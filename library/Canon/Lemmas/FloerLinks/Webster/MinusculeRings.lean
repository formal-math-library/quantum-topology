import Canon.Lemmas.FloerLinks.Webster.MinusculeGlobalDimension
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.Morita.Matrix
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Rings of finite global dimension

A ring has finite global dimension on Noetherian modules when one bound serves for the projective
dimensions of all of them. Semisimple rings have it, and it passes to isomorphic rings, to
matrix rings over a Noetherian ring and to finite products.

## Main definitions

* `FloerLinks.Webster.HasFiniteGlobalDimension`: the property.

## Main statements

* `FloerLinks.Webster.hasFiniteGlobalDimension_matrix`: matrix rings.
* `FloerLinks.Webster.hasFiniteGlobalDimension_pi`: finite products.
* `FloerLinks.Webster.hasFiniteGlobalDimension_tensor`: tensor products with matrix algebras.
-/

universe u v w

open CategoryTheory Limits
open scoped TensorProduct

noncomputable section

namespace FloerLinks.Webster

/-- One bound serves for the projective dimensions of all Noetherian modules. -/
def HasFiniteGlobalDimension (A : Type u) [Ring A] : Prop :=
  ∃ d : ℕ, ∀ (M : Type u) [AddCommGroup M] [Module A M] [IsNoetherian A M],
    HasProjectiveDimensionLT (ModuleCat.of A M) (d + 1)

/-- An exact functor that keeps projectives keeps bounds on projective dimensions. -/
theorem hasProjectiveDimensionLT_map {C : Type*} [Category C] [Abelian C] [EnoughProjectives C]
    {E : Type*} [Category E] [Abelian E] (F : C ⥤ E) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ P : C, Projective P → Projective (F.obj P)) :
    ∀ (d : ℕ) (X : C), HasProjectiveDimensionLT X (d + 1) →
      HasProjectiveDimensionLT (F.obj X) (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro X h
    exact projective_iff_hasProjectiveDimensionLT_one.1
      (hF X (projective_iff_hasProjectiveDimensionLT_one.2 h))
  | succ d ih =>
    intro X h
    let S : ShortComplex C := ShortComplex.mk (kernel.ι (Projective.π X)) (Projective.π X)
      (kernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
    have hX₁ : HasProjectiveDimensionLT S.X₁ (d + 1) :=
      (hS.hasProjectiveDimensionLT_X₃_iff d (Projective.projective_over X)).1 h
    exact ((hS.map_of_exact F).hasProjectiveDimensionLT_X₃_iff d
      (hF _ (Projective.projective_over X))).2 (ih _ hX₁)

/-- Semisimple rings have finite global dimension. -/
theorem hasFiniteGlobalDimension_of_isSemisimpleRing (A : Type u) [Ring A] [IsSemisimpleRing A] :
    HasFiniteGlobalDimension A :=
  ⟨0, fun M _ _ _ => projective_iff_hasProjectiveDimensionLT_one.1
    ((IsProjective.iff_projective (R := A) M).1 (Module.projective_of_isSemisimpleRing A M))⟩

/-- Isomorphic rings of one universe have finite global dimension together. -/
theorem hasFiniteGlobalDimension_of_ringEquiv {A B : Type u} [Ring A] [Ring B] (e : A ≃+* B)
    (h : HasFiniteGlobalDimension A) : HasFiniteGlobalDimension B := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun M _ _ _ => ?_⟩
  let : Module A M := Module.compHom M e.toRingHom
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let f : M →ₛₗ[e.toRingHom] M :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have : IsNoetherian A M :=
    (LinearMap.isNoetherian_iff_of_bijective f Function.bijective_id).2 inferInstance
  have h1 : HasProjectiveDimensionLE (ModuleCat.of A M) d := hd M
  let : RingHomInvPair (RingHomClass.toRingHom e) (RingHomClass.toRingHom e.symm) :=
    RingHomInvPair.of_ringEquiv e
  let : RingHomInvPair (RingHomClass.toRingHom e.symm) (RingHomClass.toRingHom e) :=
    RingHomInvPair.of_ringEquiv e.symm
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv (M := ModuleCat.of A M)
    (N := ModuleCat.of B M) e
    { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl } d

/-- Matrix rings over a Noetherian ring of finite global dimension have it. -/
theorem hasFiniteGlobalDimension_matrix {A : Type u} [Ring A] [IsNoetherianRing A]
    (h : HasFiniteGlobalDimension A) (n : ℕ) :
    HasFiniteGlobalDimension (Matrix (Fin n) (Fin n) A) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun M _ _ _ => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton M :=
      ⟨fun x y => by
        rw [← one_smul (Matrix (Fin 0) (Fin 0) A) x, ← one_smul (Matrix (Fin 0) (Fin 0) A) y,
          Subsingleton.elim (1 : Matrix (Fin 0) (Fin 0) A) 0, zero_smul, zero_smul]⟩
    exact hasProjectiveDimensionLT_of_subsingleton M _
  let i : Fin n := ⟨0, hn⟩
  let E : ModuleCat.{u} A ≌ ModuleCat.{u} (Matrix (Fin n) (Fin n) A) :=
    ModuleCat.matrixEquivalence A i
  let N := ModuleCat.of (Matrix (Fin n) (Fin n) A) M
  let : Module A M := Module.compHom M (Matrix.scalar (Fin n) (α := A))
  have : IsScalarTower A (Matrix (Fin n) (Fin n) A) M :=
    MatrixModCat.isScalarTower_toModuleCat A N
  have : Module.Finite A M := Module.Finite.trans (Matrix (Fin n) (Fin n) A) M
  have : IsNoetherian A M := isNoetherian_of_isNoetherianRing_of_finite A M
  have h1 := hd (MatrixModCat.toModuleCatObj A M i)
  have : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  have h2 := hasProjectiveDimensionLT_map E.functor (fun P hP => (E.map_projective_iff P).2 hP) d _ h1
  have h3 : HasProjectiveDimensionLT ((E.inverse ⋙ E.functor).obj N) (d + 1) := h2
  exact hasProjectiveDimensionLT_of_iso (E.counitIso.app N) _

section Pi

variable {ι : Type w} {A : ι → Type (max u w)} [∀ i, Ring (A i)]

/-- The projection to a factor of a product of rings keeps projectives. -/
theorem projective_compHom_eval (i : ι) (P : ModuleCat.{max u w} (A i))
    (hP : Projective P) :
    Projective ((ModuleCat.restrictScalars (Pi.evalRingHom A i)).obj P) := by
  classical
  let : Module (∀ j, A j) (A i) := Module.compHom (A i) (Pi.evalRingHom A i)
  have hAi : Module.Projective (∀ j, A j) (A i) := by
    refine Module.Projective.of_split (P := A i) (M := ∀ j, A j)
      { toFun := Pi.single i, map_add' := Pi.single_add i, map_smul' := fun a x => ?_ }
      { toFun := fun a => a i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } ?_
    · funext j
      by_cases h : j = i
      · subst h
        show Pi.single j (a j * x) j = a j * Pi.single j x j
        simp
      · show Pi.single i (a i * x) j = a j * Pi.single i x j
        simp [h]
    · exact LinearMap.ext fun x => Pi.single_eq_same i x
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ((IsProjective.iff_projective (R := A i) P).2 hP)
  let : Module (∀ j, A j) P := Module.compHom P (Pi.evalRingHom A i)
  refine (IsProjective.iff_projective (R := ∀ j, A j)
    ((ModuleCat.restrictScalars (Pi.evalRingHom A i)).obj P)).1 ?_
  have : Module.Projective (∀ j, A j) (↑P →₀ A i) :=
    Module.Projective.of_equiv' (finsuppLequivDFinsupp (∀ j, A j)).symm
  exact Module.Projective.of_split (M := ↑P →₀ A i)
    { toFun := s, map_add' := map_add s, map_smul' := fun a x => s.map_smul (a i) x }
    { toFun := Finsupp.linearCombination (A i) (id : P → P)
      map_add' := map_add _
      map_smul' := fun a x => by
        have hx : (a • x : ↑P →₀ A i) = (a i) • x := Finsupp.ext fun _ => rfl
        show Finsupp.linearCombination (A i) id (a • x) = a i • _
        rw [hx, map_smul] }
    (LinearMap.ext fun x => LinearMap.congr_fun hs x)

/-- A finite product of rings of finite global dimension has it. -/
theorem hasFiniteGlobalDimension_pi [Finite ι]
    (h : ∀ i, HasFiniteGlobalDimension (A i)) : HasFiniteGlobalDimension (∀ i, A i) := by
  classical
  have := Fintype.ofFinite ι
  choose d hd using h
  refine ⟨Finset.univ.sup d, fun M _ _ _ => ?_⟩
  suffices key : ∀ (s : Finset ι) (M : Type (max u w)) [AddCommGroup M] [Module (∀ i, A i) M]
      [IsNoetherian (∀ i, A i) M],
      (∀ i ∉ s, ∀ x : M, (Pi.single i (1 : A i) : ∀ j, A j) • x = 0) →
      HasProjectiveDimensionLT (ModuleCat.of (∀ i, A i) M) (Finset.univ.sup d + 1) from
    key Finset.univ M fun i hi => absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro M _ _ _ hM
    have : Subsingleton M := subsingleton_of_forall_eq 0 fun x => by
      rw [← one_smul (∀ i, A i) x, ← Finset.univ_sum_single (1 : ∀ i, A i), Finset.sum_smul]
      exact Finset.sum_eq_zero fun i _ => hM i (Finset.notMem_empty i) x
    exact hasProjectiveDimensionLT_of_subsingleton M _
  | insert i s _ ih =>
    intro M _ _ _ hM
    let e : ∀ j, A j := Pi.single i 1
    have hcomm : ∀ a : ∀ j, A j, e * a = a * e := fun a => funext fun j => by
      by_cases h : j = i
      · subst h; simp [e]
      · simp [e, h]
    have hee : e * e = e := by rw [← Pi.single_mul, mul_one]
    let N : Submodule (∀ j, A j) M :=
      { carrier := {x | e • x = x}
        add_mem' := fun {x y} hx hy => by
          show e • (x + y) = x + y
          rw [smul_add, show e • x = x from hx, show e • y = y from hy]
        zero_mem' := smul_zero e
        smul_mem' := fun a x hx => by
          show e • a • x = a • x
          rw [← mul_smul, hcomm, mul_smul, show e • x = x from hx] }
    refine hasProjectiveDimensionLT_of_submodule N _ ?_ (ih (M ⧸ N) fun j hj x => ?_)
    · let : Module (A i) N :=
        { smul := fun a x => (Pi.single i a : ∀ j, A j) • x
          one_smul := fun x => Subtype.ext x.2
          mul_smul := fun a b x => by
            show Pi.single i (a * b) • x = Pi.single i a • Pi.single i b • x
            rw [← mul_smul, ← Pi.single_mul]
          smul_zero := fun a => smul_zero (Pi.single i a : ∀ j, A j)
          smul_add := fun a => smul_add (Pi.single i a : ∀ j, A j)
          add_smul := fun a b x => by
            show Pi.single i (a + b) • x = Pi.single i a • x + Pi.single i b • x
            rw [Pi.single_add, add_smul]
          zero_smul := fun x => by
            show Pi.single i (0 : A i) • x = 0
            rw [Pi.single_zero, zero_smul] }
      have hsmul : ∀ (a : ∀ j, A j) (x : N), a • x = (a i) • x := fun a x => by
        show a • x = (Pi.single i (a i) : ∀ j, A j) • x
        conv_lhs => rw [show x = e • x from Subtype.ext x.2.symm]
        rw [← mul_smul]
        congr 1
        funext j
        by_cases h : j = i
        · subst h; simp [e]
        · simp [e, h]
      let f : N →ₛₗ[Pi.evalRingHom A i] N :=
        { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun a x => hsmul a x }
      have : RingHomSurjective (Pi.evalRingHom A i) :=
        ⟨fun a => ⟨Pi.single i a, Pi.single_eq_same i a⟩⟩
      have : IsNoetherian (A i) N :=
        (LinearMap.isNoetherian_iff_of_bijective f Function.bijective_id).1 inferInstance
      have h0 := hd i N
      have h1 : HasProjectiveDimensionLT (ModuleCat.of (A i) N) (Finset.univ.sup d + 1) :=
        hasProjectiveDimensionLT_of_ge _ (d i + 1) _
          (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ i)))
      have hexact := ((Functor.exact_tfae (ModuleCat.restrictScalars.{max u w}
        (Pi.evalRingHom A i))).out 1 3).1 fun S hS => by
          rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
          exact hS
      have := hexact.1
      have := hexact.2
      have h2 := hasProjectiveDimensionLT_map (ModuleCat.restrictScalars (Pi.evalRingHom A i))
        (fun P hP => projective_compHom_eval i P hP) _ _ h1
      refine hasProjectiveDimensionLT_of_iso (X := (ModuleCat.restrictScalars
        (Pi.evalRingHom A i)).obj (ModuleCat.of (A i) N)) ?_ _
      exact LinearEquiv.toModuleIso
        ({ toFun := id, invFun := id, map_add' := fun _ _ => rfl,
           map_smul' := fun a x => (hsmul a x).symm,
           left_inv := fun _ => rfl, right_inv := fun _ => rfl } :
          (ModuleCat.restrictScalars (Pi.evalRingHom A i)).obj (ModuleCat.of (A i) N) ≃ₗ[∀ j, A j] N)
    · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      by_cases hji : j = i
      · subst hji
        show e • e • y = e • y
        rw [← mul_smul, hee]
      · rw [hM j (fun h => (Finset.mem_insert.1 h).elim hji hj) y]
        exact N.zero_mem

end Pi

/-- Tensor products with matrix algebras over the ground field keep finite global dimension. -/
theorem hasFiniteGlobalDimension_tensor {k : Type v} [CommRing k] {A B : Type (max u v)} [Ring A]
    [Algebra k A] [Ring B] [Algebra k B] [IsNoetherianRing A] (h : HasFiniteGlobalDimension A)
    {n : ℕ} (f : B ≃ₐ[k] Matrix (Fin n) (Fin n) k) : HasFiniteGlobalDimension (A ⊗[k] B) :=
  hasFiniteGlobalDimension_of_ringEquiv
    ((matrixEquivTensor (Fin n) k A).trans
      (Algebra.TensorProduct.congr AlgEquiv.refl f.symm)).toRingEquiv
    (hasFiniteGlobalDimension_matrix h n)

end FloerLinks.Webster
