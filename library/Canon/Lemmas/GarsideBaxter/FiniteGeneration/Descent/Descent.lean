/-
Descent of finite cohomology along a finite extension of the field.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Eval
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Descent.BaseChange
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Descent of finite cohomology

If `L` is a finite extension of `k` and the cohomology of `L ⊗ H` is finite over classes of even
degree, then so is that of `H`: every such class is a combination of images of classes of `H`,
and `Ext_H(k, V) → Ext_{L ⊗ H}(L, L ⊗ V)` is injective.

* `GarsideBaxter.FiniteGeneration.EvenClass.baseChange`: the image of a class.
* `GarsideBaxter.FiniteGeneration.IsFiniteOver.of_mem_span`: classes which are combinations of
  new ones.
* `GarsideBaxter.FiniteGeneration.HasFiniteCohomology.of_baseChange`: the descent.
-/

noncomputable section

universe u v w

open CategoryTheory Abelian Limits
open scoped TensorProduct ModuleCat

namespace GarsideBaxter.FiniteGeneration

section Span

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] {ι : Type v} {κ : Type w}
  {χ : ι → EvenClass k H} {χ' : κ → EvenClass k H} {V : ModuleCat.{u} H}

/-- Classes which are linear combinations of new classes: finiteness over them gives finiteness
over the new classes. -/
theorem IsFiniteOver.of_mem_span
    (hχ : ∀ i, (χ i).element ∈ Submodule.span k (Set.range fun j => (χ' j).element))
    (h : IsFiniteOver χ V) : IsFiniteOver χ' V := by
  have hle : Submodule.span k (Set.range fun j => (χ' j).element) ≤
      LinearMap.range (classEval χ').toLinearMap :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨MvPolynomial.X j, classEval_X χ' j⟩)
  choose g hg using fun i => hle (hχ i)
  exact IsFiniteOver.of_classEval g (fun i => (hg i).symm) h

end Span

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] (L : Type u) [Field L] [Algebra k L]

namespace BaseChange

/-- The trivial module extends to the trivial module. -/
def trivialIso : (functor k L H).obj (Bialgebra.trivialModule k H) ≅
    Bialgebra.trivialModule L (L ⊗[k] H) :=
  let e : L ⊗[k] Bialgebra.trivialModule k H ≃ₗ[k] L :=
    (TensorProduct.congr (LinearEquiv.refl k L) (Bialgebra.trivialModuleEquiv k H)).trans
      (TensorProduct.rid k L)
  have he : ∀ a x, e (rep L _ a x) = (Bialgebra.counitAlgHom L (L ⊗[k] H) a : L) * e x := by
    intro a x
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_mul]
    | tmul l h =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy, mul_add]
      | tmul l' c =>
        rw [rep_tmul]
        show (Bialgebra.trivialModuleEquiv k H (h • c)) • (l * l') =
          (Coalgebra.counit (R := k) h • Coalgebra.counit (R := L) l) *
            (Bialgebra.trivialModuleEquiv k H c • l')
        rw [Bialgebra.trivialModuleEquiv_smul, CommSemiring.counit_apply]
        simp only [Algebra.smul_def, map_mul]
        ring
  let e' : Carrier (k := k) L (Bialgebra.trivialModule k H) ≃ₗ[L ⊗[k] H]
      Bialgebra.trivialModule L (L ⊗[k] H) :=
    { toFun := fun x => e x
      invFun := fun c => e.symm c
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := map_add e
      map_smul' := he }
  e'.toModuleIso

variable {X Y : ModuleCat.{u} H}

/-- A scalar of `k` becomes the same scalar of `L`. -/
theorem map_smul_id (r : k) (M : ModuleCat.{u} H) :
    (functor k L H).map (r • 𝟙 M) = algebraMap k L r • 𝟙 ((functor k L H).obj M) :=
  ModuleCat.hom_ext (carrier_hom_ext L fun l m => by
    show l ⊗ₜ[k] (algebraMap k H r • (show M from m)) =
      rep L M (algebraMap L (L ⊗[k] H) (algebraMap k L r)) (l ⊗ₜ[k] m)
    rw [Algebra.TensorProduct.algebraMap_apply, rep_tmul, Algebra.algebraMap_self,
      RingHom.id_apply, one_smul, algebraMap_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', Algebra.smul_def])

/-- The functor is semilinear on `Ext`. -/
theorem map_smul_ext {n : ℕ} (r : k) (x : Ext.{u} X Y n) :
    (r • x).mapExactFunctor (functor k L H) =
      algebraMap k L r • x.mapExactFunctor (functor k L H) := by
  rw [Ext.smul_eq_comp_mk₀, Ext.smul_eq_comp_mk₀, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, map_smul_id]

end BaseChange

open BaseChange

/-- The image of an even class over a larger field. -/
def EvenClass.baseChange (c : EvenClass k H) : EvenClass L (L ⊗[k] H) where
  degree := c.degree
  even := c.even
  cls := (Ext.mk₀ (trivialIso L).inv).comp
    ((c.cls.mapExactFunctor (functor k L H)).comp (Ext.mk₀ (trivialIso L).hom) (add_zero c.degree))
    (zero_add c.degree)

namespace BaseChange

variable {ι : Type v} {χ : ι → EvenClass k H} {V : ModuleCat.{u} H}

/-- The image of a class out of the trivial module. -/
def extMap (n : ℕ) :
    Ext.{u} (Bialgebra.trivialModule k H) V n →+
      Ext.{u} (Bialgebra.trivialModule L (L ⊗[k] H)) ((functor k L H).obj V) n :=
  AddMonoidHom.mk'
    (fun x => (Ext.mk₀ (trivialIso L).inv).comp (x.mapExactFunctor (functor k L H)) (zero_add n))
    fun x y => by rw [Ext.mapExactFunctor_add, Ext.comp_add]

/-- The image of a class is zero only for zero. -/
theorem extMap_injective (n : ℕ) : Function.Injective (extMap L (V := V) (H := H) (k := k) n) :=
  (injective_iff_map_eq_zero _).2 fun x hx => eq_zero_of_map_eq_zero L x (by
    have h := congrArg (fun y => (Ext.mk₀ (trivialIso L).hom).comp y (zero_add n)) hx
    change (Ext.mk₀ (trivialIso L).hom).comp
      ((Ext.mk₀ (trivialIso L).inv).comp _ (zero_add n)) (zero_add n) =
        (Ext.mk₀ (trivialIso L).hom).comp 0 (zero_add n) at h
    rwa [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp, Ext.comp_zero] at h)

/-- The image is compatible with precomposition. -/
theorem extMap_comp (c : EvenClass k H) (n : ℕ)
    (x : Ext.{u} (Bialgebra.trivialModule k H) V n) :
    extMap L (c.degree + n) (c.cls.comp x rfl) =
      (c.baseChange L).cls.comp (extMap L n x) rfl := by
  show (Ext.mk₀ (trivialIso L).inv).comp ((c.cls.comp x rfl).mapExactFunctor (functor k L H))
    (zero_add (c.degree + n)) = _
  rw [Ext.mapExactFunctor_comp]
  show _ = ((Ext.mk₀ (trivialIso L).inv).comp
    ((c.cls.mapExactFunctor (functor k L H)).comp (Ext.mk₀ (trivialIso L).hom)
      (add_zero c.degree)) (zero_add c.degree)).comp
    ((Ext.mk₀ (trivialIso L).inv).comp (x.mapExactFunctor _) (zero_add n)) rfl
  rw [Ext.comp_assoc (Ext.mk₀ (trivialIso L).inv)
      ((c.cls.mapExactFunctor _).comp (Ext.mk₀ (trivialIso L).hom) (add_zero c.degree))
      _ (zero_add _) rfl (by omega),
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]

variable (χ V)

/-- The map of total extension groups. -/
def totalHom : ExtModule χ V →+
    ExtModule (fun i => (χ i).baseChange L) ((functor k L H).obj V) :=
  DirectSum.toAddMonoid (β := fun m => Ext.{u} (Bialgebra.trivialModule k H) V m) fun n =>
    (ExtModule.of (χ := fun i => (χ i).baseChange L) n).toAddMonoidHom.comp (extMap L n)

/-- The value of `totalHom` in one degree. -/
theorem totalHom_of (n : ℕ) (x : Ext.{u} (Bialgebra.trivialModule k H) V n) :
    totalHom L χ V (ExtModule.of n x) =
      ExtModule.of (χ := fun i => (χ i).baseChange L) n (extMap L n x) := by
  delta totalHom
  exact DirectSum.toAddMonoid_of (β := fun m => Ext.{u} (Bialgebra.trivialModule k H) V m)
    (fun n => (ExtModule.of (χ := fun i => (χ i).baseChange L) n).toAddMonoidHom.comp
      (extMap L n)) n x

/-- The map of total extension groups, over the polynomial ring. -/
def totalMap : ExtModule χ V →ₛₗ[(MvPolynomial.map (algebraMap k L) :
      MvPolynomial ι k →+* MvPolynomial ι L)]
    ExtModule (fun i => (χ i).baseChange L) ((functor k L H).obj V) :=
  let F := totalHom L χ V
  have hF := totalHom_of L χ V
  have hC : ∀ (r : k) x, F (r • x) = algebraMap k L r • F x := fun r x => by
    induction x using ExtModule.induction_on with
    | h0 => rw [smul_zero, map_zero, smul_zero]
    | hadd a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
    | hof n y =>
      rw [← map_smul, hF, hF, ← map_smul]
      congr 1
      show (Ext.mk₀ (trivialIso L).inv).comp ((r • y).mapExactFunctor (functor k L H))
        (zero_add n) = _
      rw [map_smul_ext, Ext.comp_smul]
      rfl
  have hX : ∀ (i : ι) x, F ((MvPolynomial.X i : MvPolynomial ι k) • x) =
      (MvPolynomial.X i : MvPolynomial ι L) • F x := fun i x => by
    induction x using ExtModule.induction_on with
    | h0 => rw [smul_zero, map_zero, smul_zero]
    | hadd a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
    | hof n y =>
      rw [ExtModule.X_smul_of, hF, hF, ExtModule.X_smul_of, extMap_comp]
      rfl
  { toFun := F
    map_add' := map_add F
    map_smul' := fun p x => by
      induction p using MvPolynomial.induction_on generalizing x with
      | C r =>
        rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
          algebraMap_smul, algebraMap_smul, hC]
      | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
      | mul_X p i hp => rw [mul_smul, hp, hX, map_mul, MvPolynomial.map_X, mul_smul] }

/-- The map of total extension groups is injective. -/
theorem totalMap_injective : Function.Injective (totalMap L χ V) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun x hx => ExtModule.ext_component fun n => ?_
  refine extMap_injective L n ?_
  rw [map_zero, map_zero]
  have hx' : totalHom L χ V x = 0 := hx
  have key : ∀ y, ExtModule.component n (totalHom L χ V y) =
      extMap L n (ExtModule.component n y) := fun y => by
    induction y using ExtModule.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hof m y =>
      rw [totalHom_of]
      rcases eq_or_ne n m with rfl | hne
      · rw [ExtModule.component_of_self, ExtModule.component_of_self]
      · rw [ExtModule.component_of_ne hne, ExtModule.component_of_ne hne, map_zero]
  rw [← key, hx', map_zero]

variable [FiniteDimensional k L]

omit [FiniteDimensional k L] in
/-- Finite-dimensional modules extend to finite-dimensional modules. -/
theorem finiteDimensional_obj [FiniteDimensional k V] :
    FiniteDimensional L ((functor k L H).obj V) := by
  let e : L ⊗[k] V →ₗ[L] (functor k L H).obj V :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun l x => by
        show l • x = rep L V (algebraMap L (L ⊗[k] H) l) x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => rw [smul_add, map_add, ha, hb]
        | tmul l' m =>
          rw [Algebra.TensorProduct.algebraMap_apply, rep_tmul, Algebra.algebraMap_self,
            RingHom.id_apply, one_smul, TensorProduct.smul_tmul', smul_eq_mul] }
  exact Module.Finite.of_surjective e fun x => ⟨x, rfl⟩

variable {χ V}

/-- Finiteness over the images gives finiteness over the classes. -/
theorem isFiniteOver_of_baseChange [Finite ι]
    (h : IsFiniteOver (fun i => (χ i).baseChange L) ((functor k L H).obj V)) :
    IsFiniteOver χ V := by
  classical
  let f : MvPolynomial ι k →+* MvPolynomial ι L := MvPolynomial.map (algebraMap k L)
  let : Algebra (MvPolynomial ι k) (MvPolynomial ι L) := f.toAlgebra
  let W := ExtModule (fun i => (χ i).baseChange L) ((functor k L H).obj V)
  let : Module (MvPolynomial ι k) W := Module.compHom W f
  have : IsScalarTower (MvPolynomial ι k) (MvPolynomial ι L) W :=
    ⟨fun p q x => mul_smul (f p) q x⟩
  let b := Module.finBasis k L
  have : Module.Finite (MvPolynomial ι k) (MvPolynomial ι L) := by
    refine Module.finite_def.2 ⟨Finset.univ.image fun i => MvPolynomial.C (b i),
      eq_top_iff.2 fun q _ => ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    induction q using MvPolynomial.induction_on with
    | C l =>
      rw [← b.sum_repr l, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      have := Submodule.smul_mem (Submodule.span (MvPolynomial ι k)
        (Set.range fun i => MvPolynomial.C (σ := ι) (b i)))
        (MvPolynomial.C (b.repr l i)) (Submodule.subset_span ⟨i, rfl⟩)
      rwa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, MvPolynomial.map_C, ← map_mul,
        ← Algebra.smul_def] at this
    | add p q hp hq => exact Submodule.add_mem _ (hp trivial) (hq trivial)
    | mul_X p i hp =>
      have := Submodule.smul_mem _ (MvPolynomial.X i : MvPolynomial ι k) (hp trivial)
      rwa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, MvPolynomial.map_X, mul_comm] at this
  have : Module.Finite (MvPolynomial ι k) W := Module.Finite.trans (MvPolynomial ι L) W
  let φ : ExtModule χ V →ₗ[MvPolynomial ι k] W :=
    { toFun := totalMap L χ V
      map_add' := map_add _
      map_smul' := fun p x => (totalMap L χ V).map_smulₛₗ p x }
  exact Module.Finite.of_injective φ (totalMap_injective L χ V)

/-- Every class of even degree of `L ⊗ H` is a combination of images of classes of `H`. -/
theorem exists_baseChange_span (c : EvenClass L (L ⊗[k] H)) :
    ∃ (m : ℕ) (a : Fin m → EvenClass k H),
      c.element ∈ Submodule.span L (Set.range fun i => ((a i).baseChange L).element) := by
  obtain ⟨m, l, a, hz⟩ := exists_eq_sum_smul_map L
    ((Ext.mk₀ (trivialIso (H := H) L).hom).comp
      (c.cls.comp (Ext.mk₀ (trivialIso L).inv) (add_zero c.degree)) (zero_add c.degree))
  refine ⟨m, fun i => ⟨c.degree, c.even, a i⟩, ?_⟩
  have hc : c.cls = ∑ i, l i • ((⟨c.degree, c.even, a i⟩ : EvenClass k H).baseChange L).cls := by
    have h := congrArg (fun z => (Ext.mk₀ (trivialIso L).inv).comp
      (Ext.comp z (Ext.mk₀ (trivialIso L).hom) (add_zero c.degree)) (zero_add c.degree)) hz
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id,
      Ext.mk₀_id_comp, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id,
      Ext.comp_mk₀_id, Ext.sum_comp, Ext.comp_sum] at h
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Ext.smul_comp, Ext.comp_smul]
    rfl
  rw [show c.element = ExtAlgebra.of c.degree c.cls from rfl, hc]
  refine Eq.mpr (congrArg (· ∈ _) (map_sum (ExtAlgebra.of c.degree) _ Finset.univ))
    (Submodule.sum_mem _ fun i _ => ?_)
  exact (congrArg (· ∈ _) (Bialgebra.of_smul c.degree (l i) _)).mpr
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

end BaseChange

/-- **Descent along a finite extension of the field.** -/
theorem HasFiniteCohomology.of_baseChange [FiniteDimensional k L]
    (h : HasFiniteCohomology L (L ⊗[k] H)) : HasFiniteCohomology k H := by
  obtain ⟨n, χ', hχ'⟩ := h
  choose m a ha using fun j => BaseChange.exists_baseChange_span L (χ' j)
  let e := Fintype.equivFin (Σ j : Fin n, Fin (m j))
  refine ⟨_, fun t => a (e.symm t).1 (e.symm t).2, fun V _ => ?_⟩
  refine BaseChange.isFiniteOver_of_baseChange L ?_
  refine IsFiniteOver.of_mem_span (fun j => ?_)
    (hχ' _ (BaseChange.finiteDimensional_obj L (V := V)))
  refine Submodule.span_mono ?_ (ha j)
  rintro _ ⟨i, rfl⟩
  exact ⟨e ⟨j, i⟩, congrArg (fun t : Σ j : Fin n, Fin (m j) => ((a t.1 t.2).baseChange L).element)
    (e.symm_apply_apply ⟨j, i⟩)⟩

end GarsideBaxter.FiniteGeneration

end
