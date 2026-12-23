import Canon.Lemmas.LanglandsStatement.Semipurity.VectorFieldBasis
import Canon.Lemmas.LanglandsStatement.Semipurity.NilpotentDual
import Mathlib.Algebra.Module.Opposite

/-!
# Lattices in the dual module

Let `v_j` be elements of `D` normalising the functions `R`. If a module is the union of finitely
generated `R`-submodules stable under the `v_j`, and so is `D` from both sides under the
commutators, every `Ext^n(M, D)` is the union of finitely generated right `R`-submodules stable
under right multiplication by the `v_j`. The induction runs over modules with twisted operators,
which have free covers with operators of the same kind.

## Main results

* `Semipurity.hasStableLattices_ext`: the statement for twisted operators.
* `Semipurity.IsLatticeModule.hasStableLattices_ext`: the case of the actions of the `v_j`.
* `Semipurity.exists_rightStable_orderLT`: the hypothesis on `D` in a differential frame.
-/

universe w u

open CategoryTheory Abelian MulOpposite

noncomputable section

namespace Semipurity

variable {R D : Type u} [CommRing R] [Ring D] (ψ : R →+* D) {e : ℕ}

/-- Every finite set lies in a finitely generated submodule over the functions stable under the
operators. -/
def HasStableLattices {D : Type*} [Ring D] (ψ : R →+* D) {N : Type*} [AddCommGroup N]
    [Module D N] (T : Fin e → N → N) : Prop :=
  ∀ s : Finset N, ∃ (r : ℕ) (m : Fin r → N),
    (∀ x ∈ s, x ∈ (combination ψ m).range) ∧ ∀ j a, T j (m a) ∈ (combination ψ m).range

/-- The functions as multipliers from the right. -/
def rightScalars : R →+* Dᵐᵒᵖ :=
  ψ.toOpposite fun a b => (Commute.all a b).map ψ

theorem rightScalars_smul (a : R) (P : D) : rightScalars ψ a • P = P * ψ a :=
  rfl

theorem rightMulHom_one : rightMulHom (1 : D) = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext fun P => mul_one P)

theorem rightMulHom_mul (a b : D) : rightMulHom (a * b) = rightMulHom a ≫ rightMulHom b :=
  ModuleCat.hom_ext (LinearMap.ext fun P => (mul_assoc P a b).symm)

theorem rightMulHom_add (a b : D) : rightMulHom (a + b) = rightMulHom a + rightMulHom b :=
  ModuleCat.hom_ext (LinearMap.ext fun P => mul_add P a b)

theorem rightMulHom_zero : rightMulHom (0 : D) = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun P => mul_zero P)

variable [HasExt.{w} (ModuleCat.{u} D)]

/-- The right module structure on extensions by the ring. -/
@[reducible]
def rightExtModule (M : ModuleCat.{u} D) (n : ℕ) :
    Module Dᵐᵒᵖ (Ext.{w} M (ModuleCat.of D D) n) where
  smul Q x := x.comp (Ext.mk₀ (rightMulHom Q.unop)) (add_zero n)
  one_smul x := by
    change x.comp (Ext.mk₀ (rightMulHom (1 : D))) (add_zero n) = x
    rw [rightMulHom_one, Ext.comp_mk₀_id]
  mul_smul P Q x := by
    change x.comp (Ext.mk₀ (rightMulHom (Q.unop * P.unop))) (add_zero n) =
      (x.comp (Ext.mk₀ (rightMulHom Q.unop)) (add_zero n)).comp (Ext.mk₀ (rightMulHom P.unop))
        (add_zero n)
    rw [rightMulHom_mul, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]
  smul_zero Q := Ext.zero_comp _ _ _ _ _
  smul_add Q x y := Ext.add_comp _ _ _ _
  add_smul P Q x := by
    change x.comp (Ext.mk₀ (rightMulHom (P.unop + Q.unop))) (add_zero n) = _
    rw [rightMulHom_add, Ext.mk₀_add, Ext.comp_add]
    rfl
  zero_smul x := by
    change x.comp (Ext.mk₀ (rightMulHom (0 : D))) (add_zero n) = 0
    rw [rightMulHom_zero, Ext.mk₀_zero, Ext.comp_zero]

attribute [local instance] rightExtModule

theorem rightExt_smul_def {M : ModuleCat.{u} D} {n : ℕ} (Q : D)
    (x : Ext.{w} M (ModuleCat.of D D) n) :
    op Q • x = x.comp (Ext.mk₀ (rightMulHom Q)) (add_zero n) :=
  rfl

theorem addEquiv₀_smul {M : ModuleCat.{u} D} (Q : D) (x : Ext.{w} M (ModuleCat.of D D) 0)
    (m : M) : (Ext.addEquiv₀ (op Q • x)).hom m = ((Ext.addEquiv₀ x).hom m : D) * Q := by
  obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  rw [rightExt_smul_def, Ext.addEquiv₀_symm_apply, Ext.mk₀_comp_mk₀, ← Ext.addEquiv₀_symm_apply,
    ← Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rfl

variable {ψ} {v : Fin e → D} {δ : Fin e → R → R}
  (hv : ∀ j a, v j * ψ a = ψ a * v j + ψ (δ j a))
  (hfin : ∀ s : Finset D, ∃ (r : ℕ) (t : Fin r → D), (∀ P ∈ s, P ∈ (combination ψ t).range) ∧
    (∀ j a, v j * t a - t a * v j ∈ (combination ψ t).range) ∧
    ∀ a x, t a * ψ x ∈ (combination ψ t).range)
  (hfin' : ∀ s : Finset D, ∃ (r : ℕ) (t : Fin r → D),
    (∀ P ∈ s, P ∈ (combination (rightScalars ψ) t).range) ∧
    (∀ j a, v j * t a - t a * v j ∈ (combination (rightScalars ψ) t).range) ∧
    ∀ a x, ψ x * t a ∈ (combination (rightScalars ψ) t).range)

section

variable {M : Type u} [AddCommGroup M] [Module D M] {θ : Fin e → AddMonoid.End M}
  (hθ : ∀ j, IsTwisted (v j) (θ j))

omit [HasExt.{w} (ModuleCat.{u} D)] in
include hv hθ in
/-- A twisted operator keeps combinations of vectors whose images are combinations. -/
theorem twisted_range_combination (j : Fin e) {r : ℕ} {m : Fin r → M}
    (hm : ∀ a, θ j (m a) ∈ (combination ψ m).range) {y : M}
    (hy : y ∈ (combination ψ m).range) : θ j y ∈ (combination ψ m).range := by
  obtain ⟨c, rfl⟩ := hy
  rw [combination_apply, map_sum]
  refine sum_mem fun a _ => ?_
  rw [hθ j, commutatorHom_apply, hv, add_sub_cancel_left]
  exact add_mem (smul_mem_range_combination ψ _ (self_mem_range_combination ψ m a))
    (smul_mem_range_combination ψ _ (hm a))

include hv hfin' in
/-- Lattices in degree zero. -/
theorem hasStableLattices_ext_zero [IsNoetherianRing R] [Module.Finite D M]
    (hlat : HasStableLattices ψ fun j y => θ j y) :
    HasStableLattices (N := Ext.{w} (ModuleCat.of D M) (ModuleCat.of D D) 0) (rightScalars ψ)
      fun j x => twistExt (hθ j) 0 x := by
  classical
  intro s
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := D) (M := M)
  obtain ⟨r, m, hmS, hm⟩ := hlat S
  have htop : Submodule.span D (Set.range m) = ⊤ := eq_top_iff.2 (hS ▸ Submodule.span_le.2 fun y hy => by
    obtain ⟨c, rfl⟩ := hmS y hy
    rw [combination_apply]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
  obtain ⟨q, t, ht, htv, htψ⟩ :=
    hfin' (s.biUnion fun x : Ext.{w} (ModuleCat.of D M) (ModuleCat.of D D) 0 =>
      Finset.univ.image fun a => ((Ext.addEquiv₀ x).hom (m a) : D))
  let := Module.compHom D (rightScalars ψ)
  let := Module.compHom (Ext.{w} (ModuleCat.of D M) (ModuleCat.of D D) 0) (rightScalars ψ)
  let L : Submodule R D := Submodule.span R (Set.range t)
  have hL : ∀ P, P ∈ L ↔ P ∈ (combination (rightScalars ψ) t).range := fun P =>
    (Submodule.mem_span_range_iff_exists_fun R).trans Iff.rfl
  have hψL : ∀ (x : R) {P : D}, P ∈ L → ψ x * P ∈ L := fun x P hP => by
    obtain ⟨c, rfl⟩ := (hL P).1 hP
    rw [hL, combination_apply, Finset.mul_sum]
    refine sum_mem fun a _ => ?_
    rw [rightScalars_smul, ← mul_assoc]
    exact smul_mem_range_combination (rightScalars ψ) (c a) (htψ a x)
  have hvL : ∀ j {P : D}, P ∈ L → commutatorHom (v j) P ∈ L := fun j P hP => by
    obtain ⟨c, rfl⟩ := (hL P).1 hP
    rw [hL, combination_apply, map_sum]
    refine sum_mem fun a _ => ?_
    rw [rightScalars_smul, commutatorHom_apply, show v j * (t a * ψ (c a)) - t a * ψ (c a) * v j =
        (v j * t a - t a * v j) * ψ (c a) + t a * ψ (δ j (c a)) by
      rw [mul_assoc (t a), eq_sub_of_add_eq (hv j (c a)).symm]; noncomm_ring]
    exact add_mem (smul_mem_range_combination (rightScalars ψ) (c a) (htv j a))
      (smul_mem_range_combination (rightScalars ψ) _ (self_mem_range_combination _ t a))
  let ev : Ext.{w} (ModuleCat.of D M) (ModuleCat.of D D) 0 →ₗ[R] (Fin r → D) :=
    { toFun := fun x a => (Ext.addEquiv₀ x).hom (m a)
      map_add' := fun x y => funext fun a => by rw [map_add]; rfl
      map_smul' := fun c x => funext fun a => addEquiv₀_smul (ψ c) x (m a) }
  have hev : Function.Injective ev := fun x y h => Ext.addEquiv₀.injective
    (ModuleCat.hom_ext (LinearMap.ext_on htop fun _ hy => by
      obtain ⟨a, rfl⟩ := hy
      exact congrFun h a))
  let P : Submodule R (Fin r → D) := Submodule.pi Set.univ fun _ => L
  have hP : P.FG := Submodule.fg_pi fun _ => Submodule.fg_span (Set.finite_range t)
  have hH : (P.comap ev).FG := by
    have := isNoetherian_of_fg_of_noetherian P hP
    refine Submodule.fg_of_fg_map_injective ev hev ?_
    have := isNoetherian_of_le (Submodule.map_comap_le ev P)
    exact Module.Finite.iff_fg.1 inferInstance
  obtain ⟨p, ξ, hξ⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hH
  have hmem : ∀ x : Ext.{w} (ModuleCat.of D M) (ModuleCat.of D D) 0,
      (∀ a, (Ext.addEquiv₀ x).hom (m a) ∈ L) →
      x ∈ (combination (rightScalars ψ) ξ).range := fun x hx =>
    (Submodule.mem_span_range_iff_exists_fun R).1 (hξ.symm.le
      (Submodule.mem_comap.2 fun a _ => hx a))
  refine ⟨p, ξ, fun x hx => hmem x fun a => (hL _).2 (ht _ (Finset.mem_biUnion.2
    ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)), fun j b => hmem _ fun a => ?_⟩
  have hb : ∀ a, (Ext.addEquiv₀ (ξ b)).hom (m a) ∈ L := fun a =>
    Submodule.mem_comap.1 (hξ.le (Submodule.subset_span ⟨b, rfl⟩)) a trivial
  rw [addEquiv₀_twistExt]
  refine sub_mem ?_ (hvL j (hb a))
  obtain ⟨c, hc⟩ := hm j a
  rw [← show combination ψ m c = θ j (m a) from hc, combination_apply, map_sum]
  refine sum_mem fun a' _ => ?_
  rw [map_smul, smul_eq_mul]
  exact hψL _ (hb a')

end

omit [HasExt.{w} (ModuleCat.{u} D)] in
include hfin in
/-- A free module with twisted operators whose values on the basis have functions as coefficients
has stable lattices. -/
theorem hasStableLattices_freeTwist {r : ℕ} (C : Fin e → Fin r → Fin r → R) :
    HasStableLattices ψ fun j (c : Fin r → D) => freeTwist (v j) (fun a b => ψ (C j a b)) c := by
  classical
  intro s
  obtain ⟨q, t, ht, htv, htψ⟩ := hfin (s.biUnion fun c => Finset.univ.image c)
  let n : Fin (q * r) → Fin r → D := fun i =>
    Pi.single (finProdFinEquiv.symm i).2 (t (finProdFinEquiv.symm i).1)
  have hn : ∀ a i, Pi.single i (t a) ∈ (combination ψ n).range := fun a i => by
    have := self_mem_range_combination ψ n (finProdFinEquiv (a, i))
    simpa only [n, Equiv.symm_apply_apply] using this
  have hP : ∀ i {P : D}, P ∈ (combination ψ t).range →
      Pi.single i P ∈ (combination ψ n).range := by
    rintro i _ ⟨d, rfl⟩
    rw [combination_apply, ← AddMonoidHom.single_apply, map_sum]
    refine sum_mem fun a _ => ?_
    rw [AddMonoidHom.single_apply, Pi.single_smul]
    exact smul_mem_range_combination ψ _ (hn a i)
  refine ⟨q * r, n, fun c hc => ?_, fun j l => ?_⟩
  · rw [← Finset.univ_sum_single c]
    exact sum_mem fun i _ => hP i (ht _ (Finset.mem_biUnion.2
      ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))
  · obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective l
    simp only [n, Equiv.symm_apply_apply]
    have hone : Pi.single i (t a) = t a • (Pi.single i 1 : Fin r → D) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hone, isTwisted_freeTwist _ (t a) _, freeTwist_single, ← Pi.single_smul, smul_eq_mul,
      mul_one, commutatorHom_apply]
    refine add_mem (hP i (htv j a)) ?_
    rw [← Finset.univ_sum_single (t a • fun b => ψ (C j i b))]
    exact sum_mem fun b _ => hP b (htψ a _)

include hv hfin hfin' in
/-- Extensions by the ring of a module with stable lattices have stable lattices. -/
theorem hasStableLattices_ext [IsNoetherianRing R] [IsNoetherianRing D] :
    ∀ (n : ℕ) {M : Type u} [AddCommGroup M] [Module D M] [Module.Finite D M]
      {θ : Fin e → AddMonoid.End M} (hθ : ∀ j, IsTwisted (v j) (θ j)),
      HasStableLattices ψ (fun j y => θ j y) →
      HasStableLattices (N := Ext.{w} (ModuleCat.of D M) (ModuleCat.of D D) n) (rightScalars ψ)
        fun j x => twistExt (hθ j) n x
  | 0, M, _, _, _, θ, hθ, hlat => hasStableLattices_ext_zero hv hfin' hθ hlat
  | n + 1, M, _, _, _, θ, hθ, hlat => by
    classical
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := D) (M := M)
    obtain ⟨r, m, hmS, hm⟩ := hlat S
    choose C hC using hm
    let θ' : Fin e → AddMonoid.End (Fin r → D) := fun j =>
      freeTwist (v j) fun a b => ψ (C j a b)
    have hθ' : ∀ j, IsTwisted (v j) (θ' j) := fun j => isTwisted_freeTwist _
    let p : (Fin r → D) →ₗ[D] M := Fintype.linearCombination D m
    have hp1 : ∀ a, p (Pi.single a 1) = m a := fun a =>
      (Fintype.linearCombination_apply_single D m a 1).trans (one_smul _ _)
    have hsurj : Function.Surjective p := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hS, Submodule.span_le]
      intro y hy
      obtain ⟨c, rfl⟩ := hmS y hy
      exact ⟨fun a => ψ (c a), rfl⟩
    have hp : ∀ j c, p (θ' j c) = θ j (p c) := fun j c => by
      rw [← Finset.univ_sum_single c]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show Pi.single a (c a) = c a • (Pi.single a 1 : Fin r → D) by
          rw [← Pi.single_smul, smul_eq_mul, mul_one],
        hθ' j, map_add, map_smul, map_smul, map_smul, hθ j, hp1]
      change _ + c a • p (freeTwist (v j) _ _) = _
      rw [freeTwist_single]
      exact congrArg (_ + c a • ·) (hC j a)
    let θK : Fin e → AddMonoid.End (LinearMap.ker p) := fun j => AddMonoidHom.mk'
      (fun c => ⟨θ' j c, by rw [LinearMap.mem_ker, hp, c.2, map_zero]⟩)
      fun c d => Subtype.ext (map_add (θ' j) _ _)
    have hK : ∀ j, IsTwisted (v j) (θK j) := fun j P c => Subtype.ext (hθ' j P c)
    have : Module.Finite D (LinearMap.ker p) :=
      Module.Finite.iff_fg.2 (IsNoetherian.noetherian _)
    have hlatK : HasStableLattices ψ fun j (y : LinearMap.ker p) => θK j y := fun s => by
      obtain ⟨q, g₀, hs, hg₀⟩ :=
        hasStableLattices_freeTwist hfin C (s.map (Function.Embedding.subtype _))
      obtain ⟨q', g, hg⟩ := exists_combination_inter ψ (LinearMap.ker p) g₀
      exact ⟨q', g, fun x hx => (hg x).2 (hs _ (Finset.mem_map_of_mem _ hx)), fun j a => (hg _).2
        (twisted_range_combination hv hθ' j (hg₀ j)
          ((hg _).1 (self_mem_range_combination ψ g a)))⟩
    intro s
    have hseq := LinearMap.shortExact_shortComplexKer hsurj
    have : Projective (ModuleCat.of D (Fin r → D)) :=
      (IsProjective.iff_projective _).1 (Module.Projective.of_free (R := D))
    choose y hy using fun x : Ext.{w} (ModuleCat.of D M) (ModuleCat.of D D) (n + 1) =>
      Ext.contravariant_sequence_exact₃ hseq (ModuleCat.of D D) x
        (Ext.eq_zero_of_projective _) (add_comm 1 n)
    obtain ⟨q, ξ, hξs, hξ⟩ := hasStableLattices_ext n hK hlatK (s.image y)
    let conn : Ext.{w} (ModuleCat.of D (LinearMap.ker p)) (ModuleCat.of D D) n →+
        Ext.{w} (ModuleCat.of D M) (ModuleCat.of D D) (n + 1) :=
      AddMonoidHom.mk' (fun z => hseq.extClass.comp z (add_comm 1 n))
        fun z z' => Ext.comp_add _ _ _ _
    have hmap : ∀ z, z ∈ (combination (rightScalars ψ) ξ).range →
        conn z ∈ (combination (rightScalars ψ) fun a => conn (ξ a)).range := by
      rintro _ ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      rw [combination_apply, combination_apply, map_sum]
      exact Finset.sum_congr rfl fun a _ => Ext.comp_assoc_of_third_deg_zero _ _ _ (add_comm 1 n)
    refine ⟨q, fun a => conn (ξ a), fun x hx => ?_, fun j a => ?_⟩
    · rw [← hy x]
      exact hmap _ (hξs _ (Finset.mem_image_of_mem _ hx))
    · change twistExt (hθ j) (n + 1) (hseq.extClass.comp (ξ a) (add_comm 1 n)) ∈ _
      rw [twistExt_extClass_comp hsurj (hθ j) (hθ' j) (hK j) (hp j) fun _ => rfl]
      exact hmap _ (hξ j a)

include hv hfin hfin' in
/-- Every finite set of extensions by the ring of a lattice module lies in a finitely generated
right submodule over the functions stable under right multiplication by the elements. -/
theorem IsLatticeModule.hasStableLattices_ext [IsNoetherianRing R] [IsNoetherianRing D]
    {M : ModuleCat.{u} D} (hM : IsLatticeModule ψ v M) (n : ℕ) :
    HasStableLattices (rightScalars ψ)
      fun j (x : Ext.{w} M (ModuleCat.of D D) n) => op (v j) • x := by
  have := hM.1
  let θ : Fin e → AddMonoid.End M := fun j => DistribSMul.toAddMonoidHom M (v j)
  have hθ : ∀ j, IsTwisted (v j) (θ j) := fun j P m => by
    change v j • P • m = _ + P • v j • m
    rw [commutatorHom_apply, sub_smul, mul_smul, mul_smul, sub_add_cancel]
  have key : ∀ j (x : Ext.{w} M (ModuleCat.of D D) n), op (v j) • x = twistExt (hθ j) n x := fun j x => by
    have hlin : (hθ j).linearPart = 0 := ModuleCat.hom_ext (LinearMap.ext fun m => sub_self _)
    rw [twistExt_apply, hlin, Ext.mk₀_zero, Ext.zero_comp, zero_add, rightExt_smul_def]
  simp only [key]
  exact Semipurity.hasStableLattices_ext hv hfin hfin' n hθ hM.2

omit [HasExt.{w} (ModuleCat.{u} D)] in
/-- Operators of bounded order are combinations of finitely many over the functions from the
right. -/
theorem exists_rightCombination_orderLT {n : ℕ} (Φ : DifferentialFrame R D n) :
    ∀ d, ∃ (r : ℕ) (t : Fin r → D), (∀ a, t a ∈ Φ.orderLT d) ∧
      ∀ P ∈ Φ.orderLT d, P ∈ (combination (rightScalars Φ.coeff) t).range
  | 0 => ⟨0, Fin.elim0, fun a => a.elim0, fun P hP => by
      rw [Φ.orderLT_zero, AddSubgroup.mem_bot] at hP
      rw [hP]
      exact zero_mem _⟩
  | d + 1 => by
    obtain ⟨q, t, ht, hmem⟩ := exists_rightCombination_orderLT Φ d
    obtain ⟨r, t', ht', hmem'⟩ := exists_combination_orderLT Φ (d + 1)
    have hl : ∀ P ∈ Φ.orderLT d,
        P ∈ (combination (rightScalars Φ.coeff) (Fin.append t' t)).range := fun P hP => by
      obtain ⟨c, rfl⟩ := hmem P hP
      rw [combination_apply]
      refine sum_mem fun a _ => smul_mem_range_combination _ _ ?_
      rw [← Fin.append_right t' t a]
      exact self_mem_range_combination _ _ _
    refine ⟨r + q, Fin.append t' t, fun a => ?_, fun P hP => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) a
      · simpa using ht' i
      · simpa using Φ.orderLT_mono (Nat.le_succ d) (ht i)
    obtain ⟨c, rfl⟩ := hmem' P hP
    rw [combination_apply]
    refine sum_mem fun a _ => ?_
    rw [smul_eq_mul, ← sub_sub_cancel (t' a * Φ.coeff (c a)) (Φ.coeff (c a) * t' a),
      ← rightScalars_smul]
    refine sub_mem (smul_mem_range_combination _ _ ?_) (hl _ (Φ.commutator_coeff_mem (ht' a) _))
    rw [← Fin.append_left t' t a]
    exact self_mem_range_combination _ _ _

omit [HasExt.{w} (ModuleCat.{u} D)] in
/-- Operators of bounded order form finite lattices from the right stable under commutators with
operators of order one and under functions on the left. -/
theorem exists_rightStable_orderLT {n : ℕ} (Φ : DifferentialFrame R D n)
    (hv : ∀ j, v j ∈ Φ.orderLT 2) (s : Finset D) :
    ∃ (r : ℕ) (t : Fin r → D), (∀ P ∈ s, P ∈ (combination (rightScalars Φ.coeff) t).range) ∧
      (∀ j a, v j * t a - t a * v j ∈ (combination (rightScalars Φ.coeff) t).range) ∧
      ∀ a x, Φ.coeff x * t a ∈ (combination (rightScalars Φ.coeff) t).range := by
  choose dP hdP using Φ.exists_mem_orderLT
  obtain ⟨r, t, ht, hmem⟩ := exists_rightCombination_orderLT Φ (s.sup fun P => dP P + 1)
  exact ⟨r, t,
    fun P hP => hmem P (Φ.orderLT_mono (Finset.le_sup (f := fun P => dP P + 1) hP) (hdP P)),
    fun j a => hmem _ (commutator_mem_orderLT Φ (hv j) (ht a)),
    fun a x => hmem _ (Φ.coeff_mul_mem_orderLT (ht a) x)⟩

end Semipurity
