import Canon.Lemmas.KTheory.AlgebraMorita
import Canon.Lemmas.Superalgebra.GradedEnd

/-!
# Gradations in local coordinates

The endomorphisms of a graded vector space are a central simple superalgebra, and the gradation of a
vector bundle is constant in suitable local coordinates.
-/

noncomputable section

open Bundle Topology TensorProduct KTheory KTheory.AlgebraTwist

namespace Supplements.AlgebraClasses

section Involution

variable {V : Type} [AddCommGroup V] [Module ℂ V] {γ : V →ₗ[ℂ] V} (hγ : ∀ v, γ (γ v) = v)

/-- Conjugation by an involution. -/
def conjInvolution : Module.End ℂ V ≃ₐ[ℂ] Module.End ℂ V :=
  (LinearEquiv.ofInvolutive γ hγ).conjAlgEquiv ℂ

/-- A conjugate by an involution on a vector. -/
theorem conjInvolution_apply (a : Module.End ℂ V) (v : V) : conjInvolution hγ a v = γ (a (γ v)) :=
  rfl

/-- The endomorphisms of a vector space with an involution, as a superalgebra. -/
def endSuperalgebra : TenfoldWay.SuperAlgebra ℂ :=
  superAlgebraOfInvolution (conjInvolution hγ) fun a => LinearMap.ext fun v => by
    rw [conjInvolution_apply, conjInvolution_apply, hγ, hγ]

/-- The endomorphisms of a graded vector space are a central simple superalgebra. -/
theorem isCentralSimple_endSuperalgebra [FiniteDimensional ℂ V] [Nontrivial V] :
    BrauerWall.IsCentralSimple (endSuperalgebra hγ).grading := by
  let 𝒱 : ZMod 2 → Submodule ℂ V := fun i => LinearMap.ker (γ - (-1 : ℂ) ^ i.val • LinearMap.id)
  have h𝒱 : ∀ i v, v ∈ 𝒱 i ↔ γ v = (-1 : ℂ) ^ i.val • v := fun i v => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rfl
  have h₀ : ∀ v, v ∈ 𝒱 0 ↔ γ v = v := fun v => by rw [h𝒱, ZMod.val_zero, pow_zero, one_smul]
  have h₁ : ∀ v, v ∈ 𝒱 1 ↔ γ v = -v := fun v => by
    rw [h𝒱, ZMod.val_one, pow_one, neg_one_smul]
  have hp : ∀ v, (2⁻¹ : ℂ) • (v + γ v) ∈ 𝒱 0 := fun v => (h₀ _).2 (by simp [hγ, add_comm])
  have hm : ∀ v, (2⁻¹ : ℂ) • (v - γ v) ∈ 𝒱 1 := fun v => (h₁ _).2 (by
    rw [map_smul, map_sub, hγ, ← smul_neg, neg_sub])
  have hv : ∀ v, (2⁻¹ : ℂ) • (v + γ v) + (2⁻¹ : ℂ) • (v - γ v) = v := fun v => by module
  have : IsAddTorsionFree V := .of_isTorsionFree ℂ V
  have hi : DirectSum.IsInternal 𝒱 :=
    (DirectSum.isInternal_submodule_iff_isCompl 𝒱 (i := 0) (j := 1) (by decide)
      (Set.ext (by decide))).2 ⟨Submodule.disjoint_def.2 fun v h h' =>
        self_eq_neg.1 (((h₀ v).1 h).symm.trans ((h₁ v).1 h')),
        codisjoint_iff_le_sup.2 fun v _ => Submodule.mem_sup.2 ⟨_, hp v, _, hm v, hv v⟩⟩
  let _ := hi.chooseDecomposition
  let E := involutionGrading (conjInvolution hγ)
  let _ : GradedAlgebra E := (endSuperalgebra hγ).gradedAlgebra
  have hs : ∀ i j : ZMod 2, (-1 : ℂ) ^ i.val * (-1 : ℂ) ^ j.val = (-1 : ℂ) ^ (i + j).val :=
    fun i j => by
      rw [← pow_add]
      exact neg_one_pow_congr ((by decide : ∀ i j : ZMod 2,
        Even (i.val + j.val) ↔ Even (i + j).val) i j)
  have hE : ∀ (i : ZMod 2) (f : Module.End ℂ V), f ∈ E i ↔ ∀ j, ∀ v ∈ 𝒱 j, f v ∈ 𝒱 (i + j) :=
    fun i f => by
      rw [mem_involutionGrading]
      constructor
      · intro h j v hj
        have h' := LinearMap.congr_fun h (γ v)
        rw [conjInvolution_apply, hγ, LinearMap.smul_apply, (h𝒱 j v).1 hj, map_smul, smul_smul, hs]
          at h'
        exact (h𝒱 _ _).2 h'
      · intro h
        have key : ∀ j, ∀ v ∈ 𝒱 j, γ (f (γ v)) = (-1 : ℂ) ^ i.val • f v := fun j v hj => by
          rw [(h𝒱 j v).1 hj, map_smul, map_smul, (h𝒱 _ _).1 (h j v hj), smul_smul, ← hs, mul_comm,
            mul_assoc, ← mul_pow]
          simp
        refine LinearMap.ext fun v => ?_
        have h := congrArg₂ (· + ·) (key 0 _ (hp v)) (key 1 _ (hm v))
        simp only [← map_add, ← smul_add, hv] at h
        exact h
  exact ⟨inferInstanceAs (Nontrivial (Module.End ℂ V)),
    inferInstanceAs (Module.Finite ℂ (Module.End ℂ V)),
    fun I hI _ => Module.End.eq_bot_or_eq_top_of_isTwoSided I hI,
    fun i z h1 h2 => (Module.End.hasTrivialSupercenter_of_mem_iff 𝒱 E hE).2 i z ⟨h1, h2⟩⟩

end Involution

section Charts

variable {X : Type} [TopologicalSpace X] {ξ : ComplexVectorBundle X} {γ : ∀ x, ξ.E x →ₗ[ℂ] ξ.E x}
  (hγ : ∀ x v, γ x (γ x v) = v)
  (hc : Continuous fun p : TotalSpace ℂ ξ.E => (⟨p.proj, γ p.proj p.snd⟩ : TotalSpace ℂ ξ.E))

include hγ hc in
/-- Around every point there are coordinates in which the gradation is constant. -/
theorem exists_gradedChart (x₀ : X) :
    ∃ (c : LocalChart ξ) (G : (Fin c.rank → ℂ) →ₗ[ℂ] Fin c.rank → ℂ),
    x₀ ∈ c.dom ∧ (∀ w, G (G w) = w) ∧ ∀ x ∈ c.dom, ∀ v, c.coord x (γ x v) = G (c.coord x v) := by
  obtain ⟨c, h₀⟩ := exists_localChart ξ x₀
  let g : ∀ x, (Fin c.rank → ℂ) →ₗ[ℂ] Fin c.rank → ℂ := fun x => c.coord x ∘ₗ γ x ∘ₗ c.vec x
  have hg : ∀ x ∈ c.dom, ∀ w, g x (g x w) = w := fun x hx w => by
    simp [g, c.vec_coord x hx, hγ, c.coord_vec x hx]
  have hgc : ∀ x ∈ c.dom, ∀ v, ContinuousAt (fun x => g x v) x := fun x hx v =>
    ((c.continuousAt_iff (b := id) hx).1 (ContinuousAt.comp (f := fun x =>
      (⟨x, c.vec x v⟩ : TotalSpace ℂ ξ.E)) hc.continuousAt
        (c.continuousAt_vec (b := id) hx continuousAt_id continuousAt_const))).2
  let S : X → Module.End ℂ (Fin c.rank → ℂ) := fun x => (2⁻¹ : ℂ) • (1 + g x₀ * g x)
  have hS : ∀ x ∈ c.dom, ∀ v, ContinuousAt (fun x => S x v) x := fun x hx v =>
    (continuousAt_const.add ((g x₀).continuous_of_finiteDimensional.continuousAt.comp
      (hgc x hx v))).const_smul (2⁻¹ : ℂ)
  have hS₀ : S x₀ = 1 := LinearMap.ext fun v => by
    show (2⁻¹ : ℂ) • (v + g x₀ (g x₀ v)) = v
    rw [hg x₀ h₀]
    module
  have hSg : ∀ x ∈ c.dom, ∀ v, S x (g x v) = g x₀ (S x v) := fun x hx v => by
    show (2⁻¹ : ℂ) • (g x v + g x₀ (g x (g x v))) = g x₀ ((2⁻¹ : ℂ) • (v + g x₀ (g x v)))
    rw [hg x hx, map_smul, map_add, hg x₀ h₀, add_comm]
  let U : Set X := {x | x ∈ c.dom ∧ Function.Injective (S x)}
  have hU : ∀ x ∈ U, ∀ w, S x (Ring.inverse (S x) w) = w ∧ Ring.inverse (S x) (S x w) = w :=
    fun x hx w => by
      have h : IsUnit (S x) := (Module.End.isUnit_iff _).2
        ⟨hx.2, LinearMap.injective_iff_surjective.1 hx.2⟩
      exact ⟨LinearMap.congr_fun (Ring.mul_inverse_cancel _ h) w,
        LinearMap.congr_fun (Ring.inverse_mul_cancel _ h) w⟩
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [eventually_injective_family (hS x hx.1) hx.2, c.isOpen_dom.mem_nhds hx.1]
      with y h₁ h₂ using ⟨h₂, h₁⟩
  refine ⟨{
    dom := U
    rank := c.rank
    coord := fun x => S x ∘ₗ c.coord x
    vec := fun x => c.vec x ∘ₗ Ring.inverse (S x)
    isOpen_dom := hUo
    vec_coord := fun x hx v => by simp [(hU x hx _).2, c.vec_coord x hx.1]
    coord_vec := fun x hx w => by simp [(hU x hx _).1, c.coord_vec x hx.1]
    continuousOn_coord := continuousOn_of_forall_continuousAt fun p hp => ?_
    continuousOn_vec := continuousOn_of_forall_continuousAt fun q hq => ?_ }, g x₀,
      ⟨h₀, by rw [hS₀]; exact Function.injective_id⟩, hg x₀ h₀, fun x hx v => ?_⟩
  · have h := (c.continuousAt_iff (b := fun p : TotalSpace ℂ ξ.E => p.proj) (s := fun p => p.snd)
      hp.1).1 continuousAt_id
    exact continuousAt_family_apply (T := fun p : TotalSpace ℂ ξ.E => S p.proj)
      (fun v => ContinuousAt.comp (g := fun x => S x v) (hS _ hp.1 v) h.1) h.2
  · refine c.continuousAt_vec hq.1.1 continuousAt_fst (continuousAt_of_family_apply
      (T := fun q : X × (Fin c.rank → ℂ) => S q.1)
      (fun v => ContinuousAt.comp (g := fun x => S x v) (hS _ hq.1.1 v) continuousAt_fst) hq.1.2
      (continuousAt_snd.congr ?_))
    filter_upwards [continuousAt_fst (hUo.mem_nhds hq.1)] with r hr using ((hU r.1 hr _).1).symm
  · have h := hSg x hx.1 (c.coord x v)
    simp only [g, LinearMap.comp_apply, c.vec_coord x hx.1] at h
    exact h

end Charts

end Supplements.AlgebraClasses
