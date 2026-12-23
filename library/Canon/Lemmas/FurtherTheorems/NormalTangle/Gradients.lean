/-
Regular level sets are framed by gradients.
-/
import Canon.FurtherTheorems.NormalTangle

/-!
# Framings by gradients

## Main definitions

* `FurtherTheorems.NormalFraming.ofGradients`: the framing of a regular level set by the gradients of
  its equations.
* `FurtherTheorems.NormalFraming.inter`: the framing of the part in an open set.
* `FurtherTheorems.NormalFraming.neg`: the framing by the opposite vectors.
-/

open scoped ContDiff

namespace FurtherTheorems.NormalFraming

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ℕ}

/-- Linearly independent vectors are the rows of a surjective map. -/
theorem surjective_of_linearIndependent {g : Fin c → E} (hg : LinearIndependent ℝ g)
    {L : E →ₗ[ℝ] Fin c → ℝ} (hL : ∀ v i, L v i = inner ℝ (g i) v) : Function.Surjective L := by
  rw [← LinearMap.range_eq_top]
  by_contra h
  obtain ⟨f, hf, hfr⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
  have h0 : ∑ i, f (Pi.single i 1) • g i = 0 := by
    refine ext_inner_right ℝ fun v => ?_
    have hv : f (L v) = 0 := hfr ⟨v, rfl⟩
    rw [← Finset.univ_sum_single (L v), map_sum] at hv
    rw [sum_inner, inner_zero_left, ← hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, ← hL, mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul',
      smul_eq_mul, mul_one]
  refine hf (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
  simpa using Fintype.linearIndependent_iff.1 hg _ h0 i

/-- The framing by the opposite vectors. -/
def neg {M : Set E} (F : NormalFraming c M) : NormalFraming c M where
  isSubmanifold := F.isSubmanifold
  frame x j := -F.frame x j
  continuous_frame := continuous_pi fun j => ((continuous_apply j).comp F.continuous_frame).neg
  linearIndependent_frame x :=
    (F.linearIndependent_frame x).map' (LinearEquiv.neg ℝ).toLinearMap (LinearEquiv.neg ℝ).ker
  span_frame x := by
    rw [← F.span_frame x, ← Submodule.span_neg (Set.range (F.frame x))]
    congr 1
    ext v
    simp [neg_eq_iff_eq_neg]

variable [FiniteDimensional ℝ E]

/-- The common zeros of functions with linearly independent gradients, framed by these. -/
def ofGradients (F : E → Fin c → ℝ) (g : E → Fin c → E) (hF : ContDiff ℝ ∞ F) (hg : Continuous g)
    (h : ∀ x v i, fderiv ℝ F x v i = inner ℝ (g x i) v)
    (hli : ∀ x, F x = 0 → LinearIndependent ℝ (g x)) : NormalFraming c (F ⁻¹' {0}) :=
  have hloc x (hx : F x = 0) : HigherBord.IsLocalEquation (F ⁻¹' {0}) x F :=
    ⟨hF, surjective_of_linearIndependent (L := (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ)) (hli x hx) (h x),
      Set.univ, isOpen_univ, trivial, rfl⟩
  { isSubmanifold := fun x hx => ⟨F, hloc x hx⟩
    frame := fun x => g x
    continuous_frame := hg.comp continuous_subtype_val
    linearIndependent_frame := fun x => hli x x.2
    span_frame := fun x => by
      have := FiniteDimensional.complete ℝ E
      rw [HigherBord.tangentSpace_eq_ker (hloc x x.2) x.2,
        ← Submodule.orthogonal_orthogonal (Submodule.span ℝ (Set.range (g x)))]
      congr 1
      ext v
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, funext_iff, h, Pi.zero_apply,
        Submodule.mem_orthogonal]
      refine ⟨fun hv i => hv _ (Submodule.subset_span ⟨i, rfl⟩), fun hv u hu => ?_⟩
      induction hu using Submodule.span_induction with
      | mem _ hu => obtain ⟨i, rfl⟩ := hu; exact hv i
      | zero => exact inner_zero_left _
      | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
      | smul r _ _ h1 => rw [real_inner_smul_left, h1, mul_zero] }

/-- The framing of the part of a submanifold in an open set. -/
def inter {M U : Set E} (F : NormalFraming c M) (hU : IsOpen U) : NormalFraming c (M ∩ U) :=
  have hloc x (hx : x ∈ M ∩ U) {G : E → Fin c → ℝ} (hG : HigherBord.IsLocalEquation M x G) :
      HigherBord.IsLocalEquation (M ∩ U) x G := by
    obtain ⟨hG, hs, V, hV, hxV, hM⟩ := hG
    exact ⟨hG, hs, U ∩ V, hU.inter hV, ⟨hx.2, hxV⟩, Set.ext fun y =>
      ⟨fun h => ⟨(hM.le ⟨h.1.1, h.2.2⟩).1, h.2⟩, fun h => ⟨⟨(hM.ge ⟨h.1, h.2.2⟩).1, h.2.1⟩, h.2⟩⟩⟩
  { isSubmanifold := fun x hx => (F.isSubmanifold x hx.1).imp fun _ => hloc x hx
    frame := fun x => F.frame ⟨x, x.2.1⟩
    continuous_frame := F.continuous_frame.comp (continuous_inclusion Set.inter_subset_left)
    linearIndependent_frame := fun x => F.linearIndependent_frame _
    span_frame := fun x => by
      have := FiniteDimensional.complete ℝ E
      obtain ⟨G, hG⟩ := F.isSubmanifold x x.2.1
      rw [F.span_frame, HigherBord.tangentSpace_eq_ker hG x.2.1,
        HigherBord.tangentSpace_eq_ker (hloc x x.2 hG) x.2] }

end FurtherTheorems.NormalFraming
