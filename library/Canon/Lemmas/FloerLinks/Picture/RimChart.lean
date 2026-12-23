/-
Plane isotopies that fix the rim of a closed set and agree outside it.
-/
import Canon.Lemmas.FloerLinks.Picture.Chart
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Charts glued along a rim

A displacement with Lipschitz constant below one that vanishes on the frontier of a closed set
moves no point across it, and two displacements that both vanish there may be glued.  So two
families of points that share the members outside the set can be displaced by isotopies that
agree off the interior.

## Main results

* `FloerLinks.Picture.norm_le_mul_dist_frontier`: the size of such a displacement.
* `FloerLinks.Picture.exists_planeIsotopy_rim_pair`: the two isotopies.
-/

open Set FoamCat

open scoped NNReal

namespace FloerLinks.Picture

variable {U : Set (ℝ × ℝ)}

/-- A segment from a point of a set to a point off it meets the frontier. -/
theorem exists_mem_segment_frontier {x y : ℝ × ℝ} (hx : x ∈ U) (hy : y ∉ U) :
    ∃ z ∈ segment ℝ x y, z ∈ frontier U := by
  by_contra hcon
  push Not at hcon
  have hcover : segment ℝ x y ⊆ interior U ∪ (closure U)ᶜ := fun z hz => by
    by_cases hzc : z ∈ closure U
    · exact Or.inl (by_contra fun hzi => hcon z hz ⟨hzc, hzi⟩)
    · exact Or.inr hzc
  obtain ⟨z, -, hz1, hz2⟩ := (convex_segment x y).isPreconnected (interior U) (closure U)ᶜ
    isOpen_interior isClosed_closure.isOpen_compl hcover
    ⟨x, left_mem_segment ℝ x y, (hcover (left_mem_segment ℝ x y)).resolve_right
      fun h => h (subset_closure hx)⟩
    ⟨y, right_mem_segment ℝ x y, (hcover (right_mem_segment ℝ x y)).resolve_left
      fun h => hy (interior_subset h)⟩
  exact hz2 (interior_subset_closure hz1)

/-- A Lipschitz displacement that vanishes on the frontier is small near it. -/
theorem norm_le_mul_dist_frontier {u : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    (h0 : ∀ z ∈ frontier U, u z = 0) (x : ℝ × ℝ) {z : ℝ × ℝ} (hz : z ∈ frontier U) :
    ‖u x‖ ≤ K * ‖x - z‖ := by
  have := hu.dist_le_mul x z
  rwa [h0 z hz, dist_zero_right, dist_eq_norm] at this

open Classical in
/-- Two displacements that vanish on the frontier, one on the set and one off it, glue. -/
theorem lipschitzWith_piecewise {u₀ u₁ : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0} (h₀ : LipschitzWith K u₀)
    (h₁ : LipschitzWith K u₁) (z₀ : ∀ z ∈ frontier U, u₀ z = 0)
    (z₁ : ∀ z ∈ frontier U, u₁ z = 0) : LipschitzWith K (U.piecewise u₁ u₀) := by
  have hmix : ∀ x y, x ∈ U → y ∉ U → dist (u₁ x) (u₀ y) ≤ K * dist x y := by
    intro x y hx hy
    obtain ⟨z, hz, hzf⟩ := exists_mem_segment_frontier hx hy
    rw [dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    have a := norm_le_mul_dist_frontier h₁ z₁ x hzf
    have b := norm_le_mul_dist_frontier h₀ z₀ y hzf
    rw [← dist_eq_norm] at a b
    rw [← dist_add_dist_of_mem_segment hz, mul_add, dist_comm z y]
    exact add_le_add a b
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;>
    simp only [hx, hy, not_false_eq_true, piecewise_eq_of_mem, piecewise_eq_of_notMem]
  · exact h₁.dist_le_mul x y
  · exact hmix x y hx hy
  · rw [dist_comm, dist_comm x]
    exact hmix y x hy hx
  · exact h₀.dist_le_mul x y

/-- A displacement with constant below one that vanishes on the frontier keeps the sides. -/
theorem add_mem_iff (hU : IsClosed U) {u : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    (hK : K < 1) (h0 : ∀ z ∈ frontier U, u z = 0) (x : ℝ × ℝ) :
    (x + u x ∈ U ↔ x ∈ U) ∧ (x + u x ∈ interior U ↔ x ∈ interior U) := by
  by_cases hxf : x ∈ frontier U
  · simp [h0 x hxf]
  have hlt : ∀ z ∈ frontier U, z ∉ segment ℝ x (x + u x) := by
    intro z hz hzs
    have h1 := dist_add_dist_of_mem_segment hzs
    have h2 := norm_le_mul_dist_frontier hu h0 x hz
    rw [← dist_eq_norm] at h2
    rw [dist_self_add_right] at h1
    have hne : x ≠ z := fun e => hxf (e ▸ hz)
    have hK' : (K : ℝ) < 1 := hK
    nlinarith [dist_pos.2 hne, dist_nonneg (x := z) (y := x + u x)]
  have hU' : x + u x ∈ U ↔ x ∈ U := by
    constructor <;> intro h <;> by_contra h'
    · obtain ⟨z, hz, hzf⟩ := exists_mem_segment_frontier h h'
      exact hlt z hzf (by rwa [segment_symm])
    · obtain ⟨z, hz, hzf⟩ := exists_mem_segment_frontier h h'
      exact hlt z hzf hz
  refine ⟨hU', ?_⟩
  have hnot : x + u x ∉ frontier U := fun h => hlt _ h (right_mem_segment ℝ _ _)
  have hside : ∀ y, y ∉ frontier U → (y ∈ interior U ↔ y ∈ U) := fun y hy =>
    ⟨fun h => interior_subset h, fun h => by_contra fun h' => hy (hU.frontier_eq ▸ ⟨h, h'⟩)⟩
  rw [hside _ hnot, hside _ hxf, hU']

/-- **Glued charts.**  Let the displacements of a family of points off the interior of a closed set
and of two families in the set differ, together with zero displacements on the frontier, by at
most `K` times the distances, `K < 1`.  Two isotopies of the plane then displace the points, agree
off the interior, fix the frontier and map the set onto itself. -/
theorem exists_planeIsotopy_rim_pair (hU : IsClosed U) {ιo ι₁ ι₂ : Type}
    (qo fo : ιo → ℝ × ℝ) (q₁ f₁ : ι₁ → ℝ × ℝ) (q₂ f₂ : ι₂ → ℝ × ℝ) {K : ℝ≥0} (hK : K < 1)
    (hoU : ∀ a, qo a ∉ interior U) (h₁U : ∀ a, q₁ a ∈ U) (h₂U : ∀ a, q₂ a ∈ U)
    (ho : ∀ a b, ‖(fo a - qo a) - (fo b - qo b)‖ ≤ K * ‖qo a - qo b‖)
    (hor : ∀ a, ∀ z ∈ frontier U, ‖fo a - qo a‖ ≤ K * ‖qo a - z‖)
    (h₁ : ∀ a b, ‖(f₁ a - q₁ a) - (f₁ b - q₁ b)‖ ≤ K * ‖q₁ a - q₁ b‖)
    (h₁r : ∀ a, ∀ z ∈ frontier U, ‖f₁ a - q₁ a‖ ≤ K * ‖q₁ a - z‖)
    (h₂ : ∀ a b, ‖(f₂ a - q₂ a) - (f₂ b - q₂ b)‖ ≤ K * ‖q₂ a - q₂ b‖)
    (h₂r : ∀ a, ∀ z ∈ frontier U, ‖f₂ a - q₂ a‖ ≤ K * ‖q₂ a - z‖) :
    ∃ ψ₁ ψ₂ : PlaneIsotopy,
      (∀ a, ψ₁.toFun 1 (qo a) = fo a) ∧ (∀ a, ψ₁.toFun 1 (q₁ a) = f₁ a) ∧
      (∀ a, ψ₂.toFun 1 (qo a) = fo a) ∧ (∀ a, ψ₂.toFun 1 (q₂ a) = f₂ a) ∧
      (∀ z ∈ frontier U, ψ₁.toFun 1 z = z) ∧
      EqOn (ψ₁.toFun 1) (ψ₂.toFun 1) (interior U)ᶜ ∧
      (ψ₁.toFun 1 '' U = U ∧ ψ₁.toFun 1 '' interior U = interior U) ∧
      ψ₂.toFun 1 '' U = U ∧ ψ₂.toFun 1 '' interior U = interior U := by
  classical
  have hext : ∀ {ι : Type} (q f : ι → ℝ × ℝ),
      (∀ a b, ‖(f a - q a) - (f b - q b)‖ ≤ K * ‖q a - q b‖) →
      (∀ a, ∀ z ∈ frontier U, ‖f a - q a‖ ≤ K * ‖q a - z‖) →
      ∃ u : ℝ × ℝ → ℝ × ℝ, LipschitzWith K u ∧ (∀ a, u (q a) = f a - q a) ∧
        ∀ z ∈ frontier U, u z = 0 := by
    intro ι q f h hr
    obtain ⟨u, hu, hua⟩ := exists_displacement (K := K) (Sum.elim q ((↑) : frontier U → ℝ × ℝ))
      (Sum.elim f (↑)) (by
        rintro (a | z) (b | w) <;> simp only [Sum.elim_inl, Sum.elim_inr, sub_self, sub_zero,
          zero_sub, norm_neg, norm_zero]
        · exact h a b
        · exact hr a w w.2
        · rw [norm_sub_rev (z : ℝ × ℝ)]
          exact hr b z z.2
        · positivity)
    exact ⟨u, hu, fun a => hua (Sum.inl a), fun z hz => by simpa using hua (Sum.inr ⟨z, hz⟩)⟩
  obtain ⟨u₀, hu₀, hu₀q, hu₀f⟩ := hext qo fo ho hor
  obtain ⟨u₁, hu₁, hu₁q, hu₁f⟩ := hext q₁ f₁ h₁ h₁r
  obtain ⟨u₂, hu₂, hu₂q, hu₂f⟩ := hext q₂ f₂ h₂ h₂r
  have hf : ∀ {u : ℝ × ℝ → ℝ × ℝ}, (∀ z ∈ frontier U, u z = 0) → ∀ z ∈ frontier U,
      U.piecewise u u₀ z = 0 := fun hu z hz => by
    rw [piecewise_eq_of_mem _ _ _ (hU.frontier_subset hz), hu z hz]
  have hw₁ := lipschitzWith_piecewise hu₀ hu₁ hu₀f hu₁f
  have hw₂ := lipschitzWith_piecewise hu₀ hu₂ hu₀f hu₂f
  obtain ⟨ψ₁, hψ₁⟩ := exists_planeIsotopy_of_lipschitz hw₁ hK
  obtain ⟨ψ₂, hψ₂⟩ := exists_planeIsotopy_of_lipschitz hw₂ hK
  have hout : ∀ {u : ℝ × ℝ → ℝ × ℝ}, (∀ z ∈ frontier U, u z = 0) → ∀ {y}, y ∉ interior U →
      U.piecewise u u₀ y = u₀ y := fun {u} hu {y} hy => by
    by_cases hyU : y ∈ U
    · have hyf : y ∈ frontier U := hU.frontier_eq ▸ ⟨hyU, hy⟩
      rw [hf hu y hyf, hu₀f y hyf]
    · rw [piecewise_eq_of_notMem _ _ _ hyU]
  have himage : ∀ (ψ : PlaneIsotopy) (w : ℝ × ℝ → ℝ × ℝ), LipschitzWith K w →
      (∀ z ∈ frontier U, w z = 0) → (∀ x, ψ.toFun 1 x = x + w x) →
      ψ.toFun 1 '' U = U ∧ ψ.toFun 1 '' interior U = interior U := by
    intro ψ w hw hw0 hψ
    have key : ∀ S : Set (ℝ × ℝ), (∀ x, x + w x ∈ S ↔ x ∈ S) → ψ.toFun 1 '' S = S := by
      intro S hS
      ext y
      obtain ⟨x, rfl⟩ := (ψ.toFun 1).surjective y
      rw [(ψ.toFun 1).injective.mem_set_image, hψ, hS]
    exact ⟨key _ fun x => (add_mem_iff hU hw hK hw0 x).1,
      key _ fun x => (add_mem_iff hU hw hK hw0 x).2⟩
  refine ⟨ψ₁, ψ₂, fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_, fun z hz => ?_,
    fun x hx => ?_, himage ψ₁ _ hw₁ (hf hu₁f) hψ₁, himage ψ₂ _ hw₂ (hf hu₂f) hψ₂⟩
  · rw [hψ₁, hout hu₁f (hoU a), hu₀q, add_sub_cancel]
  · rw [hψ₁, piecewise_eq_of_mem _ _ _ (h₁U a), hu₁q, add_sub_cancel]
  · rw [hψ₂, hout hu₂f (hoU a), hu₀q, add_sub_cancel]
  · rw [hψ₂, piecewise_eq_of_mem _ _ _ (h₂U a), hu₂q, add_sub_cancel]
  · rw [hψ₁, hf hu₁f z hz, add_zero]
  · rw [hψ₁, hψ₂, hout hu₁f hx, hout hu₂f hx]

end FloerLinks.Picture
