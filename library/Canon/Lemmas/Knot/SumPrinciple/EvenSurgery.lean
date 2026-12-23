/-
Surgery of a smooth sphere along a level curve that a knot in sum position does not thread.
-/
import Canon.Lemmas.Knot.SphereSurgery.Outside
import Canon.Lemmas.Knot.SumPosition
import Canon.Lemmas.Knot.SumPrinciple.SphereLevel

/-!
# Surgery of a sphere away from a knot in sum position

A knot in sum position meets the plane `x = 0` in the two points `(0, ±1, 0)`, whose complex
coordinates in the plane are `1` and `-1`.  Let `S` be a smooth sphere transverse to the plane
that misses these two points, and let `γ` be a curve of the cut of `S` by the plane.  If the
inside of `γ` contains no point of `S` and neither of the two points, the closed disc of `γ`
misses the knot, and the surgery of `S` along this disc happens in a compact set that misses the
knot.  If the outside of `γ` contains no point of `S` and both points are inside `γ`, the same
holds for the surgery along the outside of `γ`, completed by the point at infinity.

## Main statements

* `Knot.IsSumPosition.eq_levelPoint_of_apply_zero`: the two points of the knot on the plane.
* `Knot.IsSumPosition.disjoint_range_image_cell`: the knot misses the closed disc.
* `Knot.IsSmoothSphere.exists_surgery_of_inside_of_disjoint`: the surgery along a free inside,
  off a closed set that misses the closed disc.
* `Knot.exists_mem_inside_notMem`: a centre for the inversion that turns the outside of a curve
  of the cut into a disc.
* `Knot.IsSmoothSphere.exists_surgery_of_isSumPosition`: the surgery off a knot in sum position,
  along a free inside that holds neither point of the knot, or along a free outside.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

/-- A curve in sum position meets the plane `x = 0` only at the two points with complex
coordinates `1` and `-1`. -/
theorem IsSumPosition.eq_levelPoint_of_apply_zero {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSumPosition k₁ k₂ k) {t : ℝ} (ht : (k t) 0 = 0) :
    k t = levelPoint 0 1 ∨ k t = levelPoint 0 (-1) := by
  have hc : Real.cos t = 0 := (h.apply_zero_eq_zero_iff t).1 ht
  have hs : Real.sin t = 1 ∨ Real.sin t = -1 := by
    have h1 := Real.sin_sq_add_cos_sq t
    rw [hc] at h1
    have h2 : (Real.sin t - 1) * (Real.sin t + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rw [h.eq_circle hc, hc]
  rcases hs with hs | hs
  · left
    rw [hs]
    ext i
    fin_cases i <;> simp [levelPoint]
  · right
    rw [hs]
    ext i
    fin_cases i <;> simp [levelPoint]

/-- Let a plane curve `γ` lie on a set `S` that contains neither of the two points of the plane
`x = 0` with complex coordinates `1` and `-1`, and let neither of these be inside `γ`.  Then a
curve in sum position misses the closed disc of `γ` in the plane `x = 0`. -/
theorem IsSumPosition.disjoint_range_image_cell {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSumPosition k₁ k₂ k) {S : Set (EuclideanSpace ℝ (Fin 3))} {J : Set ℂ}
    (hJS : ∀ z ∈ J, levelPoint 0 z ∈ S) (h₁ : levelPoint 0 1 ∉ S) (h₂ : levelPoint 0 (-1) ∉ S)
    (hin₁ : (1 : ℂ) ∉ Jordan.inside J) (hin₂ : (-1 : ℂ) ∉ Jordan.inside J) :
    Disjoint (range k) (levelPoint 0 '' Jordan.cell J) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, rfl⟩ ⟨z, hz, hzt⟩
  have ht : (k t) 0 = 0 := by rw [← hzt]; rfl
  have hcases : z = 1 ∨ z = -1 := by
    rcases h.eq_levelPoint_of_apply_zero ht with h' | h'
    · exact Or.inl (levelPoint_injective 0 (hzt.trans h'))
    · exact Or.inr (levelPoint_injective 0 (hzt.trans h'))
  rcases hz with hz | hz
  · rcases hcases with rfl | rfl
    · exact hin₁ hz
    · exact hin₂ hz
  · rcases hcases with rfl | rfl
    · exact h₁ (hJS _ hz)
    · exact h₂ (hJS _ hz)

/-- **Surgery off a closed set, inside case.**  Let `S` be a smooth sphere transverse to the
plane `x = a`, let a smooth Jordan curve `γ` of the plane be a component of the cut whose inside
contains no point of `S`, and let `Z` be a closed set that misses the closed disc of `γ`.  Then
there are disjoint smooth spheres `S₁`, `S₂`, transverse to the plane, each with fewer curves in
its cut by the plane than `S`, and a closed set `N` that misses `Z`, such that off `N` the union
`S₁ ∪ S₂` is `S`, and `S₁ \ N`, `S₂ \ N` are connected. -/
theorem IsSmoothSphere.exists_surgery_of_inside_of_disjoint
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsSmoothSphere S) {a : ℝ}
    (hreg : IsRegularLevel ∅ S a) {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z)
    (hγS : ∀ z ∈ range γ, levelPoint a z ∈ S) (hcl : IsClosed (levelPoint a ⁻¹' S \ range γ))
    (hin : ∀ z ∈ Jordan.inside (range γ), levelPoint a z ∉ S)
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsClosed Z)
    (hZd : Disjoint Z (levelPoint a '' Jordan.cell (range γ))) :
    ∃ S₁ S₂ N : Set (EuclideanSpace ℝ (Fin 3)), IsSmoothSphere S₁ ∧ IsSmoothSphere S₂ ∧
      Disjoint S₁ S₂ ∧ IsRegularLevel ∅ S₁ a ∧ IsRegularLevel ∅ S₂ a ∧ IsClosed N ∧
      Disjoint N Z ∧ (∀ p, p ∉ N → (p ∈ S₁ ∪ S₂ ↔ p ∈ S)) ∧
      IsConnected (S₁ \ N) ∧ IsConnected (S₂ \ N) ∧
      Nat.card (ConnectedComponents ↥(S₁ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) ∧
      Nat.card (ConnectedComponents ↥(S₂ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) := by
  obtain ⟨S₁, S₂, N, -, -, -, -, -, hS₁, hS₂, hd, hr₁, hr₂, hN, hNO, -, hiff, -, -, hc₁, hc₂, -,
      -, -, -, -, -, -, -, hn₁, hn₂⟩ :=
    hS.exists_surgery_of_inside hreg hγ hinj hsm hγS hcl hin hZ.isOpen_compl
      (fun p hp hpZ => Set.disjoint_left.1 hZd hpZ hp) (A := ∅) isCompact_empty
      (fun p hp => absurd hp (notMem_empty p))
  exact ⟨S₁, S₂, N, hS₁, hS₂, hd, hr₁, hr₂, hN.isClosed,
    Set.disjoint_left.2 fun p hp hpZ => hNO hp hpZ, hiff, hc₁, hc₂, hn₁, hn₂⟩

/-- **A centre for the inversion.**  Let `γ` be a Jordan curve in a set `Γ` of the plane such
that the rest of `Γ` is closed, and let `F` be a finite set that misses `γ`.  Then some point
inside `γ` lies neither in `Γ` nor in `F`. -/
theorem exists_mem_inside_notMem {Γ : Set ℂ} {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (hcl : IsClosed (Γ \ range γ)) {F : Set ℂ} (hF : F.Finite)
    (hFγ : Disjoint F (range γ)) : ∃ z₀ ∈ Jordan.inside (range γ), z₀ ∉ Γ ∧ z₀ ∉ F := by
  have hj : γ 1 ∈ closure (Jordan.inside (range γ)) := by
    have h1 : γ 1 ∈ frontier (Jordan.inside (range γ)) := by
      rw [Jordan.frontier_inside_range hγ hinj]
      exact mem_range_self 1
    exact frontier_subset_closure h1
  obtain ⟨z₀, hz₀U, hz₀in⟩ := mem_closure_iff.1 hj _
    (hcl.isOpen_compl.inter hF.isClosed.isOpen_compl)
    ⟨fun h => h.2 (mem_range_self 1), fun h => Set.disjoint_left.1 hFγ h (mem_range_self 1)⟩
  exact ⟨z₀, hz₀in, fun h => hz₀U.1 ⟨h, fun hmem => Jordan.inside_subset_compl hz₀in hmem⟩,
    hz₀U.2⟩

/-- **Surgery off a knot in sum position.**  Let `S` be a smooth sphere transverse to the plane
`x = 0` that contains neither of the two points of the plane with complex coordinates `1` and
`-1`, let `k` be a closed curve in sum position, and let a smooth Jordan curve `γ` of the plane
be a component of the cut of `S`.  Suppose that either the inside of `γ` contains no point of `S`
and neither of the two points, or the outside of `γ` contains no point of `S` and both points are
inside `γ`.  Then there are disjoint smooth spheres `S₁`, `S₂`, transverse to the plane, each
with fewer curves in its cut by the plane than `S`, and a closed set `N` that misses the curve
`k`, such that off `N` the union `S₁ ∪ S₂` is `S`, and `S₁ \ N`, `S₂ \ N` are connected. -/
theorem IsSmoothSphere.exists_surgery_of_isSumPosition {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsSmoothSphere S) (hreg : IsRegularLevel ∅ S 0) {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z)
    (hγS : ∀ z ∈ range γ, levelPoint 0 z ∈ S) (hcl : IsClosed (levelPoint 0 ⁻¹' S \ range γ))
    {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : IsSumPosition k₁ k₂ k)
    (hkc : IsCompact (range k)) (h₁ : levelPoint 0 1 ∉ S) (h₂ : levelPoint 0 (-1) ∉ S)
    (hfree : ((∀ z ∈ Jordan.inside (range γ), levelPoint 0 z ∉ S) ∧
        (1 : ℂ) ∉ Jordan.inside (range γ) ∧ (-1 : ℂ) ∉ Jordan.inside (range γ)) ∨
      ((∀ z ∈ Jordan.outside (range γ), levelPoint 0 z ∉ S) ∧
        (1 : ℂ) ∈ Jordan.inside (range γ) ∧ (-1 : ℂ) ∈ Jordan.inside (range γ))) :
    ∃ S₁ S₂ N : Set (EuclideanSpace ℝ (Fin 3)), IsSmoothSphere S₁ ∧ IsSmoothSphere S₂ ∧
      Disjoint S₁ S₂ ∧ IsRegularLevel ∅ S₁ 0 ∧ IsRegularLevel ∅ S₂ 0 ∧ IsClosed N ∧
      Disjoint N (range k) ∧ (∀ p, p ∉ N → (p ∈ S₁ ∪ S₂ ↔ p ∈ S)) ∧
      IsConnected (S₁ \ N) ∧ IsConnected (S₂ \ N) ∧
      Nat.card (ConnectedComponents ↥(S₁ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) ∧
      Nat.card (ConnectedComponents ↥(S₂ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) := by
  rcases hfree with ⟨hin, hin₁, hin₂⟩ | ⟨hout, hin₁, hin₂⟩
  · exact hS.exists_surgery_of_inside_of_disjoint hreg hγ hinj hsm hγS hcl hin hkc.isClosed
      (hk.disjoint_range_image_cell hγS h₁ h₂ hin₁ hin₂)
  · -- a centre inside the curve, off the sphere and off the two points of the knot
    have hFγ : Disjoint ({1, -1} : Set ℂ) (range γ) := by
      rw [Set.disjoint_left]
      rintro z (rfl | rfl) hz
      · exact h₁ (hγS _ hz)
      · exact h₂ (hγS _ hz)
    obtain ⟨z₀, hz₀, hz₀S, hz₀F⟩ :=
      exists_mem_inside_notMem hγ hinj hcl (Set.toFinite {1, -1}) hFγ
    have hz₀Z : levelPoint 0 z₀ ∉ range k := by
      rintro ⟨t, ht⟩
      have ht0 : (k t) 0 = 0 := by rw [ht]; rfl
      rcases hk.eq_levelPoint_of_apply_zero ht0 with h | h
      · exact hz₀F (Or.inl (levelPoint_injective 0 (ht.symm.trans h)))
      · exact hz₀F (Or.inr (levelPoint_injective 0 (ht.symm.trans h)))
    have hZin : ∀ p ∈ range k, p 0 = 0 → planeCoord p ∈ Jordan.inside (range γ) := by
      rintro _ ⟨t, rfl⟩ ht0
      rcases hk.eq_levelPoint_of_apply_zero ht0 with h | h
      · rw [h, planeCoord_levelPoint]
        exact hin₁
      · rw [h, planeCoord_levelPoint]
        exact hin₂
    obtain ⟨S₁, S₂, N, hS₁, hS₂, hd, hr₁, hr₂, hN, hNZ, hiff, hc₁, hc₂, -, -, -, hn₁, hn₂⟩ :=
      hS.exists_surgery_of_outside hreg hγ hinj hsm hγS hcl hout hz₀ hz₀S hkc hz₀Z hZin
    exact ⟨S₁, S₂, N, hS₁, hS₂, hd, hr₁, hr₂, hN, hNZ, hiff, hc₁, hc₂, hn₁, hn₂⟩

end Knot
