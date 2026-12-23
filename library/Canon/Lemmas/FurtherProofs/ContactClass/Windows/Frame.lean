/-
Domains do not leave the windows of a frame.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Count

/-!
# Frames

A frame on a surface consists of finitely many windows and a connected set that holds two opposite
corners of each of them.  The lower circles follow the frame when they pass the windows lengthwise
and miss the connected set, the upper circles when they pass the windows crosswise and miss it.

A domain without negative coefficients that vanishes somewhere on the connected set does not leave
the windows: with the first end of its edge on the fixed family the last one has a point in each of
them too.

## Main definitions

* `FurtherProofs.ContactClass.IsFrame Z Ψ`: frames.
* `FurtherProofs.ContactClass.Follows Z Ψ ω C`: sets that follow a frame in the direction `ω`.
* `FurtherProofs.ContactClass.MeetsSquares Ψ x`: tuples with a point in each window.

## Main results

* `FurtherProofs.ContactClass.IsFrame.meetsSquares_lower`: edges on the lower family.
* `FurtherProofs.ContactClass.IsFrame.meetsSquares_upper`: edges on the upper family.
-/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3
open FloerAnalysis.HS
open Complex (I)
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] {κ : Type*}

/-- The sets `C` that miss `Z` and are, in each of the windows turned by `ω`, flat graphs. -/
structure Follows (Z : Set S) (Ψ : κ → OpenPartialHomeomorph S ℂ) (ω : ℂ) (C : Set S) : Prop where
  disjoint : Disjoint Z C
  exists_isGraphOn : ∀ j, ∃ r g, 1 / 2 < r ∧ r ≤ 7 / 10 ∧ IsGraphOn (Ψ j) ω r C g

/-- The tuple `x` has a point in the square of each window. -/
def MeetsSquares (Ψ : κ → OpenPartialHomeomorph S ℂ) {d : ℕ} (x : SymmetricProductSpace S d) :
    Prop :=
  ∀ j, ∃ p ∈ SymmetricProductSpace.points x, p ∈ square (Ψ j)

/-- The closed connected set `Z` holds the corners in the directions `1 + i` and `-1 - i` of the
windows `Ψ j`. -/
structure IsFrame [ChartedSpace ℂ S] (Z : Set S) (Ψ : κ → OpenPartialHomeomorph S ℂ) : Prop where
  isClosed : IsClosed Z
  isPathConnected : IsPathConnected Z
  isWindow : ∀ j, IsWindow (Ψ j)
  corner_mem : ∀ j, corner (Ψ j) 1 ∈ Z ∧ corner (Ψ j) (-1) ∈ Z

/-- A set that passes a window crosswise misses the sides of the square that are crossed
lengthwise. -/
theorem IsGraphOn.notMem {Ψ : OpenPartialHomeomorph S ℂ} {ω ω' : ℂ} {r : ℝ} {C : Set S}
    {g : ℝ → ℝ} (h : IsGraphOn Ψ ω' r C g) (hω : ω' = I * ω ∨ ω = I * ω') (hr : 1 / 2 ≤ r)
    {t y : ℝ} (ht : |t| = 1 / 2) (hy : |y| ≤ 1 / 2) : Ψ.symm (ω * (t + y * I)) ∉ C := by
  have hmem : ∀ {s : ℝ}, |s| ≤ 1 / 2 → s ∈ Icc (-r) r := fun hs => abs_le.1 (hs.trans hr)
  intro hm
  rcases hω with rfl | rfl
  · rw [show ω * ((t : ℂ) + y * I) = I * ω * (y + (-t : ℝ) * I) by
      push_cast; linear_combination ω * t * Complex.I_sq,
      h.mem_iff y (hmem hy) (-t) (hmem (by rw [abs_neg, ht]))] at hm
    have := h.abs_lt y (hmem hy)
    rw [← hm, abs_neg, ht] at this
    norm_num at this
  · rw [show I * ω' * ((t : ℂ) + y * I) = ω' * ((-y : ℝ) + t * I) by
      push_cast; linear_combination ω' * y * Complex.I_sq,
      h.mem_iff (-y) (hmem (by rwa [abs_neg])) t (hmem ht.le)] at hm
    have := h.abs_lt (-y) (hmem (by rwa [abs_neg]))
    rw [← hm, ht] at this
    norm_num at this

/-- The corners of a square are off the sets that pass the window. -/
theorem IsGraphOn.corner_notMem {Ψ : OpenPartialHomeomorph S ℂ} {ω ε : ℂ} {r : ℝ} {C : Set S}
    {g : ℝ → ℝ} (h : IsGraphOn Ψ ω r C g) (hω : ω ^ 4 = 1) (hε : ε ^ 4 = 1) (hr : 1 / 2 ≤ r) :
    corner Ψ ε ∉ C := by
  obtain ⟨t, y, ht, hy, e⟩ : ∃ t y : ℝ, |t| = 1 / 2 ∧ |y| = 1 / 2 ∧
      ε * ((1 + I) / 2) = ω * (t + y * I) := by
    have h1 : (ε * ω ^ 3) ^ 4 = 1 := by
      rw [mul_pow, hε, one_mul, ← pow_mul, mul_comm, pow_mul, hω, one_pow]
    have h2 : ε * ((1 + I) / 2) = ω * (ε * ω ^ 3 * ((1 + I) / 2)) := by
      linear_combination -(ε * ((1 + I) / 2)) * hω
    rw [h2]
    rcases eq_of_pow_four_eq_one h1 with h | h | h | h <;> rw [h]
    · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by push_cast; ring⟩
    · exact ⟨-(1 / 2), -(1 / 2), by norm_num, by norm_num, by push_cast; ring⟩
    · exact ⟨-(1 / 2), 1 / 2, by norm_num, by norm_num, by
        push_cast; linear_combination ω / 2 * Complex.I_sq⟩
    · exact ⟨1 / 2, -(1 / 2), by norm_num, by norm_num, by
        push_cast; linear_combination -ω / 2 * Complex.I_sq⟩
  have hmem : ∀ {s : ℝ}, |s| = 1 / 2 → s ∈ Icc (-r) r := fun hs => abs_le.1 (hs.le.trans hr)
  rw [corner, e, h.mem_iff t (hmem ht) y (hmem hy)]
  rintro rfl
  have := h.abs_lt t (hmem ht)
  rw [hy] at this
  norm_num at this

variable [ChartedSpace ℂ S] [RiemannSurface S] {Z : Set S} {Ψ : κ → OpenPartialHomeomorph S ℂ}
  {d : ℕ} {c : Fin d → Circle → S} {B₁ B₂ : Set S} {f : S → ℤ} {x x' : SymmetricProductSpace S d}

open Classical in
/-- The values of a domain at the corners, and the vertices in a window. -/
private theorem IsFrame.sub_eq (hF : IsFrame Z Ψ) (hc : IsCurveFamily c) {ω ω' : ℂ}
    (hω : ω ^ 4 = 1) (hω' : ω' ^ 4 = 1) (hωω' : ω' = I * ω ∨ ω = I * ω')
    (h : Follows Z Ψ ω (circleSet c)) (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂)
    (h₁ : Follows Z Ψ ω' B₁) (h₂ : Follows Z Ψ ω' B₂)
    (hf : ∀ u ∈ (circleSet c ∪ (B₁ ∪ B₂))ᶜ,
      ∀ v ∈ connectedComponentIn (circleSet c ∪ (B₁ ∪ B₂))ᶜ u, f v = f u)
    (h0 : ∀ u ∉ circleSet c ∪ (B₁ ∪ B₂), 0 ≤ f u) {z : S} (hz : z ∈ Z) (hfz : f z = 0)
    (hj : HasEdgeJumps f c (B₁ ∪ B₂) x x') (hx : ∀ p ∈ SymmetricProductSpace.points x, p ∈ B₁ ∪ B₂)
    (hx' : ∀ p ∈ SymmetricProductSpace.points x', p ∈ B₁ ∪ B₂) (j : κ) :
    (((if ∃ p ∈ SymmetricProductSpace.points x', p ∈ square (Ψ j) then 1 else 0 : ℤ) -
      if ∃ p ∈ SymmetricProductSpace.points x, p ∈ square (Ψ j) then 1 else 0) =
      f (corner (Ψ j) (I * ω)) + f (corner (Ψ j) (-(I * ω))) - f (corner (Ψ j) ω) -
        f (corner (Ψ j) (-ω))) ∧
      (f (corner (Ψ j) 1) = 0 ∧ f (corner (Ψ j) (-1)) = 0) ∧
      0 ≤ f (corner (Ψ j) I) ∧ 0 ≤ f (corner (Ψ j) (-I)) := by
  obtain ⟨r, g, hr, hr', hg⟩ := h.exists_isGraphOn j
  obtain ⟨r₁, g₁, hr₁, -, hg₁⟩ := h₁.exists_isGraphOn j
  obtain ⟨r₂, g₂, hr₂, -, hg₂⟩ := h₂.exists_isGraphOn j
  have hoff : ∀ u ∈ Z, u ∉ circleSet c ∪ (B₁ ∪ B₂) := fun u hu hu' => hu'.elim
    (disjoint_left.1 h.disjoint hu) fun hu' => hu'.elim (disjoint_left.1 h₁.disjoint hu)
      (disjoint_left.1 h₂.disjoint hu)
  have hZ : ∀ u ∈ Z, f u = 0 := fun u hu => (hf z (hoff z hz) u
    (hF.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn hz
      (fun v hv => hoff v hv) hu)).trans hfz
  have hcor : ∀ ε : ℂ, ε ^ 4 = 1 → 0 ≤ f (corner (Ψ j) ε) := fun ε hε => h0 _ fun hu => hu.elim
    (hg.corner_notMem hω hε hr.le) fun hu => hu.elim
      (hg₁.corner_notMem hω' hε hr₁.le) (hg₂.corner_notMem hω' hε hr₂.le)
  exact ⟨hg.sub_eq_of_hasEdgeJumps hc (hF.isWindow j) hω hr hr'
    (hB₁.union hB₂) (fun t y ht hy hm => hm.elim (hg₁.notMem hωω' hr₁.le ht hy)
      (hg₂.notMem hωω' hr₂.le ht hy)) hf hj hx hx',
    ⟨hZ _ (hF.corner_mem j).1, hZ _ (hF.corner_mem j).2⟩, hcor I Complex.I_pow_four,
    hcor (-I) (by rw [Even.neg_pow (by decide), Complex.I_pow_four])⟩

/-- **Edges on the lower family.**  A domain without negative coefficients that vanishes somewhere
on the connected set of the frame leads along a lower family from tuples that meet all squares to
such tuples. -/
theorem IsFrame.meetsSquares_lower (hF : IsFrame Z Ψ) (hc : IsCurveFamily c)
    (h : Follows Z Ψ 1 (circleSet c)) (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂)
    (h₁ : Follows Z Ψ I B₁) (h₂ : Follows Z Ψ I B₂)
    (hf : ∀ u ∈ (circleSet c ∪ (B₁ ∪ B₂))ᶜ,
      ∀ v ∈ connectedComponentIn (circleSet c ∪ (B₁ ∪ B₂))ᶜ u, f v = f u)
    (h0 : ∀ u ∉ circleSet c ∪ (B₁ ∪ B₂), 0 ≤ f u) {z : S} (hz : z ∈ Z) (hfz : f z = 0)
    (hj : HasEdgeJumps f c (B₁ ∪ B₂) x x') (hx : ∀ p ∈ SymmetricProductSpace.points x, p ∈ B₁ ∪ B₂)
    (hx' : ∀ p ∈ SymmetricProductSpace.points x', p ∈ B₁ ∪ B₂) (hxΨ : MeetsSquares Ψ x) :
    MeetsSquares Ψ x' := by
  classical
  intro j
  obtain ⟨e, ⟨e1, e2⟩, e3, e4⟩ := hF.sub_eq hc (one_pow 4) Complex.I_pow_four
    (Or.inl (mul_one I).symm) h hB₁ hB₂ h₁ h₂ hf h0 hz hfz hj hx hx' j
  by_contra hne
  rw [if_neg hne, if_pos (hxΨ j), mul_one] at e
  omega

/-- **Edges on the upper family** lead the other way: from tuples that meet all squares as the last
end of the edge to such tuples as its first end. -/
theorem IsFrame.meetsSquares_upper (hF : IsFrame Z Ψ) (hc : IsCurveFamily c)
    (h : Follows Z Ψ I (circleSet c)) (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂)
    (h₁ : Follows Z Ψ 1 B₁) (h₂ : Follows Z Ψ 1 B₂)
    (hf : ∀ u ∈ (circleSet c ∪ (B₁ ∪ B₂))ᶜ,
      ∀ v ∈ connectedComponentIn (circleSet c ∪ (B₁ ∪ B₂))ᶜ u, f v = f u)
    (h0 : ∀ u ∉ circleSet c ∪ (B₁ ∪ B₂), 0 ≤ f u) {z : S} (hz : z ∈ Z) (hfz : f z = 0)
    (hj : HasEdgeJumps f c (B₁ ∪ B₂) x' x) (hx : ∀ p ∈ SymmetricProductSpace.points x, p ∈ B₁ ∪ B₂)
    (hx' : ∀ p ∈ SymmetricProductSpace.points x', p ∈ B₁ ∪ B₂) (hxΨ : MeetsSquares Ψ x) :
    MeetsSquares Ψ x' := by
  classical
  intro j
  obtain ⟨e, ⟨e1, e2⟩, e3, e4⟩ := hF.sub_eq hc Complex.I_pow_four (one_pow 4)
    (Or.inr (mul_one I).symm) h hB₁ hB₂ h₁ h₂ hf h0 hz hfz hj hx' hx j
  by_contra hne
  rw [if_neg hne, if_pos (hxΨ j), Complex.I_mul_I, neg_neg] at e
  omega

end FurtherProofs.ContactClass

end
