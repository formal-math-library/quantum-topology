/-
Domains beside curves that avoid a frame and the sides of its windows.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Frame

/-!
# Tethered frames

One family of circles follows a frame, while the curves on the other side only have to avoid the
connected set of the frame and those sides of the squares that the family crosses: the tether.  This
is enough for a domain without negative coefficients that vanishes on the connected set to lead,
along the family, from tuples with a point in each square to such tuples.

## Main definitions

* `FurtherProofs.ContactClass.tether Z Ψ ω`: the set that the other curves avoid.

## Main results

* `FurtherProofs.ContactClass.IsFrame.meetsSquares_lower_of_disjoint`: edges on the lower family.
* `FurtherProofs.ContactClass.IsFrame.meetsSquares_upper_of_disjoint`: edges on the upper family.
-/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3
open FloerAnalysis.HS
open Complex (I)
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] {κ : Type*}

/-- The set `Z` with the two sides of each square that a curve in the direction `ω` crosses. -/
def tether (Z : Set S) (Ψ : κ → OpenPartialHomeomorph S ℂ) (ω : ℂ) : Set S :=
  Z ∪ {p | ∃ j, ∃ t y : ℝ, |t| = 1 / 2 ∧ |y| ≤ 1 / 2 ∧ (Ψ j).symm (ω * (t + y * I)) = p}

/-- The corners of the squares lie on the tether. -/
theorem corner_mem_tether (Z : Set S) (Ψ : κ → OpenPartialHomeomorph S ℂ) {ω ε : ℂ}
    (hω : ω ^ 4 = 1) (hε : ε ^ 4 = 1) (j : κ) : corner (Ψ j) ε ∈ tether Z Ψ ω := by
  have h1 : (ε * ω ^ 3) ^ 4 = 1 := by
    rw [mul_pow, hε, one_mul, ← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have h2 : ε * ((1 + I) / 2) = ω * (ε * ω ^ 3 * ((1 + I) / 2)) := by
    linear_combination -(ε * ((1 + I) / 2)) * hω
  obtain ⟨t, y, ht, hy, e⟩ : ∃ t y : ℝ, |t| = 1 / 2 ∧ |y| = 1 / 2 ∧
      ω * (t + y * I) = ε * ((1 + I) / 2) := by
    rw [h2]
    rcases eq_of_pow_four_eq_one h1 with h | h | h | h <;> rw [h]
    · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by push_cast; ring⟩
    · exact ⟨-(1 / 2), -(1 / 2), by norm_num, by norm_num, by push_cast; ring⟩
    · exact ⟨-(1 / 2), 1 / 2, by norm_num, by norm_num, by
        push_cast; linear_combination -ω / 2 * Complex.I_sq⟩
    · exact ⟨1 / 2, -(1 / 2), by norm_num, by norm_num, by
        push_cast; linear_combination ω / 2 * Complex.I_sq⟩
  exact Or.inr ⟨j, t, y, ht, hy.le, congrArg _ e⟩

variable [ChartedSpace ℂ S] [RiemannSurface S] {Z : Set S} {Ψ : κ → OpenPartialHomeomorph S ℂ}
  {d : ℕ} {c : Fin d → Circle → S} {B : Set S} {f : S → ℤ} {x x' : SymmetricProductSpace S d}

open Classical in
/-- The vertices in a window, and the values of a domain at its corners. -/
private theorem IsFrame.sub_eq_of_disjoint (hF : IsFrame Z Ψ) (hc : IsCurveFamily c) {ω : ℂ}
    (hω : ω ^ 4 = 1) (h : Follows Z Ψ ω (circleSet c)) (hB : IsClosed B)
    (hd : Disjoint (tether Z Ψ ω) B)
    (hf : ∀ u ∈ (circleSet c ∪ B)ᶜ, ∀ v ∈ connectedComponentIn (circleSet c ∪ B)ᶜ u, f v = f u)
    (h0 : ∀ u ∉ circleSet c ∪ B, 0 ≤ f u) {z : S} (hz : z ∈ Z) (hfz : f z = 0)
    (hj : HasEdgeJumps f c B x x') (hx : ∀ p ∈ SymmetricProductSpace.points x, p ∈ B)
    (hx' : ∀ p ∈ SymmetricProductSpace.points x', p ∈ B) (j : κ) :
    (((if ∃ p ∈ SymmetricProductSpace.points x', p ∈ square (Ψ j) then 1 else 0 : ℤ) -
      if ∃ p ∈ SymmetricProductSpace.points x, p ∈ square (Ψ j) then 1 else 0) =
      f (corner (Ψ j) (I * ω)) + f (corner (Ψ j) (-(I * ω))) - f (corner (Ψ j) ω) -
        f (corner (Ψ j) (-ω))) ∧
      (f (corner (Ψ j) 1) = 0 ∧ f (corner (Ψ j) (-1)) = 0) ∧
      0 ≤ f (corner (Ψ j) I) ∧ 0 ≤ f (corner (Ψ j) (-I)) := by
  obtain ⟨r, g, hr, hr', hg⟩ := h.exists_isGraphOn j
  have hoff : ∀ u ∈ Z, u ∉ circleSet c ∪ B := fun u hu hu' => hu'.elim
    (disjoint_left.1 h.disjoint hu) (disjoint_left.1 hd (Or.inl hu))
  have hZ : ∀ u ∈ Z, f u = 0 := fun u hu => (hf z (hoff z hz) u
    (hF.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn hz
      (fun v hv => hoff v hv) hu)).trans hfz
  have hcor : ∀ ε : ℂ, ε ^ 4 = 1 → 0 ≤ f (corner (Ψ j) ε) := fun ε hε => h0 _ fun hu => hu.elim
    (hg.corner_notMem hω hε hr.le) (disjoint_left.1 hd (corner_mem_tether Z Ψ hω hε j))
  exact ⟨hg.sub_eq_of_hasEdgeJumps hc (hF.isWindow j) hω hr hr' hB
    (fun t y ht hy => disjoint_left.1 hd (Or.inr ⟨j, t, y, ht, hy, rfl⟩)) hf hj hx hx',
    ⟨hZ _ (hF.corner_mem j).1, hZ _ (hF.corner_mem j).2⟩, hcor I Complex.I_pow_four,
    hcor (-I) (by rw [Even.neg_pow (by decide), Complex.I_pow_four])⟩

/-- **Edges on the lower family.**  Let the family `c` follow the frame lengthwise, and let the
other curves `B` avoid the tether.  A domain without negative coefficients that vanishes somewhere
on the connected set of the frame leads along `c` from tuples that meet all squares to such
tuples. -/
theorem IsFrame.meetsSquares_lower_of_disjoint (hF : IsFrame Z Ψ) (hc : IsCurveFamily c)
    (h : Follows Z Ψ 1 (circleSet c)) (hB : IsClosed B) (hd : Disjoint (tether Z Ψ 1) B)
    (hf : ∀ u ∈ (circleSet c ∪ B)ᶜ, ∀ v ∈ connectedComponentIn (circleSet c ∪ B)ᶜ u, f v = f u)
    (h0 : ∀ u ∉ circleSet c ∪ B, 0 ≤ f u) {z : S} (hz : z ∈ Z) (hfz : f z = 0)
    (hj : HasEdgeJumps f c B x x') (hx : ∀ p ∈ SymmetricProductSpace.points x, p ∈ B)
    (hx' : ∀ p ∈ SymmetricProductSpace.points x', p ∈ B) (hxΨ : MeetsSquares Ψ x) :
    MeetsSquares Ψ x' := by
  classical
  intro j
  obtain ⟨e, ⟨e1, e2⟩, e3, e4⟩ := hF.sub_eq_of_disjoint hc (one_pow 4) h hB hd hf h0 hz hfz hj hx
    hx' j
  by_contra hne
  rw [if_neg hne, if_pos (hxΨ j), mul_one] at e
  omega

/-- **Edges on the upper family**, which follows the frame crosswise, lead the other way: from
tuples that meet all squares as the last end of the edge to such tuples as its first end. -/
theorem IsFrame.meetsSquares_upper_of_disjoint (hF : IsFrame Z Ψ) (hc : IsCurveFamily c)
    (h : Follows Z Ψ I (circleSet c)) (hB : IsClosed B) (hd : Disjoint (tether Z Ψ I) B)
    (hf : ∀ u ∈ (circleSet c ∪ B)ᶜ, ∀ v ∈ connectedComponentIn (circleSet c ∪ B)ᶜ u, f v = f u)
    (h0 : ∀ u ∉ circleSet c ∪ B, 0 ≤ f u) {z : S} (hz : z ∈ Z) (hfz : f z = 0)
    (hj : HasEdgeJumps f c B x' x) (hx : ∀ p ∈ SymmetricProductSpace.points x, p ∈ B)
    (hx' : ∀ p ∈ SymmetricProductSpace.points x', p ∈ B) (hxΨ : MeetsSquares Ψ x) :
    MeetsSquares Ψ x' := by
  classical
  intro j
  obtain ⟨e, ⟨e1, e2⟩, e3, e4⟩ := hF.sub_eq_of_disjoint hc Complex.I_pow_four h hB hd hf h0 hz hfz
    hj hx' hx j
  by_contra hne
  rw [if_neg hne, if_pos (hxΨ j), Complex.I_mul_I, neg_neg] at e
  omega

end FurtherProofs.ContactClass

end
