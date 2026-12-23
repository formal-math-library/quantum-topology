/-
The Chern pairing of a triangle from four values of the domain in each coordinate.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.SideValue

/-!
# The Chern pairing from the regions beside the first family's arcs

Let each point of `v` be joined along the first family to a point on the second, and let the arc
of the third family at that coordinate reach its end on the second with the sign with which the
first arc leaves it.  Then four times the Chern pairing is the Euler term plus four times the sum
of the values beside the two outer ends of these arcs on opposite sides and beside the inner end
at `v` less that at the other inner end on a common side.

## Main results

* `FloerTheory.NegativeDefinite.eventually_chern_regions`: the formula.
-/

noncomputable section

open Set Metric Filter Topology HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
  SymmetricProductSpace FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment
  FloerAnalysis.TransverseField
open scoped Manifold ContDiff Real ComplexConjugate

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {z : S}

/-- **The Chern pairing from four regions in each coordinate.** -/
theorem eventually_chern_regions (h : IsPointedTriple a b c z) {V σ : S → ℂ}
    (hV : IsContinuousField V)
    {sa sb sc : Fin d → ℝ} (hPa : PointsTo a sa V) (hPb : PointsTo b sb V) (hPc : PointsTo c sc V)
    {Φ : ℝ → S → S} (hΦ : IsPush Φ V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm w)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hZoff : ∀ q ∈ Z, q ∈ offTriple a b c)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {vc : Fin d → ℝ → ℝ} (hvc : IsBoundaryLift c u (π / 2) π vc) {w : Fin d → ℝ}
    (hwb : ∀ l, ∀ t ∈ uIcc (vc l (π / 2)) (w l), c l (Circle.exp t) ∉ Manifold3.circleSet b)
    (hwa : ∀ l, ∀ t ∈ uIcc (w l) (vc l π), c l (Circle.exp t) ∉ Manifold3.circleSet a)
    (hwy : ∀ l, ∀ t ∈ uIcc (w l) (vc l π), t ≠ vc l π →
      c l (Circle.exp t) ∉ Manifold3.circleSet b)
    {i j : Fin d → Fin d} {α β φ φ' u₀ u₁ w₀ w₁ : Fin d → ℝ}
    (hxb : ∀ k, a (i k) (Circle.exp (α k)) = b (j k) (Circle.exp (φ k)))
    (hvb : ∀ k, a (i k) (Circle.exp (β k)) = c k (Circle.exp (vc k (π / 2))))
    (hyb : ∀ k, c k (Circle.exp (vc k π)) = b (j k) (Circle.exp (φ' k)))
    (hu₀₁ : ∀ k, (u₀ k - α k) * (u₁ k - α k) < 0) (hw₀₁ : ∀ k, (w₀ k - β k) * (w₁ k - β k) < 0)
    (hxarc : ∀ k, ∀ t ∈ uIcc (u₀ k) (u₁ k), t ≠ α k →
      a (i k) (Circle.exp t) ∉ Manifold3.circleSet b ∪ Manifold3.circleSet c)
    (hvarc : ∀ k, ∀ t ∈ uIcc (w₀ k) (w₁ k), t ≠ β k →
      a (i k) (Circle.exp t) ∉ Manifold3.circleSet b ∪ Manifold3.circleSet c)
    (hsign : ∀ k, 0 < (w k - vc k π) * (conj (velocity (c k) (Circle.exp (vc k π))) *
        velocity (b (j k)) (Circle.exp (φ' k))).im ↔
      0 < (u₁ k - α k) * (conj (velocity (a (i k)) (Circle.exp (α k))) *
        velocity (b (j k)) (Circle.exp (φ k))).im)
    {P : S → ℤ} {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc) {l : ℤ}
    (hl : HasTriangleChernPairing z (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a))
      (torus (range ∘ b)) (torus (range ∘ c)) x y v) P l) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ((4 * l : ℤ) : ℂ) * (2 * π * Complex.I) =
      ((4 * ∑ k, (P (Φ s (a (i k) (Circle.exp (u₀ k)))) +
          P (Φ (-s) (a (i k) (Circle.exp (w₁ k)))) + P (Φ s (a (i k) (Circle.exp (w₀ k)))) -
          P (Φ s (a (i k) (Circle.exp (u₁ k))))) : ℤ) : ℂ) * (2 * π * Complex.I) +
      eulerValue a b c V σ Z sgn P ja jb jc := by
  classical
  have ha : IsCurveFamily a := Diag.isCurveFamily_of_isSmoothEmbedding h.2.1.1 h.2.1.2.1
  have hb : IsCurveFamily b := Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.1.1 h.2.2.1.2.1
  have hc : IsCurveFamily c := Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.2.1.1 h.2.2.2.1.2.1
  have hab : Crosses a b := fun i j s t e h0 =>
    h.2.2.2.2.1 i j s t e (by simp [crossingSign, h0])
  have hac : Crosses a c := fun i j s t e h0 =>
    h.2.2.2.2.2.1 i j s t e (by simp [crossingSign, h0])
  have hbc : Crosses b c := fun i j s t e h0 =>
    h.2.2.2.2.2.2.1 i j s t e (by simp [crossingSign, h0])
  have hcb : Crosses c b := fun i j s t e h0 => hbc j i t s e.symm (by
    simp [Complex.mul_im] at h0 ⊢; linarith)
  have hthree : ∀ p, p ∈ Manifold3.circleSet a → p ∈ Manifold3.circleSet b →
      p ∉ Manifold3.circleSet c := fun p h₁ h₂ h₃ =>
    (eq_empty_iff_forall_notMem.1 h.2.2.2.2.2.2.2) p ⟨⟨h₁, h₂⟩, h₃⟩
  have hmem : ∀ {e : Fin d → Circle → S} (k : Fin d) (t : Circle),
      e k t ∈ Manifold3.circleSet e := fun k t => mem_iUnion.2 ⟨k, mem_range_self t⟩
  have hcl : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → IsClosed (Manifold3.circleSet e) :=
    fun he => isClosed_iUnion_of_finite fun k => (isCompact_range (he.continuous k)).isClosed
  obtain ⟨hPc₁, hPz, hja, hjb, hjc⟩ := hP
  have hconst : ∀ K : Set S, IsPreconnected K →
      K ⊆ (Manifold3.circleSet a ∪ Manifold3.circleSet b ∪ Manifold3.circleSet c)ᶜ →
        ∀ p ∈ K, ∀ q ∈ K, P p = P q := fun K hK hKs p hp q hq =>
    hPc₁ q (hKs hq) p (hK.subset_connectedComponentIn hq hKs hp)
  obtain ⟨ε, hε, hval⟩ :=
    exists_chern_value h hV hPa hPb hPc hΦ hσ hzero hsgn hZoff hu hvc hwb hwa
  have hfour : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ k,
      pushedValue Φ s P (c k (Circle.exp (vc k (π / 2)))) +
          (pushedValue Φ s P (a (i k) (Circle.exp (α k))) -
            pushedValue Φ s P (a (i k) (Circle.exp (u₁ k)))) =
        P (Φ s (a (i k) (Circle.exp (u₀ k)))) + P (Φ (-s) (a (i k) (Circle.exp (w₁ k)))) +
          P (Φ s (a (i k) (Circle.exp (w₀ k)))) - P (Φ s (a (i k) (Circle.exp (u₁ k)))) :=
    eventually_all.2 fun k => by
      rw [← hvb k]
      exact eventually_pushedValue_four hΦ ha hb hc hab hac hPa hPb hPc hconst hja hjb hjc
        (hxb k) (hvb k) (hu₀₁ k) (hw₀₁ k)
        (hthree _ (hmem _ _) (hxb k ▸ hmem _ _))
        (fun hm => hthree _ (hmem _ _) hm (hvb k ▸ hmem _ _)) (hxarc k) (hvarc k)
  have hKa : ∀ K : Set S, IsPreconnected K →
      K ⊆ ((⋃ k, range (a k)) ∪ Manifold3.circleSet c ∪ ⋃ k, range (b k))ᶜ →
        ∀ p ∈ K, ∀ q ∈ K, P p = P q := fun K h1 h2 =>
    hconst K h1 (h2.trans (compl_subset_compl.2 fun y hy => by
      rcases hy with (h' | h') | h'
      exacts [Or.inl (Or.inl h'), Or.inr h', Or.inl (Or.inr h')]))
  have hKc : ∀ K : Set S, IsPreconnected K →
      K ⊆ ((⋃ k, range (c k)) ∪ Manifold3.circleSet a ∪ ⋃ k, range (b k))ᶜ →
        ∀ p ∈ K, ∀ q ∈ K, P p = P q := fun K h1 h2 =>
    hconst K h1 (h2.trans (compl_subset_compl.2 fun y hy => by
      rcases hy with (h' | h') | h'
      exacts [Or.inl (Or.inr h'), Or.inr h', Or.inl (Or.inl h')]))
  have hne : ∀ k, w k ≠ vc k π := fun k e =>
    hwb k (w k) right_mem_uIcc (e ▸ hyb k ▸ hmem _ _)
  have hsame : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ k,
      pushedValue Φ s P (c k (Circle.exp (vc k π))) -
          pushedValue Φ s P (c k (Circle.exp (w k))) =
        pushedValue Φ s P (a (i k) (Circle.exp (α k))) -
          pushedValue Φ s P (a (i k) (Circle.exp (u₁ k))) := eventually_all.2 fun k => by
    have hu₁ : u₁ k ≠ α k := fun e => by simpa [e] using hu₀₁ k
    have hαm : α k ∈ uIcc (u₀ k) (u₁ k) := by
      rcases mul_neg_iff.1 (hu₀₁ k) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [mem_uIcc]
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
    have s₁ := eventually_pushedValue_crossing_sub hΦ hc hb hcb hPc hPb (hcl ha) hKc
      (fun k => by rw [union_comm]; exact hjc k) (fun k => by rw [union_comm]; exact hjb k)
      (hyb k) (hne k)
      (fun hm => hwa k _ right_mem_uIcc hm) fun t ht htθ hm => hm.elim
        (hwy k t (uIcc_comm (w k) (vc k π) ▸ ht) htθ)
        (hwa k t (uIcc_comm (w k) (vc k π) ▸ ht))
    have s₂ := eventually_pushedValue_crossing_sub hΦ ha hb hab hPa hPb (hcl hc) hKa hja hjb
      (hxb k) hu₁ (hthree _ (hmem _ _) (hxb k ▸ hmem _ _))
      fun t ht => hxarc k t (uIcc_subset_uIcc hαm right_mem_uIcc ht)
    filter_upwards [s₁, s₂] with s e₁ e₂
    rw [e₁, e₂, if_congr (hsign k) rfl rfl]
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ fun s (hs : (0 : ℝ) < s) => ne_of_gt hs
  filter_upwards [hfour, hle hsame, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε)] with s h₄ h₁ (hs : (0 : ℝ) < s) hsε
  rw [hval s hs.ne' (by simpa [Real.dist_eq] using hsε) P ja jb jc
    ⟨hPc₁, hPz, hja, hjb, hjc⟩ l hl]
  congr 4
  refine Finset.sum_congr rfl fun k _ => ?_
  linarith [h₄ k, h₁ k]

end FloerTheory.NegativeDefinite

end
