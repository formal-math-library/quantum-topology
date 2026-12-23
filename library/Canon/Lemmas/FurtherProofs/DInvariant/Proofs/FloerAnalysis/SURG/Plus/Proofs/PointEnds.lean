import Canon.Lemmas.FloerAnalysis.SURG.Plus.PointValues
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.DiscEnds
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Plus.Proofs.TriangleData

/-!
# The ends at a list of points

Holomorphic discs and triangles are nowhere negative off the circles.  So the weighted inputs of a
quadruple with one basepoint at every truncation are those at any list of points off the circles
that begins at the basepoint and has all other values one.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.MultiAnalyticData.disc_nonneg_of_isPath`,
  `triangle_nonneg_of_family`: positivity.
* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus.PlusFacts.exists_pointEnds`: the inputs at
  the list. -/

open scoped Manifold ContDiff ENNReal

open Function Set HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

namespace MultiAnalyticData

variable {n : ℕ} {M : MultiDiagram n} (Δ : MultiAnalyticData M) {i j l : Fin n}

/-- **Discs are not negative off the circles.** -/
theorem disc_nonneg_of_isPath (hij : i ≠ j) {P : M.PathOn} (hP : (Δ.pairData i j hij).IsPath P)
    {x y : Degeneration.Gen (M.curve i) (M.curve j)}
    (t : Degeneration.Disc (M.curve i) (M.curve j) P x y) {p : M.Surface}
    (hp : ∀ a k, p ∉ range (M.curve a k)) {r : ℤ}
    (hr : IsClassMultiplicity (range ∘ M.curve i) (range ∘ M.curve j) p t.1.1 r) : 0 ≤ r := by
  obtain ⟨v, hv, -⟩ := t.2.2
  exact GLUA.isClassMultiplicity_nonneg (Δ.pairData i j hij).toNearlySymmetricData hP hv
    (Weighted.mem_offCurves_of_notMem (hp i) (hp j)) hr

/-- **Triangles are not negative off the circles.** -/
theorem triangle_nonneg_of_family {Jab Jbc Jac : M.PathOn} {T : ℝ} {K : M.FamilyOn}
    (hfam : IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
    {x : Degeneration.Gen (M.curve i) (M.curve j)} {y : Degeneration.Gen (M.curve j) (M.curve l)}
    {v : Degeneration.Gen (M.curve i) (M.curve l)}
    (t : Weighted.Triangle (M.curve i) (M.curve j) (M.curve l) K x y v) {p : M.Surface}
    (hp : ∀ a k, p ∉ range (M.curve a k)) {r : ℤ} (hr : IsTriangleMultiplicity p t.1.1 r) :
    0 ≤ r := by
  obtain ⟨f, -, hnn, hf⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hfam t.2.2
  have hc : ∀ a, p ∉ circleSet (M.curve a) := fun a h =>
    (mem_iUnion.1 h).elim fun k hk => hp a k hk
  rw [(hf p (hc i) (hc j) (hc l) r).1 hr]
  exact hnn p ⟨⟨trivial, fun h => h.elim (hc i) (hc j)⟩, hc l⟩

end MultiAnalyticData

namespace Surgery.Plus

open Weighted

variable {M : MultiDiagram 4} {Δ : MultiAnalyticData M} {J : Fin 4 → Fin 4 → M.PathOn}
  {L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn}

/-- **The inputs at a list of points**: the discs of every pair, the triangles of every triple and
the rectangles, at each truncation. -/
theorem PlusFacts.exists_pointEnds [Fact (1 ≤ (3 : ℝ≥0∞))] (h : PlusFacts M J L)
    (I : MinusParity.SystemInputs) (hk : M.k = 1) (hadm : M.IsAdmissible)
    (hJ : ∀ i j (hij : i < j), Δ.IsGoodPath 3 i j hij.ne (J i j))
    (hL : ∀ i j l, i < j → j < l → ∃ T, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T (L i j l))
    {r : ℕ} {w : Fin r → M.Surface} (hoff : ∀ k a c, w k ∉ range (M.curve a c)) {k₀ : Fin r}
    (m : Fin M.k) (hk₀ : w k₀ = M.w m) (N : ℕ) :
    ∃ Jr, ∀ (u : Fin r → Truncation N), u k₀ = AdjoinRoot.root _ →
      (∀ k, k ≠ k₀ → u k = 1) →
      (∀ i j, i < j → DiscEnds u (M.curve i) (M.curve j) w (J i j)) ∧
      (∀ i j l, i < j → j < l → TriangleEnds u (M.curve i) (M.curve j) (M.curve l) w (J i j)
        (J j l) (J i l) (L i j l)) ∧
      RectangleEnds u (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) w (J 0 1) (J 1 2) (J 2 3)
        (J 0 3) (L 0 1 2) (L 0 2 3) (L 1 2 3) (L 0 1 3) Jr := by
  obtain ⟨htri, hrects⟩ := h m
  obtain ⟨Jr, hrec, hnn⟩ := hrects N
  refine ⟨Jr, fun u hU hu => ?_⟩
  have hdisc : ∀ i j (hij : i < j) (x y : Degeneration.Gen (M.curve i) (M.curve j))
      (t : Degeneration.Disc (M.curve i) (M.curve j) (J i j) x y) k n,
      IsClassMultiplicity (range ∘ M.curve i) (range ∘ M.curve j) (w k) t.1.1 n → 0 ≤ n :=
    fun i j hij x y t k n hn => Δ.disc_nonneg_of_isPath hij.ne (hJ i j hij).path t (hoff k) hn
  have htriangle : ∀ i j l (hij : i < j) (hjl : j < l) x y v
      (t : Weighted.Triangle (M.curve i) (M.curve j) (M.curve l) (L i j l) x y v) k n,
      IsTriangleMultiplicity (w k) t.1.1 n → 0 ≤ n := fun i j l hij hjl x y v t k n hn => by
    obtain ⟨T, hT⟩ := hL i j l hij hjl
    exact Δ.triangle_nonneg_of_family hT t (hoff k) hn
  refine ⟨fun i j hij => (hJ i j hij).weightedDiscEnds I hk hadm
      (fun a => mem_offCurves_of_notMem (hoff a i) (hoff a j)) m (N := N) hk₀ fun e he => ?_,
    fun i j l hij hjl => TriangleEnds.of_point hu hU (hk₀.symm ▸ htri i j l hij hjl N)
      (fun k c => ⟨hoff k i c, hoff k j c, hoff k l c⟩) (hdisc i j hij) (hdisc j l hjl)
      (hdisc i l (hij.trans hjl)) (htriangle i j l hij hjl),
    RectangleEnds.of_point hu hU (hk₀.symm ▸ hrec)
      (fun k c => ⟨hoff k 0 c, hoff k 1 c, hoff k 2 c, hoff k 3 c⟩)
      (hdisc 0 1 (by decide)) (hdisc 1 2 (by decide)) (hdisc 2 3 (by decide))
      (hdisc 0 3 (by decide)) (htriangle 0 1 2 (by decide) (by decide))
      (htriangle 0 2 3 (by decide) (by decide)) (htriangle 1 2 3 (by decide) (by decide))
      (htriangle 0 1 3 (by decide) (by decide))
      fun x y z v t k n hn => hnn x y z v t (w k) (fun hm => ?_) n hn⟩
  · rw [weight_eq_pow hu hU, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_zero]
    exact pow_dvd_pow _ he
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    obtain ⟨c, hc⟩ := mem_iUnion.1 ha
    exact hoff k a c hc

end Surgery.Plus

end FurtherProofs.DInvariant.FloerAnalysis

end
