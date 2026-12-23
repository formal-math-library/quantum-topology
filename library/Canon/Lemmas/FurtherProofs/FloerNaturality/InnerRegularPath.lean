/-
Any two families over the triangle are joined by a path that is regular inside.
-/
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyRegularPath

/-!
# Paths of families that are regular inside the interval

Two families over the triangle of a triple of a multi-diagram, not necessarily regular, are the
ends of a smooth path of families all of whose pairs of a time inside the interval and a triangle
are regular.  Pairs at the other times are regular as soon as their triangles are.  So bounds on
the classes in which the two families are regular carry over to the path.

## Main results

* `FurtherProofs.FloerNaturality.exists_path_regular_inside`: the path.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology ENNReal
open FloerAnalysis.TriangleHomotopy FloerAnalysis.FamilySpace

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A sequentially compact family of pairs stays so over a closed set of times. -/
theorem isSeqCompactFamily_inter_fst {Θ M : Type*} [TopologicalSpace Θ] [TopologicalSpace M]
    {P : Θ → Set (ℝ × M)} (hP : TR.IsSeqCompactFamily P) {C : Set ℝ} (hC : IsClosed C) :
    TR.IsSeqCompactFamily fun θ => P θ ∩ Prod.fst ⁻¹' C := by
  intro θ θ₀ hθ q hq
  obtain ⟨φ, q₀, hφ, hq₀, hlim⟩ := hP θ θ₀ hθ q fun n => (hq n).1
  exact ⟨φ, q₀, hφ, ⟨hq₀, hC.mem_of_tendsto ((continuous_fst.tendsto _).comp hlim)
    (Eventually.of_forall fun n => (hq (φ n)).2)⟩, hlim⟩

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Any two families are joined by a path that is regular inside.**  The path is jointly smooth,
continuous in the time, is one of the two families outside the interval from `0` to `1`, and at
every pair of a time and a triangle that lies inside the interval or whose triangle is regular the
equation with the time has derivative onto in every chart family. -/
theorem exists_path_regular_inside (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)
    {K K' : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {T₀ T₁ : ℝ} (hT₀ : 1 ≤ T₀)
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T₀ K)
    (hK' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T₁ K') :
    ∃ (T : ℝ) (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)),
      1 ≤ T ∧
      (∀ τ, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
        Δ.nearDiagonal Δ.metric Jab Jbc Jac T (H τ)) ∧
      (∀ x₀, ContDiffOn ℝ ∞
        (fun q : ℝ × (ℂ × (Fin D.d → ℂ)) =>
          coefficients (fun _ => H q.1 q.2.1) x₀ (0, q.2.2))
        (univ ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))) ∧
      Continuous H ∧
      (∀ τ ≤ 0, EqOn (H τ) K puncturedTriangle) ∧
      (∀ τ, 1 ≤ τ → EqOn (H τ) K' puncturedTriangle) ∧
      ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (ψ : D.TriClass x y v)
        (a : pathModuli H ψ),
      (a.1.1 ∈ Ioo (0 : ℝ) 1 ∨ IsRegularTriangle p (H a.1.1) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 a.1.2) →
      ∀ Φ Ψ V W ρ R, IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V W ρ R →
      ∀ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) a.1.2 → Function.Surjective
          (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H))
            (a.1.1, ξ)) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨J, m, Y, δ, h, O, HP, hO, hJ₀, hJ₁⟩ := TriangleHomotopy.exists_isPerturbation
    (he j i hij.symm).isClosed_zero.isCompact (Δ.disjoint_closure i).symm hK hK'
  have hT : 1 ≤ max T₀ T₁ := hT₀.trans (le_max_left _ _)
  have hcoef := Δ.hasTriangleCoefficients hij hjl Jab Jbc Jac (max T₀ T₁)
  -- the pairs of one level at times at a distance from the ends
  let C : ℕ → Set ℝ := fun k => Icc (1 / ((k : ℝ) + 2)) (1 - 1 / ((k : ℝ) + 2))
  have hCI : ∀ k, C k ⊆ Ioo (0 : ℝ) 1 := fun k τ hτ =>
    have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    ⟨h2.trans_le hτ.1, by linarith [hτ.2]⟩
  have hCe : ∀ τ ∈ Ioo (0 : ℝ) 1, ∃ k, τ ∈ C k := fun τ hτ => by
    obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / τ) (1 / (1 - τ)))
    have h1 : 1 / τ < (k : ℝ) + 2 := by linarith [le_max_left (1 / τ) (1 / (1 - τ))]
    have h2 : 1 / (1 - τ) < (k : ℝ) + 2 := by linarith [le_max_right (1 / τ) (1 / (1 - τ))]
    refine ⟨k, (one_div_le (by positivity) hτ.1).2 h1.le, ?_⟩
    linarith [(one_div_le (b := 1 - τ) (by positivity : (0 : ℝ) < (k : ℝ) + 2)
      (by linarith [hτ.2])).2 h2.le]
  obtain ⟨θ, hθ⟩ := (HP.dense_regular_pairs hp hp' (he j i hij.symm).finite_inter
    (he l j hjl.symm).finite_inter (he l i hil.symm).finite_inter hcoef (hfred _ hT)
    (zero_lt_one.trans_le hT) (D.torus_inter_inter_eq_empty hij hjl hil) hO
    (Δ.hasTriangleCharts hij hjl hil hab hbc hac hp' _)
    (pieces := fun k J => trianglePieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) e ((k.unpair.1 : ℝ) + 1) J.1)
    (pairs := fun k θ => pieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) e ((k.unpair.1 : ℝ) + 1) (member J Y h θ) ∩
        Prod.fst ⁻¹' C k.unpair.2)
    (fun k K w hw => by
      obtain ⟨x, -, y, -, v, -, hW, hs, heq, -⟩ := hw
      exact ⟨x, y, v, hW, hs, heq⟩)
    (fun k => Δ.hasNearbySections_trianglePieceSet (he i l hil) hp' (by positivity))
    (fun k θ q hq => hq.1.2)
    (fun k => isSeqCompactFamily_inter_fst
      (HP.isSeqCompactFamily_pieceSet hij hjl hil he (by positivity)) isClosed_Icc)
    fun k θ q hq => Or.inl (hCI _ hq.2)).nonempty
  refine ⟨max T₀ T₁, member J Y h θ, hT, HP.isTriangleFamily_member θ,
    fun x₀ => (HP.contDiffOn_member (θ := θ) x₀).congr fun q _ => rfl,
    Continuous.comp (g := fun a : (ℕ → Fin m → ℝ) × ℝ => member J Y h a.1 a.2)
      (f := fun τ : ℝ => (θ, τ)) HP.continuous_member (continuous_const.prodMk continuous_id),
    fun τ hτ z hz => ?_, fun τ hτ z hz => ?_, fun x y v ψ a ha Φ Ψ V W ρ R hc ξ hξ => ?_⟩
  · rw [HP.member_eq_of_notMem θ fun h' => absurd h'.1 (not_lt.2 hτ)]
    exact (HP.eq_bot τ hτ hz).trans (hJ₀ hz)
  · rw [HP.member_eq_of_notMem θ fun h' => absurd h'.2 (not_lt.2 hτ)]
    exact (HP.eq_top τ hτ hz).trans (hJ₁ hz)
  suffices hreg : IsRegularPathTriangle p (member J Y h θ) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 a.1.1 a.1.2 from
    (hreg.surjective hp hp' (fun _ _ _ _ _ _ hc => HP.exists_isPuncturedCoeff_member θ hcoef hc)
      a.2.2.2.1 hc hξ).2
  rcases ha with ha | ha
  · obtain ⟨k, hk⟩ := HP.exists_mem_pieceSet hij hjl hil hab hbc hac (he j i hij.symm).contMDiff θ
      (Ioo_subset_Icc_self ha) a.2
    obtain ⟨k', hk'⟩ := hCe _ ha
    obtain ⟨x', y', v', hW', hreg⟩ := hθ (Nat.pair k k') a.1 (by simpa using ⟨hk, hk'⟩)
    obtain ⟨hx₁, hy₁, hv₁, -⟩ := a.2.1
    obtain rfl : x' = x.1 := (hW'.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans (hx₁ _ rfl)
    obtain rfl : y' = y.1 := (hW'.2.1 ⟨-1, by simp⟩ rfl).symm.trans (hy₁ _ rfl)
    obtain rfl : v' = v.1 := (hW'.2.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hv₁ _ rfl)
    exact hreg
  · exact ha.isRegularPathTriangle hp hp'
      (fun Φ Ψ V W ρ R hc => HP.exists_isPuncturedCoeff_member θ hcoef hc)
      fun Φ Ψ V W ρ R hc => hcoef.exists_const hc
        ⟨member J Y h θ a.1.1, HP.isTriangleFamily_member θ a.1.1⟩ 0

end FurtherProofs.FloerNaturality
