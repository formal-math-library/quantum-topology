/-
Arcs between the third vertices of two triangles.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.TranslatePair
import Canon.Lemmas.FloerAnalysis.SURG.ClassEdges

/-!
# The third vertices of two triangles

Let two triangles have the same first vertex and let a class of discs join their second vertices.
The edges of the three classes on the outer circles make up arcs from the third vertex of the first
triangle to that of the second and back.  Along these arcs a map to the circle turns in total by
whole turns along the middle circles, and how often each is passed is read in the multiplicities on
its two sides.

## Main results

* `FurtherNotions.KnotFloer.exists_angles_of_triangles`: the arcs.
-/

open scoped Topology Real Manifold ContDiff
open Set Filter Function HeegaardFloer FloerAnalysis Manifold3
open FloerTheory.AbsoluteGrading (crossCount_add_int_mul)
open FloerTheory.NegativeDefinite (exists_turns_of_mk_eq)
open HeegaardFloer.CurveFamily (IsCurveFamily)
open FloerAnalysis.Surgery (IsCircleLift exists_disc_edges exists_isCircleLift
  exists_triangle_edges)

noncomputable section

namespace FurtherNotions.KnotFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S}

/-- **Arcs between the third vertices of two triangles.** -/
theorem exists_angles_of_triangles (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) {i : Fin d} {t₀ : ℝ}
    (ht₀ : b i (Circle.exp t₀) ∉ circleSet a ∪ circleSet c) {p q : S} (hp : p ∈ offTriple a b c)
    (hq : q ∈ offTriple a b c)
    (hside : ∀ᶠ r : ℝ in 𝓝[>] 0, sidePoint (b i) t₀ r ∈ connectedComponentIn (offTriple a b c) p ∧
      sidePoint (b i) t₀ (-r) ∈ connectedComponentIn (offTriple a b c) q)
    {x θ θ' y v : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ')
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y)
    (ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ' v)
    {mp mq np nq np' nq' : ℤ} (hmp : IsClassMultiplicity (range ∘ b) (range ∘ c) p φ mp)
    (hmq : IsClassMultiplicity (range ∘ b) (range ∘ c) q φ mq)
    (hnp : IsTriangleMultiplicity p ψ np) (hnq : IsTriangleMultiplicity q ψ nq)
    (hnp' : IsTriangleMultiplicity p ψ' np') (hnq' : IsTriangleMultiplicity q ψ' nq') :
    ∃ (sa ea sc ec : Fin d → ℝ) (N : Fin d → ℤ),
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (sa k))) = y ∧
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (ea k))) = v ∧
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (sc k))) = v ∧
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (ec k))) = y ∧
      N i = np' - nq' - (np - nq) + (mp - mq) ∧
      ∀ (u : C(S, Circle)) (Ha Hc : Fin d → ℝ → ℝ), (∀ k, IsCircleLift u (a k) (Ha k)) →
        (∀ k, IsCircleLift u (c k) (Hc k)) →
          ∑ k, (Ha k (ea k) - Ha k (sa k)) + ∑ k, (Hc k (ec k) - Hc k (sc k)) =
            -((∑ k, N k * Circle.degree (u.comp ⟨b k, hb.continuous k⟩) : ℤ) * (2 * π)) := by
  obtain ⟨f, sa, ea, sb, eb, sc, ec, hf, hfm, hea, hec, heb, hsum⟩ :=
    exists_triangle_edges ha hb hc ψ
  obtain ⟨f', sa', ea', sb', eb', sc', ec', hf', hfm', hea', hec', heb', hsum'⟩ :=
    exists_triangle_edges ha hb hc ψ'
  obtain ⟨f₀, sd, ed, sc₀, ec₀, hf₀, hfm₀, hed, hec₀, hsum₀⟩ := exists_disc_edges hb hc φ
  -- the angles at the common ends
  choose A hA using exists_turns_of_mk_eq ha (hea.start.trans hea'.start.symm)
  choose C hC using exists_turns_of_mk_eq hc (hec.finish.trans hec₀.finish.symm)
  choose C' hC' using exists_turns_of_mk_eq hc (hec₀.start.trans hec'.finish.symm)
  choose m hm using exists_turns_of_mk_eq hb (heb.finish.trans heb'.finish.symm)
  choose l hl using exists_turns_of_mk_eq hb (hed.start.trans heb.start.symm)
  choose l' hl' using exists_turns_of_mk_eq hb (hed.finish.trans heb'.start.symm)
  have hturn : ∀ (g : Fin d → Circle → S) (s : Fin d → ℝ) (n : Fin d → ℤ),
      (SymmetricProductSpace.mk fun k => g k (Circle.exp (s k + n k * (2 * π)))) =
        SymmetricProductSpace.mk fun k => g k (Circle.exp (s k)) := fun g s n =>
    congrArg _ (funext fun k => congrArg (g k) (Circle.exp_eq_exp.2 ⟨n k, rfl⟩))
  refine ⟨fun k => ea k + A k * (2 * π), ea', sc', fun k => sc k + (C k + C' k : ℤ) * (2 * π),
    fun k => m k - l' k + l k, (hturn a _ _).trans hea.finish, hea'.finish, hec'.start,
    (hturn c _ _).trans hec.start, ?_, fun u Ha Hc hHa hHc => ?_⟩
  · obtain ⟨r, hr, hr₁, hr₂, hr₃⟩ := ((heb.jump i t₀ ht₀).and ((heb'.jump i t₀ ht₀).and
      ((hed.jump i t₀ fun h => ht₀ (.inr h)).and hside))).exists
    obtain ⟨hrp, hrq⟩ := hr₃
    have hoff : ∀ {r}, r ∈ offTriple a b c → r ∉ circleSet a ∧ r ∉ circleSet b ∧ r ∉ circleSet c :=
      fun h => ⟨fun h' => h (.inl (.inl h')), fun h' => h (.inl (.inr h')), fun h' => h (.inr h')⟩
    obtain ⟨pa, pb, pc⟩ := hoff hp
    obtain ⟨qa, qb, qc⟩ := hoff hq
    have hsub : offTriple a b c ⊆ (circleSet b ∪ circleSet c)ᶜ := fun r hr h =>
      h.elim (hoff hr).2.1 (hoff hr).2.2
    have hstart : ∀ s t (k : ℤ), crossCount t₀ (s + k * (2 * π)) t = crossCount t₀ s t - k := by
      intro s t k
      rw [crossCount_swap, crossCount_add_int_mul, crossCount_swap]
      ring
    have j₁ : np - nq = crossCount t₀ (sb i) (eb i) := by
      rw [(hfm p pa pb pc np).1 hnp, (hfm q qa qb qc nq).1 hnq, ← hf p hp _ hrp, ← hf q hq _ hrq,
        hr]
    have j₂ : np' - nq' = crossCount t₀ (sb' i) (eb' i) := by
      rw [(hfm' p pa pb pc np').1 hnp', (hfm' q qa qb qc nq').1 hnq', ← hf' p hp _ hrp,
        ← hf' q hq _ hrq, hr₁]
    have j₃ : mp - mq = crossCount t₀ (sd i) (ed i) := by
      rw [(hfm₀ p pb pc mp).1 hmp, (hfm₀ q qb qc mq).1 hmq,
        ← hf₀ p (hsub hp) _ (connectedComponentIn_mono _ hsub hrp),
        ← hf₀ q (hsub hq) _ (connectedComponentIn_mono _ hsub hrq), hr₂]
    have j₄ := crossCount_add t₀ (sd i) (ed i) (eb i)
    change m i - l' i + l i = _
    rw [j₁, j₂, j₃, hl, hl', hm, hstart, hstart, crossCount_add_int_mul]
    omega
  · choose Φ hΦ using fun k => exists_isCircleLift u (hb.continuous k)
    have e := hsum u _ Φ _ hHa hΦ hHc
    have e' := hsum' u _ Φ _ hHa hΦ hHc
    have e₀ := hsum₀ u Φ _ hΦ hHc
    have lift : ∀ {g : Circle → S} (hg : Continuous g) {H : ℝ → ℝ} (_ : IsCircleLift u g H) (s : ℝ)
        (n : ℤ), H (s + n * (2 * π)) = H s + n * Circle.degree (u.comp ⟨g, hg⟩) * (2 * π) :=
      fun hg _ hH => Circle.lift_add_int_mul (f := u.comp ⟨_, hg⟩) hH.1 hH.2
    have key : ∀ k, Ha k (ea' k) - Ha k (ea k + A k * (2 * π)) +
        (Hc k (sc k + (C k + C' k : ℤ) * (2 * π)) - Hc k (sc' k)) =
        (Ha k (ea' k) - Ha k (sa' k) + (Φ k (eb' k) - Φ k (sb' k)) +
          (Hc k (ec' k) - Hc k (sc' k))) -
        (Ha k (ea k) - Ha k (sa k) + (Φ k (eb k) - Φ k (sb k)) + (Hc k (ec k) - Hc k (sc k))) +
        (Φ k (ed k) - Φ k (sd k) + (Hc k (ec₀ k) - Hc k (sc₀ k))) -
        ((m k - l' k + l k : ℤ) * Circle.degree (u.comp ⟨b k, hb.continuous k⟩) : ℤ) * (2 * π) := by
      intro k
      rw [hA, hC, hC', hm, hl, hl']
      simp only [lift (ha.continuous k) (hHa k), lift (hb.continuous k) (hΦ k),
        lift (hc.continuous k) (hHc k)]
      push_cast
      ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => key k]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at e e' e₀ ⊢
    push_cast
    linarith

end FurtherNotions.KnotFloer

end
