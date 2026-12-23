import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.ChernSplice
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.TranslatePair
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.TripleRankOne

/-!
# The values of classes whose middle edges differ by turns

Let two triangles share their first two vertices and let a disc join their third ones.  The
periodic domain by which the second differs from the splice of the first has across a middle
circle the coefficient by which their middle edges turn apart, as the disc does not jump there.
In a triple of rank one at the circle `l` the domains with coefficient `w p` at `b l`, where `p` is
that of `P`, pair with `P` to `w` times its square, so the values on `P` differ by `2 w` squares.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.jump_eq_turns_of_spliceThird`: the
  coefficient is the turn.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.pairing_eq_mul_jump`: the pairing with the
  coefficient at `b l`.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.chernPairing_eq_add_of_turns`: the values.
  -/

open scoped Manifold Real Topology

open Set Filter Function Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x θ v v' : SymmetricProductSpace S d}
  {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **The coefficient is the turn.**  Across a middle circle the translate between a triangle and
the splice of another jumps by the turns of the former's edge less those of the latter's. -/
theorem jump_eq_turns_of_spliceThird (hT : IsPointedTriple a b c z)
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v u)
    (hu' : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v' u')
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v')
    {vb vb' : Fin d → ℝ → ℝ} (hvb : IsBoundaryLift b u π (3 * π / 2) vb)
    (hvb' : IsBoundaryLift b u' π (3 * π / 2) vb') {R : S → ℤ} {ja jb jc : Fin d → ℤ}
    (hR : HasPeriodicBoundary a b c z R ja jb jc)
    (ht : IsTranslatedBy (spliceThird (Quot.mk _ ⟨u, hu⟩) φ) (Quot.mk _ ⟨u', hu'⟩ :
      TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v') R)
    (k : Fin d) {m₀ m₁ : ℤ} (h₀ : vb' k π = vb k π + m₀ * (2 * π))
    (h₁ : vb' k (3 * π / 2) = vb k (3 * π / 2) + m₁ * (2 * π)) :
    jb k = m₁ - m₀ := by
  have ha := hT.2.1.isCurveFamily
  have hb := hT.2.2.1.isCurveFamily
  have hc := hT.2.2.2.1.isCurveFamily
  have hab := hT.2.2.2.2.1.crosses
  have hbc := hT.2.2.2.2.2.2.1.crosses
  obtain ⟨f, hf, -⟩ := HS.exists_isTriangleDomain ha hb hc hu
  obtain ⟨f', hf', -⟩ := HS.exists_isTriangleDomain ha hb hc hu'
  obtain ⟨g, hg⟩ := exists_isDomain φ
  obtain ⟨r, hr⟩ := ht
  have hoff : ∀ p ∈ offTriple a b c, f' p = (f + g) p + R p + r := by
    intro p hp
    obtain ⟨n, hn, hn'⟩ := hr p hp
    simp only [offTriple, mem_compl_iff, mem_union, not_or] at hp
    obtain ⟨⟨hpa, hpb⟩, hpc⟩ := hp
    have qa : ∀ i, p ∉ (range ∘ a) i := fun i h => hpa (mem_iUnion.2 ⟨i, h⟩)
    have qb : ∀ i, p ∉ (range ∘ b) i := fun i h => hpb (mem_iUnion.2 ⟨i, h⟩)
    have qc : ∀ i, p ∉ (range ∘ c) i := fun i h => hpc (mem_iUnion.2 ⟨i, h⟩)
    have hgp : p ∈ offCurves (range ∘ a) (range ∘ c) := by
      rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exacts [qa i hi, qc i hi]
    have e := (existsUnique_isTriangleMultiplicity qa qb qc _).unique hn
      (isTriangleMultiplicity_spliceThird qa qb qc
        ((isTriangleMultiplicity_mk_iff qa qb qc hu).2 (hf p hpa hpb hpc))
        ((hg p hgp (g p)).2 rfl))
    have e' := (existsUnique_isTriangleMultiplicity qa qb qc _).unique hn'
      ((isTriangleMultiplicity_mk_iff qa qb qc hu').2 (hf' p hpa hpb hpc))
    rw [Pi.add_apply]
    omega
  obtain ⟨τ, h₂, h₃⟩ := HS.exists_angle_notMem_two ha hb hc (MOV.crosses_symm hab) hbc k
  have hq : b k (Circle.exp τ) ∉ circleSet a ∪ circleSet c := by
    rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exacts [h₂ i hi, h₃ i hi]
  have hnot : b k (Circle.exp τ) ∉ otherCircles b (circleSet a ∪ circleSet c) k := by
    rintro (h | h)
    · exact hq h
    · obtain ⟨i, hi, hmem⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hb.disjoint hi) hmem ⟨_, rfl⟩
  have hclosed : IsClosed (otherCircles b (circleSet a ∪ circleSet c) k) :=
    ((isClosed_iUnion_of_finite ha.isClosed_range).union
      (isClosed_iUnion_of_finite hc.isClosed_range)).union
      ((Set.toFinite _).isClosed_biUnion fun i _ => hb.isClosed_range i)
  have hside : ∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint (b k) τ ε ∈ offTriple a b c ∧
      sidePoint (b k) τ (-ε) ∈ offTriple a b c := by
    have hcov : ∀ p : S, p ∉ range (b k) ∪ otherCircles b (circleSet a ∪ circleSet c) k →
        p ∈ offTriple a b c := fun p hp => by
      rintro ((h | h) | h)
      · exact hp (Or.inr (Or.inl (Or.inl h)))
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        by_cases hik : i = k
        · exact hp (Or.inl (hik ▸ hi))
        · exact hp (Or.inr (Or.inr (mem_iUnion₂.2 ⟨i, hik, hi⟩)))
      · exact hp (Or.inr (Or.inl (Or.inr h)))
    filter_upwards [eventually_sidePoint_notMem (hb.injective k) (hb.contMDiff k)
      (hb.velocity_ne_zero k) hclosed hnot] with ε hε
    exact ⟨hcov _ hε.1, hcov _ hε.2⟩
  -- the disc does not jump there
  have hg0 : HasJump g (b k) τ 0 := by
    have hC : IsClosed (circleSet a ∪ circleSet c) := (isClosed_iUnion_of_finite
      ha.isClosed_range).union (isClosed_iUnion_of_finite hc.isClosed_range)
    have hoc : offCurves (range ∘ a) (range ∘ c) = (circleSet a ∪ circleSet c)ᶜ := rfl
    have hloc := HS.eventually_eq_of_components hC (f := g) (fun p hp s hs =>
      hg.eq_of_mem_connectedComponentIn (fun i => ha.isClosed_range i)
        (fun i => hc.isClosed_range i) (hoc ▸ hp) (hoc ▸ hs)) hq
    have h0 : sidePoint (b k) τ 0 = b k (Circle.exp τ) := by
      simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
      exact (chartAt ℂ _).left_inv (mem_chart_source ℂ _)
    have hev := (tendsto_sidePoint (b k) τ).eventually hloc
    filter_upwards [nhdsWithin_le_nhds hev,
      nhdsWithin_le_nhds ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hev)]
      with ε h h'
    rw [h, h', sub_self]
  have hjump : ∀ {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {V : Fin d → ℝ → ℝ}
      {F : S → ℤ} {v₀ : SymmetricProductSpace S d},
      IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v₀ U →
      IsBoundaryLift b U π (3 * π / 2) V →
      (∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c → HasWindingAt p U (F p)) →
      HasJump F (b k) τ (crossCount τ (V k π) (V k (3 * π / 2))) := fun {U V F v₀} hU hV hF => by
    obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
      (q := SymmetricProductSpace.mk) (a := a) (b := b) (c := c) hU
    obtain ⟨va, hva⟩ := exists_isBoundaryLift ha (hedge 0 (by omega))
    obtain ⟨vc, hvc⟩ := exists_isBoundaryLift hc (hedge 1 (by omega))
    exact (hasJump_edges ha hb hc hva hvc hV (fun p h h' h'' => hF p
      (fun hm => (mem_iUnion.1 hm).elim fun i ⟨t, ht⟩ => h i t ht)
      (fun hm => (mem_iUnion.1 hm).elim fun i ⟨t, ht⟩ => h' i t ht)
      (fun hm => (mem_iUnion.1 hm).elim fun i ⟨t, ht⟩ => h'' i t ht)) k τ).2.1 h₂ h₃
  have hcc : crossCount τ (vb' k π) (vb' k (3 * π / 2)) =
      crossCount τ (vb k π) (vb k (3 * π / 2) + ((m₁ - m₀ : ℤ) : ℝ) * (2 * π)) := by
    have e : ∀ (y : ℝ) (n : ℤ), (y + n * (2 * π) - τ) / (2 * π) = (y - τ) / (2 * π) + n :=
      fun y n => by
        field_simp
        ring
    simp only [crossCount, h₀, h₁, e, Int.floor_add_intCast]
    ring
  have hJ := (hjump hu hvb hf).add hg0
  rw [add_zero] at hJ
  exact (eq_of_jumps hJ (hcc ▸ hjump hu' hvb' hf') (hR.2.2.2.1 k) hnot hside hoff).symm

/-- **The pairing with the coefficient at the middle circle `l`.** -/
theorem pairing_eq_mul_jump {l : Fin d} (hT : IsPointedTriple a b c z)
    (hlike : ∀ i j, j ≠ l → algebraicIntersection (a i) (c j) = algebraicIntersection (a i) (b j))
    (hbc : ∀ i j, (i ≠ l ∨ j ≠ l) → algebraicIntersection (b i) (c j) = 0)
    (hab : (intersectionMatrix a b).det ≠ 0) {P R : S → ℤ} {q q' : ℤ}
    (hq : HasIntersectionPairing a b c z P R q) (hq' : HasIntersectionPairing a b c z R P q')
    {pa pb pc ra rb rc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P pa pb pc)
    (hR : HasPeriodicBoundary a b c z R ra rb rc) :
    q = algebraicIntersection (b l) (c l) * pc l * rb l ∧
      q' = algebraicIntersection (b l) (c l) * pc l * rb l := by
  have e := pairing_mul_det hT hlike hbc hq hP hR
  have e' := pairing_mul_det hT hlike hbc hq' hR hP
  have h := jump_mul_det_add hT hlike hR
  constructor <;> refine mul_right_cancel₀ hab ?_
  · linear_combination e - algebraicIntersection (b l) (c l) * pc l * h
  · linear_combination e' - algebraicIntersection (b l) (c l) * pc l * h

/-- **The values.**  If the middle edge of `u'` turns `w p` times more round `b l` than that of
`u`, where `p` is the coefficient of `P` there, the value of `u'` is that of `u` and `2 w`
squares of `P`. -/
theorem chernPairing_eq_add_of_turns (hd : 2 ≤ d) {l : Fin d} (hT : IsPointedTriple a b c z)
    (hlike : ∀ i j, j ≠ l → algebraicIntersection (a i) (c j) = algebraicIntersection (a i) (b j))
    (hbc : ∀ i j, (i ≠ l ∨ j ≠ l) → algebraicIntersection (b i) (c j) = 0)
    (hab : (intersectionMatrix a b).det ≠ 0) {P : S → ℤ} {pa pb pc : Fin d → ℤ} {qP : ℤ}
    (hP : HasPeriodicBoundary a b c z P pa pb pc) (hqP : HasIntersectionPairing a b c z P P qP)
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v u)
    (hu' : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v' u')
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v')
    {vb vb' : Fin d → ℝ → ℝ} (hvb : IsBoundaryLift b u π (3 * π / 2) vb)
    (hvb' : IsBoundaryLift b u' π (3 * π / 2) vb') {m₀ m₁ w : ℤ}
    (h₀ : vb' l π = vb l π + m₀ * (2 * π))
    (h₁ : vb' l (3 * π / 2) = vb l (3 * π / 2) + m₁ * (2 * π)) (hw : m₁ - m₀ = pb l * w)
    {l₀ l₁ : ℤ}
    (hl₀ : HasTriangleChernPairing z (Quot.mk _ ⟨u, hu⟩ :
      TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v) P l₀)
    (hl₁ : HasTriangleChernPairing z (Quot.mk _ ⟨u', hu'⟩ :
      TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v') P l₁) :
    l₁ = l₀ + 2 * qP * w := by
  have ha := hT.2.1.isCurveFamily
  have hb := hT.2.2.1.isCurveFamily
  have hc := hT.2.2.2.1.isCurveFamily
  have hz : z ∈ offTriple a b c := by
    rintro ((h | h) | h)
    exacts [hT.2.1.2.2.2 h, hT.2.2.1.2.2.2 h, hT.2.2.2.1.2.2.2 h]
  have hPp : IsTriplyPeriodicDomain a b c z P := ⟨pa, pb, pc, hP⟩
  have hl := hasTriangleChernPairing_spliceThird ha hb hc hT.2.2.2.2.1.crosses
    hT.2.2.2.2.2.2.1.crosses hT.2.2.2.2.2.1.crosses hz φ hl₀
  obtain ⟨R, hR, ht⟩ := exists_isTranslatedBy_of_vertices ha hb hc z
    (spliceThird (Quot.mk _ ⟨u, hu⟩) φ) (Quot.mk _ ⟨u', hu'⟩)
  obtain ⟨q, hq⟩ := hPp.exists_intersectionPairing hR
  obtain ⟨q', hq'⟩ := hR.exists_intersectionPairing hPp
  obtain ⟨ra, rb, rc, hR'⟩ := id hR
  have hrb := jump_eq_turns_of_spliceThird hT hu hu' φ hvb hvb' hR' ht l h₀ h₁
  obtain ⟨hqe, hqe'⟩ := pairing_eq_mul_jump hT hlike hbc hab hq hq' hP hR'
  obtain ⟨hPe, -⟩ := pairing_eq_mul_jump hT hlike hbc hab hqP hqP hP hP
  rw [(hT.hasQuadraticIndex hd).pairing_translate
    (AbsoluteGrading.hasFreeSides_of_isPointedTriple hT) ht hR hPp hq hq' hl hl₁,
    hqe, hqe', hPe, hrb, hw]
  ring

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
