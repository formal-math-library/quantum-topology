/-
Marked connections over standard cobordisms with a given bundle.
-/
import Canon.Lemmas.FurtherProofs.Excision.CurveCharts
import Canon.Lemmas.FurtherProofs.Excision.GivenBundle
import Canon.Lemmas.TopologicalTheories.Excision.StandardEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FramedTwisted
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.CobordismLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Basic

/-!
# Marked connections over standard cobordisms

A bundle over the orbifold of a standard excision cobordism that comes from the bundles of a marked
crossing is the bundle of a marked connection between the marked connections at the ends.

## Main result

* `FarTopology.Excision.CobordismData.exists_isAsymptotic_isCobordism`
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis.Marking
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Join FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.CobordismData

attribute [local instance] plainSpace

variable {X X' : TwistedLink} {D : TorusExcision X X'} {S : D.StandardCobordism}
  [LindelofSpace S.W] [Nonempty X.Y] [Nonempty X'.Y] {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {φ₄ : AddSubgroup (signClasses S.W)}
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'}
  {T₂ : FurtherProofs.InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2}
  {G : QuaternionBundle (plainFrame T₂)} {T : MetricFrame 𝓘(ℝ, Coord 3) (Bifold a.atlas) 3}
  {T' : MetricFrame 𝓘(ℝ, Coord 3) (Bifold b.atlas) 3} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {μ μ' : Type} {O : μ → Set (Bifold a.atlas)}
  {p : μ → Bifold a.atlas → ℍ[ℝ]} {O' : μ' → Set (Bifold b.atlas)} {p' : μ' → Bifold b.atlas → ℍ[ℝ]}
  {u : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold a.atlas)}
  {v : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold b.atlas)}
  {Ψ : Bifold a.atlas ≃ Bifold b.atlas}

/-- **Marked connections over a standard cobordism** whose bundle is a given one. -/
theorem exists_isAsymptotic_isCobordism (E : CobordismData a b S.left S.right S.surface S.curve φ₄)
    (hΨ : IsMarkedCrossing G F F' u v Ψ D.feet (univ \ (X.link ∪ X.curve) : Set X.Y)
      (X.curve \ X.link : Set X.Y) O p O' p')
    (hΨX : ∀ y, (Ψ y ∈ X'.link ↔ y ∈ X.link) ∧ (Ψ y ∈ X'.curve ↔ y ∈ X.curve))
    (hG : ∀ x ∉ D.feet, ∀ q, G.IsSmoothAt (fun _ => q) x)
    (ho : ∀ x ∈ D.feet, G.IsOddAt (fun _ : Unit => (D.feet : Set (Circle × Circle))ᶜ)
      (fun _ _ => 1) x) (hF : ∀ y ∈ X.link, F.IsTwistedAt y) {κ : ℝ → ℝ} (hκ : κ 0 = 0)
    (hu : ∀ o q, u o q = D.collar (if o then 0 else 1) (q.2, κ q.1)) {h : X.Y ≃ X.Y}
    (hD : ∀ y ∈ D.tori, h y = y) (hΨD : ∀ y ∉ D.tori, Ψ (h y) = D.cut y)
    {j : OpenPartialHomeomorph (ℝ × Bifold a.atlas) (Bifold E.atlas)}
    {k : OpenPartialHomeomorph (ℝ × ℝ × Circle × Circle) (Bifold E.atlas)} (hN : IsCobordism u j k)
    (hl : ∀ s ≤ -2, ∀ y ∉ D.tori, S.left (s, y) = j (s, y))
    (hr : ∀ s, 2 ≤ s → ∀ y ∉ D.tori, S.right (s, D.cut y) = j (s, h y))
    (hj : ∀ q ∈ j.source, (j q ∈ S.surface ↔ q.2 ∈ X.link) ∧ (j q ∈ S.curve ↔ q.2 ∈ X.curve))
    (hk : ∀ p, k p ∉ S.surface ∧ (k p ∈ S.curve ↔ p.2.2 ∈ D.feet))
    {T₄ : MetricFrame 𝓘(ℝ, Coord 4) (Bifold E.atlas) 4} {F₄ : QuaternionBundle T₄}
    (hF₄ : F.cylinder.AgreesAlong F₄.toMetricBundle j)
    (hG₄ : G.cylinder.cylinder.AgreesAlong F₄.toMetricBundle k)
    {α : MarkedConnection a.atlas univ X.curve} {A : FrameZeroForm a.atlas}
    {s : a.atlas.Index × Set (Coord 3) → Coord 3 → ℍ[ℝ]} (hα : IsFramedBy α F O p A s)
    {β : MarkedConnection b.atlas univ X'.curve} {A' : FrameZeroForm b.atlas}
    {s' : b.atlas.Index × Set (Coord 3) → Coord 3 → ℍ[ℝ]} (hβ : IsFramedBy β F' O' p' A' s') :
    ∃ (c : MarkedConnection E.atlas univ S.curve) (R : Bifold E.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      E.leftEnd.IsAsymptotic c α (Iic (-2)) ∧ E.rightEnd.IsAsymptotic c β (Ici 2) ∧
      (∀ x q r, R x (q * r) = R x q * R x r) ∧
      (quaternionBundle E.metric E.isOriented E.isConvex c.isConnection).IsCovered
        F₄.toMetricBundle (.refl _) R ∧
      (∀ q : ℝ × Bifold a.atlas, q.1 ≤ -5 / 2 → (q.2 : X.Y) ∉ X.link →
        (pieceTurn c.bundle E.leftEnd.index q).trans (R (S.left q)) = frameTurn A q.2) ∧
      ∀ q : ℝ × Bifold b.atlas, 5 / 2 ≤ q.1 → (q.2 : X'.Y) ∉ X'.link →
        (pieceTurn c.bundle E.rightEnd.index q).trans (R (S.right q)) = frameTurn A' q.2 := by
  have hDu {y : X.Y} : (∀ o x, u o (0, x) ≠ y) ↔ y ∉ D.tori := by
    rw [iff_not_comm]
    push Not
    constructor
    · intro hy
      obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hy
      refine ⟨decide (i = 0), x, ?_⟩
      rw [hu, hκ]
      fin_cases i <;> rfl
    · rintro ⟨o, x, rfl⟩
      rw [hu, hκ]
      exact mem_iUnion.2 ⟨_, x, rfl⟩
  have hz (z : Bifold E.atlas) : (∃ q ∈ j.source, j q = z) ∨ ∃ p, k p = z := by
    by_cases h : z ∈ j.target
    · exact .inl ⟨j.symm z, j.map_target h, j.right_inv h⟩
    · obtain ⟨p, -, hp⟩ := hN.compl_target.le h
      exact .inr ⟨p, hp⟩
  obtain ⟨μ₄, N, m, hm, h1, h2, h3, h4⟩ := hΨ.exists_isUnitLift hN hF₄ hG₄
    D.feet.finite_toSet.isClosed hG ho
  have hS : j '' {q ∈ j.source | q.2 ∈ (univ \ (X.link ∪ X.curve) : Set X.Y)} ∪
      k '' {p | p.2.2 ∉ (D.feet : Set _)} = (univ \ (S.surface ∪ S.curve) : Set S.W) := by
    ext z
    constructor
    · rintro (⟨q, ⟨hq, hq'⟩, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨mem_univ _, fun h => hq'.2 (h.imp (hj q hq).1.1 (hj q hq).2.1)⟩
      · exact ⟨mem_univ _, fun h => h.elim (hk p).1 fun h => hp ((hk p).2.1 h)⟩
    · rintro ⟨-, h⟩
      obtain ⟨q, hq, rfl⟩ | ⟨p, rfl⟩ := hz z
      · exact .inl ⟨q, ⟨hq, mem_univ _, fun h' => h (h'.imp (hj q hq).1.2 (hj q hq).2.2)⟩, rfl⟩
      · exact .inr ⟨p, fun h' => h (.inr ((hk p).2.2 h')), rfl⟩
  -- the ends
  have hc (s) (hs : s ∈ Iio (-2 : ℝ)) (y) (hy : ∀ o x, u o (0, x) ≠ y) :
      S.left (s, y) = j (s, y) := hl s (mem_Iio.1 hs).le y (hDu.1 hy)
  have hd (s) (hs : s ∈ Ioi (2 : ℝ)) (y) (hy : ∀ o x, u o (0, x) ≠ y) :
      S.right (s, Ψ y) = j (s, y) := by
    obtain ⟨y, rfl⟩ := h.surjective y
    have hy' : y ∉ D.tori := fun hy' => hDu.1 hy ((hD y hy').symm ▸ hy')
    rw [hΨD y hy']
    exact hr s (mem_Ioi.1 hs).le y hy'
  have hs : (E.leftEnd.isPiece.map.restrOpen {q | q.1 < -2}
      (isOpen_lt continuous_fst continuous_const)).source = Iio (-2) ×ˢ univ := by
    rw [prod_univ]
    exact inter_eq_right.2 fun q hq =>
      ⟨lt_trans (show q.1 < -2 from hq) (by norm_num), mem_univ _⟩
  have hs' : (E.rightEnd.isPiece.map.restrOpen {q | 2 < q.1}
      (isOpen_lt continuous_const continuous_fst)).source = Ioi 2 ×ˢ univ := by
    rw [prod_univ]
    exact inter_eq_right.2 fun q hq =>
      ⟨lt_trans (by norm_num) (show 2 < q.1 from hq), mem_univ _⟩
  have hn (s : ℝ) (h : s ∈ Iio (-2 : ℝ)) : s < 0 := (mem_Iio.1 h).trans (by norm_num)
  have hp (s : ℝ) (h : s ∈ Ioi (2 : ℝ)) : 0 < s := two_pos.trans h
  have hV' : Ψ '' (univ \ (X.link ∪ X.curve) : Set X.Y) =
      (univ \ (X'.link ∪ X'.curve) : Set X'.Y) := by
    ext y
    obtain ⟨y, rfl⟩ := Ψ.surjective y
    refine ⟨?_, fun h => ⟨y, ⟨mem_univ _, fun h' => h.2 (h'.imp (hΨX y).1.2 (hΨX y).2.2)⟩, rfl⟩⟩
    rintro ⟨z, h, hzy⟩
    obtain rfl := Ψ.injective hzy
    exact ⟨mem_univ _, fun h' => h.2 (h'.imp (hΨX z).1.1 (hΨX z).2.1)⟩
  refine E.exists_isAsymptotic_isCovered hα hβ (fun z hz' => ?_) (hS ▸ hm) (fun z hz' => ?_)
    (fun z hz' => ?_) (hN.agreesAlong_early hΨ.isPair hΨ.agreesAlong hF₄ hG₄ hs hn hc)
    (hN.agreesAlong_late hΨ.toIsCrossing hF₄ hG₄ hs' hp hd) hΨ.isUnitLift (hV' ▸ hΨ.isUnitLift')
    (fun a l => (h3 _ _ hs hn hc a l).mono ?_) fun a l => (h4 _ _ hs' hp hd a l).mono ?_
  · obtain ⟨q, hq, rfl⟩ | ⟨p, rfl⟩ := hz z
    · refine hF₄.symm.isCovered.isTwistedAt (j.map_source hq) ?_
      show F.cylinder.IsTwistedAt (j.symm (j q))
      rw [j.left_inv hq]
      exact (hF q.2 ((hj q hq).1.1 hz')).cylinder q.1
    · exact absurd hz' (hk p).1
  · obtain ⟨q, hq, rfl⟩ | ⟨p, rfl⟩ := hz z
    · exact h1 q hq ⟨(hj q hq).2.1 hz'.1, fun h => hz'.2 ((hj q hq).1.2 h)⟩
    · exact h2 p ((hk p).2.1 hz'.1)
  · have hV : (univ \ S.surface : Set S.W) ∈ nhds z := compl_eq_univ_sdiff S.surface ▸
      (FurtherProofs.BifoldPart.regularPart E.atlas).isOpen.mem_nhds hz'.2
    obtain ⟨q, hq, rfl⟩ | ⟨p, rfl⟩ := hz z
    · have hq' := (hj q hq).2.1 hz'.1
      exact isCodimTwoAt_apply j hq (isCodimTwoAt_prod (X.isCodimTwoAt_curve
        ⟨hq', fun h => hz'.2 ((hj q hq).1.2 h)⟩ Filter.univ_mem) hq' q.1 (subset_univ _))
          ⟨trivial, hq'⟩ (fun p hp => (hj p hp).2.trans (and_iff_right trivial).symm) hV
    · exact isCodimTwoAt_apply k (hN.source_right ▸ mem_univ p) (isCodimTwoAt_feet D.feet
        ((hk p).2.1 hz'.1)) ((hk p).2.1 hz'.1) (fun p _ => (hk p).2) hV
  · exact fun q hq => ⟨hs.ge ⟨hq.1, mem_univ _⟩, hq.2⟩
  · exact fun q hq => ⟨hs'.ge ⟨hq.1, mem_univ _⟩, hq.2⟩

end FarTopology.Excision.CobordismData
