/-
Near a broken twisted curve only one normalised map.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.BrokenLate
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.BrokenRecover
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.GluedFamily

/-!
# One normalised map near a broken twisted curve

Maps of a class near two maps moved far apart are late twisted curves near a broken curve, so
sections of regular models of the two stories stand for them.  Where the clocks of the stories
vanish these are small matched increments, whose weighted parts are those of the glued zero.  So for
a long neck only one map near the pair has both clocks zero.

## Main results

* `BorderedFloer.Isotopy.CurveModel.eventually_functional_eq`: clocks read on sections.
* `BorderedFloer.Isotopy.exists_pairSections`: sections of maps near a pair.
* `BorderedFloer.Isotopy.exists_unique_near_pair`: **one normalised map near the pair**.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open FloerAnalysis.Orbits (arcForm shiftForm IsNearPair)

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Isotopy

open Strips Linear

variable {k : ℕ} {Z : PointedMatchedCircle k}

namespace CurveModel

variable {H : TwistedDiagram Z} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set H.Surface}
  {Jp : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V Jp U₀ p₀ u v Pm Pp E ι κ)
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {h : IsSimpleCurve H J x y ρs Pm Pp E u v} {δ' : ℝ} {b : ℕ → M.data.Parameter}
  {c : ℕ → ℝ} {G : ℕ → Set X} {T : ℕ → Set ℝ}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {ξ : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p}
  {η : ℕ → (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p}

/-- **Clocks read on sections.**  Where the clock of a level vanishes on late maps, its functional
takes on their sections the value on that of the level. -/
theorem eventually_functional_eq (hp : 2 < p) (hp' : p ≠ ⊤) {δ c₀ : ℝ} (hδ : M.IsChangeRadius δ)
    (hc₀ : c₀ < δ)
    (hξ : ∀ i a, ‖CR.rep (combine (M.cover.reading h.isStripMap
      (M.isFrame h.boundary h.isStripMap)) p ξ.1 i) a‖ ≤ c₀)
    (hsec : M.IsPartSections h δ' b c G T w ξ η) (hb : Tendsto b atTop (𝓝 0))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : C(ℝ × I, SymmetricProductSpace H.Surface H.genus) → F} {s₀ : I}
    (hσ : (s₀ : ℝ) ∈ Ioo (0 : ℝ) 1) {t₀ t₁ : ℝ} (hT : ∀ᶠ n in atTop, Ioo t₀ t₁ ⊆ T n)
    {l : (Fin M.cover.size → TR.StripSections 1 p) →L[ℝ] F} {W : Set (H.Surface × H.Surface)}
    (hW : IsOpen W) (hWd : ∀ z, (z, z) ∈ W)
    (hid : ∀ᶠ β in 𝓝 (0 : M.data.Parameter), ∀ (η : Fin M.cover.size → TR.StripSections 1 p)
      (f : C(ℝ × I, SymmetricProductSpace H.Surface H.genus)),
      (∀ i, ∀ q ∈ (M.cover.chart i).source, M.cover.psi i q ≠ 0 →
        ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius ∧
          M.curve η q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) η i q)) →
      (∃ N : Set ℝ, N.Finite ∧ ∀ t ∈ Ioo t₀ t₁ \ N, ∃ S : Finset X,
        (∀ r, r ∈ S ↔ r ∉ Pm ∪ Pp ∧ M.data.deform β r = windowPoint s₀ t) ∧
        (∀ r ∈ S, (u r, M.curve η r) ∈ W) ∧
        SymmetricProductSpace.points (f (t, s₀)) = S.val.map (M.curve η)) →
      C f = l η - l ξ.1)
    (hC : ∀ᶠ n in atTop, C (shiftForm (c n) (arcForm (w n))) = 0) :
    ∀ᶠ n in atTop, l (η n).1 = l ξ.1 := by
  obtain ⟨c', hc', hc'δ⟩ := exists_between hc₀
  filter_upwards [hC, hsec.readings _ (sub_pos.2 hc'), hsec.near W hW hWd, hsec.tuples,
    hb.eventually hid, hT] with n hCn hread hnear ⟨B, hB, htup⟩ hidn hTn
  have hle : ∀ i a, ‖CR.rep (combine (M.cover.reading h.isStripMap
      (M.isFrame h.boundary h.isStripMap)) p (η n).1 i) a‖ ≤ c' := fun i a => by
    have hdiff : ∀ a, ‖CR.rep (combine (M.cover.reading h.isStripMap
        (M.isFrame h.boundary h.isStripMap)) p ((η n).1 - ξ.1) i) a‖ ≤ c' - c₀ := fun a => by
      by_cases ha : a ∈ strip
      · exact hread i a ha
      · rw [CR.rep_of_notMem _ ha, norm_zero]
        linarith
    have h := Gluing.norm_rep_add_le hp hp' hdiff (hξ i) a
    rwa [← Pi.add_apply, ← map_add, sub_add_cancel, sub_add_cancel] at h
  have key := M.clock_shift_eq h.isStripMap h.boundary hp' hδ hc'δ (r₀ := l (η n).1 - l ξ.1)
    hle hσ (fun f => hidn (η n).1 f) hnear (w := w n) (c₀ := -c n)
    (hB.image fun a : ℝ × ℝ => (a.1, a.2 + c n)) fun q hq hq1 hq2 => by
      obtain ⟨S, hS, hval⟩ := htup (q.1, q.2 + -c n)
        (fun hm => hq ⟨_, hm, by simp⟩) hq1 (hTn hq2)
      exact ⟨S, hS, by simpa using hval⟩
  rw [neg_neg, hCn] at key
  exact sub_eq_zero.1 key.symm

end CurveModel


variable {S : TwoStories Z} {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  [BorderedRiemannSurface X₁] [BorderedRiemannSurface X₂] [CompactSpace X₁] [CompactSpace X₂]
  [Nonempty X₁] [Nonempty X₂] {V : Set S.Surface} (J : S.structuresSplitOver V)
  {P₁ P₂ : Type} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [NormedAddCommGroup P₂]
  [NormedSpace ℝ P₂] {U₁ : Set P₁} {U₂ : Set P₂} {p₁ : P₁} {p₂ : P₂}
  {u₁ : X₁ → S.Surface} {v₁ : X₁ → ℂ} {Pm₁ Pp₁ E₁ : Set X₁} {u₂ : X₂ → S.Surface}
  {v₂ : X₂ → ℂ} {Pm₂ Pp₂ E₂ : Set X₂} {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
  {x y z : S.Generator} {n n₁ n₂ : S.Surface → ℤ}
  {ρs₁ ρs₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {w₁ w₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S.Surface S.genus)}
  (M₁ : CurveModel S.first V (fun _ : P₁ => J.1) U₁ p₁ u₁ v₁ Pm₁ Pp₁ E₁ ι₁ (Fin ρs₁.length))
  (M₂ : CurveModel S.second V (fun _ : P₂ => J.1) U₂ p₂ u₂ v₂ Pm₂ Pp₂ E₂ ι₂ (Fin ρs₂.length))
  {G : Type*} [MetricSpace G] {e : SymmetricProductSpace S.Surface S.genus → G}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (h₁ : S.first.IsCurve (J.1 : S.StructureFamily) x z ρs₁ Pm₁ Pp₁ E₁ u₁ v₁)
  (h₂ : S.second.IsCurve (J.1 : S.StructureFamily) z y ρs₂ Pm₂ Pp₂ E₂ u₂ v₂)
  (hv₁ : IsStripMap v₁ Pm₁ Pp₁) (hv₂ : IsStripMap v₂ Pm₂ Pp₂)
  (hV : V ∈ 𝓝 S.puncture) (hw₁ : IsTautological S.1 Pm₁ Pp₁ u₁ v₁ w₁)
  (hw₂ : IsTautological S.1 Pm₂ Pp₂ u₂ v₂ w₂)
  (hn₁ : ∀ a ∉ S.alphaSet ∪ S.betaSet, HasWindingAt a w₁ (n₁ a))
  (hn₂ : ∀ a ∉ S.alphaSet ∪ S.betaSet, HasWindingAt a w₂ (n₂ a))
  (hsum : ∀ a ∉ S.alphaSet ∪ S.betaSet, n₁ a + n₂ a = n a)
  {Wa : S.Surface → ℂ} (hWa₁ : IsAngularField S.first Wa) (hWa₂ : IsAngularField S.second Wa)
  (hWa : ∀ r, IsAngularField (S.glued r) Wa) (he : Topology.IsEmbedding e)
  (hord₁ : ∀ i, 2 ≤ M₁.data.order i) {t₁ : Fin ρs₁.length → ℝ} (ht₁ : StrictMono t₁)
  (hcentre₁ : ∀ l, M₁.data.centre l = 1 + t₁ l * Complex.I)
  (hsep₁ : Pairwise fun l l' => Disjoint (closedBall (M₁.data.centre l) (M₁.data.bump l).rOut)
    (closedBall (M₁.data.centre l') (M₁.data.bump l').rOut))
  (hEt₁ : ∀ q ∈ E₁, ∃ l, v₁ q = M₁.data.centre l)
  (hord₂ : ∀ i, 2 ≤ M₂.data.order i) {t₂ : Fin ρs₂.length → ℝ} (ht₂ : StrictMono t₂)
  (hcentre₂ : ∀ l, M₂.data.centre l = 1 + t₂ l * Complex.I)
  (hsep₂ : Pairwise fun l l' => Disjoint (closedBall (M₂.data.centre l) (M₂.data.bump l).rOut)
    (closedBall (M₂.data.centre l') (M₂.data.bump l').rOut))
  (hEt₂ : ∀ q ∈ E₂, ∃ l, v₂ q = M₂.data.centre l)
  (hsys : M₁.system = M₂.system)
  (hread₁ : ∀ i, ∀ q ∈ Pp₁ ∩ M₁.cover.nbhd i, M₁.cover.readingChart i = flatChartAt S.1 (u₁ q))
  (hread₂ : ∀ i, ∀ q ∈ Pm₂ ∩ M₂.cover.nbhd i, M₂.cover.readingChart i = flatChartAt S.1 (u₂ q))
  (hp : 2 < p) (hp' : p ≠ ⊤) {δ₁ δ₂ η₀ : ℝ} (hδ₁ : M₁.IsChangeRadius δ₁)
  (hδ₂ : M₂.IsChangeRadius δ₂) (hη₀ : 0 < η₀)
  (hclose₁ : ∀ i, Disjoint (M₁.cover.nbhd i) E₁ → ∀ q ∈ closure (M₁.cover.nbhd i),
    let c := M₁.cover.readingChart i
    u₁ q ∈ c.source ∧ (M₁.centre q, u₁ q) ∈ M₁.system.domain ∧ ∀ a : ℂ,
      ‖a - c (u₁ q)‖ < η₀ → a ∈ c.target ∧ (M₁.centre q, c.symm a) ∈ M₁.system.domain ∧
        ‖flatDifference M₁.system c (M₁.centre q) (c.symm a)‖ < δ₁ ∧
        M₁.expMap i (c (M₁.centre q))
          (flatDifference M₁.system c (M₁.centre q) (c.symm a)) = a)
  (hclose₂ : ∀ i, Disjoint (M₂.cover.nbhd i) E₂ → ∀ q ∈ closure (M₂.cover.nbhd i),
    let c := M₂.cover.readingChart i
    u₂ q ∈ c.source ∧ (M₂.centre q, u₂ q) ∈ M₂.system.domain ∧ ∀ a : ℂ,
      ‖a - c (u₂ q)‖ < η₀ → a ∈ c.target ∧ (M₂.centre q, c.symm a) ∈ M₂.system.domain ∧
        ‖flatDifference M₂.system c (M₂.centre q) (c.symm a)‖ < δ₂ ∧
        M₂.expMap i (c (M₂.centre q))
          (flatDifference M₂.system c (M₂.centre q) (c.symm a)) = a)
  (ξ₁ : (M₁.cover.system hv₁ (M₁.isFrame h₁.boundary hv₁)).sections p)
  (ξ₂ : (M₂.cover.system hv₂ (M₂.isFrame h₂.boundary hv₂)).sections p)
  (hξ₁ : ∀ i, ∀ q ∈ (M₁.cover.chart i).source,
    M₁.cover.patch (M₁.cover.frameChange M₁.centre) ξ₁.1 i q =
      M₁.cover.fibreReading M₁.system M₁.centre i q (u₁ q))
  (hξ₂ : ∀ i, ∀ q ∈ (M₂.cover.chart i).source,
    M₂.cover.patch (M₂.cover.frameChange M₂.centre) ξ₂.1 i q =
      M₂.cover.fibreReading M₂.system M₂.centre i q (u₂ q))

include hV hw₁ hw₂ hn₁ hn₂ hsum hWa₁ hWa₂ hWa he hord₁ ht₁ hcentre₁ hsep₁ hEt₁ hord₂ ht₂ hcentre₂
  hsep₂ hEt₂ hsys hp hp' hδ₁ hδ₂ hη₀ hclose₁ hclose₂ hξ₁ hξ₂ in
/-- **Sections of maps near a pair.** -/
theorem exists_pairSections
    {a ε : ℕ → ℝ} (w : ∀ j, tautMaps (S.glued (a j)) (J.1 : S.StructureFamily) x y n (ρs₁ ++ ρs₂))
    (ha : Tendsto a atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hnear : let _ := he.comapMetricSpace
      ∀ j, IsNearPair w₁ w₂ (-a j) (a j) (ε j) (w j).1) :
    ∃ b₁ b₂ η₁ η₂, Tendsto b₁ atTop (𝓝 0) ∧ Tendsto b₂ atTop (𝓝 0) ∧
      M₁.IsPartSections (isSimpleCurve_of_isCurve h₁) δ₁ b₁ (fun j => -a j)
        (fun j => (M₁.data.upperPart (b₁ j) Pm₁ Pp₁ (5 / 4 * a j))ᶜ)
        (fun j => Iio (5 / 4 * a j)) (fun j => (w j).1) ξ₁ η₁ ∧
      M₂.IsPartSections (isSimpleCurve_of_isCurve h₂) δ₂ b₂ a
        (fun j => (M₂.data.lowerPart (b₂ j) Pm₂ Pp₂ (-(5 / 4 * a j)))ᶜ)
        (fun j => Ioi (-(5 / 4 * a j))) (fun j => (w j).1) ξ₂ η₂ ∧
      ∀ q ∈ Pp₁, ∀ q' ∈ Pm₂, u₁ q = u₂ q' → ∀ i i', q ∈ M₁.cover.nbhd i →
        q' ∈ M₂.cover.nbhd i' → M₁.cover.readingChart i = M₂.cover.readingChart i' →
        ∀ᶠ j in atTop, ∀ c ∈ HeegaardFloer.strip, |c.2| < a j / 8 →
          CR.rep ((η₁ j).1 i) (GLUA.timeShift (a j) c) =
            CR.rep ((η₂ j).1 i') (GLUA.timeShift (-a j) c) := by
  obtain ⟨Xn, tX, cX, Pmn, Ppn, En, un, vn, hcur, hA₁, hA₂, hgap, hχ⟩ :=
    exists_late_of_isNearPair hV hWa₁ hWa₂ hWa J.2 h₁ hw₁ ⟨w₁, hw₁, hn₁⟩ h₂ hw₂ ⟨w₂, hw₂, hn₂⟩
      (fun a ha => (hsum a ha).symm) he ha hε w hnear
  exact exists_brokenSections M₁ M₂ hA₁ hA₂ (fun j => by ring) hgap (fun j => (hcur j).2) hV J.2
    (.of_forall hχ) hord₁ ht₁ hcentre₁ hsep₁ hEt₁ hord₂ ht₂ hcentre₂ hsep₂ hEt₂ hsys hp hp'
    hδ₁.pos hδ₁.le_radius hδ₂.pos hδ₂.le_radius hη₀ hclose₁ hclose₂ ξ₁ hξ₁ ξ₂ hξ₂

variable {L₁ : Fin M₁.cover.size → Fin M₁.cover.size → X₁ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  {L₂ : Fin M₂.cover.size → Fin M₂.cover.size → X₂ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  (hL₁ : M₁.cover.IsFrame L₁) (hL₂ : M₂.cover.IsFrame L₂)
  (hrep₁ : ∀ i a, ‖CR.rep (combine (M₁.cover.reading hv₁ (M₁.isFrame h₁.boundary hv₁)) p ξ₁.1 i)
    a‖ ≤ δ₁ / 2)
  (hrep₂ : ∀ i a, ‖CR.rep (combine (M₂.cover.reading hv₂ (M₂.isFrame h₂.boundary hv₂)) p ξ₂.1 i)
    a‖ ≤ δ₂ / 2)
  (hr₁ : δ₁ / 2 < M₂.radius) (hr₂ : δ₂ / 2 < M₁.radius)
  (hzero₁ : M₁.structureEquation hv₁ (M₁.isFrame h₁.boundary hv₁) hL₁ hp'
    (ContinuousLinearMap.id ℝ M₁.data.Parameter) J (0, ξ₁) = 0)
  (hzero₂ : M₂.structureEquation hv₂ (M₂.isFrame h₂.boundary hv₂) hL₂ hp'
    (ContinuousLinearMap.id ℝ M₂.data.Parameter) J (0, ξ₂) = 0)
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  {G₁ : C(ℝ × I, SymmetricProductSpace S.Surface S.genus) → F₁}
  {G₂ : C(ℝ × I, SymmetricProductSpace S.Surface S.genus) → F₂} {τ₁ τ₂ : I}
  (hτ₁ : (τ₁ : ℝ) ∈ Ioo (0 : ℝ) 1) (hτ₂ : (τ₂ : ℝ) ∈ Ioo (0 : ℝ) 1) {a₁ a₁' a₂ a₂' : ℝ}
  {l₁ : (Fin M₁.cover.size → TR.StripSections 1 p) →L[ℝ] F₁}
  {l₂ : (Fin M₂.cover.size → TR.StripSections 1 p) →L[ℝ] F₂}
  {W₁ W₂ : Set (S.Surface × S.Surface)} (hW₁ : IsOpen W₁) (hW₁d : ∀ c, (c, c) ∈ W₁)
  (hW₂ : IsOpen W₂) (hW₂d : ∀ c, (c, c) ∈ W₂)
  (hid₁ : ∀ᶠ β in 𝓝 (0 : M₁.data.Parameter), ∀ (η : Fin M₁.cover.size → TR.StripSections 1 p)
    (f : C(ℝ × I, SymmetricProductSpace S.Surface S.genus)),
    (∀ i, ∀ q ∈ (M₁.cover.chart i).source, M₁.cover.psi i q ≠ 0 →
      ‖M₁.cover.patch (M₁.cover.frameChange M₁.centre) η i q‖ < M₁.radius ∧
        M₁.curve η q = M₁.point i q (M₁.cover.patch (M₁.cover.frameChange M₁.centre) η i q)) →
    (∃ N : Set ℝ, N.Finite ∧ ∀ t ∈ Ioo a₁ a₁' \ N, ∃ S : Finset X₁,
      (∀ r, r ∈ S ↔ r ∉ Pm₁ ∪ Pp₁ ∧ M₁.data.deform β r = windowPoint τ₁ t) ∧
      (∀ r ∈ S, (u₁ r, M₁.curve η r) ∈ W₁) ∧
      SymmetricProductSpace.points (f (t, τ₁)) = S.val.map (M₁.curve η)) →
    G₁ f = l₁ η - l₁ ξ₁.1)
  (hid₂ : ∀ᶠ β in 𝓝 (0 : M₂.data.Parameter), ∀ (η : Fin M₂.cover.size → TR.StripSections 1 p)
    (f : C(ℝ × I, SymmetricProductSpace S.Surface S.genus)),
    (∀ i, ∀ q ∈ (M₂.cover.chart i).source, M₂.cover.psi i q ≠ 0 →
      ‖M₂.cover.patch (M₂.cover.frameChange M₂.centre) η i q‖ < M₂.radius ∧
        M₂.curve η q = M₂.point i q (M₂.cover.patch (M₂.cover.frameChange M₂.centre) η i q)) →
    (∃ N : Set ℝ, N.Finite ∧ ∀ t ∈ Ioo a₂ a₂' \ N, ∃ S : Finset X₂,
      (∀ r, r ∈ S ↔ r ∉ Pm₂ ∪ Pp₂ ∧ M₂.data.deform β r = windowPoint τ₂ t) ∧
      (∀ r ∈ S, (u₂ r, M₂.curve η r) ∈ W₂) ∧
      SymmetricProductSpace.points (f (t, τ₂)) = S.val.map (M₂.curve η)) →
    G₂ f = l₂ η - l₂ ξ₂.1)
  {R₁ R₂ : ℝ}
  (hvan₁ : ∀ η : Fin M₁.cover.size → TR.StripSections 1 p,
    (∀ j, η j = 0 ∨ ((M₁.cover.nbhd j ∩ (Pm₁ ∪ Pp₁)).Nonempty ∧
      ∀ c ∈ HeegaardFloer.strip, |c.2| ≤ R₁ → CR.rep (η j) c = 0)) → l₁ η = 0)
  (hvan₂ : ∀ η : Fin M₂.cover.size → TR.StripSections 1 p,
    (∀ j, η j = 0 ∨ ((M₂.cover.nbhd j ∩ (Pm₂ ∪ Pp₂)).Nonempty ∧
      ∀ c ∈ HeegaardFloer.strip, |c.2| ≤ R₂ → CR.rep (η j) c = 0)) → l₂ η = 0)
  (e₁ : (M₁.data.Parameter × (M₁.cover.system hv₁ (M₁.isFrame h₁.boundary hv₁)).sections p) ≃L[ℝ]
    (M₁.cover.system hv₁ hL₁).values p × F₁)
  (he₁ : ∀ c, e₁ c = (M₁.structureDeriv hv₁ (M₁.isFrame h₁.boundary hv₁) hL₁ hp'
    (ContinuousLinearMap.id ℝ M₁.data.Parameter) J (0, ξ₁) c, l₁ c.2.1))
  (e₂ : (M₂.data.Parameter × (M₂.cover.system hv₂ (M₂.isFrame h₂.boundary hv₂)).sections p) ≃L[ℝ]
    (M₂.cover.system hv₂ hL₂).values p × F₂)
  (he₂ : ∀ c, e₂ c = (M₂.structureDeriv hv₂ (M₂.isFrame h₂.boundary hv₂) hL₂ hp'
    (ContinuousLinearMap.id ℝ M₂.data.Parameter) J (0, ξ₂) c, l₂ c.2.1))

include hV hw₁ hw₂ hn₁ hn₂ hsum hWa₁ hWa₂ hWa hord₁ ht₁ hcentre₁ hsep₁ hEt₁ hord₂ ht₂ hcentre₂
  hsep₂ hEt₂ hsys hread₁ hread₂ hp hδ₁ hδ₂ hη₀ hclose₁ hclose₂ hξ₁ hξ₂ hrep₁ hrep₂ hr₁ hr₂ hzero₁
  hzero₂ hτ₁ hτ₂ hW₁ hW₁d hW₂ hW₂d hid₁ hid₂ hvan₁ hvan₂ he₁ he₂ in
-- unifying the structures of the spaces of sections is slow
set_option maxHeartbeats 800000 in
/-- **One normalised map near the pair.**  Two regular models of curves that meet at a generator,
with clocks that complete their derivatives, allow for each long neck only one map of the glued
class near the pair of their maps on which both clocks vanish. -/
theorem exists_unique_near_pair :
    let _ := he.comapMetricSpace
    ∃ ε > 0, ∀ᶠ a in atTop,
      ∀ w w' : tautMaps (S.glued a) (J.1 : S.StructureFamily) x y n (ρs₁ ++ ρs₂),
      IsNearPair w₁ w₂ (-a) a ε w.1 → IsNearPair w₁ w₂ (-a) a ε w'.1 →
      G₁ (shiftForm (-a) (arcForm w.1)) = 0 → G₂ (shiftForm a (arcForm w.1)) = 0 →
      G₁ (shiftForm (-a) (arcForm w'.1)) = 0 → G₂ (shiftForm a (arcForm w'.1)) = 0 → w = w' := by
  let := he.comapMetricSpace
  show ∃ ε > 0, _
  have hs₁ := isSimpleCurve_of_isCurve h₁
  have hs₂ := isSimpleCurve_of_isCurve h₂
  -- a sequence of pairs of different maps with vanishing clocks
  by_contra hcon
  push Not at hcon
  have hseq : ∀ j : ℕ, ∃ (a : ℝ)
      (w w' : tautMaps (S.glued a) (J.1 : S.StructureFamily) x y n (ρs₁ ++ ρs₂)),
      (j : ℝ) ≤ a ∧ IsNearPair w₁ w₂ (-a) a (1 / ((j : ℝ) + 1)) w.1 ∧
      IsNearPair w₁ w₂ (-a) a (1 / ((j : ℝ) + 1)) w'.1 ∧
      G₁ (shiftForm (-a) (arcForm w.1)) = 0 ∧ G₂ (shiftForm a (arcForm w.1)) = 0 ∧
      G₁ (shiftForm (-a) (arcForm w'.1)) = 0 ∧ G₂ (shiftForm a (arcForm w'.1)) = 0 ∧ w ≠ w' :=
    fun j => by
      obtain ⟨a, ⟨w, w', h1, h2, h3, h4, h5, h6, h7⟩, hja⟩ :=
        ((hcon (1 / ((j : ℝ) + 1)) (by positivity)).and_eventually
          (eventually_ge_atTop (j : ℝ))).exists
      exact ⟨a, w, w', hja, h1, h2, h3, h4, h5, h6, h7⟩
  choose a w w' hja hnear hnear' hC₁ hC₂ hC₁' hC₂' hne using hseq
  have ha : Tendsto a atTop atTop := tendsto_atTop_mono hja tendsto_natCast_atTop_atTop
  have hε : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨b₁, b₂, η₁, η₂, hb₁, hb₂, hsec₁, hsec₂, hm⟩ := exists_pairSections J M₁ M₂ h₁ h₂ hv₁
    hv₂ hV hw₁ hw₂ hn₁ hn₂ hsum hWa₁ hWa₂ hWa he hord₁ ht₁ hcentre₁ hsep₁ hEt₁ hord₂ ht₂ hcentre₂
    hsep₂ hEt₂ hsys hp hp' hδ₁ hδ₂ hη₀ hclose₁ hclose₂ ξ₁ ξ₂ hξ₁ hξ₂ w ha hε hnear
  obtain ⟨b₁', b₂', η₁', η₂', hb₁', hb₂', hsec₁', hsec₂', hm'⟩ := exists_pairSections J M₁ M₂ h₁
    h₂ hv₁ hv₂ hV hw₁ hw₂ hn₁ hn₂ hsum hWa₁ hWa₂ hWa he hord₁ ht₁ hcentre₁ hsep₁ hEt₁ hord₂ ht₂
    hcentre₂ hsep₂ hEt₂ hsys hp hp' hδ₁ hδ₂ hη₀ hclose₁ hclose₂ ξ₁ ξ₂ hξ₁ hξ₂ w' ha hε hnear'
  -- the neck
  obtain ⟨K, hW⟩ : ∃ K, GLUA.IsJetSpace (TR.StripSections 1 p) GLUA.isTimeInvariant_strip K :=
    GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin 1 → ℂ) hp hp' _ _
  have : Finite Pp₁ := (hv₁.finite.subset subset_union_right).to_subtype
  let : Fintype Pp₁ := Fintype.ofFinite _
  obtain ⟨ch, ch', a₀, b₀, hch, hch', hcoef, hstat, hev⟩ := exists_neckData M₁ M₂ hv₁ hv₂
    hs₁.punctures.2.2.2 hs₂.punctures.2.2.2 (z := z)
    ⟨hs₁.asymptotic.2.1, hs₁.asymptotic.2.2⟩ ⟨hs₂.asymptotic.1.1, hs₂.asymptotic.1.2⟩
    (fun q hq hqp => disjoint_left.1 hs₁.punctures.2.2.2 (.inr hq) ((h₁.eq_puncture_iff q).1 hqp))
    hsys hread₁ hread₂ (M₁.isFrame h₁.boundary hv₁) (M₂.isFrame h₂.boundary hv₂) hL₁ hL₂
  obtain ⟨r₀, ⟨hS, hS', hr, hG, hend, hT, hT', hr', hG', hend'⟩, hR₀⟩ :=
    (hev.and (eventually_gt_atTop (max R₁ R₂))).exists
  have hd₁ : δ₁ / 2 < δ₁ := half_lt_self hδ₁.pos
  have hd₂ : δ₂ / 2 < δ₂ := half_lt_self hδ₂.pos
  have hlt₁ : δ₁ / 2 < M₁.radius := hd₁.trans_le hδ₁.le_radius
  have hlt₂ : δ₂ / 2 < M₂.radius := hd₂.trans_le hδ₂.le_radius
  have hne₁ : ∀ m, (M₁.cover.nbhd (ch m) ∩ (Pm₁ ∪ Pp₁)).Nonempty := fun m =>
    ⟨m, hch m, .inr m.2⟩
  have hne₂ : ∀ m, (M₂.cover.nbhd (ch' m) ∩ (Pm₂ ∪ Pp₂)).Nonempty := fun m =>
    let ⟨q, hq, _⟩ := hch' m
    ⟨q, hq.2, .inl hq.1⟩
  obtain ⟨m, hm₀, hglue⟩ := exists_glued_models (H₁ := S.first) (H₂ := S.second) (F₁ := F₁)
    (F₂ := F₂) (ξ₁ := ξ₁) (ξ₂ := ξ₂) (l₁ := l₁) (l₂ := l₂) hp hp' hW J J M₁ M₂ hcoef hstat hS hS' hr
    hG hend hT hT' hr' hG' hend'
    (mem_gluedDomain_of_bound M₁.isOpen_params.2.2.2 (c := fun _ => δ₁ / 2) (fun _ => hlt₁) hrep₁)
    (mem_gluedDomain_of_bound M₂.isOpen_params.2.2.2 (c := fun _ => δ₂ / 2) (fun _ => hlt₂) hrep₂)
    (M₁.mem_gluedDomain_neckDomain hp hp' hv₁ _ ξ₁ (lt_min hlt₁ hr₁) (min_le_left _ _) hrep₁
      ch).2
    (M₂.mem_gluedDomain_neckDomain hp hp' hv₂ _ ξ₂ (lt_min hr₂ hlt₂) (min_le_right _ _) hrep₂
      ch').2
    (by simpa only [CurveModel.levelEquation, add_zero] using hzero₁)
    (by simpa only [CurveModel.levelEquation, add_zero] using hzero₂)
    e₁ he₁ e₂ he₂ hR₀
    (fun η hη => hvan₁ η fun j => (hη j).imp_right fun ⟨hj, h0⟩ =>
      ⟨by obtain ⟨m, rfl⟩ := hj; exact hne₁ m,
        fun c hc hcR => h0 c hc (hcR.trans (le_max_left _ _))⟩)
    (fun η hη => hvan₂ η fun j => (hη j).imp_right fun ⟨hj, h0⟩ =>
      ⟨by obtain ⟨m, rfl⟩ := hj; exact hne₂ m,
        fun c hc hcR => h0 c hc (hcR.trans (le_max_right _ _))⟩)
  obtain ⟨s₀, hs₀⟩ := hglue 1 one_pos
  -- the punctures of the crossings
  have hchP : ∀ q ∈ Pp₁, ∃ m, q ∈ M₁.cover.nbhd (ch m) := fun q hq => ⟨⟨q, hq⟩, hch ⟨q, hq⟩⟩
  have hchP' : ∀ q ∈ Pm₂, ∃ m, q ∈ M₂.cover.nbhd (ch' m) := fun q hq => by
    obtain ⟨r, hr₁, hru⟩ :=
      hs₁.asymptotic.2.2.symm.subset (hs₂.asymptotic.1.2.subset (mem_image_of_mem u₂ hq))
    obtain ⟨g, hg, hgu⟩ := hch' ⟨r, hr₁⟩
    exact ⟨⟨r, hr₁⟩, hs₂.asymptotic.1.1 hg.1 hq (hgu.trans hru) ▸ hg.2⟩
  -- matched pairs
  have hab₁ := fun i => M₁.isSmoothStripCoeff_path (contDiffOn_coefficients_structure J) i
  have hab₂ := fun i => M₂.isSmoothStripCoeff_path (contDiffOn_coefficients_structure J) i
  have hwin : ∀ t₀ t₁ : ℝ, ∀ᶠ j in atTop,
      Ioo t₀ t₁ ⊆ Iio (5 / 4 * a j) ∧ Ioo t₀ t₁ ⊆ Ioi (-(5 / 4 * a j)) := fun t₀ t₁ =>
    (ha.eventually (eventually_ge_atTop (|t₀| + |t₁|))).mono fun j hj =>
      ⟨fun t ht => mem_Iio.2 (by linarith [ht.2, le_abs_self t₁, abs_nonneg t₀, abs_nonneg t₁]),
        fun t ht => mem_Ioi.2 (by linarith [ht.1, neg_abs_le t₀, abs_nonneg t₀, abs_nonneg t₁])⟩
  have hover : ∀ m' : Pp₁, ∀ᶠ j in atTop, ∀ c ∈ HeegaardFloer.strip, |c.2| < a j / 8 →
      CR.rep ((η₁ j).1 (ch m')) (GLUA.timeShift (a j) c) =
        CR.rep ((η₂ j).1 (ch' m')) (GLUA.timeShift (-a j) c) := fun m' => by
    obtain ⟨g, hg, hgu⟩ := hch' m'
    exact hm m' m'.2 g hg.1 hgu.symm _ _ (hch m') hg.2
      ((hread₁ _ _ ⟨m'.2, hch m'⟩).trans ((hread₂ _ _ hg).trans (congrArg _ hgu)).symm)
  have hover' : ∀ m' : Pp₁, ∀ᶠ j in atTop, ∀ c ∈ HeegaardFloer.strip, |c.2| < a j / 8 →
      CR.rep ((η₁' j).1 (ch m')) (GLUA.timeShift (a j) c) =
        CR.rep ((η₂' j).1 (ch' m')) (GLUA.timeShift (-a j) c) := fun m' => by
    obtain ⟨g, hg, hgu⟩ := hch' m'
    exact hm' m' m'.2 g hg.1 hgu.symm _ _ (hch m') hg.2
      ((hread₁ _ _ ⟨m'.2, hch m'⟩).trans ((hread₂ _ _ hg).trans (congrArg _ hgu)).symm)
  have hpair := eventually_isMatchedPair M₁ M₂ hsec₁ hsec₂ hb₁ hb₂ ha hab₁ hab₂ hlt₁ hlt₂ hrep₁
    hrep₂ ch ch' hchP hchP' hover hp hp' hW hL₁ hL₂ hS hS' hT hT'
    (N := M₁.levelEquation hv₁ (M₁.isFrame h₁.boundary hv₁) hL₁ hp' J ξ₁) (fun _ => rfl)
    (N' := M₂.levelEquation hv₂ (M₂.isFrame h₂.boundary hv₂) hL₂ hp' J ξ₂) (fun _ => rfl)
    (M₁.levelFunctional hv₁ (M₁.isFrame h₁.boundary hv₁) l₁)
    (M₂.levelFunctional hv₂ (M₂.isFrame h₂.boundary hv₂) l₂) m hm₀
  have hpair' := eventually_isMatchedPair M₁ M₂ hsec₁' hsec₂' hb₁' hb₂' ha hab₁ hab₂ hlt₁ hlt₂
    hrep₁ hrep₂ ch ch' hchP hchP' hover' hp hp' hW hL₁ hL₂ hS hS' hT hT'
    (N := M₁.levelEquation hv₁ (M₁.isFrame h₁.boundary hv₁) hL₁ hp' J ξ₁) (fun _ => rfl)
    (N' := M₂.levelEquation hv₂ (M₂.isFrame h₂.boundary hv₂) hL₂ hp' J ξ₂) (fun _ => rfl)
    (M₁.levelFunctional hv₁ (M₁.isFrame h₁.boundary hv₁) l₁)
    (M₂.levelFunctional hv₂ (M₂.isFrame h₂.boundary hv₂) l₂) m hm₀
  have hrec := eventually_eq_of_mul_eq M₁ M₂ hsec₁ hsec₁' hsec₂ hsec₂' hb₁ hb₂ ha
    (fun j => by ring) ch ch' hne₁ hne₂ hp hp' hW hS hT
  -- one of the pairs is then one map
  have hlev := (M₁.eventually_functional_eq hp hp' hδ₁ hd₁ hrep₁ hsec₁ hb₁ hτ₁
      ((hwin a₁ a₁').mono fun _ h => h.1) hW₁ hW₁d hid₁ (.of_forall hC₁)).and
    (M₂.eventually_functional_eq hp hp' hδ₂ hd₂ hrep₂ hsec₂ hb₂ hτ₂
      ((hwin a₂ a₂').mono fun _ h => h.2) hW₂ hW₂d hid₂ (.of_forall hC₂))
  have hlev' := (M₁.eventually_functional_eq hp hp' hδ₁ hd₁ hrep₁ hsec₁' hb₁' hτ₁
      ((hwin a₁ a₁').mono fun _ h => h.1) hW₁ hW₁d hid₁ (.of_forall hC₁')).and
    (M₂.eventually_functional_eq hp hp' hδ₂ hd₂ hrep₂ hsec₂' hb₂' hτ₂
      ((hwin a₂ a₂').mono fun _ h => h.2) hW₂ hW₂d hid₂ (.of_forall hC₂'))
  have hfin : ∀ᶠ j in atTop, (w j).1 = (w' j).1 := by
    refine ((((hpair.and hpair').and hrec).and (hlev.and hlev')).and
      (ha.eventually (eventually_gt_atTop (max s₀ (max (2 * r₀) 0))))).mono fun j h => ?_
    have hbig : s₀ < a j ∧ 2 * r₀ < a j ∧ 0 < a j := by simpa only [max_lt_iff] using h.2
    obtain ⟨g, -, -, -, -, -, huniq⟩ := hs₀ (a j) hbig.1 hbig.2.1.le hbig.2.2
    have e := huniq ((b₁ j, η₁ j - ξ₁), (b₂ j, η₂ j - ξ₂)) h.1.1.1.1.1 h.1.1.1.1.2.1
      (h.1.1.1.1.2.2 hbig.2.1.le (by simp [CurveModel.levelFunctional_apply, h.1.2.1.1])
        (by simp [CurveModel.levelFunctional_apply, h.1.2.1.2]))
    have e' := huniq ((b₁' j, η₁' j - ξ₁), (b₂' j, η₂' j - ξ₂)) h.1.1.1.2.1 h.1.1.1.2.2.1
      (h.1.1.1.2.2.2 hbig.2.1.le (by simp [CurveModel.levelFunctional_apply, h.1.2.2.1])
        (by simp [CurveModel.levelFunctional_apply, h.1.2.2.2]))
    exact h.1.1.2 hbig.2.1.le (e.1.trans e'.1.symm) (e.2.trans e'.2.symm)
  obtain ⟨j, hj⟩ := hfin.exists
  exact hne j (Subtype.ext hj)

end BorderedFloer.Isotopy
