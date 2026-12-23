/-
Late twisted curves near a broken curve as matched sections of two models.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenSectionsMatch
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.BrokenSections
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.BrokenSectionsLevel
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.BrokenSectionsModel
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.BrokenSource

/-!
# Late twisted curves near a broken curve as sections of two models

Late curves near a broken curve give, for parameters tending to zero, sections of models at its two
levels that tend uniformly to the sections of the levels, solve there the equations of the models
below five quarters of half the neck and above their negatives, have there the tautological tuples
of the curves and have equal components around the middle of the neck.  So gluing finds the curves.

## Main definitions

* `BorderedFloer.Isotopy.CurveModel.IsPartSections`: what the sections of one level satisfy.

## Main results

* `BorderedFloer.Isotopy.CurveModel.exists_lowerSections`, `exists_upperSections`: one level.
* `BorderedFloer.Isotopy.exists_brokenSections`: **both levels**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k}

namespace CurveModel

section Definition

variable {H : TwistedDiagram Z} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X] [BorderedRiemannSurface X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {Jp : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {J : H.StructureFamily} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (M : CurveModel H V Jp U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (h : IsSimpleCurve H J x y ρs Pm Pp E u v)

/-- The sections `η` tend uniformly to `ξ` and are near the curve; with small readings, standing
in every chart for their values, they solve eventually on the parts `G n` the equations of the
model for the parameters `b n`, and over the heights in `I n` the tuples `w n`, moved by `c n`,
consist of their values at the points of the level. -/
structure IsPartSections (δ : ℝ) (b : ℕ → M.data.Parameter) (c : ℕ → ℝ) (G : ℕ → Set X)
    (I : ℕ → Set ℝ) (w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
    (ξ : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p)
    (η : ℕ → (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p) :
    Prop where
  /-- The readings tend to those of `ξ`. -/
  readings : ∀ m > (0 : ℝ), ∀ᶠ n in atTop, ∀ i, ∀ z ∈ HeegaardFloer.strip,
    ‖CR.rep (combine (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) p
      ((η n).1 - ξ.1) i) z‖ ≤ m
  /-- The maps are uniformly near the curve. -/
  near : ∀ W : Set (H.Surface × H.Surface), IsOpen W → (∀ z, (z, z) ∈ W) →
    ∀ᶠ n in atTop, ∀ r, (u r, M.curve (η n).1 r) ∈ W
  /-- The values are small and stand for the maps. -/
  small : ∀ᶠ n in atTop, ∀ i, ∀ q ∈ (M.cover.chart i).source,
    ‖M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q‖ < δ ∧
      M.curve (η n).1 q =
        M.point i q (M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q) ∧
      (q ∉ E → M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q =
        M.cover.fibreReading M.system M.centre i q (M.curve (η n).1 q))
  /-- The equations hold on the parts. -/
  equation : ∀ᶠ n in atTop, ∀ i, ∀ᵐ a ∂volume.restrict HeegaardFloer.strip,
    toC a ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) a) ≠ 0 →
      chartPoint (M.cover.chart i) a ∈ G n →
      TR.jetExpr (M.pathLead J i) (M.pathZero J i) a
        (b n, CR.jet (combine (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) p
          (η n).1 i) a) = 0
  /-- The tuples over the heights. -/
  tuples : ∀ᶠ n in atTop, ∃ B : Set (ℝ × ℝ), B.Finite ∧
    ∀ a ∉ B, a.1 ∈ Ioo (0 : ℝ) 1 → a.2 ∈ I n →
      ∃ S : Finset X,
        (∀ r, r ∈ S ↔ r ∉ Pm ∪ Pp ∧ M.data.deform (b n) r = a.1 + a.2 * Complex.I) ∧
        SymmetricProductSpace.points (stripForm (w n) (a.1, a.2 + c n)) =
          S.val.map (M.curve (η n).1)

end Definition

variable {H : TwistedSequence Z} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X] [BorderedRiemannSurface X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {Jp : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {J : H.StructureFamily} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (M : CurveModel H.1 V Jp U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (h : IsSimpleCurve H.1 J x y ρs Pm Pp E u v)

variable {x' y' : H.Generator} {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} {c s : ℕ → ℝ}
  {b : ℕ → M.data.Parameter} {Φ : ∀ n, X → Xn n} [Nonempty X]
  (hV : V ∈ 𝓝 H.puncture)
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
    (closedBall (M.data.centre l') (M.data.bump l').rOut))
  (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
  (hn : ∀ n, IsSimpleCurve (H.late n) J x' y' ρs' (Pmn n) (Ppn n) (En n) (un n)
    fun q => vn n q - c n * Complex.I)
  (hw : ∀ n, IsTautological H.1.1 (Pmn n) (Ppn n) (un n) (vn n) (wn n))
  (hb : Tendsto b atTop (𝓝 0)) (hs : Tendsto s atTop atTop)
  {δ η₀ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ M.radius) (hη₀ : 0 < η₀)
  (hclose : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
    let c := M.cover.readingChart i
    u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
      z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
        ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ ∧
        M.expMap i (c (M.centre q))
          (flatDifference M.system c (M.centre q) (c.symm z)) = z)
  (hp : 2 < p) (hp' : p ≠ ⊤)
  (ξ : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p)
  (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
    M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
      M.cover.fibreReading M.system M.centre i q (u q))
include h hV hJ hsep hE hn hw hb hs hδ hδr hη₀ hclose hp hp' hξ

/-- **The sections of the lower level.** -/
theorem exists_lowerSections
    (htw : ∀ᶠ n in atTop, ∀ z : ℂ, z.im < 3 / 2 * s n → ∀ a, H.twists n z a = H.twist z a)
    (hΦ : ∀ᶠ n in atTop, let L := M.data.lowerPart (b n) Pm Pp (3 / 2 * s n)
      (ContinuousOn (Φ n) L ∧ InjOn (Φ n) L) ∧ Φ n '' Pm = Pmn n ∧
      (∀ r ∈ L, (Φ n r ∈ En n ↔ r ∈ E) ∧
        (Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X)) ∧
      ∀ r ∈ L, r ∉ Pm → Φ n r ∉ Pmn n ∪ Ppn n ∧
        vn n (Φ n r) = M.data.deform (b n) r + c n * Complex.I)
    (hnear : ∀ W : Set (H.Surface × H.Surface), IsOpen W → (∀ z, (z, z) ∈ W) →
      ∀ᶠ n in atTop, ∀ r ∈ M.data.lowerPart (b n) Pm Pp (3 / 2 * s n),
        (u r, un n (Φ n r)) ∈ W) :
    ∃ η, M.IsPartSections h δ b c (fun n => (M.data.upperPart (b n) Pm Pp (5 / 4 * s n))ᶜ)
        (fun n => Iio (5 / 4 * s n)) wn ξ η ∧
      ∀ᶠ n in atTop, ∀ r ∈ M.data.lowerPart (b n) Pm Pp (5 / 4 * s n),
        M.curve (η n).1 r = un n (Φ n r) := by
  have hv := h.isStripMap
  have hd := hv.disjoint
  have hlift := eventually_lowerLift (Φ := Φ) (h := fun n => 3 / 2 * s n) (D := M.data) h hn hb
    (hΦ.mono fun n hn' => ⟨hn'.1, hn'.2.1, hn'.2.2.1, fun r hr hm =>
      ⟨(hn'.2.2.2 r hr hm).1, sub_eq_iff_eq_add.2 (hn'.2.2.2 r hr hm).2⟩⟩)
  obtain ⟨hparts, hexh⟩ := M.data.eventually_lowerParts hv hb
    (h := fun n => 5 / 4 * s n) (h' := fun n => 11 / 8 * s n) (h'' := fun n => 3 / 2 * s n)
    (hs.const_mul_atTop (by norm_num))
    ((hs.eventually_gt_atTop 0).mono fun n h0 => by linarith)
    ((hs.eventually_gt_atTop 0).mono fun n h0 => by linarith)
  have hOL : ∀ (n : ℕ) (a : ℝ), (M.data.upperPart (b n) Pm Pp a)ᶜ ⊆
      M.data.lowerPart (b n) Pm Pp a := fun n a r hr => by
    simp only [DeformationData.upperPart, mem_compl_iff, mem_ofPred_eq, not_or, not_and,
      not_le] at hr
    exact (em (r ∈ Pm)).imp id fun hm => ⟨hr.1, (hr.2 hm).le⟩
  obtain ⟨η, hη, hηW, hηm⟩ := M.exists_cut_sections (b := b) (Φ := Φ) (Q := Pp)
    (O := fun n => (M.data.upperPart (b n) Pm Pp (3 / 2 * s n))ᶜ)
    (T := fun n => M.data.lowerPart (b n) Pm Pp (5 / 4 * s n))
    (S := fun n => M.data.upperPart (b n) Pm Pp (11 / 8 * s n))
    (Jn := fun _ => J) (vn := fun n q => vn n q - c n * Complex.I)
    h hV hJ hsep hE (fun _ => hJ) hn hb subset_union_right hparts (hlift.mono fun n hn' => hn'.1)
    hexh (fun W hW hd' => (hnear W hW hd').mono fun n hn' r hr => hn' r (hOL n _ hr))
    hδ hη₀ hclose hp hp' ξ hξ
  refine ⟨η, ⟨fun m hm => (hηm m hm).mono fun n hn' i => (hn' i).2, hηW, ?_, ?_, ?_⟩,
    hη.mono fun n hn' => hn'.1⟩
  · filter_upwards [hη] with n hn' i q hq
    exact ⟨(hn'.2 i q hq).1, M.curve_eq_point hq fun hqE => ((hn'.2 i q hq).2 hqE).2,
      fun hqE => ((hn'.2 i q hq).2 hqE).1⟩
  · filter_upwards [hη, hlift, hb.eventually M.data.eventually_regular,
      hb.eventually (M.data.eventually_exists_adapted hv),
      hb.eventually (M.isOpen_params.2.2.1.mem_nhds M.isOpen_params.2.2.2),
      hb.eventually (M.data.eventually_isClosed_parts hv), hs.eventually_gt_atTop 0, htw]
      with n hn' ⟨⟨hc1, hc2, _, hiff⟩, _⟩ hreg hada hbn hcl h0 htw i
    have hGO : (M.data.upperPart (b n) Pm Pp (5 / 4 * s n))ᶜ ⊆
        (M.data.upperPart (b n) Pm Pp (3 / 2 * s n))ᶜ := fun r hr hr' =>
      hr (hr'.imp id fun h' => ⟨h'.1, le_trans (by linarith) h'.2⟩)
    exact M.ae_jetExpr_eq_zero_on_part hp' hv h.boundary
      (h.punctures.1.subset subset_union_right) hJ (hn n) hreg hbn
      (hada.imp fun _ hC => hC.1) (hcl _).2.isOpen_compl (hc1.mono hGO) (hc2.mono hGO)
      (fun r hr => ⟨(hiff r (hGO hr)).1, (hiff r (hGO hr)).2.1⟩)
      (fun r hr => (hiff r (hGO hr)).2.2.2.1) (fun r hr => (hiff r (hGO hr)).2.2.2.2)
      (fun r hr hP => funext (htw _ (lt_trans (not_le.1 fun hle =>
        hr (.inr ⟨fun h => hP (.inl h), hle⟩)) (by linarith)))) (η n).1
      (fun r hr => hn'.1 r (hOL n _ hr))
      (fun i q hq => ⟨(hn'.2 i q hq).1.trans_le hδr,
        M.curve_eq_point hq fun hqE => ((hn'.2 i q hq).2 hqE).2⟩) i
  · filter_upwards [hη, hlift, hs.eventually_gt_atTop 0] with n hn' ⟨⟨_, hi, _, hiff⟩, hsurj⟩ h0
    refine (hw n).exists_fibre_points (c := c n) hi (fun r hr hlt => ?_) (fun r hr => ?_)
      (fun q hq hlt => hsurj ⟨hq, ?_⟩) fun r hr hlt => hn'.1 r ?_
    · rintro (hrP | ⟨-, hle⟩)
      · exact hr (.inr hrP)
      · linarith [mem_Iio.1 hlt]
    · exact ⟨or_congr (hiff r hr).1 (hiff r hr).2.1,
        fun hP => sub_eq_iff_eq_add.1 ((hiff r hr).2.2.2.2 hP)⟩
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      linarith [mem_Iio.1 hlt]
    · exact .inr ⟨fun h' => hr (.inr h'), le_of_lt hlt⟩

/-- **The sections of the upper level.** -/
theorem exists_upperSections
    (htw : ∀ᶠ n in atTop, ∀ z : ℂ, -(3 / 2 * s n) < z.im → ∀ a, H.twists n z a = H.twist z a)
    (hΦ : ∀ᶠ n in atTop, let U := M.data.upperPart (b n) Pm Pp (-(3 / 2 * s n))
      (ContinuousOn (Φ n) U ∧ InjOn (Φ n) U) ∧ Φ n '' Pp = Ppn n ∧
      (∀ r ∈ U, (Φ n r ∈ En n ↔ r ∈ E) ∧
        (Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X)) ∧
      ∀ r ∈ U, r ∉ Pp → Φ n r ∉ Pmn n ∪ Ppn n ∧
        vn n (Φ n r) = M.data.deform (b n) r + c n * Complex.I)
    (hnear : ∀ W : Set (H.Surface × H.Surface), IsOpen W → (∀ z, (z, z) ∈ W) →
      ∀ᶠ n in atTop, ∀ r ∈ M.data.upperPart (b n) Pm Pp (-(3 / 2 * s n)),
        (u r, un n (Φ n r)) ∈ W) :
    ∃ η, M.IsPartSections h δ b c (fun n => (M.data.lowerPart (b n) Pm Pp (-(5 / 4 * s n)))ᶜ)
        (fun n => Ioi (-(5 / 4 * s n))) wn ξ η ∧
      ∀ᶠ n in atTop, ∀ r ∈ M.data.upperPart (b n) Pm Pp (-(5 / 4 * s n)),
        M.curve (η n).1 r = un n (Φ n r) := by
  have hv := h.isStripMap
  have hlift := eventually_upperLift (Φ := Φ) (h := fun n => -(3 / 2 * s n)) (D := M.data) h hn hb
    (hΦ.mono fun n hn' => ⟨hn'.1, hn'.2.1, hn'.2.2.1, fun r hr hm =>
      ⟨(hn'.2.2.2 r hr hm).1, sub_eq_iff_eq_add.2 (hn'.2.2.2 r hr hm).2⟩⟩)
  obtain ⟨hparts, hexh⟩ := M.data.eventually_upperParts hv hb
    (h := fun n => -(5 / 4 * s n)) (h' := fun n => -(11 / 8 * s n))
    (h'' := fun n => -(3 / 2 * s n))
    (tendsto_neg_atTop_atBot.comp (hs.const_mul_atTop (by norm_num)))
    ((hs.eventually_gt_atTop 0).mono fun n h0 => by linarith)
    ((hs.eventually_gt_atTop 0).mono fun n h0 => by linarith)
  have hOU : ∀ (n : ℕ) (a : ℝ), (M.data.lowerPart (b n) Pm Pp a)ᶜ ⊆
      M.data.upperPart (b n) Pm Pp a := fun n a r hr => by
    simp only [DeformationData.lowerPart, mem_compl_iff, mem_ofPred_eq, not_or, not_and,
      not_le] at hr
    exact (em (r ∈ Pp)).imp id fun hm => ⟨hr.1, (hr.2 hm).le⟩
  obtain ⟨η, hη, hηW, hηm⟩ := M.exists_cut_sections (b := b) (Φ := Φ) (Q := Pm)
    (O := fun n => (M.data.lowerPart (b n) Pm Pp (-(3 / 2 * s n)))ᶜ)
    (T := fun n => M.data.upperPart (b n) Pm Pp (-(5 / 4 * s n)))
    (S := fun n => M.data.lowerPart (b n) Pm Pp (-(11 / 8 * s n)))
    (Jn := fun _ => J) (vn := fun n q => vn n q - c n * Complex.I)
    h hV hJ hsep hE (fun _ => hJ) hn hb subset_union_left hparts (hlift.mono fun n hn' => hn'.1)
    hexh (fun W hW hd' => (hnear W hW hd').mono fun n hn' r hr => hn' r (hOU n _ hr))
    hδ hη₀ hclose hp hp' ξ hξ
  refine ⟨η, ⟨fun m hm => (hηm m hm).mono fun n hn' i => (hn' i).2, hηW, ?_, ?_, ?_⟩,
    hη.mono fun n hn' => hn'.1⟩
  · filter_upwards [hη] with n hn' i q hq
    exact ⟨(hn'.2 i q hq).1, M.curve_eq_point hq fun hqE => ((hn'.2 i q hq).2 hqE).2,
      fun hqE => ((hn'.2 i q hq).2 hqE).1⟩
  · filter_upwards [hη, hlift, hb.eventually M.data.eventually_regular,
      hb.eventually (M.data.eventually_exists_adapted hv),
      hb.eventually (M.isOpen_params.2.2.1.mem_nhds M.isOpen_params.2.2.2),
      hb.eventually (M.data.eventually_isClosed_parts hv), hs.eventually_gt_atTop 0, htw]
      with n hn' ⟨⟨hc1, hc2, _, hiff⟩, _⟩ hreg hada hbn hcl h0 htw i
    have hGO : (M.data.lowerPart (b n) Pm Pp (-(5 / 4 * s n)))ᶜ ⊆
        (M.data.lowerPart (b n) Pm Pp (-(3 / 2 * s n)))ᶜ := fun r hr hr' =>
      hr (hr'.imp id fun h' => ⟨h'.1, h'.2.trans (by linarith)⟩)
    exact M.ae_jetExpr_eq_zero_on_part hp' hv h.boundary
      (h.punctures.1.subset subset_union_right) hJ (hn n) hreg hbn
      (hada.imp fun _ hC => hC.1) (hcl _).1.isOpen_compl (hc1.mono hGO) (hc2.mono hGO)
      (fun r hr => ⟨(hiff r (hGO hr)).1, (hiff r (hGO hr)).2.1⟩)
      (fun r hr => (hiff r (hGO hr)).2.2.2.1) (fun r hr => (hiff r (hGO hr)).2.2.2.2)
      (fun r hr hP => funext (htw _ (lt_trans (by linarith) (not_le.1 fun hle =>
        hr (.inr ⟨fun h => hP (.inr h), hle⟩))))) (η n).1
      (fun r hr => hn'.1 r (hOU n _ hr))
      (fun i q hq => ⟨(hn'.2 i q hq).1.trans_le hδr,
        M.curve_eq_point hq fun hqE => ((hn'.2 i q hq).2 hqE).2⟩) i
  · filter_upwards [hη, hlift, hs.eventually_gt_atTop 0] with n hn' ⟨⟨_, hi, _, hiff⟩, hsurj⟩ h0
    refine (hw n).exists_fibre_points (c := c n) hi (fun r hr hlt => ?_) (fun r hr => ?_)
      (fun q hq hlt => hsurj ⟨hq, ?_⟩) fun r hr hlt => hn'.1 r ?_
    · rintro (hrP | ⟨-, hle⟩)
      · exact hr (.inl hrP)
      · linarith [mem_Ioi.1 hlt]
    · exact ⟨or_congr (hiff r hr).1 (hiff r hr).2.1,
        fun hP => sub_eq_iff_eq_add.1 ((hiff r hr).2.2.2.2 hP)⟩
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      linarith [mem_Ioi.1 hlt]
    · exact .inr ⟨fun h' => hr (.inl h'), le_of_lt hlt⟩

end CurveModel

variable {S : TwoStories Z} {s : ℕ → ℝ} {hs : Tendsto s atTop atTop}
  {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  [CompactSpace X₁] [CompactSpace X₂] [BorderedRiemannSurface X₁] [BorderedRiemannSurface X₂]
  [Nonempty X₁] [Nonempty X₂]
  {V : Set S.Surface} {J : S.StructureFamily}
  {P₁ P₂ : Type} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [NormedAddCommGroup P₂]
  [NormedSpace ℝ P₂] {Jp₁ : P₁ → EndomorphismPath 𝓘(ℝ, ℂ) S.Surface}
  {Jp₂ : P₂ → EndomorphismPath 𝓘(ℝ, ℂ) S.Surface} {U₁ : Set P₁} {U₂ : Set P₂} {p₁ : P₁} {p₂ : P₂}
  {u₁ : X₁ → S.Surface} {v₁ : X₁ → ℂ} {Pm₁ Pp₁ E₁ : Set X₁}
  {u₂ : X₂ → S.Surface} {v₂ : X₂ → ℂ} {Pm₂ Pp₂ E₂ : Set X₂}

variable {x y z : S.Generator} {ρs₁ ρs₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
  {w₁ w₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S.Surface S.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → S.Surface} {vn : ∀ n, Xn n → ℂ}
  {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S.Surface S.genus)}
  {c₁ c₂ : ℕ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Late curves near a broken curve as sections of two models.**  For parameters tending to zero
they give sections of models of the levels that tend to those of the levels, solve the equations
and have the tuples of the curves on the parts of the levels, and have equal components over the
middle of the neck in the charts at matched crossings. -/
theorem exists_brokenSections
    (M₁ : CurveModel S.first V Jp₁ U₁ p₁ u₁ v₁ Pm₁ Pp₁ E₁ ι₁ (Fin ρs₁.length))
    (M₂ : CurveModel S.second V Jp₂ U₂ p₂ u₂ v₂ Pm₂ Pp₂ E₂ ι₂ (Fin ρs₂.length))
    (hA₁ : IsEmbeddedApproximationOn (S.firstSequence hs) (closedBall 0 1 \ {-1}) J (fun _ => J)
      x z ρs₁ x y (ρs₁ ++ ρs₂) Pm₁ Pp₁ E₁ u₁ v₁ w₁ Pmn Ppn En un
      fun n q => vn n q - c₁ n * Complex.I)
    (hA₂ : IsEmbeddedApproximationOn (S.secondSequence hs) (closedBall 0 1 \ {1}) J (fun _ => J)
      z y ρs₂ x y (ρs₁ ++ ρs₂) Pm₂ Pp₂ E₂ u₂ v₂ w₂ Pmn Ppn En un
      fun n q => vn n q - c₂ n * Complex.I)
    (hc : ∀ n, c₂ n - c₁ n = 2 * s n)
    (hgap : ∀ O : S.Surface → Set S.Surface, (∀ a ∈ z.1, O a ∈ 𝓝 a) → ∃ R : ℝ, ∀ᶠ n in atTop,
      ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → c₁ n + R ≤ c.im → c.im ≤ c₂ n - R →
        ∀ a ∈ z.1, ∃ q, q ∉ Pmn n ∪ Ppn n ∧ vn n q = c ∧ un n q ∈ O a)
    (hw : ∀ n, IsTautological S.1 (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    (hV : V ∈ 𝓝 S.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) S.Surface) ∈ S.structuresSplitOver V)
    (hχ : ∀ᶠ n in atTop, AlgebraicTopology.eulerCharacteristic (Xn n) =
      AlgebraicTopology.eulerCharacteristic X₁ + AlgebraicTopology.eulerCharacteristic X₂ - S.genus)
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
    (hsys : M₁.system = M₂.system) (hp : 2 < p) (hp' : p ≠ ⊤)
    {δ₁ δ₂ η₀ : ℝ} (hδ₁ : 0 < δ₁) (hδr₁ : δ₁ ≤ M₁.radius) (hδ₂ : 0 < δ₂) (hδr₂ : δ₂ ≤ M₂.radius)
    (hη₀ : 0 < η₀)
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
    (ξ₁ : (M₁.cover.system hA₁.curve.isStripMap
      (M₁.isFrame hA₁.curve.boundary hA₁.curve.isStripMap)).sections p)
    (hξ₁ : ∀ i, ∀ q ∈ (M₁.cover.chart i).source,
      M₁.cover.patch (M₁.cover.frameChange M₁.centre) ξ₁.1 i q =
        M₁.cover.fibreReading M₁.system M₁.centre i q (u₁ q))
    (ξ₂ : (M₂.cover.system hA₂.curve.isStripMap
      (M₂.isFrame hA₂.curve.boundary hA₂.curve.isStripMap)).sections p)
    (hξ₂ : ∀ i, ∀ q ∈ (M₂.cover.chart i).source,
      M₂.cover.patch (M₂.cover.frameChange M₂.centre) ξ₂.1 i q =
        M₂.cover.fibreReading M₂.system M₂.centre i q (u₂ q)) :
    ∃ b₁ b₂ η₁ η₂, Tendsto b₁ atTop (𝓝 0) ∧ Tendsto b₂ atTop (𝓝 0) ∧
      M₁.IsPartSections hA₁.curve δ₁ b₁ c₁
        (fun n => (M₁.data.upperPart (b₁ n) Pm₁ Pp₁ (5 / 4 * s n))ᶜ)
        (fun n => Iio (5 / 4 * s n)) wn ξ₁ η₁ ∧
      M₂.IsPartSections hA₂.curve δ₂ b₂ c₂
        (fun n => (M₂.data.lowerPart (b₂ n) Pm₂ Pp₂ (-(5 / 4 * s n)))ᶜ)
        (fun n => Ioi (-(5 / 4 * s n))) wn ξ₂ η₂ ∧
      ∀ q ∈ Pp₁, ∀ q' ∈ Pm₂, u₁ q = u₂ q' → ∀ i i', q ∈ M₁.cover.nbhd i →
        q' ∈ M₂.cover.nbhd i' → M₁.cover.readingChart i = M₂.cover.readingChart i' →
        ∀ᶠ n in atTop, ∀ a ∈ HeegaardFloer.strip, |a.2| < s n / 8 →
          CR.rep ((η₁ n).1 i) (GLUA.timeShift (s n) a) =
            CR.rep ((η₂ n).1 i') (GLUA.timeShift (-s n) a) := by
  have half : ∀ n, (c₂ n - c₁ n) / 2 = s n := fun n => by linarith [hc n]
  have hapart : Tendsto (fun n => c₂ n - c₁ n) atTop atTop := by
    simpa only [hc] using hs.const_mul_atTop two_pos
  obtain ⟨b₁, b₂, Φ₁, Φ₂, hb₁, hb₂, hsrc, hnear, hmatch⟩ :=
    exists_brokenSource hA₁ hA₂ hapart hgap hV hJ (fun _ => hJ) hχ hord₁ ht₁ hcentre₁ hsep₁ hEt₁
      hord₂ ht₂ hcentre₂ hsep₂ hEt₂
  have hv₁ := hA₁.curve.isStripMap
  have hv₂ := hA₂.curve.isStripMap
  have hEiff := eventually_mem_east_iff (Pmn := Pmn) (Ppn := Ppn) (En := En) (vn := vn) M₁.data
    M₂.data hv₁ hv₂ (hA₁.curve.punctures.1.subset subset_union_right)
    (hA₂.curve.punctures.1.subset subset_union_right) hA₁.curve.punctures.2.2.2
    hA₂.curve.punctures.2.2.2 hb₁ hb₂ hapart (Φ₁ := Φ₁) (Φ₂ := Φ₂)
    (hsrc.mono fun n ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ =>
      ⟨h1.2, h2.2, h3, h4, h5, h6, h7, fun r hr => (h8 r hr).2, fun r hr => (h9 r hr).2⟩)
  simp only [half] at hsrc hnear hEiff
  obtain ⟨η₁, hη₁, hval₁⟩ := M₁.exists_lowerSections (H := S.firstSequence hs) (J := J) (vn := vn)
    (wn := wn) (b := b₁) (Φ := Φ₁) (s := s) (c := c₁) hA₁.curve hV hJ hsep₁
    (fun q hq => (hEt₁ q hq).imp fun l hl => hl.symm) hA₁.curves hw hb₁ hs hδ₁ hδr₁ hη₀ hclose₁
    hp hp' ξ₁ hξ₁ (hs.eventually S.eventually_lower)
    (by
      filter_upwards [hsrc, hEiff] with n ⟨hc, _, _, _, hPm, _, _, hval, _, _⟩ hiff
      exact ⟨hc, hPm, fun r hr => ⟨hiff.1 r hr, (hval r hr).1⟩, fun r hr => (hval r hr).2⟩)
    fun W hW hd => (hnear W hW hd).mono fun n hn => hn.1
  obtain ⟨η₂, hη₂, hval₂⟩ := M₂.exists_upperSections (H := S.secondSequence hs) (J := J) (vn := vn)
    (wn := wn) (b := b₂) (Φ := Φ₂) (s := s) (c := c₂) hA₂.curve hV hJ hsep₂
    (fun q hq => (hEt₂ q hq).imp fun l hl => hl.symm) hA₂.curves hw hb₂ hs hδ₂ hδr₂ hη₀ hclose₂
    hp hp' ξ₂ hξ₂
    ((hs.eventually S.eventually_upper).mono fun n hn e he a =>
      (congrArg (S.gluedTwist (s n) · a) (by push_cast; ring)).trans (hn e he a))
    (by
      filter_upwards [hsrc, hEiff] with n ⟨_, hc, _, _, _, hPp, _, _, hval, _⟩ hiff
      exact ⟨hc, hPp, fun r hr => ⟨hiff.2 r hr, (hval r hr).1⟩, fun r hr => (hval r hr).2⟩)
    fun W hW hd => (hnear W hW hd).mono fun n hn => hn.2
  refine ⟨b₁, b₂, η₁, η₂, hb₁, hb₂, hη₁, hη₂, fun q hq q' hq' hu i i' hi hi' hchart => ?_⟩
  have h := Strips.CurveModel.rep_eq_of_matched M₁.toCurveModel M₂.toCurveModel hp hp' hv₁ hv₂ _ _
    hA₁.curve.punctures.2.2.2 hA₂.curve.punctures.2.2.2 hsys hapart
    (hη₁.small.mono fun n hn i q hq => (hn i q hq).2.2)
    (hη₂.small.mono fun n hn i q hq => (hn i q hq).2.2)
    (by simpa only [half] using hval₁) (by simpa only [half] using hval₂) hq hq' hu
    (hmatch q hq q' hq' hu) hi hi' hchart
  simpa only [half] using h

end BorderedFloer.Isotopy
