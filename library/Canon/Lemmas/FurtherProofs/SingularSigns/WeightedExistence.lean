/-
The weighted spaces of a cobordism of singular instanton homology exist over its orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsValues
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FormFamilies
import Canon.Lemmas.FurtherProofs.SingularSigns.ReadBorders
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedCobordism
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedLimits

/-!
# The weighted spaces of a cobordism over its orbifold

The weighted Sobolev spaces of a cobordism with data of singular instanton homology are defined in
the charts, by limits of smooth forms with compact support.  Multiplied with the weight they are
spaces of limits over the orbifold with its ends, inside of the forms of class `L²_1` and of the
square integrable right sides of the linearised equation.

## Main results

* `FarTopology.Excision.CobordismData.exists_formMap`: the space of one-forms.
* `FarTopology.Excision.CobordismData.exists_valueMap`: that of sections and two-forms.
* `FarTopology.Excision.CobordismData.exists_isWeighted`: **the spaces exist.**
-/

open scoped Manifold ContDiff
open Set Filter MeasureTheory InstantonWeb GaugeAnalysis
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPart)

noncomputable section

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} {c : MarkedConnection E.atlas univ w₄} {κ : Type}
  [Finite κ] {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {Φ : BifoldEnds E.metric c.bundle N ε ρ}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} [MeasurableSpace W] [BorelSpace W]
  [LindelofSpace W] {m : Φ.Model E.isOriented E.isConvex S δ}

omit [Finite κ] in
/-- Norms of lower order. -/
private theorem toReal_orderSize_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle m.frame V} {w : Bifold E.atlas → V} {k l : ℕ}
    (h : k ≤ l) (hw : eLpNorm (F.orderSize l w) 2 m.frame.volume ≠ ⊤) :
    (eLpNorm (F.orderSize k w) 2 m.frame.volume).toReal ≤
      (eLpNorm (F.orderSize l w) 2 m.frame.volume).toReal :=
  ENNReal.toReal_mono hw (eLpNorm_mono_enorm fun _ => MetricBundle.orderSize_le_orderSize h)

/-- **The weighted space of one-forms** over the orbifold.  Sequences of smooth one-forms which have
their limit there have it in the norm with the weight. -/
theorem exists_formMap (hΦ : AreEnds Φ) (hδ : 0 ≤ δ)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right)) {η : ℝ}
    {U : Submodule ℝ (FrameOneForm E.atlas)}
    (hU : (U : Set (FrameOneForm E.atlas)) = E.variations c η) :
    ∃ e : U →ₗ[ℝ] m.bundle.imaginaryForms.jets, Function.Injective e ∧
      (∀ u : U, m.bundle.imaginaryForms.jetValue (e u) =ᵐ[m.frame.volume] fun x =>
        Real.exp (η * time left right x) • imaginaryPart (m.read u x)) ∧
      e.range = limitSpace m.ends.formJet (m.ends.formSize 5) ∧
      ∀ (u : U) (v : ℕ → FrameOneForm E.atlas) (w : ℕ → m.ends.decayingForms),
        (∀ n, c.bundle.IsOneForm (v n)) →
        (∀ n x, (w n).1 x = Real.exp (η * time left right x) • m.read (v n) x) →
          TendsToBy m.ends.formJet (m.ends.formSize 5) w (e u) →
            TendsToIn E.leftEnd E.rightEnd η 5 v u := by
  have hw (t : ℝ) (i : E.atlas.Index) : ContDiffOn ℝ ∞
      (fun z => Real.exp (t * time left right (E.atlas.chart i z))) (E.atlas.domain i) :=
    (contDiffOn_const.mul (contDiffOn_comp_chart hτ i)).exp
  refine exists_weightedMap (Z₁ := oneForms c.bundle) (r := m.readMap) (d := LinearMap.id)
    (F := m.bundle.forms) (η := η) (k := 5) (T := imaginaryPart)
    (fun u hu i => ⟨contDiffOn_of_isOneForm hu i, hu.2.1 i⟩)
    (fun t u hu => ⟨_, isOneForm_smul (f := fun x => Real.exp (t * time left right x)) (hw t) hu,
      fun _ _ => rfl⟩) hΦ (m.isFamily_read hδ) hδ hτ (by norm_num) Function.bijective_id
    m.exists_read_eq_zero (fun u => Set.ext_iff.1 hU u)
    (fun w hw => ⟨fun h => m.exists_read_eq h.1, ?_⟩) (fun w =>
      (ENNReal.ofReal_toReal (eLpNorm_orderSize_ne_top m.ends 5 w.2.2)).symm)
    QuaternionBundle.Ends.eLpNorm_orderSize_zero_le ⟨2, fun w => ?_⟩
    (MetricBundle.injective_jetValue _) (fun w => (QuaternionBundle.Ends.isJet_formJet w).fst_ae_eq)
    fun w => ?_
  · rintro ⟨u, hu, rfl⟩
    have h1 := m.isConnection_read hu
    exact ⟨h1, exists_orderSize_le_exp_of_hasCompactSupport m.ends h1.1 hw⟩
  · exact (QuaternionBundle.Ends.norm_formJet_le w).trans (mul_le_mul_of_nonneg_left
      (toReal_orderSize_le (k := 1) (l := 5) (by norm_num)
        (eLpNorm_orderSize_ne_top m.ends 5 w.2.2)) zero_le_two)
  · obtain ⟨v, hv, -, h⟩ := QuaternionBundle.Ends.exists_tendsto_forms w
    exact ⟨v, hv, h 5⟩

/-- Pairs of a section and a two-form, by their components. -/
private def components (A : BifoldAtlas 4 (𝓡 4) W S₄) :
    FrameZeroForm A × FrameTwoForm A →ₗ[ℝ] A.Index → Coord 4 → End3 × (Fin 4 → Fin 4 → End3) where
  toFun := valueAt
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The weighted space of sections and self-dual two-forms. -/
private theorem exists_tgt (hΦ : AreEnds Φ) (hδ : 0 ≤ δ)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right)) {η : ℝ}
    {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
    (hV : (V : Set (FrameZeroForm E.atlas × FrameTwoForm E.atlas)) = E.values c η) :
    ∃ e : V →ₗ[ℝ] Lp (ImaginaryForm 4) 2 m.frame.volume, Function.Injective e ∧
      (∀ v : V, e v =ᵐ[m.frame.volume] fun x =>
        Real.exp (η * time left right x) • imaginaryPart (m.readValue v x)) ∧
      e.range = limitSpace m.ends.valueClass (m.ends.valueSize 4) ∧
      ∀ (f : V) (v : ℕ → FrameZeroForm E.atlas × FrameTwoForm E.atlas)
        (w : ℕ → m.ends.decayingValues), (∀ n, v n ∈ selfDualPairs E.metric c.bundle) →
        (∀ n x, (w n).1 x = Real.exp (η * time left right x) • m.readValue (v n) x) →
          TendsToBy m.ends.valueClass (m.ends.valueSize 4) w (e f) →
            TendsToIn E.leftEnd E.rightEnd η 4 (fun n => valueAt (v n)) (valueAt f) := by
  have hw (t : ℝ) (i : E.atlas.Index) : ContDiffOn ℝ ∞
      (fun z => Real.exp (t * time left right (E.atlas.chart i z))) (E.atlas.domain i) :=
    (contDiffOn_const.mul (contDiffOn_comp_chart hτ i)).exp
  refine exists_weightedMap (Z₁ := selfDualPairs E.metric c.bundle) (r := m.readValueMap)
    (d := components E.atlas) (F := m.bundle.values) (η := η) (k := 4) (T := imaginaryPart)
    (L := .id ℝ _) (fun v hv i => ⟨contDiffOn_valueAt hv.1 hv.2.1 i, fun z hz =>
      Prod.ext (hv.1.2.1 i z hz) (hv.2.1.2.1 i z hz)⟩) (fun t v hv => ⟨(_, _),
        ⟨isZeroForm_smul (f := fun x => Real.exp (t * time left right x)) (hw t) hv.1,
          isTwoForm_smul (f := fun x => Real.exp (t * time left right x)) (hw t) hv.2.1,
          fun i z hz μ ν => ?_⟩, fun i z => rfl⟩) hΦ (m.isFamily_readValue hδ) hδ hτ le_rfl
    ⟨fun v w h => ?_, fun f => ⟨(fun i z => (f i z).1, fun i z => (f i z).2), rfl⟩⟩ (fun x => ?_)
    (fun v => (Set.ext_iff.1 hV v).trans ?_) (fun w hw => ⟨fun h => ?_, ?_⟩)
    (fun w => ?_) (fun w => ?_) ⟨1, fun w => ?_⟩ Function.injective_id (fun w => ?_) fun w => ?_
  · exact (selfDual_smul _ rfl μ ν).trans (congrArg (_ • ·) (hv.2.2 i z hz μ ν))
  · have h1 (i z) := congrFun₂ h i z
    exact Prod.ext (funext₂ fun i z => congrArg Prod.fst (h1 i z))
      (funext₂ fun i z => congrArg Prod.snd (h1 i z))
  · obtain ⟨i, z, hx, h⟩ := m.exists_readValue_eq_zero x
    exact ⟨i, z, hx, fun v hv => h v (congrArg Prod.fst hv) (congrArg Prod.snd hv)⟩
  · exact exists_congr fun f => and_congr_left' <| forall_congr' fun n =>
      ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩⟩
  · obtain ⟨v, hv⟩ := m.exists_readValue_eq h.1 h.2.1
    exact ⟨v, v.2, hv⟩
  · rintro ⟨v, hv, rfl⟩
    have h1 := m.isSmooth_readValue ⟨v, hv⟩
    exact ⟨h1, m.re_readValue v, exists_orderSize_le_exp_of_hasCompactSupport m.ends h1 hw⟩
  · exact (ENNReal.ofReal_toReal (eLpNorm_orderSize_ne_top m.ends 4 w.2.2.2)).symm
  · refine (eLpNorm_mono_enorm_ae ?_).trans_eq (Lp.enorm_def _).symm
    filter_upwards [QuaternionBundle.Ends.toForm_valueClass w] with x hx
    rw [← FurtherProofs.InstantonKnot.toForm.enorm_map, hx]
    exact le_rfl
  · rw [one_mul]
    exact (QuaternionBundle.Ends.norm_valueClass_le w).trans
      (toReal_orderSize_le (k := 0) (l := 4) (by norm_num)
        (eLpNorm_orderSize_ne_top m.ends 4 w.2.2.2))
  · filter_upwards [QuaternionBundle.Ends.toForm_valueClass w] with x hx
    exact (FurtherProofs.InstantonKnot.imaginaryPart_toForm _).symm.trans (congrArg _ hx)
  · obtain ⟨v, hv, -, h⟩ := QuaternionBundle.Ends.exists_tendsto_values w
    exact ⟨v, hv, h 4⟩

set_option maxSynthPendingDepth 3 in
/-- Pairs with the opposite section and a multiple of the two-form. -/
private def turned (A : BifoldAtlas 4 (𝓡 4) W S₄) (t : ℝ) :
    FrameZeroForm A × FrameTwoForm A →ₗ[ℝ] FrameZeroForm A × FrameTwoForm A where
  toFun v := (-v.1, t • v.2)
  map_add' v w := by simp [add_comm]
  map_smul' r v := by simp [smul_comm t]

set_option maxSynthPendingDepth 3 in
omit [MeasurableSpace W] [BorelSpace W] [LindelofSpace W] in
/-- Limits of such pairs. -/
private theorem tendsToIn_turned (t : ℝ) {η : ℝ} {f : FrameZeroForm E.atlas × FrameTwoForm E.atlas}
    {v : ℕ → FrameZeroForm E.atlas × FrameTwoForm E.atlas}
    (hv : ∀ n i, ContDiffOn ℝ ∞ (valueAt (v n) i) (E.atlas.domain i))
    (h : TendsToIn E.leftEnd E.rightEnd η 4 (fun n => valueAt (v n)) (valueAt f)) :
    TendsToIn E.leftEnd E.rightEnd η 4 (fun n => valueAt (turned E.atlas t (v n)))
      (valueAt (turned E.atlas t f)) := by
  let L : End3 × (Fin 4 → Fin 4 → End3) →L[ℝ] End3 × (Fin 4 → Fin 4 → End3) :=
    (-ContinuousLinearMap.fst ℝ _ _).prod (t • ContinuousLinearMap.snd ℝ _ _)
  have hL (C : Set (Coord 4)) (j : ℕ) : ∃ r : ℝ, ∀ z ∈ C,
      ‖iteratedFDeriv ℝ j (fun _ : Coord 4 => L) z‖ ≤ r := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨_, fun z _ => (norm_iteratedFDeriv_zero ..).le⟩
    · exact ⟨0, fun z _ => by simp [iteratedFDeriv_const_of_ne hj.ne']⟩
  exact h.apply hv (a := fun _ _ => L) (fun _ => contDiffOn_const) (fun _ _ _ _ _ _ => hL _ _)
    fun _ _ _ _ _ _ => hL _ _

omit [MeasurableSpace W] [BorelSpace W] [LindelofSpace W] in
private theorem turned_mem (t : ℝ) {v : FrameZeroForm E.atlas × FrameTwoForm E.atlas}
    (hv : v ∈ selfDualPairs E.metric c.bundle) :
    turned E.atlas t v ∈ selfDualPairs E.metric c.bundle :=
  ⟨isZeroForm_neg hv.1, isTwoForm_smul (f := fun _ => t) (fun _ => contDiffOn_const) hv.2.1,
    fun i z hz μ ν => (selfDual_smul t rfl μ ν).trans (congrArg (t • ·) (hv.2.2 i z hz μ ν))⟩

set_option maxSynthPendingDepth 3 in
omit [MeasurableSpace W] [BorelSpace W] [LindelofSpace W] in
private theorem turned_mem_values (t : ℝ) {η : ℝ}
    {v : FrameZeroForm E.atlas × FrameTwoForm E.atlas} (hv : v ∈ E.values c η) :
    turned E.atlas t v ∈ E.values c η := by
  obtain ⟨f, hf, h⟩ := hv
  have h1 (n : ℕ) := turned_mem t (show f n ∈ selfDualPairs E.metric c.bundle from
    ⟨(hf n).1, (hf n).2.1, (hf n).2.2.1⟩)
  refine ⟨fun n => turned E.atlas t (f n), fun n => ⟨(h1 n).1, (h1 n).2.1, (h1 n).2.2,
    (hf n).2.2.2.mono fun i z _ hz => ?_⟩,
      tendsToIn_turned t (fun n i => contDiffOn_valueAt (hf n).1 (hf n).2.1 i) h⟩
  have h2 : (f n).1 i z = 0 ∧ (f n).2 i z = 0 := Prod.mk_eq_zero.1 hz
  exact Prod.ext (neg_eq_zero.2 h2.1) ((congrArg (t • ·) h2.2).trans (smul_zero t))

/-- **The weighted space of sections and self-dual two-forms** over the orbifold, where these are
read with the opposite section and half of the two-form.  Sequences of smooth ones which have their
limit there have it in the norm with the weight. -/
theorem exists_valueMap (hΦ : AreEnds Φ) (hδ : 0 ≤ δ)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right)) {η : ℝ}
    {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
    (hV : (V : Set (FrameZeroForm E.atlas × FrameTwoForm E.atlas)) = E.values c η) :
    ∃ e : V →ₗ[ℝ] Lp (ImaginaryForm 4) 2 m.frame.volume, Function.Injective e ∧
      (∀ v : V, e v =ᵐ[m.frame.volume] fun x => Real.exp (η * time left right x) •
        imaginaryPart (m.readValue (-v.1.1, (2 : ℝ)⁻¹ • v.1.2) x)) ∧
      e.range = limitSpace m.ends.valueClass (m.ends.valueSize 4) ∧
      ∀ (f : V) (v : ℕ → FrameZeroForm E.atlas × FrameTwoForm E.atlas)
        (w : ℕ → m.ends.decayingValues), (∀ n, v n ∈ selfDualPairs E.metric c.bundle) →
        (∀ n x, (w n).1 x = Real.exp (η * time left right x) •
          m.readValue (-(v n).1, (2 : ℝ)⁻¹ • (v n).2) x) →
          TendsToBy m.ends.valueClass (m.ends.valueSize 4) w (e f) →
            TendsToIn E.leftEnd E.rightEnd η 4 (fun n => valueAt (v n)) (valueAt f) := by
  obtain ⟨e, he, hev, her, h⟩ := exists_tgt (m := m) hΦ hδ hτ hV
  have hVm {v : FrameZeroForm E.atlas × FrameTwoForm E.atlas} : v ∈ V ↔ v ∈ E.values c η :=
    Set.ext_iff.1 hV v
  let σ (t : ℝ) : V →ₗ[ℝ] V := (turned E.atlas t).restrict fun v hv =>
    hVm.2 (turned_mem_values t (hVm.1 hv))
  have h1 {t t' : ℝ} (h : t * t' = 1) (v : FrameZeroForm E.atlas × FrameTwoForm E.atlas) :
      turned E.atlas t (turned E.atlas t' v) = v :=
    Prod.ext (neg_neg _) ((smul_smul t t' v.2).trans (by rw [h, one_smul]))
  have h2 {t t' : ℝ} (h : t * t' = 1) : Function.LeftInverse (σ t) (σ t') :=
    fun v => Subtype.ext (h1 h v)
  refine ⟨e ∘ₗ σ 2⁻¹, he.comp (h2 (t := 2) (by norm_num)).injective, fun v => hev _, ?_,
    fun f v w hv hw hf => ?_⟩
  · exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2
      (h2 (t' := 2) (by norm_num)).surjective)).trans her
  · have h3 := h (σ 2⁻¹ f) (fun n => turned E.atlas 2⁻¹ (v n)) w (fun n => turned_mem _ (hv n)) hw
      hf
    have h4 := tendsToIn_turned 2 (fun n i => contDiffOn_valueAt (turned_mem _ (hv n)).1
      (turned_mem _ (hv n)).2.1 i) h3
    have h5 := h1 (t := 2) (t' := 2⁻¹) (by norm_num)
    simpa only [h5, show turned E.atlas 2 (σ 2⁻¹ f) = f from h5 f] using h4

/-- **The weighted spaces of a cobordism over its orbifold.** -/
theorem exists_isWeighted (hΦ : AreEnds Φ) (hδ : 0 ≤ δ)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right)) (η : ℝ) :
    ∃ (U : Submodule ℝ (FrameOneForm E.atlas))
      (V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas))
      (Q : Set (FrameOneForm E.atlas → ℝ)) (R : Realisation U V Q m.bundle.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 m.frame.volume)), IsWeighted m η R := by
  obtain ⟨U, hU⟩ := exists_submodule_weightedForms E.leftEnd E.rightEnd η c.bundle
  obtain ⟨V, hV⟩ := exists_submodule_weightedValues E.leftEnd E.rightEnd η c.bundle
  obtain ⟨e, he, heu, her, -⟩ := exists_formMap (m := m) hΦ hδ hτ hU
  obtain ⟨f, hf, hfv, hfr, -⟩ := exists_valueMap (m := m) hΦ hδ hτ hV
  refine ⟨U, V, Realisation.boundedForms e, {
    emb := e
    tgt := f
    emb_injective := he
    tgt_injective := hf
    denseRange_tgt := QuaternionBundle.Ends.denseRange_valueClass.mono <| by
      rintro _ ⟨v, rfl⟩
      exact hfr.ge ⟨fun _ => v, tendsto_const_nhds, by simp⟩
    exists_form := fun _ hq => hq
    forms_separate := fun _ hu => Realisation.eq_zero_of_boundedForms he hu },
    hΦ, hU, hV, heu, hfv, her, hfr⟩

end FarTopology.Excision.CobordismData
