/-
Signs over four-orbifolds when the metric is changed and the two-form keeps its components.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Count.MetricFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.FrameSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FrameSystems
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OneFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OtherCoordinates
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StretchedForms

/-!
# Signs when the two-form keeps its components

Signs of the operators over a four-orbifold with ends belong to a self-dual two-form of length one.
The components of the two-form are those of another two-form, which is self-dual for another metric,
in the frames of this metric.  The signs belong to this two-form, too: the complex structures for a
path of metrics are continuous.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsCoherent.isOrientedBy_inFrames`: **coherent
  orientations** in the frames of the other metric belong to the two-form with the same components.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.isOrientedBy_stretch`: so do the signs
  of a system.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.IsInFrames.belongsTo`: so do the signs
  of all families in the frames of this metric.
-/

open scoped Manifold ContDiff Matrix NNReal Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot
  (BorderFunction ImaginaryForm IsMultiple IsThin Orientation carried changeForm changeForm_mul
  changeForm_one complexSigns corner corner_carried formMap_apply hull isInvertible_carried
  isMultiple_complexSigns toForm toForm_changeForm)
open OrbifoldSpace
open PropertyP (IsAlmostComplex approximable comp_mem_approximable mem_approximable_comp)

/-- Operators which correspond are complex linear together, up to limits of operators of finite
rank. -/
private theorem isAlmostComplex_of_equiv {E F E' F' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] (e : E ≃L[ℝ] E') (f : F ≃L[ℝ] F')
    {J' : F →L[ℝ] F} {K : E' →L[ℝ] E'} {K' : F' →L[ℝ] F'} (hf : ∀ y, f (J' y) = K' (f y))
    {L : E →L[ℝ] F}
    (h : IsAlmostComplex K K' (f.toContinuousLinearMap ∘L L ∘L e.symm.toContinuousLinearMap)) :
    IsAlmostComplex (e.symm.toContinuousLinearMap ∘L K ∘L e.toContinuousLinearMap) J' L := by
  refine (congrArg (· ∈ approximable E F) ?_).mpr (comp_mem_approximable
    f.symm.toContinuousLinearMap (mem_approximable_comp h e.toContinuousLinearMap))
  ext x
  refine f.injective ?_
  simp [hf]

/-- Operators which correspond. -/
private theorem comp_eq_comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : E ≃L[ℝ] G) {K : G →L[ℝ] G} {A B J : E →L[ℝ] E}
    (h : ∀ x, K (e x) = e (B (J (A x)))) :
    e.symm.toContinuousLinearMap ∘L K ∘L e.toContinuousLinearMap = B ∘L J ∘L A := by
  ext x
  simp [h]

/-- Complex structures which correspond. -/
private theorem conj_comp_self {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : E ≃L[ℝ] G) {K : G →L[ℝ] G}
    (h : K ∘L K = -.id ℝ G) :
    (e.symm.toContinuousLinearMap ∘L K ∘L e.toContinuousLinearMap) ∘L
      (e.symm.toContinuousLinearMap ∘L K ∘L e.toContinuousLinearMap) = -.id ℝ E := by
  ext x
  have h1 : K (K (e x)) = -e x := DFunLike.congr_fun h (e x)
  simp [h1]

/-- The signs of complex structures which correspond. -/
private theorem isMultiple_complexSigns_conj {E F G H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {J' : F →L[ℝ] F} {K : G →L[ℝ] G} {K' : H →L[ℝ] H} {𝒟 : Set (E →L[ℝ] F)} (a : E ≃L[ℝ] G)
    (b : F ≃L[ℝ] H) (hK : K ∘L K = -.id ℝ G) (hJ' : J' ∘L J' = -.id ℝ F)
    (hb : ∀ v, b (J' v) = K' (b v)) (h : ∀ T ∈ 𝒟, IsAlmostComplex
      (a.symm.toContinuousLinearMap ∘L K ∘L a.toContinuousLinearMap) J' T) :
    IsMultiple 1 𝒟 (complexSigns (a.symm.toContinuousLinearMap ∘L K ∘L a.toContinuousLinearMap) J')
      ((complexSigns K K').carried a.symm b.symm) :=
  isMultiple_complexSigns (conj_comp_self a hK) hJ' (fun _ => a.apply_symm_apply _) hb h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {G : T.Stretch}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

section Frames

variable (P : Family F Λ) {C : Set M} (hC : IsCompact C) (hG : ∀ x ∉ C, G.toFun x = 1)

omit [T2Space M] in
/-- Almost all points are regular. -/
private theorem ae_mem_regular (T : MetricFrame I M 4) :
    ∀ᵐ x ∂T.volume, lift (I := I) x ∈ regular := by
  refine T.ae_volume_iff.2 ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular] with y hy
  exact lift_mem_regular_iff.2 (not_not.1 hy)

/-- The components of one-forms in the frames of the metric `G`. -/
private theorem Family.jetValue_frameJets (L : F.imaginaryForms.jets) :
    (F.stretch G).imaginaryForms.jetValue (P.frameJets hC hG L) =ᵐ[(T.stretch G).volume]
      fun x => changeForm (G.toFun x) (F.imaginaryForms.jetValue L x) := by
  have h := F.isEquivalence_stretch hC hG
  filter_upwards [(P.isImage_stretch hC hG).jetValue_jets P.continuous_metric
    (P.stretch hC hG).continuous_metric L, ae_mem_regular (T.stretch G)] with x h1 h2
  refine h1.trans (toForm.injective ?_)
  have h3 : h.matrix x = G.toFun x := by
    have h4 := h.turn_mul ((P.stretch hC hG).metric 0) (P.metric 0) x
    rw [P.turn_stretch hC hG 0 h2] at h4
    have h5 : (P.metric 0).toFun x * ((G.toFun x)⁻¹ * h.matrix x) = (P.metric 0).toFun x * 1 := by
      rw [← Matrix.mul_assoc]
      exact h4.symm.trans ((one_mul _).trans (mul_one _).symm)
    have h6 := ((Matrix.isUnit_iff_isUnit_det _).2
      ((P.metric 0).det_pos x).ne'.isUnit).mul_left_cancel h5
    rw [← one_mul (h.matrix x), ← Matrix.mul_nonsing_inv _ (G.det_pos x).ne'.isUnit,
      Matrix.mul_assoc, h6, mul_one]
  refine (h.toForm_variation x _).trans (PiLp.ext fun i => ?_)
  rw [h3, formMap_apply, toForm_changeForm]
  rfl

variable {w : F.TwoForm} {w' : (F.stretch G).TwoForm} (hw : w'.toFun = w.toFun)

include hw in
/-- The complex structures of the values are the same. -/
private theorem frameValues_lpStructure (f : Lp (ImaginaryForm 4) 2 T.volume) :
    P.frameValues hC hG (w.lpStructure f) = w'.lpStructure (P.frameValues hC hG f) := by
  have h {p : M → Prop} (hp : ∀ᵐ x ∂T.volume, p x) : ∀ᵐ x ∂(T.stretch G).volume, p x :=
    ((F.isEquivalence_stretch hC hG).ae_iff p).2 hp
  refine Lp.ext ?_
  filter_upwards [h (P.coeFn_frameValues hC hG (w.lpStructure f)),
    h (P.coeFn_frameValues hC hG f), h (w.coeFn_lpStructure f),
    w'.coeFn_lpStructure (P.frameValues hC hG f)] with x h1 h2 h3 h4
  rw [h1, h3, h4, h2, hw]

include hw in
/-- The complex structure of a one-form in the frames of the metric `G`. -/
private theorem jetStructure_frameJets {A B : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets}
    (hA : ∀ L, F.imaginaryForms.jetValue (A L) =ᵐ[T.volume]
      fun x => changeForm (G.toFun x) (F.imaginaryForms.jetValue L x))
    (hB : ∀ L, F.imaginaryForms.jetValue (B L) =ᵐ[T.volume]
      fun x => changeForm (G.toFun x)⁻¹ (F.imaginaryForms.jetValue L x))
    (L : F.imaginaryForms.jets) :
    w'.jetStructure (P.frameJets hC hG L) = P.frameJets hC hG (B (w.jetStructure (A L))) := by
  have h {p : M → Prop} (hp : ∀ᵐ x ∂T.volume, p x) : ∀ᵐ x ∂(T.stretch G).volume, p x :=
    ((F.isEquivalence_stretch hC hG).ae_iff p).2 hp
  refine (F.stretch G).imaginaryForms.injective_jetValue ?_
  rw [w'.jetValue_jetStructure]
  refine Lp.ext ?_
  filter_upwards [P.jetValue_frameJets hC hG L, P.jetValue_frameJets hC hG
      (B (w.jetStructure (A L))), h (hB (w.jetStructure (A L))), h (hA L),
    h (w.coeFn_lpStructure (F.imaginaryForms.jetValue (A L))),
    w'.coeFn_lpStructure ((F.stretch G).imaginaryForms.jetValue (P.frameJets hC hG L))]
    with x h1 h2 h3 h4 h5 h6
  rw [h2, h3, ← changeForm_mul, Matrix.mul_nonsing_inv _ (G.det_pos x).ne'.isUnit, changeForm_one,
    w.jetValue_jetStructure, h5, h4, h6, h1, hw]
  rfl

include hw in
/-- The complex structure of the one-forms in the frames of the metric `G`. -/
private theorem frameJets_jetStructure {A B : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets}
    (hA : ∀ L, F.imaginaryForms.jetValue (A L) =ᵐ[T.volume]
      fun x => changeForm (G.toFun x) (F.imaginaryForms.jetValue L x))
    (hB : ∀ L, F.imaginaryForms.jetValue (B L) =ᵐ[T.volume]
      fun x => changeForm (G.toFun x)⁻¹ (F.imaginaryForms.jetValue L x)) :
    (P.frameJets hC hG).symm ∘L w'.jetStructure ∘L P.frameJets hC hG =
      B ∘L w.jetStructure ∘L A :=
  comp_eq_comp _ (jetStructure_frameJets P hC hG hw hA hB)

end Frames

variable (F) in
/-- **Smooth families of matrices** which are one off a compact set act on the one-forms. -/
private theorem exists_maps {Z : ℝ → T.Stretch} (hZ : MetricFrame.IsSmoothFamily Z) {K : Set M}
    (hK : IsCompact K) (h : ∀ s, ∀ x ∉ K, (Z s).toFun x = 1) (h0 : ∀ x, (Z 0).toFun x = 1) :
    ∃ A : ℝ → F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets, Continuous A ∧
      (∀ L, A 0 L = L) ∧ ∀ s L, F.imaginaryForms.jetValue (A s L) =ᵐ[T.volume]
        fun x => changeForm ((Z s).toFun x) (F.imaginaryForms.jetValue L x) := by
  have h1 := F.isFieldFamily_changeForm_sub hZ hK 0 fun s x hx => (h s x hx).trans (h0 x).symm
  set A : ℝ → F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets :=
    fun s => .id ℝ _ + h1.jetMap s with hA
  have h2 (s : ℝ) (L : F.imaginaryForms.jets) : F.imaginaryForms.jetValue (A s L) =ᵐ[T.volume]
      fun x => changeForm ((Z s).toFun x) (F.imaginaryForms.jetValue L x) := by
    have h3 : F.imaginaryForms.jetValue (A s L) =
        F.imaginaryForms.jetValue L + h1.lpMap s (F.imaginaryForms.jetValue L) :=
      (map_add F.imaginaryForms.jetValue _ _).trans (congrArg (_ + ·) (h1.jetValue_jetMap s L))
    rw [h3]
    filter_upwards [h1.coeFn_lpMap s (F.imaginaryForms.jetValue L),
      Lp.coeFn_add (F.imaginaryForms.jetValue L) (h1.lpMap s (F.imaginaryForms.jetValue L))]
      with x h4 h5
    rw [h5, Pi.add_apply, h4, h0, changeForm_one]
    exact add_sub_cancel _ _
  refine ⟨A, continuous_const.add h1.contDiff_jetMap.continuous, fun L =>
    F.imaginaryForms.injective_jetValue (Lp.ext ((h2 0 L).trans (.of_forall fun x => ?_))), h2⟩
  show changeForm ((Z 0).toFun x) _ = _
  rw [h0, changeForm_one]
  rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε}

omit [J.Boundaryless] in
/-- Families with the metric `G` are cylindrical in the frames of this metric. -/
private theorem isCylindrical_inFrames {P : Family F Λ} (hP : P.IsCylindrical W)
    (hG : ∀ x, 0 < W.time x → G.toFun x = 1) (hPG : ∀ l, P.metric l = G) :
    (P.inFrames W hG).IsCylindrical (W.inFrames hG) := by
  have ht : (W.inFrames hG).time = W.time := funext fun x => sub_zero _
  obtain ⟨R, hR⟩ := hP.isAdapted
  obtain ⟨R', h1, h2⟩ := hP.exists_isLocalOver
  have hK := W.isEndSystem.isCompact_le 0
  have hG' (x) (hx : x ∉ {x | W.time x ≤ 0}) := hG x (not_le.1 hx)
  refine ⟨fun l x => ?_, ⟨_, fun k => W.isSliceTermAfter_stretch le_rfl hG (hR k)⟩, R',
    ht ▸ h1.stretch hK hG', fun m => ht ▸ (h2 m).stretch hK hG'⟩
  have h3 : ((P.inFrames W hG).metric l).toFun x = 1 :=
    G.relative_toFun_eq_one _ (congrArg (fun G => G.toFun x) (hPG l))
  exact h3 ▸ .one

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [J.Boundaryless] in
/-- The ends in the frames of the metric `G`. -/
private theorem inFrames_map (hG : ∀ x, 0 < W.time x → G.toFun x = 1) (k : κ)
    (p : ℝ × (N k).Slice) : ((W.inFrames hG).endAt k).map p = (W.endAt k).map p := by
  refine (W.stretch_map le_rfl hG k p).trans ?_
  rw [mul_zero, add_zero]

omit [I.Boundaryless] [T2Space M] [J.Boundaryless] in
/-- The given term with other metrics. -/
private theorem exists_family {P : Family F Λ} (hP : P.IsCylindrical W) (G : T.Metric)
    (hG : ∀ x, 0 < W.time x → G.toFun x = 1) :
    ∃ P' : Family F Unit, P'.IsCylindrical W ∧ P'.metric () = G.toStretch := by
  obtain ⟨P', h1, -, h2, h3⟩ := Family.exists_of_metrics P.fixedTerm
    (MetricFrame.isSmoothFamily_const (P := Unit) G.toStretch) (W.isEndSystem.isCompact_le 0)
    fun _ x hx => hG x (not_le.1 hx)
  obtain ⟨R, h4, -⟩ := hP.exists_isLocalOver
  refine ⟨P', ⟨fun l x => (h3 l).1 ▸ G.isStraight x, ?_, R, h1 ▸ h4, fun m => h2.elim m⟩,
    (h3 ()).1⟩
  have h5 := hP.isAdapted
  rwa [Family.IsAdapted, ← h1] at h5

omit [J.Boundaryless] in
/-- The values correspond in the same way for all parameters. -/
private theorem turn_eq (hG : ∀ x, 0 < W.time x → G.toFun x = 1) (P : Family F Λ) (l l' : Λ) (x : M)
    (hx : lift (I := I) x ∈ regular) :
    (F.isEquivalence_stretch (W.isEndSystem.isCompact_le 0) fun x hx => hG x (not_le.1 hx)).turn
      ((P.inFrames W hG).metric l) (P.metric l) x =
    (F.isEquivalence_stretch (W.isEndSystem.isCompact_le 0) fun x hx => hG x (not_le.1 hx)).turn
      ((P.inFrames W hG).metric l') (P.metric l') x :=
  (P.turn_stretch _ _ l hx).trans (P.turn_stretch _ _ l' hx).symm

section Structure

variable {w : F.TwoForm} {w' : (F.stretch G).TwoForm} (hw : w'.toFun = w.toFun)
  (hG : ∀ x, 0 < W.time x → G.toFun x = 1) {v : ∀ k, (N k).UnitForm}
include hw

omit [T2Space M] in
/-- Two-forms with the same components are the same at the ends. -/
theorem QuaternionBundle.Ends.IsAtEnds.inFrames (h : W.IsAtEnds v w) :
    (W.inFrames hG).IsAtEnds v w' := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R, fun k p hp => (congrArg w'.toFun (inFrames_map hG k p)).trans
    ((congrFun hw _).trans (hR k p hp))⟩

variable [Fintype κ] [FiniteDimensional ℝ Λ]

/-- Operators with complex linear limits for the metric `G` are complex linear in its frames. -/
private theorem isAlmostComplex_frameJets {P : Family F Λ} (hP : P.IsCylindrical W)
    (hPG : ∀ l, P.metric l = G) (h : W.IsAtEnds v w) (C : ∀ k, SliceDatum.ComplexTerm (v k))
    {l : Λ} {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hL : L ∈ W.labelClass (fun k => .inr (C k)) (hP.metricAt l)) :
    IsAlmostComplex ((P.frameJets (W.isEndSystem.isCompact_le 0)
        fun x hx => hG x (not_le.1 hx)).symm ∘L w'.jetStructure ∘L
      P.frameJets (W.isEndSystem.isCompact_le 0) fun x hx => hG x (not_le.1 hx))
      w.lpStructure L := by
  have hC := W.isEndSystem.isCompact_le 0
  have hG' (x) (hx : x ∉ {x | W.time x ≤ 0}) := hG x (not_le.1 hx)
  have hP' := isCylindrical_inFrames hP hG hPG
  have h1 := (P.isImage_stretch hC hG').comp_comp_mem_labelClass hP hP' (R := 0) (turn_eq hG P)
    (fun k t y _ => inFrames_map hG k (t, y)) (l₀ := 0) hL
  have h2 : hP'.metricAt l = 1 := (MetricFrame.Metric.mk.injEq ..).mpr <|
    MetricFrame.Stretch.ext <| funext fun x =>
      G.relative_toFun_eq_one _ (congrArg (fun G => G.toFun x) (hPG l))
  rw [h2, QuaternionBundle.Ends.labelClass_one] at h1
  exact isAlmostComplex_of_equiv _ (P.frameValues hC hG') (frameValues_lpStructure P hC hG' hw)
    ((h.inFrames hw hG).isAlmostComplex h1 fun k => (C k).2.2)

variable [DecidableEq κ] {D : ∀ k, (N k).NormalSigns} {r : κ → ℕ}
  {σ : (∀ k, SliceDatum.Label (D k).unitForm) → T.Metric →
    BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}

omit [FiniteDimensional ℝ Λ] in
/-- **Signs for complex linear limits** are those of the complex structure in other frames. -/
private theorem isMultiple_complexSigns_frameJets (hσ : W.AreFormSigns D r w σ)
    (hwW : W.IsAtEnds (fun k => (D k).unitForm) w) {S : Set M} {c : ℝ≥0}
    (hwS : T.IsRoughTwoForm S c w.toFun)
    (hS : ∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ S))) {P : Family F Λ}
    (hP : P.IsCylindrical W) (hPG : ∀ l, P.metric l = G)
    (C : ∀ k, SliceDatum.ComplexTerm (D k).unitForm) (l : Λ) :
    IsMultiple 1 (W.labelClass (fun k => .inr (C k)) (hP.metricAt l))
      (σ (fun k => .inr (C k)) (hP.metricAt l))
      (complexSigns ((P.frameJets (W.isEndSystem.isCompact_le 0)
          fun x hx => hG x (not_le.1 hx)).symm ∘L w'.jetStructure ∘L
        P.frameJets (W.isEndSystem.isCompact_le 0) fun x hx => hG x (not_le.1 hx))
        w.lpStructure) := by
  have hK := W.isEndSystem.isCompact_le 0
  obtain ⟨γ, hγ, hγG, hγ0, hγ1⟩ := (hP.metricAt l).exists_path
  have hγK (s) (x) (hx : 0 < W.time x) : (γ s).toFun x = 1 :=
    hγG s x ((congrArg (fun G => G.toFun x) (hPG l)).trans (hG x hx))
  have hγK' (s x) (hx : x ∉ {x | W.time x ≤ 0}) := hγK s x (not_le.1 hx)
  have h0 (x) : (γ 0).toFun x = 1 := by
    rw [hγ0]
    rfl
  obtain ⟨γ', hγ', h1⟩ := hγ.exists_inv
  obtain ⟨A, hA, hA0, hA'⟩ := exists_maps F hγ hK hγK' h0
  obtain ⟨B, hB, hB0, hB'⟩ := exists_maps F hγ' hK
    (fun s x hx => by rw [h1, hγK' s x hx, inv_one]) fun x => by rw [h1, h0, inv_one]
  simp only [h1] at hB'
  have h2 (s : ℝ) : (B s ∘L w.jetStructure ∘L A s) ∘L (B s ∘L w.jetStructure ∘L A s) = -.id ℝ _ ∧
      ∀ L ∈ W.labelClass (fun k => .inr (C k)) (γ s),
        IsAlmostComplex (B s ∘L w.jetStructure ∘L A s) w.lpStructure L := by
    obtain ⟨P', hP', hPs⟩ := exists_family hP (γ s) (hγK s)
    obtain ⟨w'', hw''⟩ := QuaternionBundle.TwoForm.exists_stretch hwS hS hK (hγK' s)
    rw [← frameJets_jetStructure P' hK (hγK' s) hw'' (hA' s) (hB' s)]
    refine ⟨conj_comp_self _ w''.jetStructure_comp_self, fun L hL =>
      isAlmostComplex_frameJets hw'' (hγK s) hP' (fun _ => hPs) hwW C (l := ()) ?_⟩
    have h2 : hP'.metricAt () = γ s := (MetricFrame.Metric.mk.injEq ..).mpr hPs
    exact h2 ▸ hL
  have h3 := (hσ.areLabelSigns.orientsMoving fun k => .inr (C k)).comap
    (hγ.continuous_metric hK hγK')
  have h4 := h3.toIsMoving.orientsMoving_complexSigns_of_continuous (fun s => (h2 s).1)
    (fun s => w.lpStructure_comp_self) (hB.clm_comp (continuous_const.clm_comp hA))
    continuous_const fun s => (h2 s).2
  have h5 : B 0 ∘L w.jetStructure ∘L A 0 = w.jetStructure :=
    ContinuousLinearMap.ext fun L => (hB0 _).trans (congrArg w.jetStructure (hA0 L))
  have h6 := h3.isMultiple h4 (z₀ := 0) (by
    rw [h5, hγ0]
    exact hσ.isMultiple_complexSigns C) 1
  have h7 (x) : (γ 1).toFun x = G.toFun x := by
    rw [hγ1]
    exact congrArg (fun G => G.toFun x) (hPG l)
  have h8 := frameJets_jetStructure P hK (fun x hx => hG x (not_le.1 hx)) hw (A := A 1) (B := B 1)
    (by simpa only [h7] using hA' 1) (by simpa only [h7] using hB' 1)
  rw [← h8, hγ1] at h6
  exact h6

/-- **Signs which belong to two-forms** with the same components correspond for all limits. -/
private theorem isMultiple_carried_inFrames (hN : ∀ k, (N k).term.IsRegular)
    (hσ : W.AreFormSigns D r w σ) (hwW : W.IsAtEnds (fun k => (D k).unitForm) w) {S : Set M}
    {c : ℝ≥0} (hwS : T.IsRoughTwoForm S c w.toFun)
    (hS : ∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ S)))
    {σ' : (∀ k, SliceDatum.Label (D k).unitForm) → (T.stretch G).Metric → BorderFunction
      (F.stretch G).imaginaryForms.jets (Lp (ImaginaryForm 4) 2 (T.stretch G).volume)}
    (hσ' : (W.inFrames hG).AreFormSigns D r w' σ') {P : Family F Λ} (hP : P.IsCylindrical W)
    (hPG : ∀ l, P.metric l = G) (l : Λ) (x : ∀ k, SliceDatum.Label (D k).unitForm) :
    IsMultiple 1 (W.labelClass x (hP.metricAt l)) (σ x (hP.metricAt l))
      ((σ' x 1).carried (P.isImage_stretch (W.isEndSystem.isCompact_le 0)
        fun x hx => hG x (not_le.1 hx)).ofFamilies.jets.symm
        ((P.isImage_stretch (W.isEndSystem.isCompact_le 0)
          fun x hx => hG x (not_le.1 hx)).ofFamilies.values 0).symm) := by
  have hC := W.isEndSystem.isCompact_le 0
  have hG' (x) (hx : x ∉ {x | W.time x ≤ 0}) := hG x (not_le.1 hx)
  have hP' := isCylindrical_inFrames hP hG hPG
  have h2 : hP'.metricAt l = 1 := (MetricFrame.Metric.mk.injEq ..).mpr <|
    MetricFrame.Stretch.ext <| funext fun x =>
      G.relative_toFun_eq_one _ (congrArg (fun G => G.toFun x) (hPG l))
  have h3 := (P.isImage_stretch hC hG').isMultiple_carried_of_inr hP hP' (turn_eq hG P)
    (R := 0) (fun k t y _ => inFrames_map hG k (t, y)) hN hσ hσ' (l := l) (l₀ := 0)
    (C := fun _ => Classical.arbitrary _) ?_ x
  · rw [h2] at h3
    exact h3
  · rw [h2]
    intro p q L hL i
    set C : ∀ k, SliceDatum.ComplexTerm (D k).unitForm := fun _ => Classical.arbitrary _
    have h4 := isMultiple_complexSigns_conj (P.frameJets hC hG') (P.frameValues hC hG')
      w'.jetStructure_comp_self w.lpStructure_comp_self (frameValues_lpStructure P hC hG' hw)
      (fun L hL => isAlmostComplex_frameJets hw hG hP hPG hwW C hL) L hL i
    have h5 := isMultiple_complexSigns_frameJets hw hG hσ hwW hwS hS hP hPG C l L hL i
    have h6 := (P.isImage_stretch hC hG').comp_comp_mem_labelClass hP hP' (turn_eq hG P)
      (R := 0) (fun k t y _ => inFrames_map hG k (t, y)) (l₀ := 0) hL
    rw [h2] at h6
    have h7 := hσ'.isMultiple_complexSigns C
      (carried (P.frameJets hC hG') (P.frameValues hC hG') L)
      (corner_carried (a := P.frameJets hC hG') (b := P.frameValues hC hG') L ▸ h6)
      (isInvertible_carried i)
    exact (h7.trans (one_mul _)).symm.trans (h4.trans (congrArg _ (h5.trans (one_mul _))))

/-- The signs at a parameter with the metric `G`, in the frames of this metric. -/
private theorem areSigns_inFrames (hN : ∀ k, (N k).term.IsRegular) (hσ : W.AreFormSigns D r w σ)
    (hwW : W.IsAtEnds (fun k => (D k).unitForm) w) {S : Set M} {c : ℝ≥0}
    (hwS : T.IsRoughTwoForm S c w.toFun)
    (hS : ∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ S)))
    {σ' : (∀ k, SliceDatum.Label (D k).unitForm) → (T.stretch G).Metric → BorderFunction
      (F.stretch G).imaginaryForms.jets (Lp (ImaginaryForm 4) 2 (T.stretch G).volume)}
    (hσ' : (W.inFrames hG).AreFormSigns D r w' σ') {P : Family F Λ} (hP : P.IsCylindrical W) {l : Λ}
    (hPG : P.metric l = G) {o : ∀ x, P.Signs (W.withLimits x)}
    {B : ∀ k, {B // (N k).term.IsCritical B}}
    (ho : W.AreSigns o l B (σ (fun k => .inl (B k)) (hP.metricAt l))) {R : ℝ}
    (hj : ∀ k t y, R < ε k * t → OpenPartialHomeomorph.refl M
      (((W.inFrames hG).endAt k).map (t, y)) = (W.endAt k).map (t, y)) :
    (W.inFrames hG).AreSigns (((P.isImage_stretch (W.isEndSystem.isCompact_le 0)
      fun x hx => hG x (not_le.1 hx)).isMatching_symm (W := W) (W' := W.inFrames hG) hj
        (turn_eq hG P) 0).signs o) l B (σ' (fun k => .inl (B k)) 1) := fun A hA hB p q L hL hi => by
  have hC := W.isEndSystem.isCompact_le 0
  have hG' (x) (hx : x ∉ {x | W.time x ≤ 0}) := hG x (not_le.1 hx)
  have hM := (P.isImage_stretch hC hG').isMatching_symm (W := W) (W' := W.inFrames hG) hj
    (turn_eq hG P) 0
  have hl : ContDiff ℝ ∞ fun _ : Unit => l := contDiff_const
  have h1 := isMultiple_carried_inFrames hw hG hN hσ hwW hwS hS hσ' (hP.comp hl) (fun _ => hPG) ()
    fun k => .inl (B k)
  have h2 := hM.isField hA
  have h3 := hM.mem_near hB
  set e := (P.isImage_stretch hC hG').ofFamilies.jets
  set f := (P.isImage_stretch hC hG').ofFamilies.values 0
  have hf : ((P.comp hl).isImage_stretch hC hG').ofFamilies.values 0 = f :=
    (P.isImage_stretch hC hG').values_eq (turn_eq hG P) l 0
  have h4 : corner (carried e.symm f.symm L) =
      P.operator l ((F.isEquivalence_stretch hC hG').carry.symm A) :=
    Orientation.corner_carried_eq (hM.fieldOperator_apply (l, A)) hL
  have h5 := isInvertible_carried (a := e.symm) (b := f.symm) hi
  rw [hf] at h1
  have h6 := h1 _ (h4 ▸ hP.operator_mem_labelClass h2 h3) h5
  have h7 : carried e.symm.symm f.symm.symm (carried e.symm f.symm L) = L :=
    InstantonKnot.carried_symm_carried L
  exact ((congrArg (fun L => σ' (fun k => .inl (B k)) 1 L) h7).symm.trans
    (h6.trans (one_mul _))).trans (ho h2 h3 _ h4 h5)

variable {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}

/-- **Coherent orientations which belong to a two-form** belong to the one with the same components
in the frames of the metric of one parameter. -/
theorem QuaternionBundle.Ends.IsCoherent.isOrientedBy_inFrames (hN : ∀ k, (N k).term.IsRegular)
    (hr : ∀ j k, ε j = ε k → r j = r k → j = k) (hD : ∀ k, (D k).Gives (d k) (o₀ k))
    (hwW : W.IsAtEnds (fun k => (D k).unitForm) w) {S : Set M} {c : ℝ≥0}
    (hwS : T.IsRoughTwoForm S c w.toFun)
    (hS : ∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ S))) {Λ' : Type} [NormedAddCommGroup Λ']
    [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] {P : Family F Λ'} (hP : P.IsCylindrical W)
    (hP' : (P.inFrames W hG).IsCylindrical (W.inFrames hG)) {l₀ : Λ'} (hPG : P.metric l₀ = G)
    {σ : ∀ x, P.Signs (W.withLimits x)} (hσ : W.IsCoherent r d o₀ P σ)
    (hσw : W.IsOrientedBy D r w σ) {R : ℝ} (hj : ∀ k t y, R < ε k * t →
      OpenPartialHomeomorph.refl M (((W.inFrames hG).endAt k).map (t, y)) = (W.endAt k).map (t, y))
    (hl : ∀ l l' x, lift (I := I) x ∈ regular →
      (F.isEquivalence_stretch (W.isEndSystem.isCompact_le 0) fun x hx => hG x (not_le.1 hx)).turn
        ((P.inFrames W hG).metric l) (P.metric l) x =
      (F.isEquivalence_stretch (W.isEndSystem.isCompact_le 0) fun x hx => hG x (not_le.1 hx)).turn
        ((P.inFrames W hG).metric l') (P.metric l') x) :
    (W.inFrames hG).IsOrientedBy D r w' (((P.isImage_stretch (W.isEndSystem.isCompact_le 0)
      fun x hx => hG x (not_le.1 hx)).isMatching_symm (W := W) (W' := W.inFrames hG) hj hl
        0).signs σ) := by
  obtain ⟨ρ, hρ, hρσ⟩ := hσw
  obtain ⟨ρ', hρ'⟩ := (hwW.inFrames hw hG).exists_areFormSigns (r := r) hN hr
  have h0 : hP'.metricAt l₀ = 1 := (MetricFrame.Metric.mk.injEq ..).mpr <|
    MetricFrame.Stretch.ext <| funext fun x =>
      G.relative_toFun_eq_one _ (congrArg (fun G => G.toFun x) hPG)
  refine (((P.isImage_stretch _ _).isMatching_symm hj hl 0).isCoherent_signs hσ).isOrientedBy hP'
    (hwW.inFrames hw hG) hN hr hD hρ' (l := l₀) fun B => h0 ▸
      areSigns_inFrames hw hG hN hρ hwW hwS hS hρ' hP hPG (hρσ l₀ (hP.metricAt l₀) rfl B) hj

variable {Q : Perturbation F}

/-- **Signs which belong to a two-form** belong to the one with the same components in the frames of
the metric. -/
theorem QuaternionBundle.Ends.SignSystem.isOrientedBy_stretch (hN : ∀ k, (N k).term.IsRegular)
    (hr : ∀ j k, ε j = ε k → r j = r k → j = k) (hwW : W.IsAtEnds (fun k => (D k).unitForm) w)
    {S : Set M} {c : ℝ≥0} (hwS : T.IsRoughTwoForm S c w.toFun)
    (hS : ∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ S))) {Λ' : Type} [NormedAddCommGroup Λ']
    [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] {P : Family F Λ'} (hP : P.IsOver W Q)
    (hPG : ∀ l, P.metric l = G) (σ : W.SignSystem Q r d o₀)
    (hσ : W.IsOrientedBy D r w (σ.signs hP)) : (W.inFrames hG).IsOrientedBy D r w'
      (σ.stretch hP (W.isEndSystem.isCompact_le 0) (fun x hx => hG x (not_le.1 hx)) hG) := by
  obtain ⟨ρ, hρ, hρσ⟩ := hσ
  obtain ⟨ρ', hρ'⟩ := (hwW.inFrames hw hG).exists_areFormSigns (r := r) hN hr
  refine ⟨ρ', hρ', fun l G₁ hG₁ B => ?_⟩
  obtain rfl : 1 = G₁ := (MetricFrame.Metric.mk.injEq ..).mpr <|
    (MetricFrame.Stretch.ext <| funext fun x =>
      (G.relative_toFun_eq_one _ (congrArg (fun G => G.toFun x) (hPG l))).symm).trans hG₁
  exact areSigns_inFrames hw hG hN hρ hwW hwS hS hρ' hP.toIsCylindrical (hPG l)
    (hρσ l (hP.toIsCylindrical.metricAt l) rfl B) (R := 0) fun k t y _ => inFrames_map hG k (t, y)

/-- **Signs in other frames** belong to the two-form with the same components. -/
theorem QuaternionBundle.Ends.SignSystem.IsInFrames.belongsTo {σ : W.SignSystem Q r d o₀}
    {σ' : (W.inFrames hG).SignSystem (Q.inFrames W hG) r d o₀} (h : σ'.IsInFrames hG σ)
    (hσ : σ.BelongsTo D w) (hN : ∀ k, (N k).term.IsRegular)
    (hr : ∀ j k, ε j = ε k → r j = r k → j = k) (hd : ∀ k B, (D k).degree (.inl B) = d k ⟦B⟧)
    (ho₀ : ∀ k (x : ∀ j, {B // (Sum.elim (fun _ : Fin 1 => N k)
      (fun _ : Fin 1 => N k) j).term.IsCritical B}),
      (((N k).cylinder.nearSigns (o₀ k) univ x).comap (continuous_subtype_val
        (p := fun y => (N k).bundle.cylinder.theory.IsField y.1.2))).IsGivenBy
          (fun _ => hull ((N k).lines 1 ((N k).term.limitTerm (x (.inl 0)).2.1)
            ((N k).term.limitTerm (x (.inr 0)).2.1)))
          fun _ => (D k).signs (.inl (x (.inr 0))) (.inl (x (.inl 0))))
    (hwW : W.IsAtEnds (fun k => (D k).unitForm) w) {S : Set M} {c : ℝ≥0}
    (hwS : T.IsRoughTwoForm S c w.toFun)
    (hS : ∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ S))) {P : Family F Unit}
    (hP : P.IsOver W Q) (hPG : P.metric () = G) : σ'.BelongsTo D w' := by
  have h1 (x : M) : ((P.inFrames W hG).metric ()).toFun x = 1 :=
    G.relative_toFun_eq_one _ (congrArg (fun G => G.toFun x) hPG)
  have hP' : (P.inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG) :=
    ⟨isCylindrical_inFrames hP.toIsCylindrical hG fun _ => hPG,
      congrArg (fun Q => Q.inFrames W hG) hP.fixedTerm_eq, fun _ _ _ => .of_forall h1⟩
  have h2 : P.IsStraightFrom G := fun _ x c _ => by
    rw [hPG, ← add_smul, sub_add_cancel, one_smul, ← hPG]
    exact hP.isStraight () x
  have h3 : (W.inFrames hG).IsOrientedBy D r w' (σ'.signs hP') :=
    (isOrientedBy_stretch hw hG hN hr hwW hwS hS hP (fun _ => hPG) σ (hσ hP)).of_isMultiple
      (h hP hP' h2)
  exact fun {Λ _ _ _ _} hP => belongsTo_of_isOrientedBy h3 (hwW.inFrames hw hG) hN hr hd
    ho₀ hP

end Structure

end FurtherProofs.Orbifold
