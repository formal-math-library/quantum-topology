/-
Bundles which are carried to other orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PrescribedFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.LocalMove

/-!
# Bundles which are carried to other orbifolds

A space may be an orbifold in several ways, with other manifolds over it.  A bundle of quaternion
algebras over one of them is carried to each other one along a partial homeomorphism which lifts to
the manifolds near each point.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_agreesAlong_of_regular`: bundles which agree
  over the regular points.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_carried`: the bundle which is carried.
-/

open scoped Manifold ContDiff Topology Quaternion MeasureTheory
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

namespace QuaternionBundle

/-- **Bundles which agree over the regular points** agree after a change of the fibres of one of
them over the singular points. -/
theorem exists_agreesAlong_of_regular {F : QuaternionBundle T} {F' : QuaternionBundle T'}
    (hj : T'.IsPositive T j) (ht : j.target = univ) (h : ∀ x ∈ j.source, ∃ e W,
      OrbifoldSpace.IsLift j x e ∧ F'.cover.IsCovered F.cover e W ∧
        ∀ y ∈ e.source, y ∈ regular → W y = .refl ℝ ℍ[ℝ]) :
    ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁), T₁.IsIdentification T (.refl X) ∧
      F'.AgreesAlong F₁.toMetricBundle j := by
  have hD : Dense (proj ⁻¹' {x : X' | lift x ∈ (regular : Set (Cover I' X'))} :
      Set (Cover I' X')) := dense_regular.mono fun y => lift_mem_regular_iff.2
  obtain ⟨U, hU, hU'⟩ := MetricBundle.exists_isCovered_of_dense (F := F.toMetricBundle)
    (F' := F'.toMetricBundle) (j := j) (U := fun _ => .refl ℝ ℍ[ℝ]) hD fun x hx => by
      obtain ⟨e, W, he, hW, h1⟩ := h x hx
      exact ⟨e, W, he, hW, fun y hy hy' => h1 y hy (lift_mem_regular_iff.1 hy')⟩
  -- a metric for which the map is an isometry
  obtain ⟨G, -, -, hG⟩ := MetricFrame.exists_isIsometry_stretch hj (φ := fun _ => 1)
    contMDiff_const (fun _ => zero_le_one) (fun _ => le_rfl) (ht ▸ subset_univ _)
  have hjG : T'.IsIsometry (T.stretch G) j := fun x hx => by
    obtain ⟨e, he, h1⟩ := hG isOpen_univ (fun _ _ => rfl) x ⟨hx, mem_univ x⟩
    exact ⟨e, he.congr fun y hy => ⟨(he.proj_mem_source hy).1, rfl⟩, h1⟩
  have hUG : F'.toMetricBundle.IsCovered (F.stretch G).toMetricBundle j U := fun x hx => by
    obtain ⟨e, W, he⟩ := hU' x hx
    exact ⟨e, W, he.toIsLift, he.isCovered, he.apply_eq⟩
  obtain ⟨_, R, -, hRm, hlift, hRU, -⟩ := hUG.exists_measurable hjG
  have hR : F'.toMetricBundle.IsCovered F.toMetricBundle j (R ∘ j) := fun x hx => by
    obtain ⟨e, W, he, -⟩ := hlift x hx
    exact ⟨e, W, he.toIsLift, he.isCovered, he.apply_eq⟩
  have hmul (y : X) (p q : ℍ[ℝ]) : R y (p * q) = R y p * R y q := by
    have hy : y ∈ j.target := ht ▸ mem_univ y
    have h1 := map_mul_of_dense hD hR (fun x hx hx' p q => by
      have h2 := hRU (lift x) hx' (by rwa [proj_lift])
      rw [proj_lift, hU x hx hx'] at h2
      rw [Function.comp_apply, h2]
      rfl) (j.map_target hy) p q
    rwa [Function.comp_apply, j.right_inv hy] at h1
  have hRm' (k : T.cover.Index) (p : ℍ[ℝ]) : @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ])
      fun y => F.cover.turn k y ((R (proj y)).symm.symm p) := by
    borelize X (Cover I X) ℍ[ℝ]
    exact (F.cover.stronglyMeasurable_turn k
      ((hRm p).comp continuous_proj.measurable).stronglyMeasurable).measurable
  have h1 (i l : Fin n) : Measurable[borel X] fun _ : X => (1 : Matrix (Fin n) (Fin n) ℝ) i l :=
    @measurable_const _ _ _ (borel X) _
  have hT : (T.regauge (fun _ => 1) (fun _ => one_mem _) h1).IsIdentification T (.refl X) :=
    fun x _ => ⟨_, isLift_refl x, fun i z _ _ => by
      show mfderiv I I id z (∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • T.cover.frame l z) =
        T.cover.frame i z
      rw [mfderiv_id]
      simp [Matrix.one_apply]⟩
  exact ⟨T.regauge (fun _ => 1) (fun _ => one_mem _) h1, F.regauge (S := fun _ => 1)
    (fun _ => one_mem _) h1 (fun y => (R y).symm) hRm' (fun y p q => (R y).injective
      (by simp [hmul])), hT, by simpa using hj.trans hT.isPositive.symm,
    (hR.regauge (S := fun _ => 1) (fun _ => one_mem _) h1 (R := fun y => (R y).symm)
      hRm').congr fun x hx => by simp⟩

/-- The partial diffeomorphism `d` of the manifolds keeps the orientation and lies over the inverse
of `j`. -/
private structure IsOverInverse (T : MetricFrame I X n) (T' : MetricFrame I' X' n)
    (j : OpenPartialHomeomorph X' X) (d : OpenPartialHomeomorph (Cover I X) (Cover I' X')) : Prop
    extends T.cover.IsPositive T'.cover d where
  proj_apply {z : Cover I X} : z ∈ d.source → proj (d z) = j.symm (proj z)
  mem_regular_iff {z : Cover I X} : z ∈ d.source → (d z ∈ regular ↔ z ∈ regular)

omit [I'.Boundaryless] in
private theorem exists_isOverInverse (hj : T'.IsPositive T j) (ht : j.target = univ)
    (y : Cover I X) : ∃ d, y ∈ d.source ∧ IsOverInverse T T' j d := by
  have hy : proj y ∈ j.target := ht ▸ mem_univ _
  obtain ⟨e, he, hp⟩ := hj _ (j.map_target hy)
  have h1 := he.symm
  rw [j.right_inv hy] at h1
  set b := base y
  have hb : lift (proj y) ∈ (move b).source := lift_mem_source y
  have hb' : move b (lift (proj y)) = y := move_base y
  have hbs : (move b).symm y = lift (proj y) := by rw [← hb', (move b).left_inv hb, hb']
  have h2 {z : Cover I X} (hz : z ∈ (move b).target) : proj ((move b).symm z) = proj z := by
    rw [← proj_move b ((move b).map_target hz), (move b).right_inv hz]
  have h3 {z : Cover I X} (hz : z ∈ (move b).target) : (move b).symm z ∈ regular ↔ z ∈ regular := by
    rw [← move_mem_regular_iff b ((move b).map_target hz), (move b).right_inv hz]
  refine ⟨(move b).symm.trans e.symm, ⟨hb' ▸ (move b).map_source hb, ?_⟩,
    (((MetricBundle.trivial T ℝ).isIdentificationOn_move b).isIsometry
      dense_regular).isPositive.symm.trans hp.symm, fun hz => (h1.proj_apply hz.2).trans
        (congrArg j.symm (h2 hz.1)), fun hz => (h1.mem_regular_iff hz.2).trans (h3 hz.1)⟩
  show (move b).symm y ∈ e.symm.source
  rw [hbs]
  exact h1.lift_mem_source

variable {F' : QuaternionBundle T'} {T₀ : InstantonKnot.MetricFrame I (Cover I X) n}
  {F₀ : InstantonKnot.QuaternionBundle T₀}

/-- The bundle `F₀` on the manifold is carried by `d`. -/
private def IsCarried (F₀ : InstantonKnot.QuaternionBundle T₀) (F' : QuaternionBundle T')
    (d : OpenPartialHomeomorph (Cover I X) (Cover I' X')) : Prop :=
  ∃ U B, F₀.IsBundleMap F'.onCover d U B (fun _ => 0) ∧
    ∀ x ∈ d.source ∩ regular, U x = .refl ℝ ℍ[ℝ]

/-- **The moves identify a bundle with itself** if it is carried near each point. -/
private theorem isIdentificationOn_move (hT₀ : T₀.frame = T.cover.frame)
    (h : ∀ y, ∃ d, y ∈ d.source ∧ IsOverInverse T T' j d ∧ IsCarried F₀ F' d) (m : Move I X) :
    F₀.IsIdentificationOn F₀.toMetricBundle (move m) isOpen_regular := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  refine .of_forall_exists dense_regular fun y hy => ?_
  obtain ⟨a, ha, ha', U, B, hU, hU1⟩ := h y
  obtain ⟨b, hb, hb', U', B', hU', hU1'⟩ := h (move m y)
  have hba : T₀.IsPositive T'.cover b :=
    ⟨hb'.contMDiffOn, hb'.contMDiffOn_symm, hT₀ ▸ hb'.exists_matrix⟩
  obtain ⟨W, C, hW, hW1⟩ := InstantonKnot.QuaternionBundle.exists_isBundleMap_of_dense
    (F := F'.onCover) (F' := F'.onCover) dense_regular (F'.isIdentificationOn_of_isMove
      (φ := a.symm.trans ((move m).trans b))
      ⟨(hb'.contMDiffOn.comp' (contMDiffOn_move m)).comp' ha'.contMDiffOn_symm,
        ha'.contMDiffOn.comp' ((contMDiffOn_move_symm m).comp' hb'.contMDiffOn_symm),
        fun {w} hw => by
          have h1 := ha'.proj_apply (a.map_target hw.1)
          rw [a.right_inv hw.1] at h1
          exact (hb'.proj_apply hw.2.2).trans
            ((congrArg j.symm (proj_move m hw.2.1)).trans h1.symm)⟩)
  have hK := hU.trans (hW.trans (hU'.symm hba))
  set K := a.trans ((a.symm.trans ((move m).trans b)).trans b.symm)
  have h1 {z : Cover I X} :
      z ∈ K.source ↔ z ∈ a.source ∧ z ∈ (move m).source ∧ move m z ∈ b.source := by
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · have h2 : a.symm (a z) ∈ ((move m).trans b).source := hz.2.1.2
      rw [a.left_inv hz.1] at h2
      exact ⟨hz.1, h2.1, h2.2⟩
    · simp [K, hz.1, hz.2.1, hz.2.2, a.left_inv hz.1, a.map_source hz.1, b.map_source hz.2.2]
  have h2 {z : Cover I X} (hz : z ∈ K.source) : K z = move m z := by
    simp [K, a.left_inv (h1.1 hz).1, b.left_inv (h1.1 hz).2.2]
  refine ⟨K, hK.isIdentificationOn isOpen_regular fun z hz => ⟨?_, ?_, by simp⟩,
    h1.2 ⟨ha, hy, hb⟩, ?_⟩
  · obtain ⟨h3, h4, h5⟩ := h1.1 hz.1
    show (U z).trans ((W (a z)).trans (U' (K z)).symm) = _
    rw [h2 hz.1, hU1 z ⟨h3, hz.2⟩, hW1 (a z) ⟨hz.1.2.1, (ha'.mem_regular_iff h3).2 hz.2⟩,
      hU1' _ ⟨h5, (move_mem_regular_iff m h4).2 hz.2⟩]
    rfl
  · refine T₀.eq_of_sum_smul_frame_eq (x := K z) fun i => (hK.mfderiv_frame i hz.1).symm.trans ?_
    have h3 : K =ᶠ[𝓝 z] move m := by
      filter_upwards [K.open_source.mem_nhds hz.1] with w hw using h2 hw
    rw [h3.mfderiv_eq, hT₀]
    refine (T.mfderiv_frame i ⟨(h1.1 hz.1).2.1, .inl hz.2⟩).trans ?_
    rw [h2 hz.1]
    simp [Matrix.one_apply]
  · filter_upwards [K.open_source.mem_nhds (h1.2 ⟨ha, hy, hb⟩)] with z hz using (h2 hz).symm

omit [I.Boundaryless] in
/-- The bundle is isomorphic to the one which is carried, over a lift near each point. -/
private theorem exists_isCovered {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {x : X'}
    (he : OrbifoldSpace.IsLift j x e)
    (h : ∃ d, e (lift x) ∈ d.source ∧ IsOverInverse T T' j d ∧ IsCarried F₀ F' d) :
    ∃ e W, OrbifoldSpace.IsLift j x e ∧ F'.cover.IsCovered F₀.toMetricBundle e W ∧
      ∀ y ∈ e.source, y ∈ regular → W y = .refl ℝ ℍ[ℝ] := by
  obtain ⟨d, hd, hd', U, B, hU, hU1⟩ := h
  obtain ⟨W, hW, hW1⟩ := (F'.isIdentificationOn_of_isMove (φ := e.trans d)
    ⟨hd'.contMDiffOn.comp' he.contMDiffOn, he.contMDiffOn_symm.comp' hd'.contMDiffOn_symm,
      fun {w} hw => ((hd'.proj_apply hw.2).trans (congrArg j.symm (he.proj_apply hw.1))).trans
        (j.left_inv (he.proj_mem_source hw.1))⟩).exists_isCovered
  have h1 := hW.trans (hU.isCovered.symm hU.contMDiffOn_symm) (hd'.contMDiffOn.comp' he.contMDiffOn)
  have hs := e.isOpen_inter_preimage d.open_source
  refine ⟨_, fun z => (W z).trans (U (e z)).symm, he.restr hs ⟨he.lift_mem_source, hd⟩,
    .of_forall fun z hz => ⟨_, ?_, _, ?_, ?_, h1⟩, fun z hz hz' => ?_⟩
  · filter_upwards [hs.mem_nhds hz.2] with w hw
    simp [d.left_inv hw.2]
  · simp [hz.1, d.map_source hz.2.2, show e z ∈ d.source from hz.2.2]
  · filter_upwards [hs.mem_nhds hz.2] with w hw
    simp [d.left_inv hw.2]
  · show (W z).trans (U (e z)).symm = _
    rw [hW1 z ⟨⟨hz.1, hz.2.2⟩, hz'⟩, hU1 _ ⟨hz.2.2, (he.mem_regular_iff hz.1).2 hz'⟩]
    rfl

/-- **A bundle is carried to another orbifold** with a given metric. -/
theorem exists_carried (F' : QuaternionBundle T') (hj : T'.IsPositive T j) (ht : j.target = univ) :
    ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁), T₁.IsIdentification T (.refl X) ∧
      F'.AgreesAlong F₁.toMetricBundle j := by
  choose d hd hd' using exists_isOverInverse hj ht
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.countable_cover_nhds fun y =>
    (d y).open_source.mem_nhds (hd y)
  have hDd' (y : Cover I X) : ∃ a : D, y ∈ (d a).source := by
    obtain ⟨a, ha, hy⟩ := mem_iUnion₂.1 (hDd ▸ mem_univ y)
    exact ⟨⟨a, ha⟩, hy⟩
  have := hD.to_subtype
  obtain ⟨T₀, F₀, hT₀, hF₀⟩ := F'.onCover.exists_forall_isBundleMap (T := T.cover)
    (e := fun a : D => d a) (fun a => (hd' a).toIsPositive) hDd' (R := regular)
    (hR' := isOpen_regular) dense_regular (fun a x => (hd' a).mem_regular_iff) fun a b =>
      F'.isIdentificationOn_of_isMove ⟨(hd' b).contMDiffOn.comp' (hd' a).contMDiffOn_symm,
        (hd' a).contMDiffOn.comp' (hd' b).contMDiffOn_symm, fun {w} hw => by
          have h1 := (hd' a).proj_apply ((d a).map_target hw.1)
          rw [(d a).right_inv hw.1] at h1
          exact ((hd' b).proj_apply hw.2).trans h1.symm⟩
  have h1 (y : Cover I X) : ∃ d, y ∈ d.source ∧ IsOverInverse T T' j d ∧ IsCarried F₀ F' d := by
    obtain ⟨a, ha⟩ := hDd' y
    exact ⟨d a, ha, hd' a, hF₀ a⟩
  have hm := isIdentificationOn_move hT₀ h1
  have hT₁ := isIdentification_frameOfMoves hm (T₁ := T) hT₀.symm
  obtain ⟨V, hV, hV1⟩ := exists_isCovered_bundleOfMoves hm
  obtain ⟨T₂, F₂, hT₂, hF₂⟩ := exists_agreesAlong_of_regular (F := bundleOfMoves hm) (F' := F')
    (by simpa using hj.trans hT₁.isPositive.symm) ht fun x hx => by
      obtain ⟨e₀, he₀, -⟩ := hj x hx
      obtain ⟨e, W, he, hW, hW1⟩ := exists_isCovered he₀ (h1 (e₀ (lift x)))
      have h2 := hW.trans hV he.contMDiffOn
      rw [e.trans_refl] at h2
      refine ⟨e, _, he, h2, fun y hy hy' => ?_⟩
      rw [hW1 y hy hy', hV1 _ ((he.mem_regular_iff hy).2 hy')]
      rfl
  exact ⟨T₂, F₂, by simpa using hT₂.trans hT₁, hF₂⟩

end QuaternionBundle

end FurtherProofs.Orbifold
