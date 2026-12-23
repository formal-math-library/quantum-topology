/-
The metric on the regular part of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Space

/-!
# The metric on the regular part

The regular part of a Riemannian orbifold is a Riemannian manifold.  Its frame at a point is that at
the chosen point over it, and its gauges are the gauges of the manifold over the orbifold, in the
sheets of the projection.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.onRegular`: the frames of the regular part.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.isIdentification_sheet`: sheets are isometries.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}

namespace RegularPart

theorem below_lift (z : RegularPart I X) : below (lift z.1) z.2 = z := Subtype.ext (proj_lift z.1)

variable (I X) in
private theorem exists_countable : ∃ D : Set (Cover I X), D.Countable ∧ ∃ h : D ⊆ regular,
    ∀ x : RegularPart I X, ∃ c : D, x ∈ (sheetAt (below c (h c.2))).source := by
  obtain ⟨s, hs, hU⟩ := TopologicalSpace.countable_cover_nhds fun x : RegularPart I X =>
    (sheetAt x).open_source.mem_nhds (mem_source_sheetAt x)
  refine ⟨(fun z => lift z.1) '' s, hs.image _, ?_, fun x => ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact z.2
  · obtain ⟨z, hz, hx⟩ := mem_iUnion₂.1 (hU.symm ▸ mem_univ x : x ∈ ⋃ z ∈ s, (sheetAt z).source)
    refine ⟨⟨_, z, hz, rfl⟩, ?_⟩
    rwa [below_lift]

variable (I X) in
/-- The index set of countably many sheets which cover the regular part. -/
def Center : Type := (exists_countable I X).choose

instance : Countable (Center I X) := (exists_countable I X).choose_spec.1.to_subtype

/-- Countably many sheets which cover the regular part. -/
def sheet (c : Center I X) : OpenPartialHomeomorph (RegularPart I X) (Cover I X) :=
  sheetAt (below c.1 ((exists_countable I X).choose_spec.2.choose c.2))

theorem isSheet_sheet (c : Center I X) : IsSheet (sheet c) := isSheet_sheetAt _

theorem exists_mem_sheet (x : RegularPart I X) : ∃ c : Center I X, x ∈ (sheet c).source :=
  (exists_countable I X).choose_spec.2.choose_spec x

end RegularPart

variable (T : MetricFrame I X n)

/-- The frame of the regular part. -/
private def regularFrame (i : Fin n) (x : RegularPart I X) : TangentSpace I x :=
  T.cover.frame i (lift x.1)

/-- Sheets carry the frame to the frame. -/
private theorem RegularPart.IsSheet.mfderiv_regularFrame
    {e : OpenPartialHomeomorph (RegularPart I X) (Cover I X)} (he : IsSheet e) {x : RegularPart I X}
    (hx : x ∈ e.source) (i : Fin n) :
    mfderiv I I e x (regularFrame T i x) = T.cover.frame i (e x) := by
  obtain ⟨b, h1, h2⟩ : ∃ b : Move I X, IsMatched b (sheetAt x x) ∧ move b (sheetAt x x) = e x := by
    refine ⟨base (e x), ?_, ?_⟩
    · rw [sheetAt_self, ← he x hx]
      exact isMatched_base (e x)
    · rw [sheetAt_self, ← he x hx, move_base]
  have hx' := mem_source_sheetAt x
  have h3 : e =ᶠ[𝓝 x] move b ∘ sheetAt x := by
    have h4 : ∀ᶠ z in 𝓝 x, move b (sheetAt x z) ∈ e.target :=
      (((move b).continuousAt h1.1).comp ((sheetAt x).continuousAt hx')).eventually_mem
        (e.open_target.mem_nhds (by
          rw [Function.comp_apply, h2]
          exact e.map_source hx))
    filter_upwards [h4, ((sheetAt x).continuousAt hx').eventually_mem
      ((move b).open_source.mem_nhds h1.1), (sheetAt x).open_source.mem_nhds hx'] with z hz hz' hz''
    exact he.apply_eq hz ((proj_move _ hz').trans (isSheet_sheetAt x z hz''))
  have h4 {w : Cover I X} (hw : w = lift x.1) :
      (T.cover.frame i (lift x.1) : E) = T.cover.frame i w := by rw [hw]
  have h5 := mfderiv_comp x ((contMDiffAt_move h1.1).mdifferentiableAt (by simp))
    (((isSheet_sheetAt x).contMDiffOn.contMDiffAt
      ((sheetAt x).open_source.mem_nhds hx')).mdifferentiableAt (by simp))
  rw [h3.mfderiv_eq, h5]
  refine (congrArg (mfderiv I I (move b) (sheetAt x x))
    ((mfderiv_sheetAt x _).trans (h4 (sheetAt_self x)))).trans ((T.mfderiv_frame i h1).trans ?_)
  rw [h2]

/-- **The metric on the regular part** of a Riemannian orbifold. -/
def MetricFrame.onRegular : InstantonKnot.MetricFrame I (RegularPart I X) n where
  frame := regularFrame T
  Index := T.cover.Index × Center I X
  countable_index := have := T.cover.countable_index; inferInstance
  source k := (sheet k.2).source ∩ sheet k.2 ⁻¹' T.cover.source k.1
  isOpen_source k := (sheet k.2).isOpen_inter_preimage (T.cover.isOpen_source k.1)
  exists_mem_source x := by
    obtain ⟨c, hc⟩ := exists_mem_sheet x
    exact ⟨(T.cover.index (sheet c x), c), hc, T.cover.mem_source_index _⟩
  turn k := InstantonKnot.pushFun (sheet k.2).symm 1 (T.cover.turn k.1)
  turn_mem k x := by
    rw [InstantonKnot.pushFun]
    split_ifs
    exacts [T.cover.turn_mem _ _, one_mem _]
  measurable_turn k i j := by
    have h := InstantonKnot.measurable_pushFun (j := (sheet k.2).symm)
      ((1 : Matrix (Fin n) (Fin n) ℝ) i j) (T.cover.measurable_turn k.1 i j)
    refine (congrArg (@Measurable _ _ (borel _) _) (funext fun x => ?_)).mp h
    exact (InstantonKnot.apply_pushFun (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) 1 _ x).symm
  isLocalFrameOn k := by
    have he := isSheet_sheet k.2
    refine InstantonKnot.isLocalFrameOn_push (T.cover.isLocalFrameOn_gauge k.1)
      he.contMDiffOn_symm (by simpa using he.contMDiffOn) fun i u hu hk => ?_
    have hd : (sheet k.2).MDifferentiable I I :=
      ⟨he.contMDiffOn.mdifferentiableOn (by simp), he.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (sheet k.2).source, sheet k.2 x = u :=
      ⟨(sheet k.2).symm u, (sheet k.2).map_target hu, (sheet k.2).right_inv hu⟩
    rw [InstantonKnot.MetricFrame.gauge, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : mfderiv I I (sheet k.2).symm (sheet k.2 x) (T.cover.frame a (sheet k.2 x)) =
        regularFrame T a x := by
      rw [← he.mfderiv_regularFrame T hx a]
      exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L (regularFrame T a x))
        (hd.symm_comp_deriv hx)
    have h2 {z : RegularPart I X} (hz : z = x) :
        (regularFrame T a x : E) = regularFrame T a z := by rw [hz]
    rw [map_smul, InstantonKnot.pushFun_apply (j := (sheet k.2).symm) _ _ hu]
    exact congrArg (fun v : E => T.cover.turn k.1 (sheet k.2 x) i a • v)
      (h1.trans (h2 ((sheet k.2).left_inv hx)))

theorem MetricFrame.onRegular_frame (i : Fin n) (x : RegularPart I X) :
    T.onRegular.frame i x = T.cover.frame i (lift x.1) := rfl

/-- **Sheets are isometries.** -/
theorem MetricFrame.isIdentification_sheet
    {e : OpenPartialHomeomorph (RegularPart I X) (Cover I X)} (he : IsSheet e) :
    T.onRegular.IsIdentification T.cover e where
  contMDiffOn := he.contMDiffOn
  contMDiffOn_symm := he.contMDiffOn_symm
  mfderiv_frame i _ hx := he.mfderiv_regularFrame T hx i

end FurtherProofs.Orbifold
