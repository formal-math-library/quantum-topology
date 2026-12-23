/-
Bundles over the regular part of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Frame

/-!
# Bundles over the regular part

A bundle with a connection over an orbifold is one over its regular part, with the same fibres.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.onRegular`,
  `FurtherProofs.Orbifold.QuaternionBundle.onRegular`: the restriction to the regular part.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.isIdentification_sheet`: in sheets it is the bundle of the
  manifold over the orbifold.
-/

open scoped Manifold ContDiff Topology MeasureTheory
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace MetricBundle

variable (F : MetricBundle T V)

/-- Moves identify the bundle with itself at the regular points. -/
theorem isIdentification_move (m : Move I X) :
    F.cover.IsIdentification F.cover ((move m).restrOpen regular isOpen_regular) := by
  have hT : T.cover.IsIdentification T.cover ((move m).restrOpen regular isOpen_regular) :=
    ⟨(contMDiffOn_move m).mono inter_subset_left, (contMDiffOn_move_symm m).mono inter_subset_left,
      fun i y hy => T.mfderiv_frame i ⟨hy.1, .inl hy.2⟩⟩
  have hs (l : T.cover.Index) {y : Cover I X}
      (hy : y ∈ ((move m).restrOpen regular isOpen_regular).source) (hl : y ∈ T.cover.source l) :
      move m y ∈ T.cover.source (T.carry m l) := T.mem_source_carry hy.1 hl
  have h1 (k l : T.cover.Index) {y : Cover I X}
      (hy : y ∈ ((move m).restrOpen regular isOpen_regular).source) (hl : y ∈ T.cover.source l) :
      F.cover.transition F.cover ((move m).restrOpen regular isOpen_regular) k l =ᶠ[𝓝 y]
        F.cover.change k (T.carry m l) ∘ move m := by
    filter_upwards [((move m).restrOpen regular isOpen_regular).open_source.mem_nhds hy,
      (T.cover.isOpen_source l).mem_nhds hl] with z hz hz'
    rw [InstantonKnot.MetricBundle.transition, Function.comp_apply,
      InstantonKnot.MetricBundle.change, F.turn_carry ⟨hz.1, .inl hz.2⟩ hz']
    rfl
  refine ⟨hT, fun {k l y} hy hk hl => ?_, fun {k l y} i p hy hk hl => ?_⟩
  · exact ((F.cover.contMDiffAt_change hk (hs l hy hl)).comp y
      (hT.contMDiffAt hy)).congr_of_eventuallyEq (h1 k l hy hl)
  · have hc := (F.cover.contMDiffAt_change hk (hs l hy hl)).mdifferentiableAt (by simp)
    have hm : IsMatched m y := ⟨hy.1, .inl hy.2⟩
    have h2 := F.cover.turn_form k (T.carry m l) i (move m y) p hk (hs l hy hl)
    rw [F.turn_carry hm hl, F.form_carry i hm hl] at h2
    have h3 := (hc.comp y ((hT.contMDiffAt hy).mdifferentiableAt (by simp))).congr_of_eventuallyEq
      (h1 k l hy hl)
    have h4 := hT.frameDeriv_comp hy i
      (f := fun z => F.cover.turn k z ((F.cover.turn (T.carry m l) z).symm p))
      (hc.clm_apply (mdifferentiableAt_const (c := p)))
    refine h2.trans (congrArg (· + F.cover.form k i (move m y) (F.cover.transition F.cover
      ((move m).restrOpen regular isOpen_regular) k l y p)) (h4.symm.trans ?_))
    refine Eq.trans ?_ (InstantonKnot.frameDeriv_fun_apply_const T.cover.frame i h3 p)
    refine congrArg (fun L : TangentSpace I y →L[ℝ] V => L (T.cover.frame i y))
      (Filter.EventuallyEq.mfderiv_eq ?_)
    filter_upwards [h1 k l hy hl] with z hz using congrArg (fun L : V →L[ℝ] V => L p) hz.symm

/-- Changes of sheets identify the bundle with itself. -/
theorem isIdentification_change {e e' : OpenPartialHomeomorph (RegularPart I X) (Cover I X)}
    (he : IsSheet e) (he' : IsSheet e') :
    F.cover.IsIdentification F.cover (e.symm ≫ₕ e') := by
  refine .of_forall_exists fun u hu => ?_
  obtain ⟨hu1, hu2⟩ : u ∈ e.target ∧ e.symm u ∈ e'.source := hu
  have h1 : proj (e' (e.symm u)) = proj u := by
    rw [he' _ hu2, ← he _ (e.map_target hu1), e.right_inv hu1]
  have hr : lift (proj u) ∈ (regular : Set (Cover I X)) := by
    rw [← h1, he' _ hu2]
    exact (e.symm u).2
  have ha := lift_mem_source u
  have hb := lift_mem_source (e' (e.symm u))
  have hb' := move_base (e' (e.symm u))
  rw [h1] at hb hb'
  set a := (move (base u)).restrOpen regular isOpen_regular with ha'
  set b := (move (base (e' (e.symm u)))).restrOpen regular isOpen_regular with hb''
  have hau : a.symm u = lift (proj u) := by
    have h := (move (base u)).left_inv ha
    rwa [move_base] at h
  have hu3 : u ∈ (a.symm ≫ₕ b).source := by
    have h : a (lift (proj u)) ∈ a.target := a.map_source ⟨ha, hr⟩
    refine ⟨(congrArg (· ∈ a.target) (move_base u)).mp h, ?_⟩
    exact (congrArg (· ∈ b.source) hau).mpr ⟨hb, hr⟩
  refine ⟨_, (F.isIdentification_move (base u)).symm.trans
    (F.isIdentification_move (base (e' (e.symm u)))), hu3, ?_⟩
  have h2 : (a.symm ≫ₕ b) u = e' (e.symm u) := by
    rw [OpenPartialHomeomorph.trans_apply, hau]
    exact hb'
  filter_upwards [(a.symm ≫ₕ b).open_source.mem_nhds hu3, e.open_target.mem_nhds hu1,
    ((a.symm ≫ₕ b).continuousAt hu3).eventually_mem
      (e'.open_target.mem_nhds (h2.symm ▸ e'.map_source hu2))] with w hw hw' hw''
  have h3 : proj (a.symm w) = proj w :=
    (proj_move _ (a.map_target hw.1).1).symm.trans (congrArg proj (a.right_inv hw.1))
  exact he'.apply_eq hw'' ((proj_move _ hw.2.1).trans (h3.trans
    ((congrArg proj (e.right_inv hw')).symm.trans (he _ (e.map_target hw')))))

/-- The rotation from the fibre to a gauge. -/
private def regularTurn (k : T.onRegular.Index) : RegularPart I X → V ≃ₗᵢ[ℝ] V :=
  InstantonKnot.pushFun (sheet k.2).symm (.refl ℝ V) (F.cover.turn k.1)

omit [FiniteDimensional ℝ V] in
private theorem regularTurn_eq {k : T.onRegular.Index} {x : RegularPart I X}
    (hx : x ∈ (sheet k.2).source) : F.regularTurn k x = F.cover.turn k.1 (sheet k.2 x) :=
  InstantonKnot.pushFun_of_mem _ _ hx

omit [FiniteDimensional ℝ V] in
/-- The changes of gauge are those on the manifold over the orbifold. -/
private theorem regularTurn_eventuallyEq {k l : T.onRegular.Index} {x : RegularPart I X}
    (hk : x ∈ (sheet k.2).source) (hl : x ∈ (sheet l.2).source) (p : V) :
    (fun y => F.regularTurn k y ((F.regularTurn l y).symm p)) =ᶠ[𝓝 x]
      (fun u => F.cover.transition F.cover ((sheet l.2).symm ≫ₕ sheet k.2) k.1 l.1 u p) ∘
        sheet l.2 := by
  filter_upwards [(sheet k.2).open_source.mem_nhds hk, (sheet l.2).open_source.mem_nhds hl]
    with y hy hy'
  rw [F.regularTurn_eq hy, F.regularTurn_eq hy', Function.comp_apply,
    InstantonKnot.MetricBundle.transition_apply, OpenPartialHomeomorph.trans_apply,
    (sheet l.2).left_inv hy']

private theorem mem_source_change {k l : T.onRegular.Index} {x : RegularPart I X}
    (hk : x ∈ T.onRegular.source k) (hl : x ∈ T.onRegular.source l) :
    sheet l.2 x ∈ ((sheet l.2).symm ≫ₕ sheet k.2).source ∧
      ((sheet l.2).symm ≫ₕ sheet k.2) (sheet l.2 x) ∈ T.cover.source k.1 := by
  have h := (sheet l.2).left_inv hl.1
  exact ⟨⟨(sheet l.2).map_source hl.1, (congrArg (· ∈ (sheet k.2).source) h).mpr hk.1⟩,
    (congrArg (fun y => sheet k.2 y ∈ T.cover.source k.1) h).mpr hk.2⟩

/-- **The restriction of a bundle to the regular part.** -/
def onRegular : InstantonKnot.MetricBundle T.onRegular V where
  turn := F.regularTurn
  measurable_turn k p := by
    have h := @InstantonKnot.measurable_pushFun _ _ _ _ (sheet k.2).symm _ (borel V) p _
      (F.cover.measurable_turn k.1 p)
    refine (congrArg (@Measurable _ _ (borel _) (borel V)) (funext fun x => ?_)).mp h
    exact (InstantonKnot.apply_pushFun (j := (sheet k.2).symm) (fun A : V ≃ₗᵢ[ℝ] V => A p)
      (.refl ℝ V) (F.cover.turn k.1) x).symm
  contMDiffOn_turn k l p x hx := by
    obtain ⟨h1, h2⟩ := mem_source_change hx.1 hx.2
    have h3 := (F.isIdentification_change (isSheet_sheet l.2)
      (isSheet_sheet k.2)).contMDiffAt_transition h1 h2 hx.2.2
    exact (((h3.clm_apply (contMDiffAt_const (c := p))).comp x ((T.isIdentification_sheet
      (isSheet_sheet l.2)).contMDiffAt hx.2.1)).congr_of_eventuallyEq
        (F.regularTurn_eventuallyEq hx.1.1 hx.2.1 p)).contMDiffWithinAt
  form k i := InstantonKnot.pushFun (sheet k.2).symm 0 (F.cover.form k.1 i)
  contMDiffOn_form k i p := by
    refine ((F.cover.contMDiffOn_form k.1 i p).comp ((isSheet_sheet k.2).contMDiffOn.mono
      inter_subset_left) fun x hx => hx.2).congr fun x hx => Finset.sum_congr rfl fun m _ => ?_
    exact congrArg₂ (fun (A : Matrix (Fin n) (Fin n) ℝ) (L : V →ₗ[ℝ] V) => A i m • L p)
      (InstantonKnot.pushFun_of_mem (j := (sheet k.2).symm) _ _ hx.1)
        (InstantonKnot.pushFun_of_mem (j := (sheet k.2).symm) _ _ hx.1)
  inner_form k i x p q := by
    rw [InstantonKnot.pushFun]
    split_ifs
    exacts [F.cover.inner_form k.1 i _ p q, by simp]
  turn_form k l i x p hk hl := by
    obtain ⟨h1, h2⟩ := mem_source_change hk hl
    have h := F.isIdentification_change (isSheet_sheet l.2) (isSheet_sheet k.2)
    have h3 := (h.contMDiffAt_transition h1 h2 hl.2).mdifferentiableAt (by simp)
    have h4 := (T.isIdentification_sheet (isSheet_sheet l.2)).frameDeriv_comp hl.1 i
      (h3.clm_apply (mdifferentiableAt_const (c := p)))
    have h5 := h.transition_form i p h1 h2 hl.2
    have h6 := (F.regularTurn_eventuallyEq hk.1 hl.1 p).mfderiv_eq (I := I) (I' := 𝓘(ℝ, V))
    have h7 : sheet k.2 ((sheet l.2).symm (sheet l.2 x)) = sheet k.2 x :=
      congrArg (sheet k.2) ((sheet l.2).left_inv hl.1)
    simp only [InstantonKnot.MetricBundle.transition_apply, OpenPartialHomeomorph.trans_apply, h7]
      at h5
    rw [F.regularTurn_eq hk.1, F.regularTurn_eq hl.1,
      InstantonKnot.pushFun_of_mem (j := (sheet l.2).symm) _ _ hl.1,
      InstantonKnot.pushFun_of_mem (j := (sheet k.2).symm) _ _ hk.1]
    refine h5.trans (congrArg (· + F.cover.form k.1 i (sheet k.2 x) (F.cover.turn k.1 (sheet k.2 x)
      ((F.cover.turn l.1 (sheet l.2 x)).symm p))) ?_)
    exact (InstantonKnot.frameDeriv_fun_apply_const T.cover.frame i h3 p).symm.trans (h4.symm.trans
      (congrArg (fun L : TangentSpace I x →L[ℝ] V => L (T.onRegular.frame i x)) h6.symm))

private theorem isIdentification_center (c : Center I X) :
    F.onRegular.IsIdentification F.cover (sheet c) := by
  have h := InstantonKnot.MetricBundle.isIdentification_of_gauge (F := F.cover) (B := F.onRegular)
    (j := (sheet c).symm) (T.isIdentification_sheet (isSheet_sheet c)).symm (fun k => (k, c))
    (fun k u hu hk => ⟨(sheet c).map_target hu, by
      rwa [mem_preimage, (sheet c).right_inv hu]⟩)
    (fun k u hu => InstantonKnot.pushFun_apply (j := (sheet c).symm) _ _ hu)
    fun k i u hu => InstantonKnot.pushFun_apply (j := (sheet c).symm) _ _ hu
  exact h.symm

/-- **In sheets the restriction is the bundle on the manifold over the orbifold.** -/
theorem isIdentification_sheet {e : OpenPartialHomeomorph (RegularPart I X) (Cover I X)}
    (he : IsSheet e) : F.onRegular.IsIdentification F.cover e := by
  refine .of_forall_exists fun x hx => ?_
  obtain ⟨c, hc⟩ := exists_mem_sheet x
  have h1 : x ∈ (sheet c ≫ₕ ((sheet c).symm ≫ₕ e)).source :=
    ⟨hc, (sheet c).map_source hc, (congrArg (· ∈ e.source) ((sheet c).left_inv hc)).mpr hx⟩
  refine ⟨_, (F.isIdentification_center c).trans (F.isIdentification_change (isSheet_sheet c) he),
    h1, ?_⟩
  filter_upwards [(sheet c).open_source.mem_nhds hc] with y hy
  exact congrArg e ((sheet c).left_inv hy).symm

end MetricBundle

open scoped Quaternion in
/-- The restriction of a bundle of quaternion algebras to the regular part. -/
def QuaternionBundle.onRegular (F : QuaternionBundle T) :
    InstantonKnot.QuaternionBundle T.onRegular where
  toMetricBundle := F.toMetricBundle.onRegular
  turn_mul k x p q := by
    show InstantonKnot.pushFun (sheet k.2).symm (.refl ℝ ℍ[ℝ]) (F.cover.turn k.1) x (p * q) =
      InstantonKnot.pushFun (sheet k.2).symm (.refl ℝ ℍ[ℝ]) (F.cover.turn k.1) x p *
        InstantonKnot.pushFun (sheet k.2).symm (.refl ℝ ℍ[ℝ]) (F.cover.turn k.1) x q
    unfold InstantonKnot.pushFun
    split_ifs
    exacts [F.turn_mul k.1 _ p q, rfl]
  form_mul k i x p q := by
    show InstantonKnot.pushFun (sheet k.2).symm 0 (F.cover.form k.1 i) x (p * q) =
      InstantonKnot.pushFun (sheet k.2).symm 0 (F.cover.form k.1 i) x p * q +
        p * InstantonKnot.pushFun (sheet k.2).symm 0 (F.cover.form k.1 i) x q
    unfold InstantonKnot.pushFun
    split_ifs
    exacts [F.form_mul k.1 i _ p q, by simp]

end FurtherProofs.Orbifold
