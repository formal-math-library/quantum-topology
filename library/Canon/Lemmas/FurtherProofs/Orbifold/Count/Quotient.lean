/-
Solutions over quotients by finitely many moves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.GlobalQuotient

/-!
# Solutions over global quotients

Let an orbifold be the quotient of the manifold over it by finitely many moves, and let a problem
over the orbifold come from one over the manifold which the moves keep.  Then the solutions over the
orbifold are the solutions over the manifold which are constant on the fibres, and a solution is
regular over the orbifold if it is regular over the manifold.

## Main definition

* `FurtherProofs.Orbifold.Problem.IsBelow`: the problem over the quotient.

## Main results

* `FurtherProofs.Orbifold.Problem.IsBelow.isSolution_iff`: solutions.
* `FurtherProofs.Orbifold.Problem.IsBelow.isRegular`: regular solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (ImaginaryForm toForm)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {s : Finset (Move I M)} {A a : M → FormSpace} {y : Cover I M}

namespace QuaternionBundle

/-- The equation on the manifold over the orbifold. -/
theorem equation_comp_proj (G : T.Stretch) (hA : F.forms.IsSmooth A) :
    F.onCover.theory.equation G.cover (A ∘ proj) y = F.theory.equation G A (proj y) := by
  ext i : 1
  refine Fin.cases rfl (fun i => ?_) i
  exact selfDualCurvature_proj (F := F.stretch G)
    (((F.isSmooth_components G).2 hA).isDiffAt (proj y)) i

/-- The term which fixes the gauge on the manifold over the orbifold. -/
theorem fixing_comp_proj (G : T.Stretch) (ha : F.forms.IsSmooth a) :
    F.onCover.theory.fixing G.cover (A ∘ proj) (a ∘ proj) y = F.theory.fixing G A a (proj y) := by
  ext i : 1
  refine Fin.cases ?_ (fun i => rfl) i
  have h : (F.stretch G).divergence (G.components a) (proj y) =
      (F.stretch G).cover.divergence (G.components a ∘ proj) y :=
    congrFun (MetricBundle.divergence_comp_proj ((F.isSmooth_components G).2 ha)) y
  exact congrArg (· + ∑ k, ⁅G.components A (proj y) k, G.components a (proj y) k⁆) h.symm

section Move

variable {m : Move I M} {A B a b : Cover I M → FormSpace} (hy : y ∈ (move m).source)
  (hr : y ∈ regular)
include hy hr

/-- The equation for a connection which is carried by a move. -/
theorem equation_move (G : T.Stretch) (hA : F.onCover.forms.IsSmooth A)
    (h : ∀ y ∈ regular, B y = A (move m y)) : F.onCover.theory.equation G.cover B y =
      F.onCover.theory.equation G.cover A (move m y) :=
  InstantonKnot.QuaternionBundle.equation_comp (F := F.onCover) (F' := F.onCover)
    (j := (move m).restrOpen regular isOpen_regular) (F.toMetricBundle.isIdentification_move m)
    (fun x (hx : x ∈ (move m).source ∩ regular) => congrArg G.toFun (proj_move m hx.1))
    (show y ∈ (move m).source ∩ regular from ⟨hy, hr⟩) (hA.isSmoothAt _)
    ((isOpen_regular.eventually_mem hr).mono fun z hz => (h z hz).symm)

omit [I.Boundaryless] in
/-- The term which fixes the gauge for connections which are carried by a move. -/
theorem fixing_move (G : T.Stretch) (ha : F.onCover.forms.IsSmooth a)
    (h : ∀ y ∈ regular, B y = A (move m y)) (h' : ∀ y ∈ regular, b y = a (move m y)) :
    F.onCover.theory.fixing G.cover B b y = F.onCover.theory.fixing G.cover A a (move m y) := by
  refine (InstantonKnot.QuaternionBundle.fixing_comp (F := F.onCover) (F' := F.onCover) (A := A)
    (G := G.cover) (G' := G.cover) (j := (move m).restrOpen regular isOpen_regular)
    (F.toMetricBundle.isIdentification_move m)
    (fun x (hx : x ∈ (move m).source ∩ regular) => congrArg G.toFun (proj_move m hx.1))
    (show y ∈ (move m).source ∩ regular from ⟨hy, hr⟩) (ha.isSmoothAt _)
    ((isOpen_regular.eventually_mem hr).mono fun z hz => (h' z hz).symm)).trans ?_
  have h1 : G.cover.components B y = G.cover.components A (move m y) := by
    ext i : 1
    simp only [G.cover.components_apply, h y hr, G.cover_toFun, Function.comp_apply,
      proj_move m hy]
  have h2 : G.cover.components B y - G.cover.components A ((move m).restrOpen regular
      isOpen_regular y) = 0 := sub_eq_zero.2 h1
  rw [h2, map_zero, zero_apply, map_zero, add_zero]
  rfl

end Move

end QuaternionBundle

variable {Λ Φ : Type*}

/-- The problem `P` over a quotient by the moves `s` is the problem `P'` over the manifold: on
connections which are constant on the fibres they agree, and the moves keep `P'`. -/
structure Problem.IsBelow (P : Problem F.theory Λ Φ)
    (P' : InstantonKnot.Problem F.onCover.theory Λ Φ) (s : Finset (Move I M)) : Prop where
  metric_eq (l : Λ) : P'.metric l = (P.metric l).cover
  term_comp (l : Λ) {A : M → FormSpace} : F.IsConnection A →
    P'.term l (A ∘ proj) = P.term l A ∘ proj
  condition_comp (l : Λ) {A : M → FormSpace} : F.IsConnection A →
    P'.condition l (A ∘ proj) = P.condition l A
  term_move (l : Λ) {A B : Cover I M → FormSpace} {m : Move I M} : m ∈ s →
    F.onCover.IsConnection A → F.onCover.IsConnection B →
      (∀ y ∈ regular, B y = A (move m y)) → ∀ y ∈ regular, P'.term l B y = P'.term l A (move m y)
  condition_move (l : Λ) {A B : Cover I M → FormSpace} {m : Move I M} : m ∈ s →
    F.onCover.IsConnection A → F.onCover.IsConnection B →
      (∀ y ∈ regular, B y = A (move m y)) → P'.condition l B = P'.condition l A

namespace Problem.IsBelow

variable {P : Problem F.theory Λ Φ} {P' : InstantonKnot.Problem F.onCover.theory Λ Φ}
  (h : P.IsBelow P' s)
include h

/-- The equation on the manifold over the quotient. -/
theorem equation_comp {z : Λ × (M → FormSpace)} (hz : F.IsConnection z.2) :
    P'.equation (z.1, z.2 ∘ proj) = P.equation z ∘ proj := by
  funext y
  rw [InstantonKnot.Problem.equation, h.metric_eq, h.term_comp _ hz,
    QuaternionBundle.equation_comp_proj _ hz.1]
  rfl

/-- **Solutions over a quotient** are those over the manifold which are constant on the fibres. -/
theorem isSolution_iff [Zero Φ] {z : Λ × (M → FormSpace)} :
    P'.IsSolution (z.1, z.2 ∘ proj) ↔ P.IsSolution z := by
  have h0 := (isOpenQuotientMap_proj I M).surjective
  have h1 : F.onCover.theory.IsField (z.2 ∘ proj) ↔ F.theory.IsField z.2 :=
    and_congr QuaternionBundle.isConnection_comp_proj_iff
      (exists_congr fun C => (h0.forall (p := fun x => ‖z.2 x‖ ≤ C)).symm)
  have h2 (hz : F.IsConnection z.2) : P'.equation (z.1, z.2 ∘ proj) = 0 ↔ P.equation z = 0 := by
    rw [h.equation_comp hz]
    exact ⟨fun h => h0.injective_comp_right h, fun h => by rw [h]; rfl⟩
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · have h3 := h1.1 hz.isField
    exact ⟨h3, (h2 h3.1).1 hz.equation_eq_zero,
      (h.condition_comp z.1 h3.1).symm.trans hz.condition_eq_zero⟩
  · exact ⟨h1.2 hz.isField, (h2 hz.isField.1).2 hz.equation_eq_zero,
      (h.condition_comp z.1 hz.isField.1).trans hz.condition_eq_zero⟩

variable [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] (hs : IsUniformized (univ : Set (Cover I M)) s)
  {z : Λ × (M → FormSpace)} (hz : F.IsConnection z.2)
include hs hz

/-- The linearised problem on the manifold commutes with the moves. -/
theorem linearization_moveJets [T2Space M]
    {L : Λ × F.onCover.theory.bundle.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.cover.volume × Φ}
    (hL : P'.IsLinearization (z.1, z.2 ∘ proj) L) {m : Move I M} (hm : m ∈ s) (l : Λ)
    (J : F.theory.bundle.cover.jets) : L (l, hs.moveJets F.theory.bundle hm J) =
      ((hs.increasesAtMost_move T hm).compLp (ImaginaryForm 4) (L (l, J)).1, (L (l, J)).2) := by
  refine InstantonKnot.MetricBundle.jets_induction (F := F.theory.bundle.cover)
    (P := fun J => L (l, hs.moveJets F.theory.bundle hm J) =
      ((hs.increasesAtMost_move T hm).compLp (ImaginaryForm 4) (L (l, J)).1, (L (l, J)).2))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => ?_) J
  have hJ' := hs.isJet_moveJets hm hJ
  set w' := F.theory.bundle.along m w
  have hw {y : Cover I M} (hy : y ∈ regular) : w' y = w (move m y) :=
    F.theory.bundle.along_eq ⟨hs.subset_source hm (mem_univ y), .inl hy⟩
  -- the fields in the two directions
  let A (w : Cover I M → ImaginaryForm 4) (t : ℝ) : Cover I M → FormSpace :=
    z.2 ∘ proj + t • fun y => toForm (w y)
  have hA (t : ℝ) {w : Cover I M → ImaginaryForm 4} (hw : F.onCover.imaginaryForms.IsSmooth w) :
      F.onCover.IsConnection (A w t) :=
    (QuaternionBundle.isConnection_comp_proj_iff.2 hz).add
      ((InstantonKnot.QuaternionBundle.isConnection_toForm hw).const_smul t)
  have hAA (t : ℝ) (y : Cover I M) (hy : y ∈ regular) : A w' t y = A w t (move m y) := by
    simp only [A, Pi.add_apply, Pi.smul_apply, Function.comp_apply, hw hy,
      proj_move m (hs.subset_source hm (mem_univ y))]
  have h1 (t : ℝ) {y : Cover I M} (hy : y ∈ regular) :
      P'.sliceEquation (z.1, z.2 ∘ proj) (t • (l, fun y => toForm (w' y))) y =
        P'.sliceEquation (z.1, z.2 ∘ proj) (t • (l, fun y => toForm (w y))) (move m y) := by
    have hy' : y ∈ (move m).source := hs.subset_source hm (mem_univ y)
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (h.term_move _ hm (hA t hJ.isSmooth)
      (hA t hJ'.isSmooth) (hAA t) y hy)) ?_
    · have h1 := QuaternionBundle.equation_move hy' hy (P.metric (z.1 + t • l))
        (hA t hJ.isSmooth).1 (hAA t)
      rw [← h.metric_eq] at h1
      exact h1
    · have ha : F.onCover.forms.IsSmooth (t • fun y => toForm (w y)) :=
        ((InstantonKnot.QuaternionBundle.isConnection_toForm (F := F.onCover)
          hJ.isSmooth).const_smul t).1
      have h1 := QuaternionBundle.fixing_move hy' hy (P.metric z.1) (F := F) (A := z.2 ∘ proj)
        (B := z.2 ∘ proj) (a := t • fun y => toForm (w y)) (b := t • fun y => toForm (w' y)) ha
        (fun y _ => congrArg z.2 (proj_move m (hs.subset_source hm (mem_univ y))).symm)
        (fun y hy => congrArg (fun p => t • toForm p) (hw hy))
      rw [← h.metric_eq] at h1
      exact h1
  have h2 (t : ℝ) : P'.condition (z.1 + t • l) (A w' t) = P'.condition (z.1 + t • l) (A w t) :=
    h.condition_move _ hm (hA t hJ.isSmooth) (hA t hJ'.isSmooth) (hAA t)
  have h3 := hL l (hs.moveJets F.theory.bundle hm J) w' hJ'
  have h4 := hL l J w hJ
  have h5 := (hs.increasesAtMost_move T hm).quasiMeasurePreserving.ae (p := fun y => HasDerivAt
    (fun t : ℝ => P'.sliceEquation (z.1, z.2 ∘ proj) (t • (l, fun y => toForm (w y))) y)
      (toForm ((L (l, J)).1 y)) 0) h4.1
  refine Prod.ext (Lp.ext ?_) ?_
  · filter_upwards [h3.1, h5,
      (hs.increasesAtMost_move T hm).coeFn_compLp (L (l, J)).1,
      measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular] with y h5 h6 h7 h8
    refine Eq.trans ?_ h7.symm
    refine toForm.injective (h5.unique ?_)
    exact h6.congr_of_eventuallyEq (.of_forall fun t => h1 t (not_not.1 h8))
  · exact h3.2.unique (h4.2.congr_of_eventuallyEq (.of_forall fun t => h2 t))

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {L' : Λ × F.onCover.theory.bundle.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.cover.volume × Φ}

/-- The values of the linearised problem are functions on the quotient. -/
private theorem compLp_linearization (hL' : P'.IsLinearization (z.1, z.2 ∘ proj) L')
    (x : Λ × F.theory.bundle.jets) : (hs.increasesAtMost_proj T).compLp (ImaginaryForm 4)
      (T.increasesAtMost_lift.compLp (ImaginaryForm 4)
        (L' (x.1, hs.pullJets F.theory.bundle x.2)).1) =
          (L' (x.1, hs.pullJets F.theory.bundle x.2)).1 :=
  hs.compLp_proj_compLp_lift T fun m hm => by
    have h2 := h.linearization_moveJets hs hz hL' hm x.1 (hs.pullJets F.theory.bundle x.2)
    rw [hs.moveJets_pullJets] at h2
    exact (congrArg Prod.fst h2).symm

/-- **The linearised problem over a quotient** is that over the manifold, on the sections which are
constant on the fibres. -/
theorem isLinearization (hL' : P'.IsLinearization (z.1, z.2 ∘ proj) L') :
    P.IsLinearization z ((T.increasesAtMost_lift.compLp (ImaginaryForm 4)).prodMap (.id ℝ Φ) ∘L
      L' ∘L (ContinuousLinearMap.id ℝ Λ).prodMap (hs.pullJets F.theory.bundle)) := by
  intro l J w hJ
  have hp := hs.increasesAtMost_proj T
  set L := (T.increasesAtMost_lift.compLp (ImaginaryForm 4)).prodMap (.id ℝ Φ) ∘L
    L' ∘L (ContinuousLinearMap.id ℝ Λ).prodMap (hs.pullJets F.theory.bundle)
  have h2 := hL' l (hs.pullJets F.theory.bundle J) (w ∘ proj) (hs.isJet_pullJets hJ)
  have hA (t : ℝ) : F.IsConnection (z.2 + t • fun x => toForm (w x)) :=
    hz.add ((QuaternionBundle.isConnection_toForm hJ.isSmooth).const_smul t)
  have h3 (t : ℝ) (y : Cover I M) : P.sliceEquation z (t • (l, fun x => toForm (w x))) (proj y) =
      P'.sliceEquation (z.1, z.2 ∘ proj) (t • (l, fun y => toForm (w (proj y)))) y := by
    refine congrArg₂ (· + ·) ?_ ?_
    · exact (congrFun (h.equation_comp (z := z + t • (l, fun x => toForm (w x))) (hA t)) y).symm
    · rw [h.metric_eq]
      exact (QuaternionBundle.fixing_comp_proj (P.metric z.1) (A := z.2)
        ((QuaternionBundle.isConnection_toForm hJ.isSmooth).const_smul t).1).symm
  refine ⟨T.ae_volume_iff.2 ?_, ?_⟩
  · filter_upwards [h2.1, hp.coeFn_compLp (L (l, J)).1] with y h4 h5
    have h6 : (L' (l, hs.pullJets F.theory.bundle J)).1 y = (L (l, J)).1 (proj y) := by
      rw [← h.compLp_linearization hs hz hL' (l, J)]
      exact h5
    exact ((congrArg (fun p => HasDerivAt _ (toForm p) 0) h6).mp h4).congr_of_eventuallyEq
      (.of_forall fun t => h3 t y)
  · exact h2.2.congr_of_eventuallyEq (.of_forall fun t => (h.condition_comp _ (hA t)).symm)

omit [T2Space M] in
/-- **A solution over a quotient is regular** if it is regular over the manifold. -/
theorem isRegular (hP : P'.IsRegular (z.1, z.2 ∘ proj)) : P.IsRegular z := by
  have := hs.t2Space
  obtain ⟨_, hL, e, rfl⟩ := hP
  set pull := hs.pullJets F.theory.bundle
  set push := hs.pushJets F.theory.bundle
  have hp := hs.increasesAtMost_proj T
  have hl := T.increasesAtMost_lift
  have h1 (l : Λ) (J : F.theory.bundle.jets) : hp.compLp (ImaginaryForm 4)
      (hl.compLp (ImaginaryForm 4) (e (l, pull J)).1) = (e (l, pull J)).1 :=
    h.compLp_linearization hs hz hL (l, J)
  let L : Λ × F.theory.bundle.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ :=
    (hl.compLp (ImaginaryForm 4)).prodMap (.id ℝ Φ) ∘L e.toContinuousLinearMap ∘L
      (ContinuousLinearMap.id ℝ Λ).prodMap pull
  let R : Lp (ImaginaryForm 4) 2 T.volume × Φ →L[ℝ] Λ × F.theory.bundle.jets :=
    (ContinuousLinearMap.id ℝ Λ).prodMap push ∘L e.symm.toContinuousLinearMap ∘L
      (hp.compLp (ImaginaryForm 4)).prodMap (.id ℝ Φ)
  refine ⟨L, h.isLinearization hs hz hL, .equivOfInverse L R (fun x => ?_) (fun y => ?_), rfl⟩
  · have h2 : (hp.compLp (ImaginaryForm 4) (L x).1, (L x).2) = e (x.1, pull x.2) :=
      Prod.ext (h1 x.1 x.2) rfl
    have h3 : R (L x) = ((e.symm (hp.compLp (ImaginaryForm 4) (L x).1, (L x).2)).1,
      push (e.symm (hp.compLp (ImaginaryForm 4) (L x).1, (L x).2)).2) := rfl
    rw [h3, h2, e.symm_apply_apply]
    exact Prod.ext rfl (hs.pushJets_pullJets x.2)
  · set x := e.symm (hp.compLp (ImaginaryForm 4) y.1, y.2)
    have h2 : e (x.1, x.2) = (hp.compLp (ImaginaryForm 4) y.1, y.2) := e.apply_symm_apply _
    have h3 : pull (push x.2) = x.2 := hs.pullJets_pushJets fun m hm => by
      have h3 := h.linearization_moveJets hs hz hL hm x.1 x.2
      have h4 : e (x.1, hs.moveJets F.theory.bundle hm x.2) = e (x.1, x.2) := by
        refine h3.trans (Eq.trans ?_ h2.symm)
        refine (congrArg (fun p => ((hs.increasesAtMost_move T hm).compLp (ImaginaryForm 4) p.1,
          p.2)) h2).trans ?_
        exact Prod.ext (hs.compLp_move_compLp_proj T hm y.1) rfl
      exact congrArg Prod.snd (e.injective h4)
    have h4 : L (R y) = (hl.compLp (ImaginaryForm 4) (e (x.1, pull (push x.2))).1,
      (e (x.1, pull (push x.2))).2) := rfl
    rw [h4, h3, h2]
    exact Prod.ext (hs.compLp_lift_compLp_proj T y.1) rfl

end Problem.IsBelow

end FurtherProofs.Orbifold
