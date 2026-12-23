/-
Cylinders whose incoming end is turned by a diffeomorphism.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Bend

/-!
# Mapping cylinders

Let `e` and `e'` be two diffeomorphisms from `K` to `N` which reverse the orientation.  Join the
bordism with two outgoing ends for `e` and the one with two incoming ends for `e'` along `K`.  The
result is the cylinder over `N`, whose incoming end is turned by the difference of `e` and `e'`.

## Main definition

* `FurtherProofs.InstantonKnot.SliceIso.mappingCylinder`: this cylinder.

## Main results

* `FurtherProofs.InstantonKnot.SliceIso.isComposite_mappingCylinder`: it is cut into the two
  bordisms.
* `FurtherProofs.InstantonKnot.LineData.isIsomorphism`: bordisms on the line with the same ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {K N : FloerSlice}

/-- A change of the time and an isomorphism of the slices. -/
theorem LineData.agreesAlong_prod {N' : FloerSlice} {ι κ ι' κ' : Type} {A : ι → FloerSlice}
    {B : κ → FloerSlice} {A' : ι' → FloerSlice} {B' : κ' → FloerSlice} (X' : LineData N A' B')
    (X : LineData N' A B) {ψ : SliceIso N N'} (hψ : ψ.HasSign true) {τ : OpenPartialHomeomorph ℝ ℝ}
    (hτ : ContDiffOn ℝ ∞ τ τ.source) (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target)
    (hm : StrictMonoOn τ τ.source)
    (h : ∀ t ∈ τ.source, ∀ y, (ψ.turn y).trans (X.turn (τ t, ψ.map y)) = X'.turn (t, y)) :
    X'.toBordism.bundle.AgreesAlong X.toBordism.bundle.toMetricBundle
      (τ.prod ψ.map.toHomeomorph.toOpenPartialHomeomorph) := by
  have h1 := N.isPositive_lineFrame.symm.trans <| hψ.isPositive_prod hτ hτ' fun t ht =>
    (one_mul (deriv τ t)).ge.trans_lt' (deriv_pos_of_strictMonoOn hm hτ hτ' ht)
  simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h1
  refine ⟨h1, ((ψ.isCovered.prod τ).regauge_regauge _ _ _ _ _ _).congr fun x hx => ?_⟩
  exact ((congrArg (X'.turn x).symm.trans (h x.1 hx.1 x.2)).trans
    (LinearIsometryEquiv.symm_trans_self _)).symm

/-- Two bordisms on the line are isomorphic if their ends are the same. -/
theorem LineData.isIsomorphism {ι κ : Type} {A : ι → FloerSlice} {B : κ → FloerSlice}
    {X X' : LineData N A B} (ht : X.time = X'.time) (hs : X.side = X'.side)
    (hi : X.incoming = X'.incoming) (ho : X.outgoing = X'.outgoing) :
    X.toBordism.IsIsomorphism X'.toBordism (.refl (ℝ × N.Space))
      fun x => (X.turn x).symm.trans (X'.turn x) := by
  have key {K : FloerSlice} {f : SliceIso K N} {x : ℝ × N.Space} {y : K.Space}
      (h : ∀ p, X.turn x (f.turn y p) = p) (h' : ∀ p, X'.turn x (f.turn y p) = p) :
      (X.turn x).symm.trans (X'.turn x) = .refl ℝ ℍ[ℝ] :=
    LinearIsometryEquiv.ext fun p =>
      (congrArg (X'.turn x) ((X.turn x).injective (by simp [h]))).trans (h' p)
  have hmul (x : ℝ × N.Space) (p q : ℍ[ℝ]) :
      (X.turn x).symm (p * q) = (X.turn x).symm p * (X.turn x).symm q :=
    (X.turn x).injective (by simp [X.turn_mul])
  have h1 := N.isPositive_prod (τ := .refl ℝ) contDiff_id.contDiffOn contDiff_id.contDiffOn
    (strictMono_id.strictMonoOn _)
  have h2 := X.isCovered X' (.refl ℝ)
  rw [OpenPartialHomeomorph.refl_prod_refl] at h1 h2
  refine ⟨rfl, rfl, h1, fun x p q => (congrArg (X'.turn x) (hmul x p q)).trans (X'.turn_mul x _ _),
    h2, fun i => ⟨0, fun p hp => ⟨?_, ?_⟩⟩, fun k => ⟨0, fun p hp => ⟨?_, ?_⟩⟩⟩
  · show X.incomingMap i p = X'.incomingMap i p
    rw [incomingMap, incomingMap, ht, hs, hi]
  · refine key (fun q => X.turn_incoming i p.1 p.2 q (by simpa using hp)) fun q => ?_
    have h3 := X'.turn_incoming i p.1 p.2 q (by simpa using hp)
    rwa [← ht, ← hs, ← hi] at h3
  · show X.outgoingMap k p = X'.outgoingMap k p
    rw [outgoingMap, outgoingMap, ht, hs, ho]
  · refine key (fun q => X.turn_outgoing k p.1 p.2 q hp) fun q => ?_
    have h3 := X'.turn_outgoing k p.1 p.2 q hp
    rwa [← ht, ← hs, ← ho] at h3

namespace SliceIso

theorem HasSign.trans_false {L : FloerSlice} {e : SliceIso K N} {e' : SliceIso N L}
    (h : e.HasSign false) (h' : e'.HasSign false) : (e.trans e').HasSign true := fun y => by
  obtain ⟨A, hA, hA'⟩ := h y
  obtain ⟨B, hB, hB'⟩ := h' (e.map y)
  refine ⟨A * B, ?_, fun i => ?_⟩
  · simp only [sideSign, cond_true, cond_false, neg_mul, one_mul, neg_pos] at hA hB ⊢
    rw [Matrix.det_mul]
    exact mul_pos_of_neg_of_neg hA hB
  · have h1 := mfderiv_comp y (e'.map.contMDiff.mdifferentiableAt (x := e.map y) (by simp))
      (e.map.contMDiff.mdifferentiableAt (x := y) (by simp))
    refine (congrArg (fun L' : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) (e'.map (e.map y)) =>
      L' (K.frame.frame i y)) h1).trans ?_
    refine (congrArg (mfderiv (𝓡 3) (𝓡 3) e'.map (e.map y)) (hA' i)).trans ?_
    rw [map_sum, sum_mul_smul]
    exact Finset.sum_congr rfl fun m _ => (map_smul _ _ _).trans (congrArg (_ • ·) (hB' m))

theorem ext_of_eq {e e' : SliceIso K N} (h : e.map = e'.map) (h' : e.turn = e'.turn) : e = e' := by
  cases e
  cases e'
  cases h
  cases h'
  rfl

theorem trans_symm_trans {L : FloerSlice} (e : SliceIso K N) (f : SliceIso N L) :
    (e.trans f).symm.trans e = f.symm :=
  ext_of_eq (Diffeomorph.ext fun y => e.map.apply_symm_apply (f.map.symm y)) <| funext fun y =>
    LinearIsometryEquiv.ext fun p => ((e.turn _).apply_symm_apply _).trans <|
      congrArg (fun z => (f.turn z).symm p) (e.map.apply_symm_apply (f.map.symm y))

variable (e e' : SliceIso K N)

open Classical in
/-- The identifications of the fibres over the mapping cylinder. -/
def cylinderTurn (x : ℝ × N.Space) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  if x.1 ≤ -1 then (e'.symm.trans e).back univ x else e.back (Iio 1) x

theorem cylinderTurn_of_le {x : ℝ × N.Space} (h : x.1 ≤ -1) :
    e.cylinderTurn e' x = (e'.symm.trans e).back univ x := if_pos h

theorem cylinderTurn_of_lt {x : ℝ × N.Space} (h : -1 < x.1) :
    e.cylinderTurn e' x = e.back (Iio 1) x := if_neg h.not_ge

variable (he : e.HasSign false) (he' : e'.HasSign false)

/-- The cylinder over `N` whose incoming end is turned by the difference of `e'` and `e`. -/
def mappingCylinder : LineData N (Sum.elim noSlice fun _ : Unit => N)
    (Sum.elim (fun _ : Unit => N) noSlice) where
  time := .shift 1 zero_le_one
  side := e.middle.side
  incoming := Sum.rec (fun k => k.elim) fun _ => e'.symm.trans e
  outgoing := Sum.rec (fun _ => refl N) fun k => k.elim
  hasSign_incoming := Sum.rec (fun k => k.elim) fun _ => he'.symm.trans_false he
  hasSign_outgoing := Sum.rec (fun _ => hasSign_refl N) fun k => k.elim
  turn := e.cylinderTurn e'
  turn_mul x p q := by
    rcases le_or_gt x.1 (-1) with h | h
    · rw [cylinderTurn_of_le _ _ h, back_mul]
    · rw [cylinderTurn_of_lt _ _ h, back_mul]
  measurable_turn p := by
    classical
    borelize (ℝ × N.Space) ℍ[ℝ]
    have h1 : MeasurableSet {x : ℝ × N.Space | x.1 ≤ -1} :=
      (isClosed_le continuous_fst continuous_const).measurableSet
    have h2 : (fun x => (e.cylinderTurn e' x).symm p) = fun x : ℝ × N.Space =>
        if x.1 ≤ -1 then ((e'.symm.trans e).back univ x).symm p else (e.back (Iio 1) x).symm p :=
      funext fun x => by
        rcases le_or_gt x.1 (-1) with h | h
        · rw [cylinderTurn_of_le _ _ h, if_pos h]
        · rw [cylinderTurn_of_lt _ _ h, if_neg h.not_ge]
    rw [h2]
    exact Measurable.ite h1 ((e'.symm.trans e).measurable_back _ .univ p)
      (e.measurable_back _ measurableSet_Iio p)
  turn_incoming := by
    rintro (k | _) t y p ht
    · exact k.elim
    · have h1 : -(1 + -t) ≤ -1 := by linarith
      exact (DFunLike.congr_fun (cylinderTurn_of_le e e' (x := (_, _)) h1) _).trans
        (back_turn _ _ (mem_univ _) y p)
  turn_outgoing := by
    rintro (_ | k) t y p ht
    · have h1 : -1 < 1 + t := by linarith
      refine (DFunLike.congr_fun (cylinderTurn_of_lt e e' (x := (_, _)) h1) p).trans
        (DFunLike.congr_fun (e.back_of_notMem _ fun h => ?_) p)
      have h2 : 1 + t < 1 := h
      linarith
    · exact k.elim

/-- **The mapping cylinder** is cut into the bordism with two outgoing ends for `e` and the one with
two incoming ends for `e'`. -/
theorem isComposite_mappingCylinder : (e.mappingCylinder e' he he').toBordism.IsComposite
    (e.coevaluation he).toBordism (e'.evaluation he').toBordism (positiveLine.prod (.refl N.Space))
      (negativeLine.prod (e'.symm.trans e).map.toHomeomorph.toOpenPartialHomeomorph)
        (fun _ => e.neck) fun k => k.elim where
  source_left := univ_prod_univ
  source_right := univ_prod_univ
  agreesAlong_left := (e.coevaluation he).agreesAlong (e.mappingCylinder e' he he')
    contDiff_positiveLine.contDiffOn contDiffOn_positiveLine_symm
    (strictMono_positiveLine.strictMonoOn _) fun t _ y =>
      (cylinderTurn_of_lt e e' (x := (_, _)) (neg_one_lt_zero.trans (positiveLine_pos t))).trans
        (e.back_congr _ positiveLine_lt_one_iff y)
  agreesAlong_right := (e'.evaluation he').agreesAlong_prod (e.mappingCylinder e' he he')
    (he'.symm.trans_false he) (contDiff_positiveLine.comp contDiff_neg).neg.contDiffOn (by
      rw [target_negativeLine]
      exact (contDiffOn_positiveLine_symm.comp contDiff_neg.contDiffOn fun v (hv : v < 0) =>
        show 0 < -v from neg_pos.2 hv).neg)
    (fun u _ v _ h => neg_lt_neg (strictMono_positiveLine (neg_lt_neg h))) fun t _ y => by
      have h1 : -1 < -positiveLine (-t) ↔ 0 < t :=
        neg_lt_neg_iff.trans (positiveLine_lt_one_iff.trans neg_lt_zero)
      refine LinearIsometryEquiv.ext fun p => ?_
      rcases lt_or_ge 0 t with ht | ht
      · refine (DFunLike.congr_fun (cylinderTurn_of_lt e e' (x := (_, _)) (h1.2 ht)) _).trans ?_
        refine (e.back_turn _ ?_ (e'.map.symm y) _).trans
          (DFunLike.congr_fun (e'.back_of_mem (Ioi 0) (x := (t, y)) ht) p).symm
        exact (neg_lt_zero.2 (positiveLine_pos _)).trans one_pos
      · refine (DFunLike.congr_fun (cylinderTurn_of_le e e' (x := (_, _)) (not_lt.1 fun h =>
          ht.not_gt (h1.1 h))) _).trans ?_
        exact (back_turn _ _ (mem_univ _) y p).trans
          (DFunLike.congr_fun (e'.back_of_notMem (Ioi 0) (x := (t, y)) ht.not_gt) p).symm
  disjoint := by
    refine disjoint_left.2 fun q hq hq' => ?_
    have h1 : 0 < q.1 := hq.1
    have h2 : 0 < -q.1 := hq'.1
    linarith
  isNeck _ :=
    { source_eq := congrArg (fun s => s ×ˢ univ) (univ_inter (Ioo (-1 : ℝ) 1))
      agreesAlong := he.agreesAlong (hmul := (e.mappingCylinder e' he he').turn_mul)
        (hR := (e.mappingCylinder e' he he').measurable_turn)
        contDiff_neg.contDiffOn contDiff_neg.contDiffOn (fun t _ => by
          show 0 < -1 * deriv (fun t : ℝ => -t) t
          simp) fun t ht y p =>
            (DFunLike.congr_fun (cylinderTurn_of_lt e e' (x := (_, _)) (neg_lt_neg ht.2.2)) _).trans
              (e.back_turn _ (neg_lt.1 ht.2.1) y p)
      apply_neg t y ht ht' := Prod.ext (by
        show - -t = positiveLine (-EndTime.half.time (1 / t - 1))
        rw [positiveLine_neg, EndTime.positiveLine_half (sub_pos.2 (one_lt_one_div ht ht'))]
        simp) rfl
      apply_pos t y ht ht' := Prod.ext (by
        show -t = -positiveLine (-EndTime.half.time (-(1 - 1 / t)))
        rw [neg_sub, positiveLine_neg,
          EndTime.positiveLine_half (sub_pos.2 (one_lt_one_div ht ht'))]
        simp) (congrArg e.map (e'.map.symm_apply_apply y)).symm }
  isNeck' k := k.elim
  disjoint_neck := by
    rintro (_ | k) (_ | k') h
    exacts [(h rfl).elim, k'.elim, k.elim, k.elim]
  compl_eq := by
    ext q
    constructor
    · intro h
      have h1 : ¬0 < q.1 := fun h' => h (.inl ⟨h', trivial⟩)
      have h2 : ¬0 < -q.1 := fun h' => h (.inr ⟨h', trivial⟩)
      exact .inl (mem_iUnion.2 ⟨(), e.map.symm q.2, Prod.ext (show -0 = q.1 by linarith)
        (e.map.apply_symm_apply q.2)⟩)
    · rintro (h | h)
      · obtain ⟨-, y, rfl⟩ := mem_iUnion.1 h
        rintro (h | h)
        · exact lt_irrefl (0 : ℝ) (by simpa using show (0 : ℝ) < -0 from h.1)
        · exact lt_irrefl (0 : ℝ) (by simpa using show (0 : ℝ) < - -0 from h.1)
      · obtain ⟨k, -⟩ := mem_iUnion.1 h
        exact k.elim
  incoming_inl k := k.elim
  incoming_inr _ p hp := Prod.ext (by
    show -(1 + -p.1) = -positiveLine (- -EndTime.half.time (-p.1))
    rw [neg_neg, EndTime.positiveLine_half (neg_pos.2 hp)]) rfl
  outgoing_inl _ p hp := Prod.ext (EndTime.positiveLine_half hp).symm rfl
  outgoing_inr k := k.elim

end SliceIso

end FurtherProofs.InstantonKnot
