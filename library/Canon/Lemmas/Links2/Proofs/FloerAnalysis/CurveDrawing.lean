import Canon.Lemmas.FurtherTheory.IntersectionNumber
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.Links2.Proofs.CombinatorialMap.CurveMap
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.CurvePairs
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.DomainCorners
import Canon.Lemmas.Surface.CircleIntersection
import Canon.Published2.CurveMap.Drawing

/-!
# The combinatorial map of two families of curves

The proofs about nice diagrams read the darts of two crossing families of closed curves on a Riemann
surface off a straight chart at every crossing, `FloerAnalysis.Cells.CurvePair.dartMap`.  The
official `Published2.CurveMap.Drawing` says what it means that a combinatorial map is that of given
smooth circles on a compact surface.  The maps with such a drawing are exactly those isomorphic to
the dart map of the proofs, if the surface is compact and the curves are smooth.

## Main results

* `Published2.Links.CurveDrawing.nonempty_drawing_iff`
* `Published2.Links.CurveDrawing.nonempty_drawing_ofDartMap`
-/

open Set Module HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Cells
open scoped Manifold ContDiff ComplexConjugate

namespace Published2.Links.CurveDrawing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}

/-- The sign of a crossing of two smooth circles on a Riemann surface is that of the area spanned by
their velocities. -/
theorem intersectionSign_eq_sign_velocity (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {c c' : Circle → S} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hc' : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c')
    {s t : Circle} (h : c s = c' t) :
    Manifold.intersectionSign Surface.circleOrientation Surface.circleOrientation o c c' s t =
      SignType.sign (conj (velocity c s) * velocity c' t).im := by
  have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1)) + finrank ℝ (EuclideanSpace ℝ (Fin 1)) =
      finrank ℝ ℂ := by rw [h1, Complex.finrank_real_complex]
  rw [FurtherTheory.intersectionSign_eq_sign_det Surface.circleOrientation
    Surface.circleOrientation o hdim h
    (bA := (Surface.circleFrame s).reindex (finCongr h1.symm)) rfl
    (bB := (Surface.circleFrame t).reindex (finCongr h1.symm)) rfl (ho _).symm, ← Basis.det_apply,
    Basis.det_reindex]
  have e : FurtherTheory.imageFamily (𝓡 1) (𝓡 1) 𝓘(ℝ, ℂ) hdim c c' s t
      ((Surface.circleFrame s).reindex (finCongr h1.symm))
      ((Surface.circleFrame t).reindex (finCongr h1.symm)) ∘
        finCongr Complex.finrank_real_complex.symm = ![velocity c s, velocity c' t] := by
    funext i
    show FurtherTheory.imageFamily (𝓡 1) (𝓡 1) 𝓘(ℝ, ℂ) hdim c c' s t _ _
      (i.cast Complex.finrank_real_complex.symm) = _
    unfold FurtherTheory.imageFamily
    fin_cases i
    · refine (congrArg _ (Fin.ext rfl : _ = Fin.castAdd _ (Fin.cast h1.symm 0))).trans
        ((Fin.append_left _ _ _).trans ?_)
      exact (congrArg (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) c s) ((Basis.reindex_apply _ _ _).trans
        (Surface.circleFrame_apply s _))).trans (Heegaard.mfderiv_circleTangent hc s)
    · refine (congrArg _ (Fin.ext (by simp) : _ = Fin.natAdd _ (Fin.cast h1.symm 0))).trans
        ((Fin.append_right _ _ _).trans ?_)
      exact (congrArg (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) c' t) ((Basis.reindex_apply _ _ _).trans
        (Surface.circleFrame_apply t _))).trans (Heegaard.mfderiv_circleTangent hc' t)
  refine (congrArg (fun v => (SignType.sign (Complex.basisOneI.det v) : ℤ)) e).trans ?_
  rw [Basis.det_apply, Matrix.det_fin_two]
  congr 2
  simp [Basis.toMatrix_apply, Complex.coe_basisOneI_repr]
  ring

variable {d : ℕ} (P : CurvePair S d)

/-- The sign of a direction along a curve. -/
def unitOf (v : Bool) : ℤˣ := bif v then 1 else -1

/-- It is the sign used in the proofs. -/
theorem coe_unitOf (v : Bool) : ((unitOf v : ℤ) : ℝ) = sgn v := by
  cases v <;> simp [unitOf]

/-- The directions are determined by their signs. -/
theorem unitOf_injective : Function.Injective unitOf := by decide

/-- The sign of the area spanned by two vectors, from that spanned by multiples of them. -/
theorem sign_eq_unitOf_mul {r : ℝ} (hr : 0 < r) {a b : Bool} {v w : ℂ}
    (h : 0 < (conj ((r * sgn a) • v) * ((r * sgn b) • w)).im) :
    (SignType.sign (conj v * w).im : ℤ) = unitOf a * unitOf b := by
  have e : (conj ((r * sgn a) • v) * ((r * sgn b) • w)).im =
      r ^ 2 * (sgn a * sgn b * (conj v * w).im) := by
    simp
    ring
  rw [e] at h
  have h' := pos_of_mul_pos_right h (by positivity)
  generalize (conj v * w).im = x at h' ⊢
  have hx : 0 < x ∧ a = b ∨ x < 0 ∧ a = !b := by cases a <;> cases b <;> simpa using h'
  obtain ⟨hx, rfl⟩ | ⟨hx, rfl⟩ := hx
  · cases a <;> simp [sign_pos hx, unitOf]
  · cases b <;> simp [sign_neg hx, unitOf]

/-- The circle `i` of the family `c`; the second family of the proofs comes first. -/
def circleOf (c : Bool) (i : Fin d) : Fin d ⊕ Fin d := bif c then .inl i else .inr i

omit [RiemannSurface S] in
/-- The circle with this name. -/
theorem elim_circleOf (c : Bool) (i : Fin d) :
    Sum.elim (P.curve true) (P.curve false) (circleOf c i) = P.curve c i := by
  cases c <;> rfl

/-- In the frame at its crossing a dart moves in its own direction. -/
theorem exists_velocity_eq (p : P.Crossing) : ∃ L : ℂ →L[ℝ] ℂ, 0 < L.det ∧
    ∀ j, L (dir j) = ((P.frame p).radius * sgn (P.forward (p, j)) : ℝ) •
      velocity (P.curve (P.family (p, j)) (P.curveIndex (p, j)))
        (Circle.exp (P.angleOf (p, j))) := by
  obtain ⟨L, hL, hdet⟩ := Domains.exists_hasFDerivAt_frame P p
  refine ⟨L, hdet, fun j => ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => chartAt ℂ (p : S) ((P.frame p).chart.symm ((s : ℂ) * dir j)))
      (L (dir j)) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * dir j) (dir j) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (dir j)
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hL) h2
  set c := P.family (p, j)
  set θ := P.angleOf (p, j)
  have h3 : HasDerivAt (fun s : ℝ => θ + (P.frame p).radius * (sgn (P.forward (p, j)) * s))
      ((P.frame p).radius * sgn (P.forward (p, j))) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (sgn (P.forward (p, j)))).const_mul
      (P.frame p).radius).const_add θ
  have h4 := HasDerivAt.scomp (0 : ℝ) (h' := _)
    (by simpa using hasDerivAt_velocity ((P.isCurveFamily c).contMDiff (P.curveIndex (p, j))) θ) h3
  refine h1.unique (h4.congr_of_eventuallyEq ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
  rw [(P.frame p).symm_dir j s (by simpa using hs)]
  exact congrArg (fun q => chartAt ℂ q _) (P.path_angleOf (p, j)).symm

/-- The circle, the start and the direction of a dart. -/
noncomputable def data (p : P.Dart) : (Fin d ⊕ Fin d) × Circle × ℤˣ :=
  (circleOf (P.family p) (P.curveIndex p), Circle.exp (P.angleOf p), unitOf (P.forward p))

/-- A dart starts at its crossing. -/
theorem elim_data (p : P.Dart) :
    Sum.elim (P.curve true) (P.curve false) (data P p).1 (data P p).2.1 = (p.1 : S) :=
  (congrFun (elim_circleOf P _ _) _).trans (P.path_angleOf p)

/-- The second family of the proofs comes first. -/
theorem isLeft_data (p : P.Dart) : (data P p).1.isLeft = P.family p := by
  simp only [data]
  cases P.family p <;> rfl

/-- Circle, start and direction determine a dart. -/
theorem data_injective : Function.Injective (data P) := fun p q h => by
  refine P.dart_ext ?_ ?_ (unitOf_injective (congrArg (fun x => x.2.2) h))
  · rw [← elim_data, h, elim_data]
  · rw [← isLeft_data, h, isLeft_data]

omit [RiemannSurface S] in
/-- A common point of two circles of different families is a crossing. -/
theorem mem_crossings {i j : Fin d} {s t : Circle} (h : P.curve true i s = P.curve false j t) :
    P.curve true i s ∈ P.crossings :=
  ⟨h ▸ mem_iUnion.2 ⟨j, mem_range_self _⟩, mem_iUnion.2 ⟨i, mem_range_self _⟩⟩

/-- The darts of one family at a crossing start on the same circle. -/
theorem data_eq {p q : P.Dart} (h : (p.1 : S) = q.1) (hc : P.family p = P.family q) :
    (data P p).1 = (data P q).1 ∧ (data P p).2.1 = (data P q).2.1 := by
  rw [← P.path_angleOf p, ← P.path_angleOf q, hc] at h
  obtain ⟨h1, h2⟩ := P.eq_of_path_eq h
  exact ⟨by simp only [data, hc, h1], h2⟩

/-- At a crossing darts start in both directions of both circles. -/
theorem exists_data_eq {x : Fin d ⊕ Fin d} {s : Circle}
    (h : Sum.elim (P.curve true) (P.curve false) x s ∈ P.crossings) (ε : ℤˣ) :
    ∃ p, data P p = (x, s, ε) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨v, rfl⟩ : ∃ v, unitOf v = ε := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  obtain ⟨c, i, rfl⟩ : ∃ c i, circleOf c i = x := by
    rcases x with i | i
    exacts [⟨true, i, rfl⟩, ⟨false, i, rfl⟩]
  rw [elim_circleOf] at h
  obtain ⟨h1, h2, h3, h4⟩ := P.endAt_spec c i θ v h
  exact ⟨P.endAt c i θ v h, by simp only [data, h1, h2, h3, h4]⟩

/-- At a crossing the directions of a dart and of the next one are a positive frame. -/
theorem intersectionSign_rot (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hP : ∀ c i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (P.curve c i)) (e : P.Dart) :
    Manifold.intersectionSign Surface.circleOrientation Surface.circleOrientation o
      (Sum.elim (P.curve true) (P.curve false) (data P e).1)
      (Sum.elim (P.curve true) (P.curve false) (data P (P.dartMap.rot e)).1)
      (data P e).2.1 (data P (P.dartMap.rot e)).2.1 =
        (data P e).2.2 * (data P (P.dartMap.rot e)).2.2 := by
  obtain ⟨p, j⟩ := e
  simp only [data, elim_circleOf, P.dartMap_rot]
  rw [intersectionSign_eq_sign_velocity ho (hP _ _) (hP _ _)
    ((P.path_angleOf (p, j)).trans (P.path_angleOf (p, j + 1)).symm)]
  obtain ⟨L, hdet, hL⟩ := exists_velocity_eq P p
  have h := im_conj_mul_map L (dir j) (dir (j + 1))
  rw [hL, hL, dir_add_one, mul_left_comm, conj_dir_mul_dir, CodeOrientation.area_eq_det] at h
  exact sign_eq_unitOf_mul (P.frame p).radius_pos (h.symm ▸ mul_pos hdet (by simp))

/-- The point at the distance `u` on the way of a dart. -/
theorem elim_data_mul_exp (e : P.Dart) (u : ℝ) : Sum.elim (P.curve true) (P.curve false)
    (data P e).1 ((data P e).2.1 * Circle.exp ((data P e).2.2 * u)) =
      P.path (P.family e) (P.curveIndex e) (P.angleOf e + sgn (P.forward e) * u) := by
  simp only [data, elim_circleOf, coe_unitOf, ← Circle.exp_add]
  rfl

/-- The other end of an edge lies on the same circle, and the dart there runs back. -/
theorem data_flip (e : P.Dart) : data P (P.dartMap.flip e) = ((data P e).1,
    (data P e).2.1 * Circle.exp ((data P e).2.2 * P.len e), -(data P e).2.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := P.flipDart_spec e
  simp only [P.dartMap_flip, data, h1, h2, h3, h4, coe_unitOf, ← Circle.exp_add, Prod.mk.injEq,
    true_and]
  exact ⟨rfl, by cases P.forward e <;> rfl⟩

variable {D V A F : Type*} [Finite D] {M : Published2.CurveMap D V A F}

/-- A combinatorial map that is isomorphic to the dart map of the proofs is that of the circles. -/
theorem nonempty_drawing [CompactSpace S] (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hP : ∀ c i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (P.curve c i)) (e : D ≃ P.Dart)
    (hr : ∀ d, e (M.rot d) = P.dartMap.rot (e d)) (hf : ∀ d, e (M.flip d) = P.dartMap.flip (e d))
    (hc : ∀ d, M.edge d ∈ M.first ↔ P.dartMap.colour (e d) = true) :
    Nonempty (M.Drawing o (P.curve true) (P.curve false)) := by
  have hT := (CurvePair.isSuturedDiagram_iff (o := o).2
    ⟨inferInstance, hP false, hP true, P, rfl, rfl⟩).1
  refine ⟨{
    isSuturedDiagram := ⟨hT.1, hT.2, hT.4, hT.3, hT.6, hT.5, hT.8, hT.7⟩
    circle := fun d => (data P (e d)).1
    start := fun d => (data P (e d)).2.1
    sign := fun d => (data P (e d)).2.2
    injective := (data_injective P).comp e.injective
    exists_dart := fun i j s t h ε => ?_
    rot := fun d => ?_
    flip := fun d => ?_
    isLeft_circle := fun d => ?_ }⟩
  · have hx : P.curve true i s ∈ P.crossings := mem_crossings P h
    have hy : P.curve false j t ∈ P.crossings := h ▸ hx
    obtain ⟨p, hp⟩ := exists_data_eq P (x := .inl i) hx ε
    obtain ⟨q, hq⟩ := exists_data_eq P (x := .inr j) hy ε
    exact ⟨⟨e.symm p, by simp [hp]⟩, ⟨e.symm q, by simp [hq]⟩⟩
  · rw [hr]
    exact intersectionSign_rot P ho hP (e d)
  · obtain ⟨h1, -, h2⟩ := P.len_spec (e d)
    rw [hf, data_flip]
    refine ⟨P.len (e d), h1, rfl, rfl, rfl, fun u hu d' hd hs => h2 u hu ?_⟩
    rw [← elim_data_mul_exp, ← hd, ← hs, elim_data]
    exact (e d').1.2
  · rw [hc, P.dartMap_colour, isLeft_data]

/-- The combinatorial map of the circles is isomorphic to the dart map of the proofs. -/
theorem exists_equiv_of_drawing (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hP : ∀ c i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (P.curve c i))
    (Δ : M.Drawing o (P.curve true) (P.curve false)) : ∃ e : D ≃ P.Dart,
      (∀ d, e (M.rot d) = P.dartMap.rot (e d)) ∧ (∀ d, e (M.flip d) = P.dartMap.flip (e d)) ∧
        ∀ d, M.edge d ∈ M.first ↔ P.dartMap.colour (e d) = true := by
  have hleft (d : D) : (Δ.circle (M.rot d)).isLeft ↔ ¬ (Δ.circle d).isLeft := by
    rw [Δ.isLeft_circle, Δ.isLeft_circle, M.edge_rot_mem_iff]
  have hpoint (d : D) : Sum.elim (P.curve true) (P.curve false) (Δ.circle d) (Δ.start d) =
      Sum.elim (P.curve true) (P.curve false) (Δ.circle (M.rot d)) (Δ.start (M.rot d)) := by
    by_contra hne
    have h := Δ.rot d
    rw [Manifold.intersectionSign_of_ne hne, ← Units.val_mul] at h
    exact Units.ne_zero _ h.symm
  have hmem (d : D) :
      Sum.elim (P.curve true) (P.curve false) (Δ.circle d) (Δ.start d) ∈ P.crossings := by
    have h1 := hpoint d
    have h2 := hleft d
    generalize Δ.circle d = x at h1 h2 ⊢
    generalize Δ.circle (M.rot d) = y at h1 h2
    rcases x with i | i <;> rcases y with j | j <;> simp at h2
    · exact mem_crossings P h1
    · exact Set.mem_of_eq_of_mem h1 (mem_crossings P h1.symm)
  have hex {x s} (h : Sum.elim (P.curve true) (P.curve false) x s ∈ P.crossings) (ε : ℤˣ) :
      ∃ d, (Δ.circle d, Δ.start d, Δ.sign d) = (x, s, ε) := by
    rcases x with i | j
    · obtain ⟨j, θ, hj⟩ := P.exists_path_eq h.1
      obtain ⟨⟨d, h1, h2, h3⟩, -⟩ := Δ.exists_dart i j s _ hj.symm ε
      exact ⟨d, by rw [h1, h2, h3]⟩
    · obtain ⟨i, θ, hi⟩ := P.exists_path_eq h.2
      obtain ⟨-, d, h1, h2, h3⟩ := Δ.exists_dart i j _ s hi ε
      exact ⟨d, by rw [h1, h2, h3]⟩
  choose f hf using fun d => exists_data_eq P (hmem d) (Δ.sign d)
  have hfam (d : D) : P.family (f d) = (Δ.circle d).isLeft := by
    rw [← isLeft_data, hf]
  have hinj : Function.Injective f := fun d d' h => Δ.injective ((hf d).symm.trans (h ▸ hf d'))
  have hsurj : Function.Surjective f := fun p => by
    obtain ⟨d, hd⟩ := hex (Set.mem_of_eq_of_mem (elim_data P p) p.1.2) (data P p).2.2
    exact ⟨d, data_injective P ((hf d).trans hd)⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun d => ?_, fun d => ?_, fun d => ?_⟩
  · change f (M.rot d) = P.dartMap.rot (f d)
    obtain ⟨h1, h2⟩ := data_eq P (p := f (M.rot d)) (q := P.dartMap.rot (f d)) (by
      rw [← elim_data, hf]
      refine (hpoint d).symm.trans ?_
      have h := elim_data P (f d)
      rwa [hf] at h) (by
      rw [← P.dartMap_colour (P.dartMap.rot _), P.dartMap.colour_rot, P.dartMap_colour, hfam, hfam,
        Bool.eq_iff_iff, hleft, Bool.not_eq_true', Bool.not_eq_true])
    have h3 := intersectionSign_rot P ho hP (f d)
    rw [← h1, ← h2, hf, hf, Δ.rot] at h3
    exact data_injective P (Prod.ext h1 (Prod.ext h2 (by
      rw [hf]
      exact Units.ext (mul_left_cancel₀ (Units.ne_zero _) h3))))
  · change f (M.flip d) = P.dartMap.flip (f d)
    obtain ⟨θ, h0, h1, h2, h3, h4⟩ := Δ.flip d
    have hlen : P.len (f d) = θ := by
      refine P.gap_eq_of h0 ?_ fun w hw hc => ?_
      · rw [← elim_data_mul_exp, hf]
        have h := hmem (M.flip d)
        rwa [h1, h2] at h
      · rw [← elim_data_mul_exp, hf] at hc
        obtain ⟨d', hd'⟩ := hex hc 1
        exact h4 w hw d' (congrArg Prod.fst hd') (congrArg (fun x => x.2.1) hd')
    exact data_injective P (by rw [data_flip, hlen, hf, hf, h1, h2, h3])
  · change _ ↔ P.dartMap.colour (f d) = true
    rw [P.dartMap_colour, hfam, Δ.isLeft_circle]

/-- **The combinatorial map of two families of curves.**  Two crossing families of closed curves on
a Riemann surface have a dart map in the sense of the proofs, for which continuously differentiable
curves are enough.  A combinatorial map of two families is officially that of these circles, with
the complex orientation of the surface, exactly when the surface is compact, the curves are smooth
and it is isomorphic to this dart map.  The family of the curves `P.curve true` is the first one. -/
theorem nonempty_drawing_iff (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) :
    Nonempty (M.Drawing o (P.curve true) (P.curve false)) ↔ CompactSpace S ∧
      (∀ c i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (P.curve c i)) ∧ ∃ e : D ≃ P.Dart,
        (∀ d, e (M.rot d) = P.dartMap.rot (e d)) ∧ (∀ d, e (M.flip d) = P.dartMap.flip (e d)) ∧
          ∀ d, M.edge d ∈ M.first ↔ P.dartMap.colour (e d) = true := by
  refine ⟨fun ⟨Δ⟩ => ?_, fun ⟨_, hP, e, hr, hf, hc⟩ => nonempty_drawing P ho hP e hr hf hc⟩
  have hP : ∀ c i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (P.curve c i) := Bool.forall_bool.2
    ⟨fun i => (Δ.isSuturedDiagram.isSmoothEmbedding_right i).contMDiff,
      fun i => (Δ.isSuturedDiagram.isSmoothEmbedding_left i).contMDiff⟩
  exact ⟨Δ.isSuturedDiagram.compactSpace, hP, exists_equiv_of_drawing P ho hP Δ⟩

/-- On a compact surface the dart map of the proofs is the official combinatorial map of the smooth
circles. -/
theorem nonempty_drawing_ofDartMap [CompactSpace S] (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hP : ∀ c i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (P.curve c i)) :
    Nonempty ((CurveMap.ofDartMap P.dartMap).Drawing o (P.curve true) (P.curve false)) :=
  nonempty_drawing P ho hP (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (CurveMap.mk_mem_first _)

end Published2.Links.CurveDrawing
