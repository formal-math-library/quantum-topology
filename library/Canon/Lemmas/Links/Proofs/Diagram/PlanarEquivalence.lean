/-
Planar equivalences of diagrams, and maps of the plane that carry one drawing onto another.
-/
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.Diagram.PresentsErase
import Canon.Lemmas.Diagram.Raw.Drawing.RegionMap
import Canon.Lemmas.Diagram.SublinkCode
import Canon.Lemmas.Links.Diagram.CircleReparam
import Canon.Lemmas.Skein.SignedHeight.Disc
import Canon.Published.Diagram.PlanarEquivalence

/-!
# Planar equivalences carry drawings to drawings

That a map of the plane carries one link diagram onto another is said in two ways.
`Published.Diagram.IsPlanarEquivalence D D' h` speaks of plane diagrams with equally many curves,
and `Diagram.RawPD.ComplexDrawing.IsCarriedBy` of drawings of codes in the complex plane; if the
second drawing has more curves than the first, the curves that are left over carry no darts.  Every
plane diagram has such a drawing.

For the drawings of two plane diagrams the second condition, together with the condition that the
overcrossings go to the overcrossings, says that the map is a planar equivalence onto the diagram
of some of the curves of the second one, which has all its crossings.  If there are equally many
curves, these are all curves.  The numbers of the curves, the changes of parameter and the map of
the darts that belong to the second condition are known from the map of the plane, the changes of
parameter up to whole turns.

The overcrossings have to be mentioned, for the identity carries the drawing of a diagram to that
of its mirror image.

## Main results

* `Published.Links.PlanarEquivalence.exists_isCarriedBy_iff`: the comparison.
* `Published.Links.PlanarEquivalence.isPlanarEquivalence_iff`: the comparison for equally many
  curves.
* `Published.Links.PlanarEquivalence.data_unique`: the map of the plane determines the other data.
* `Published.Links.PlanarEquivalence.isCarriedBy_mirror`: the condition on the overcrossings is
  needed.
-/

noncomputable section

open Set ComplexCurve
open _root_.Diagram _root_.Diagram.RawPD Published.Diagram
open Skein.SignedHeight (det_eq_planeDet)

namespace Published.Links.PlanarEquivalence

variable {n m : ℕ} {D : PlaneDiagram n} {D' : PlaneDiagram m} {P P' : RawPD} {o : P.Orientation}
  {o' : P'.Orientation} {A : P.ComplexDrawing o n} {B : P'.ComplexDrawing o' m}
  {h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}

/-! ### The Euclidean plane and the complex plane -/

/-- A homeomorphism of the Euclidean plane, written in the complex plane. -/
def onComplex (h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) : ℂ ≃ₜ ℂ :=
  (Complex.orthonormalBasisOneI.repr.toHomeomorph.trans h).trans
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph

theorem planeToComplex_eq (x : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex x = Complex.orthonormalBasisOneI.repr.symm x := by
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  apply Complex.ext <;> simp [planeToComplex_re, planeToComplex_im]

theorem onComplex_planeToComplex (x : EuclideanSpace ℝ (Fin 2)) :
    onComplex h (planeToComplex x) = planeToComplex (h x) := by
  rw [planeToComplex_eq, planeToComplex_eq]
  exact congrArg (fun y => Complex.orthonormalBasisOneI.repr.symm (h y))
    (Complex.orthonormalBasisOneI.repr.apply_symm_apply x)

/-- A homeomorphism is differentiable and preserves the orientation in the complex plane exactly
when it is differentiable with positive Jacobian determinant in the Euclidean plane. -/
theorem exists_deriv_onComplex_iff :
    (∀ p, ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (onComplex h) L p ∧
      ∀ v w, 0 < cross v w → 0 < cross (L v) (L w)) ↔
    Differentiable ℝ h ∧ ∀ x, 0 < (fderiv ℝ h x).det := by
  set E : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hcross : ∀ u v, cross (E.symm u) (E.symm v) = planeDet u v := fun u v => by
    rw [← cross_planeToComplex, planeToComplex_eq, planeToComplex_eq]
    rfl
  constructor
  · intro H
    have key : ∀ x, ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        HasFDerivAt h L x ∧ 0 < L.det := fun x => by
      obtain ⟨L, hL, hpos⟩ := H (E.symm x)
      refine ⟨(E : ℂ →L[ℝ] _).comp (L.comp (E.symm : _ →L[ℝ] ℂ)), ?_, ?_⟩
      · have h1 := E.hasFDerivAt.comp x (hL.comp x E.symm.hasFDerivAt)
        refine h1.congr_of_eventuallyEq (.of_forall fun y => ?_)
        show h y = E (E.symm (h (E (E.symm y))))
        rw [E.apply_symm_apply, E.apply_symm_apply]
      · rw [det_eq_planeDet, ← hcross]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          E.symm_apply_apply]
        refine hpos _ _ ?_
        rw [hcross]
        simp [planeDet]
    refine ⟨fun x => ?_, fun x => ?_⟩ <;> obtain ⟨L, hL, hpos⟩ := key x
    · exact hL.differentiableAt
    · rwa [hL.fderiv]
  · rintro ⟨hd, hpos⟩ p
    refine ⟨(E.symm : _ →L[ℝ] ℂ).comp ((fderiv ℝ h (E p)).comp (E : ℂ →L[ℝ] _)),
      E.symm.hasFDerivAt.comp p ((hd (E p)).hasFDerivAt.comp p E.hasFDerivAt), fun v w hvw => ?_⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [hcross, planeDet_map, ← det_eq_planeDet, ← hcross, E.symm_apply_apply, E.symm_apply_apply]
    exact mul_pos (hpos _) hvw

/-! ### Drawings of plane diagrams -/

/-- The drawing `A` is the plane diagram `D`, seen in the complex plane, and its darts sit at the
crossings of `D` as in a code of `D`. -/
def IsDrawingOf (A : P.ComplexDrawing o n) (D : PlaneDiagram n) : Prop :=
  P.IsMarking o D A.comp A.par ∧ ∀ i t, A.curve i t = planeToComplex (D i t)

/-- Every plane diagram has a drawing. -/
theorem exists_isDrawingOf (D : PlaneDiagram n) :
    ∃ (P : RawPD) (o : P.Orientation) (A : P.ComplexDrawing o n), IsDrawingOf A D := by
  obtain ⟨P, o, comp, par, hm⟩ := exists_marking D
  obtain ⟨A, hA, -, rfl, rfl⟩ := hm.exists_complexDrawing
  exact ⟨P, o, A, hm, hA⟩

/-- The code of a drawing of a plane diagram is the code of a planar diagram. -/
theorem IsDrawingOf.isMarking (hA : IsDrawingOf A D) :
    (P.toPD A.isPlanar).IsMarking ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ D A.comp A.par :=
  hA.1

/-- A dart lies on the overcrossing strand exactly when its branch of the diagram passes over. -/
theorem IsDrawingOf.isOver_iff (hA : IsDrawingOf A D) (d : P.Dart) :
    P.isOver d = true ↔ D.IsOver (A.comp d) (A.par d) :=
  hA.isMarking.isOver_iff d

/-- Both directions at a parameter point of a crossing belong to darts. -/
theorem IsDrawingOf.exists_dart (hA : IsDrawingOf A D) {i : Fin n} {t : ℝ}
    (ht : D i t ∈ D.crossings) (b : Bool) :
    ∃ d : P.Dart, SameParam (A.comp d) i (A.par d) t ∧ o.out d = b :=
  (hA.isMarking.existsUnique_dart ht b).exists

/-! ### Maps that carry the curves -/

/-- Two parameters give one point of the circles exactly when the curves meet there without
crossing each other. -/
theorem sameParam_iff (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} :
    SameParam i j s t ↔ D i s = D j t ∧ planeDet (deriv (D i) s) (deriv (D j) t) = 0 := by
  refine ⟨fun hs => ⟨D.apply_eq_of_sameParam hs, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · rw [D.deriv_eq_of_sameParam hs]
    simp only [planeDet]
    ring
  · by_contra hne
    exact D.planeDet_deriv_ne_zero h1 hne h2

variable {e : Fin n → Fin m} {f : Fin n ↪ Fin m} {φ φ' : Fin n → ℝ → ℝ}

/-- If an orientation preserving map carries curves to curves, the changes of parameter respect the
points of the circles. -/
theorem sameParam_map_iff (hd : Differentiable ℝ h) (hpos : ∀ x, 0 < (fderiv ℝ h x).det)
    (hφ : ∀ i t, HasDerivAt (φ i) (φ' i t) t ∧ 0 < φ' i t)
    (hc : ∀ i t, h (D i t) = D' (e i) (φ i t)) {i j : Fin n} {s t : ℝ} :
    SameParam (e i) (e j) (φ i s) (φ j t) ↔ SameParam i j s t := by
  have hder : ∀ i t, fderiv ℝ h (D i t) (deriv (D i) t) = φ' i t • deriv (D' (e i)) (φ i t) :=
    fun i t => by
    have h1 := (hd (D i t)).hasFDerivAt.comp_hasDerivAt t
      ((D.contDiff i).differentiable (by simp) t).hasDerivAt
    have h2 := ((D'.contDiff (e i)).differentiable (by simp) (φ i t)).hasDerivAt.scomp t (hφ i t).1
    exact h1.unique (h2.congr_of_eventuallyEq (.of_forall fun u => hc i u))
  rw [sameParam_iff D', sameParam_iff D, ← hc, ← hc, h.injective.eq_iff]
  refine and_congr_right fun heq => ?_
  have h1 := planeDet_map (fderiv ℝ h (D i s)) (deriv (D i) s) (deriv (D j) t)
  have h2 : planeDet (φ' i s • deriv (D' (e i)) (φ i s)) (φ' j t • deriv (D' (e j)) (φ j t)) =
      φ' i s * φ' j t * planeDet (deriv (D' (e i)) (φ i s)) (deriv (D' (e j)) (φ j t)) := by
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hder, heq, hder, h2, ← det_eq_planeDet] at h1
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩ <;> rw [h0, mul_zero] at h1
  · exact (mul_eq_zero.1 h1.symm).resolve_left (hpos _).ne'
  · exact (mul_eq_zero.1 h1).resolve_left (mul_pos (hφ _ _).2 (hφ _ _).2).ne'

/-- An increasing map of the line onto itself that respects the points of the circle goes once
around the circle when its variable does. -/
theorem apply_add_two_pi {f : ℝ → ℝ} (hf : StrictMono f) (hs : Function.Surjective f)
    (h : ∀ s t, (∃ k : ℤ, f s - f t = k * (2 * Real.pi)) ↔ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (t : ℝ) : f (t + 2 * Real.pi) = f t + 2 * Real.pi := by
  have hpi := Real.two_pi_pos
  obtain ⟨k, hk⟩ := (h (t + 2 * Real.pi) t).2 ⟨1, by push_cast; ring⟩
  obtain ⟨s, hs⟩ := hs (f t + 2 * Real.pi)
  obtain ⟨m, hm⟩ := (h s t).1 ⟨1, by push_cast; linarith⟩
  have hone : ∀ {k : ℤ}, (0 : ℝ) < k * (2 * Real.pi) → (1 : ℝ) ≤ k := fun hk => by
    exact_mod_cast Int.add_one_le_iff.2 (Int.cast_pos.1 (pos_of_mul_pos_left hk hpi.le))
  have hk1 := hone (k := k) (by linarith [hf (show t < t + 2 * Real.pi by linarith)])
  have hm1 := hone (k := m) (by linarith [hf.lt_iff_lt.1 (show f t < f s by linarith)])
  have hle : f (t + 2 * Real.pi) ≤ f s := hf.monotone (by nlinarith)
  nlinarith

/-! ### The diagram of the curves with the crossings -/

/-- If the curves that are left out pass through no crossing, no crossing is lost. -/
theorem crossings_subdiagram (hf : ∀ i t, D' i t ∈ D'.crossings → i ∈ range f) :
    (D'.subdiagram f).crossings = D'.crossings := by
  refine (D'.crossings_subdiagram_subset f).antisymm fun p hp => ?_
  obtain ⟨i, j, s, t, h1, h2, hne⟩ := id hp
  obtain ⟨a, rfl⟩ := hf i s (h1 ▸ hp)
  obtain ⟨b, rfl⟩ := hf j t (h2 ▸ hp)
  exact ⟨a, b, s, t, h1, h2, mt (sameParam_embedding_iff f).2 hne⟩

/-- If the curves that are left out pass through no crossing, no overcrossing is lost. -/
theorem isOver_subdiagram_iff (hf : ∀ i t, D' i t ∈ D'.crossings → i ∈ range f) {i : Fin n}
    {t : ℝ} : (D'.subdiagram f).IsOver i t ↔ D'.IsOver (f i) t := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨j, u, h1, hne⟩ := D'.isOver_crossing h
  obtain ⟨b, rfl⟩ := hf j u ⟨f i, j, t, u, h1, rfl, hne⟩
  exact ⟨b, u, h1, mt (sameParam_embedding_iff f).2 hne⟩

/-- A map that carries curves to curves carries crossings to crossings. -/
theorem mem_crossings_iff (hf : ∀ i t, D' i t ∈ D'.crossings → i ∈ range f)
    (hφ : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi ∧ 0 < deriv (φ i) t)
    (hc : ∀ i t, h (D i t) = D' (f i) (φ i t)) {i : Fin n} {t : ℝ} :
    D' (f i) (φ i t) ∈ D'.crossings ↔ D i t ∈ D.crossings := by
  have h1 : D.crossings = h.symm '' (D'.subdiagram f).crossings :=
    crossings_eq_image hφ h.symm.injective fun i t => (h.symm_apply_eq.2 (hc i t).symm).symm
  rw [h1, crossings_subdiagram hf, ← hc, ← h.symm_apply_apply (D i t), h.apply_symm_apply,
    h.symm.injective.mem_set_image]

/-! ### The comparison -/

/-- A map that carries the curves of one plane diagram to curves of another one, up to changes of
parameter, carries the drawing of the first diagram to that of the second, if the curves that are
left over pass through no crossing. -/
theorem exists_isCarriedBy (hA : IsDrawingOf A D) (hB : IsDrawingOf B D')
    (hd : Differentiable ℝ h) (hpos : ∀ x, 0 < (fderiv ℝ h x).det)
    (hf : ∀ i t, D' i t ∈ D'.crossings → i ∈ range f)
    (hφ : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi ∧ 0 < deriv (φ i) t)
    (hc : ∀ i t, h (D i t) = D' (f i) (φ i t)) :
    ∃ μ, A.IsCarriedBy B (onComplex h) f φ (fun i => deriv (φ i)) μ := by
  have hder (i : Fin n) (t : ℝ) := hasDerivAt_of_deriv_pos (fun t => (hφ i t).2) t
  have hsurj (i : Fin n) := surjective_of_deriv_pos (fun t => (hφ i t).1) fun t => (hφ i t).2
  have hmono (i : Fin n) := strictMono_of_deriv_pos fun t => (hφ i t).2
  have hsame {i j : Fin n} {s t : ℝ} :
      SameParam (f i) (f j) (φ i s) (φ j t) ↔ SameParam i j s t :=
    sameParam_map_iff hd hpos (fun i t => ⟨hder i t, (hφ i t).2⟩) hc
  choose μ hμ hout using fun d =>
    hB.exists_dart ((mem_crossings_iff hf hφ hc).2 (hA.1.mem_crossings d)) (o.out d)
  -- the arcs, first those that are run through forwards
  have hedge (d : P.Dart) (hd : o.out d = true) : P'.edge (μ d) = μ (P.edge d) := by
    obtain ⟨b, hb, hs, hfree⟩ := hA.isMarking.exists_free_of_out hd
    refine hB.isMarking.edge_eq_of_free (hmono _ hb) (hμ d) ((hμ _).trans (hsame.2 hs))
      ((hout d).trans hd) ((hout _).trans (by rw [o.out_edge, hd]; rfl)) fun t ht => ?_
    obtain ⟨t, rfl⟩ := hsurj (A.comp d) t
    exact (mem_crossings_iff hf hφ hc).not.2
      (hfree t ⟨(hmono _).lt_iff_lt.1 ht.1, (hmono _).lt_iff_lt.1 ht.2⟩)
  refine ⟨μ, exists_deriv_onComplex_iff.2 ⟨hd, hpos⟩, fun i t => ?_, fun i t =>
    ⟨hder i t, (hφ i t).2⟩, hsurj, hμ, hout, fun d => ?_, fun d' => ?_⟩
  · rw [hA.2, hB.2, onComplex_planeToComplex, hc]
  · by_cases hd : o.out d = true
    · exact hedge d hd
    · have he := hedge (P.edge d) (by rw [o.out_edge]; simpa using hd)
      rw [P.edge_edge] at he
      rw [← he, P'.edge_edge]
  · have hcr' := hB.1.mem_crossings d'
    obtain ⟨i, hi⟩ := hf _ _ hcr'
    obtain ⟨t, ht⟩ := hsurj i (B.par d')
    have hcr : D i t ∈ D.crossings := by
      rwa [← mem_crossings_iff hf hφ hc, hi, ht]
    obtain ⟨d, hd, hdo⟩ := hA.exists_dart hcr (o'.out d')
    refine ⟨d, hB.isMarking.dart_ext ((hμ d).trans ?_) ((hout d).trans hdo)⟩
    rw [← hi, ← ht]
    exact hsame.2 hd

/-- The curves of the diagrams are carried like those of the drawings. -/
theorem apply_eq {μ : P.Dart → P'.Dart} (hA : IsDrawingOf A D) (hB : IsDrawingOf B D')
    (H : A.IsCarriedBy B (onComplex h) e φ φ' μ) (i : Fin n) (t : ℝ) :
    h (D i t) = D' (e i) (φ i t) :=
  planeToComplex_injective (by rw [← onComplex_planeToComplex, ← hA.2, ← hB.2, H.curve])

/-- **Planar equivalences carry drawings to drawings.**  Let `A` and `B` be the drawings of the
plane diagrams `D` and `D'`.  A homeomorphism `h` of the plane carries `A` into `B` in the sense of
`Diagram.RawPD.ComplexDrawing.IsCarriedBy`, so that the darts on overcrossing strands go to darts on
overcrossing strands, exactly when it is a planar equivalence
`Published.Diagram.IsPlanarEquivalence` from `D` to the diagram of some of the curves of `D'` and
the other curves of `D'` pass through no crossing. -/
theorem exists_isCarriedBy_iff (hA : IsDrawingOf A D) (hB : IsDrawingOf B D') :
    (∃ e φ φ' μ, A.IsCarriedBy B (onComplex h) e φ φ' μ ∧ ∀ d, P'.isOver (μ d) = P.isOver d) ↔
      ∃ f : Fin n ↪ Fin m, IsPlanarEquivalence D (D'.subdiagram f) h ∧
        ∀ i t, D' i t ∈ D'.crossings → i ∈ range f := by
  constructor
  · rintro ⟨e, φ, φ', μ, H, ho⟩
    obtain ⟨hd, hpos⟩ := exists_deriv_onComplex_iff.1 H.exists_deriv
    have hc := apply_eq hA hB H
    have hsame : ∀ {i j s t}, SameParam (e i) (e j) (φ i s) (φ j t) ↔ SameParam i j s t :=
      sameParam_map_iff hd hpos H.hasDerivAt hc
    obtain ⟨f, rfl⟩ : ∃ f : Fin n ↪ Fin m, f = e :=
      ⟨⟨e, fun i j hij => by
        obtain ⟨s, hs⟩ := H.surjective i (φ j 0)
        exact (hsame.1 ⟨hij, 0, by simp [hs]⟩ : SameParam i j s 0).1⟩, rfl⟩
    have hφ (i : Fin n) (t : ℝ) : φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi ∧
        0 < deriv (φ i) t :=
      ⟨apply_add_two_pi (H.strictMono i) (H.surjective i) (fun s t => by
        simpa [SameParam] using hsame (i := i) (j := i) (s := s) (t := t)) t,
        (H.hasDerivAt i t).1.deriv ▸ (H.hasDerivAt i t).2⟩
    have hf (i : Fin m) (t : ℝ) (ht : D' i t ∈ D'.crossings) : i ∈ range f := by
      obtain ⟨d', hd', -⟩ := hB.exists_dart ht true
      obtain ⟨d, rfl⟩ := H.dart_surjective d'
      exact ⟨A.comp d, (H.dart d).1.symm.trans hd'.1⟩
    have hover : ∀ i t, D.IsOver i t ↔ D'.IsOver (f i) (φ i t) := fun i t => by
      by_cases ht : D i t ∈ D.crossings
      · obtain ⟨d, hd, -⟩ := hA.exists_dart ht true
        rw [← D.over_iff_of_sameParam hd, ← hA.isOver_iff, ← ho, hB.isOver_iff,
          D'.over_iff_of_sameParam ((H.dart d).trans (hsame.2 hd))]
      · refine iff_of_false (fun hi => ht ?_) fun hi => ht ((mem_crossings_iff hf hφ hc).1 ?_)
        · obtain ⟨j, u, h1, h2⟩ := D.isOver_crossing hi
          exact D.mem_crossings h1 h2
        · obtain ⟨j, u, h1, h2⟩ := D'.isOver_crossing hi
          exact D'.mem_crossings h1 h2
    choose ψ hψ hψ' using fun i => exists_inverse (fun t => (hφ i t).1) fun t => (hφ i t).2
    refine ⟨f, ⟨hd, hpos, 1, ψ, hψ', fun i t => ?_⟩, hf⟩
    rw [isOver_subdiagram_iff hf]
    show h (D i (ψ i t)) = D' (f i) t ∧ (D.IsOver i (ψ i t) ↔ _)
    rw [hc, hover, hψ]
    exact ⟨rfl, Iff.rfl⟩
  · rintro ⟨f, ⟨hd, hpos, σ, φ, hφ, hD⟩, hf⟩
    choose ψ hψ hψ' using fun i => exists_inverse (fun t => (hφ i t).1) fun t => (hφ i t).2
    have hc (i : Fin n) (t : ℝ) :
        h (D i t) = D' ((σ.symm.toEmbedding.trans f) i) (ψ (σ.symm i) t) := by
      refine Eq.trans ?_ (hD (σ.symm i) _).1
      rw [hψ, σ.apply_symm_apply]
    obtain ⟨μ, H⟩ := exists_isCarriedBy hA hB hd hpos (fun i t ht => by
      obtain ⟨a, rfl⟩ := hf i t ht
      exact ⟨σ a, by simp⟩) (fun i => hψ' _) hc
    refine ⟨_, _, _, μ, H, fun d => ?_⟩
    rw [Bool.eq_iff_iff, hA.isOver_iff, hB.isOver_iff, D'.over_iff_of_sameParam (H.dart d)]
    refine (isOver_subdiagram_iff hf).symm.trans ((hD (σ.symm _) _).2.symm.trans ?_)
    rw [hψ, σ.apply_symm_apply]

/-- **The other data are known from the map of the plane**: if it carries a drawing into that of a
plane diagram in two ways, the numbers of the curves and the map of the darts are the same, and the
changes of parameter differ by whole turns. -/
theorem data_unique {g : ℂ ≃ₜ ℂ} {e₁ : Fin n → Fin m} {φ₁ φ₁' : Fin n → ℝ → ℝ}
    {μ μ₁ : P.Dart → P'.Dart} (hB : IsDrawingOf B D') (H : A.IsCarriedBy B g e φ φ' μ)
    (H₁ : A.IsCarriedBy B g e₁ φ₁ φ₁' μ₁) :
    e = e₁ ∧ μ = μ₁ ∧ φ' = φ₁' ∧ ∀ i, ∃ k : ℤ, ∀ t, φ i t = φ₁ i t + k * (2 * Real.pi) := by
  have heq (i : Fin n) (t : ℝ) : D' (e i) (φ i t) = D' (e₁ i) (φ₁ i t) :=
    planeToComplex_injective (by rw [← hB.2, ← hB.2, ← H.curve, ← H₁.curve])
  have hder (i : Fin n) (t : ℝ) : φ' i t • deriv (D' (e i)) (φ i t) =
      φ₁' i t • deriv (D' (e₁ i)) (φ₁ i t) := by
    have h1 := ((D'.contDiff (e i)).differentiable (by simp) (φ i t)).hasDerivAt.scomp t
      (H.hasDerivAt i t).1
    have h2 := ((D'.contDiff (e₁ i)).differentiable (by simp) (φ₁ i t)).hasDerivAt.scomp t
      (H₁.hasDerivAt i t).1
    exact h1.unique (h2.congr_of_eventuallyEq (.of_forall fun u => heq i u))
  have hsame (i : Fin n) (t : ℝ) : SameParam (e i) (e₁ i) (φ i t) (φ₁ i t) := by
    refine (sameParam_iff D').2 ⟨heq i t, ?_⟩
    have h1 : φ' i t * planeDet (deriv (D' (e i)) (φ i t)) (deriv (D' (e₁ i)) (φ₁ i t)) = 0 := by
      have h2 := congrArg (fun v => planeDet v (deriv (D' (e₁ i)) (φ₁ i t))) (hder i t)
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul] at h2 ⊢
      linarith
    exact (mul_eq_zero.1 h1).resolve_left (H.hasDerivAt i t).2.ne'
  have hturn (i : Fin n) : ∃ k : ℤ, ∀ t, φ i t = φ₁ i t + k * (2 * Real.pi) := by
    choose k hk using fun t => (hsame i t).2
    have hcont : Continuous k := by
      refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
      have : ((↑) : ℤ → ℝ) ∘ k = fun t => (φ i t - φ₁ i t) / (2 * Real.pi) := funext fun t => by
        rw [Function.comp_apply, hk, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
      rw [this]
      exact ((H.continuous i).sub (H₁.continuous i)).div_const _
    refine ⟨k 0, fun t => ?_⟩
    rw [PreconnectedSpace.constant inferInstance hcont (x := 0) (y := t), ← hk]
    ring
  refine ⟨funext fun i => (hsame i 0).1, funext fun d => hB.isMarking.dart_ext
    ((H.dart d).trans ((hsame _ _).trans (H₁.dart d).symm)) ((H.out d).trans (H₁.out d).symm),
    funext fun i => funext fun t => ?_, hturn⟩
  obtain ⟨k, hk⟩ := hturn i
  exact (H.hasDerivAt i t).1.unique
    (((H₁.hasDerivAt i t).1.add_const _).congr_of_eventuallyEq (.of_forall hk))

/-- **Equally many curves.**  If `D` and `D'` have equally many curves, a homeomorphism `h` of the
plane is a planar equivalence from `D` to `D'` exactly when it carries `A` onto `B`, so that the
darts on overcrossing strands go to darts on overcrossing strands. -/
theorem isPlanarEquivalence_iff {D' : PlaneDiagram n} {B : P'.ComplexDrawing o' n}
    (hA : IsDrawingOf A D) (hB : IsDrawingOf B D') :
    IsPlanarEquivalence D D' h ↔ ∃ e φ φ' μ, A.IsCarriedBy B (onComplex h) e φ φ' μ ∧
      ∀ d, P'.isOver (μ d) = P.isOver d := by
  rw [exists_isCarriedBy_iff hA hB]
  constructor
  · have hr (i : Fin n) (t : ℝ) (_ : D' i t ∈ D'.crossings) :
        i ∈ range (Function.Embedding.refl (Fin n)) := ⟨i, rfl⟩
    have heq : D'.subdiagram (.refl _) = D' :=
      PlaneDiagram.ext (fun _ _ => rfl) fun i t => isOver_subdiagram_iff hr
    exact fun H => ⟨.refl _, heq.symm ▸ H, hr⟩
  · rintro ⟨f, ⟨hd, hpos, σ, φ, hφ, hD⟩, hf⟩
    obtain ⟨τ, rfl⟩ : ∃ τ : Equiv.Perm (Fin n), τ.toEmbedding = f :=
      ⟨.ofBijective f (Finite.injective_iff_bijective.1 f.injective), rfl⟩
    refine ⟨hd, hpos, τ.symm.trans σ, fun i => φ (τ.symm i), fun i => hφ _, fun i t => ?_⟩
    have h1 := hD (τ.symm i) t
    rw [isOver_subdiagram_iff hf] at h1
    simpa [PlaneDiagram.subdiagram] using h1

/-- **Carried drawings need not be equivalent diagrams.**  The identity carries the drawing of a
plane diagram onto that of its mirror image, but if there is a crossing, it is no planar
equivalence between the two diagrams. -/
theorem isCarriedBy_mirror {B : P'.ComplexDrawing o' n} (hA : IsDrawingOf A D)
    (hB : IsDrawingOf B D.mirror) (hD : D.crossings.Nonempty) :
    (∃ e φ φ' μ, A.IsCarriedBy B (onComplex (.refl _)) e φ φ' μ) ∧
      ¬ IsPlanarEquivalence D D.mirror (.refl _) := by
  constructor
  · have hid : ∀ x, fderiv ℝ (Homeomorph.refl (EuclideanSpace ℝ (Fin 2))) x = .id ℝ _ := fun x =>
      fderiv_id
    obtain ⟨μ, H⟩ := exists_isCarriedBy (h := .refl _) (f := .refl _) hA hB differentiable_id
      (fun x => by rw [hid, det_eq_planeDet]; simp [planeDet]) (fun i _ _ => ⟨i, rfl⟩)
      (φ := fun _ => id) (fun _ _ => ⟨rfl, by simp⟩) fun _ _ => rfl
    exact ⟨_, _, _, μ, H⟩
  · rintro ⟨-, -, σ, φ, hφ, h⟩
    obtain ⟨p, hp⟩ := hD
    obtain ⟨i, j, s, t, -, -, -, hi, -⟩ := D.exists_over_of_mem_crossings hp
    have hs : SameParam (σ i) i (φ i s) s := by
      refine (sameParam_iff D).2 ⟨(h i s).1, ?_⟩
      have h1 := ((D.contDiff (σ i)).differentiable (by simp) (φ i s)).hasDerivAt.scomp s
        (hasDerivAt_of_deriv_pos (fun t => (hφ i t).2) s)
      have h2 : deriv (D i) s = _ :=
        (h1.congr_of_eventuallyEq (.of_forall fun u => ((h i u).1 : _ = D i u).symm)).deriv
      rw [h2]
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
      ring
    exact ((h i s).2.1 ((D.over_iff_of_sameParam hs).2 hi)).2 hi

end Published.Links.PlanarEquivalence
