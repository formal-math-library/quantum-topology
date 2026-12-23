/-
Regularity and signs of discs under an isometry between knots.
-/
import Canon.Lemmas.KnotContact.ConeFrame
import Canon.Lemmas.KnotContact.LagrangianForms
import Canon.Lemmas.KnotContact.MorseChords
import Canon.Lemmas.KnotContact.StandardRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PunctureFrames
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.Conjugate
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.Discs

/-!
# Signs of discs under isometries between knots

At the image of a disc under an isometry between knots the linearised equation is that of the disc
in other constant frames, except at the punctures, where the values of a disc and of its boundary
condition do not matter.  So the images of regular discs are regular, and signs are kept when the
capping operators are carried along.

## Main results

* `KnotContact.KnotIsometry.isRegular_disc_iff`,
  `KnotContact.KnotIsometry.isRegularStructure_carry`: regular discs and generic structures.
* `KnotContact.KnotIsometry.exists_framedCapping`, `KnotContact.KnotIsometry.hasSign_disc_iff`:
  capping operators and signs.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

namespace DiscProblem

variable (P : DiscProblem) {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}

/-- The sections do not see the frame at the punctures. -/
theorem sections_frame (hF : ∀ s, (∀ i, s ≠ P.puncture i) → F s = P.frame s) :
    ({ P with frame := F } : DiscProblem).sections = P.sections := by
  refine Set.ext fun ξ => and_congr_right fun _ => and_congr_right fun _ => and_congr_left' ?_
  exact forall₂_congr fun s hs =>
    iff_of_eq (congrArg (fun f : (Fin 3 → ℝ) →L[ℝ] Vec => ξ s ∈ range f) (hF s hs))

/-- Regularity does not see the frame at the punctures. -/
theorem isRegular_frame_iff (hF : ∀ s, (∀ i, s ≠ P.puncture i) → F s = P.frame s) :
    ({ P with frame := F } : DiscProblem).IsRegular ↔ P.IsRegular := by
  rw [IsRegular, P.sections_frame hF]
  rfl

/-- Framings do not see the frame at the punctures. -/
theorem isFramedBy_frame_iff (hF : ∀ s, (∀ i, s ≠ P.puncture i) → F s = P.frame s) {n : ℕ}
    (Q : Fin n → (ℂ → Vec) → ℝ) :
    ({ P with frame := F } : DiscProblem).IsFramedBy Q ↔ P.IsFramedBy Q := by
  rw [IsFramedBy, P.sections_frame hF]
  rfl

end DiscProblem

namespace KnotIsometry

variable {K K' : SpaceKnot} (σ : KnotIsometry K K') {J : Phase → Phase →L[ℝ] Phase}

/-- Real parts are carried along. -/
theorem horizontalRe_coordinates (v : Vec) :
    horizontalRe (σ.coordinates v) = σ.lift (horizontalRe v) := by
  refine Prod.ext ?_ ?_
  · ext i
    rw [lift_apply, isometry_apply]
    simp [horizontalRe, coordinates, complexAction_apply]
  · simp [horizontalRe, lift_apply]

/-- Imaginary parts are carried along. -/
theorem horizontalIm_coordinates (v : Vec) :
    horizontalIm (σ.coordinates v) = σ.lift (horizontalIm v) := by
  refine Prod.ext ?_ ?_
  · ext i
    rw [lift_apply, isometry_apply]
    simp [horizontalIm, coordinates, complexAction_apply]
  · simp [horizontalIm, lift_apply]

/-- The complex frame at the image of a point. -/
theorem complexFrame_lift (x : Phase) (v : Vec) :
    complexFrame (σ.carry J) (σ.lift x) (σ.coordinates v) = σ.lift (complexFrame J x v) := by
  simp [complexFrame, horizontalRe_coordinates, horizontalIm_coordinates, carry_lift]

/-- The signs of the frame of the cone. -/
theorem frameSigns_apply (v : Fin 3 → ℝ) (i : Fin 3) :
    σ.frameSigns v i = v i * (![σ.slope, σ.slope * σ.sign, 1] i : ℝˣ) :=
  rfl

/-- The frame of the cone at the image of a point over the knot. -/
theorem coneFrame_lift {x : Phase} (hx : x ∈ conormalCone K) (v : Fin 3 → ℝ) :
    coneFrame K' (σ.lift x) v = σ.lift (coneFrame K x (σ.frameSigns v)) := by
  obtain ⟨-, s, hs, -⟩ := id hx
  obtain ⟨h1, h2⟩ := σ.deriv_parameter_map ⟨s, hs⟩
  have h3 : ‖(σ.slope : ℝ)‖ = 1 := by
    rcases mul_self_eq_one_iff.1 σ.slope_mul_slope with h | h <;> simp [h]
  have h4 (a : ℝ) (v w : Space) : cross (a • v) w = a • cross v w := by
    simp [cross]
  rw [FurtherNotions.ConormalCone.coneFrame_eq hx,
    FurtherNotions.ConormalCone.coneFrame_eq (σ.lift_mem_conormalCone hx)]
  refine Prod.ext ?_ ?_ <;>
  · simp [lift_apply, h1, h2, Fin.sum_univ_three, frameSigns_apply, norm_smul, h3, h4,
      σ.map_cross, Units.smul_def]
    module

/-- Coordinates in the complex frame at the image of a point. -/
theorem inverse_complexFrame_lift (x v : Phase) :
    (complexFrame (σ.carry J) (σ.lift x)).inverse (σ.lift v) =
      σ.coordinates ((complexFrame J x).inverse v) := by
  let R := σ.coordinates.restrictScalars ℝ
  have h : complexFrame (σ.carry J) (σ.lift x) = (σ.lift : Phase →L[ℝ] Phase).comp
      ((complexFrame J x).comp (R.symm : Vec →L[ℝ] Vec)) := by
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨w, rfl⟩ := R.surjective w
    exact (σ.complexFrame_lift x w).trans (by simp)
  rw [h, ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.inverse_comp_equiv]
  simp [R]

/-- The boundary condition at the image of a point of the cone. -/
theorem coneCondition_lift {x : Phase} (hx : x ∈ conormalCone K) (v : Fin 3 → ℝ) :
    coneCondition K' (σ.carry J) (σ.lift x) v =
      σ.coordinates (coneCondition K J x (σ.frameSigns v)) := by
  rw [coneCondition, ContinuousLinearMap.comp_apply, σ.coneFrame_lift hx,
    inverse_complexFrame_lift]
  rfl

/-- The derivative of the image of a structure. -/
theorem fderiv_carry (x v w : Phase) :
    fderiv ℝ (σ.carry J) (σ.lift x) (σ.lift v) (σ.lift w) = σ.lift (fderiv ℝ J x v w) := by
  let Λ := σ.lift.arrowCongr σ.lift
  have h : σ.carry J = Λ ∘ J ∘ σ.lift.symm := rfl
  rw [h, Λ.comp_fderiv, σ.lift.symm.comp_right_fderiv]
  simp [Λ]

/-- The term of order zero at the image of a map. -/
theorem linearPotential_lift (u : ℂ → Phase) {S : Set ℂ} {z : ℂ} (hz : UniqueDiffWithinAt ℝ S z)
    (v : Vec) : linearPotential (σ.carry J) (fun w => σ.lift (u w)) S z (σ.coordinates v) =
      σ.coordinates (linearPotential J u S z v) := by
  let Λ := (σ.coordinates.restrictScalars ℝ).arrowCongr σ.lift
  have h1 (M : Vec →L[ℝ] Phase) (v : Vec) : Λ M (σ.coordinates v) = σ.lift (M v) := by
    simp [Λ]
  have h2 : (fun w => complexFrame (σ.carry J) (σ.lift (u w))) =
      Λ ∘ fun w => complexFrame J (u w) := by
    refine funext fun w => ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := σ.coordinates.surjective v
    exact (σ.complexFrame_lift (u w) v).trans (h1 _ v).symm
  have h3 (w : ℂ) : fderivWithin ℝ (fun w => σ.lift (u w)) S z w =
      σ.lift (fderivWithin ℝ u S z w) :=
    congrArg (fun L : ℂ →L[ℝ] Phase => L w) (σ.lift.comp_fderivWithin (f := u) hz)
  simp only [linearPotential, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply, h2, h3, Λ.comp_fderivWithin hz, complexFrame_lift,
    ContinuousLinearEquiv.coe_coe, h1, carry_lift, fderiv_carry]
  rw [← map_add, ← map_add, inverse_complexFrame_lift]

/-- The radial vector at the image of a chord. -/
theorem radialVector_chord (c : ReebChord K) :
    radialVector (σ.carry J) (σ.chord c) = σ.coordinates (radialVector J c) := by
  have h : ((0, (σ.chord c).start.2) : Phase) = σ.lift (0, c.start.2) := by
    simp [chord, lift_apply]
  rw [radialVector, h]
  exact σ.inverse_complexFrame_lift c.start _

/-- The cylinder over the image of a chord. -/
theorem chordCylinder_chord (c : ReebChord K) (w : ℂ) :
    chordCylinder (σ.chord c) w = σ.lift (chordCylinder c w) := by
  simp [chordCylinder, chord, lift_apply]

/-- **Capping operators** are carried to capping operators. -/
theorem exists_framedCapping {c : ReebChord K} (C : FramedCapping J c) :
    ∃ C' : FramedCapping (σ.carry J) (σ.chord c),
      C'.toEndOperator = C.toEndOperator.conj σ.coordinates σ.frameSigns := by
  let C₀ := C.toEndOperator.conj σ.coordinates σ.frameSigns
  have hn : (σ.chord c).degree + 2 = c.degree + 2 := by rw [degree_chord]
  refine ⟨FurtherNotions.ConormalCaps.framedCapping C₀.frame C₀.potential
    (fun i => C₀.forms (Fin.cast hn i))
    (contDiff_const.clm_comp (C.contDiff_frame.clm_comp contDiff_const)) (fun s => ?_)
    (contDiffOn_const.clm_comp (C.contDiffOn_potential.clm_comp contDiffOn_const))
    (σ.isCylindrical_carry C.cylindrical) ?_ ?_, ?_⟩
  · let a (i : Fin 3) : ℂˣ :=
      Units.map (algebraMap ℝ ℂ).toMonoidHom (![σ.slope, σ.slope * σ.sign, 1] i)
    have h := ((C.totallyReal s).map' σ.coordinates.toLinearMap
      (LinearMap.ker_eq_bot.2 σ.coordinates.injective)).units_smul a
    have e : (fun i => C₀.frame s (Pi.single i 1)) =
        a • (σ.coordinates.toLinearMap ∘ fun i => C.frame s (Pi.single i 1)) := by
      funext i
      have h' : σ.frameSigns (Pi.single i 1) =
          ((![σ.slope, σ.slope * σ.sign, 1] i : ℝˣ) : ℝ) • Pi.single i 1 := by
        ext j
        rcases eq_or_ne j i with rfl | hj
        · simp [frameSigns_apply]
        · simp [frameSigns_apply, hj]
      change σ.coordinates (C.frame s (σ.frameSigns (Pi.single i 1))) = _
      rw [h', map_smul]
      exact (σ.coordinates.restrictScalars ℝ).map_smul _ _
    rw [e]
    exact h
  · obtain ⟨r, h1, h2, h3⟩ := C.static
    have hf : (σ.chord c).finish = σ.lift c.finish := by
      simp [ReebChord.finish, chord, reebFlow, lift_apply]
    refine ⟨r, fun s hs => ?_, fun s hs => ?_, fun z hz hr v => ?_⟩
    · refine ContinuousLinearMap.ext fun v => ?_
      refine Eq.trans ?_ (σ.coneCondition_lift (FurtherNotions.ConormalCone.start_mem c) v).symm
      rw [← h1 s hs]
      rfl
    · refine ContinuousLinearMap.ext fun v => ?_
      rw [hf]
      refine Eq.trans ?_ (σ.coneCondition_lift (FurtherNotions.ConormalCone.finish_mem c) v).symm
      rw [← h2 s hs]
      rfl
    · obtain ⟨v, rfl⟩ := σ.coordinates.surjective v
      have hu : UniqueDiffWithinAt ℝ endStrip (z.arg * Complex.I) :=
        uniqueDiffOn_endStrip _ (by simpa [endStrip] using ⟨hz, Complex.arg_le_pi z⟩)
      have h4 := σ.linearPotential_lift (J := J) (chordCylinder c) hu v
      rw [funext (σ.chordCylinder_chord c), h4, ← map_smul, ← h3 z hz hr]
      exact congrArg (fun w => σ.coordinates (C.potential z w)) (σ.coordinates.symm_apply_apply v)
  · have h := ((frameEquiv σ.coordinates σ.frameSigns (Fin.elim0 : Fin 0 → ℝ) C.frame
      (radialVector J c)).isFraming_push_iff (D' := dbarOperator Fin.elim0 C₀.potential)
      (dbarOperator_valueEquiv σ.coordinates fun z _ v =>
        congrArg (fun w => σ.coordinates (C.potential z w)) (σ.coordinates.symm_apply_apply v))
      _).2 C.isFraming
    rw [radialVector_chord]
    refine Eq.subst (motive := fun b => SingularInstanton.Border.IsFraming b _ _ _ _) ?_ h
    exact (border_eq hn (fun j => j.elim0) fun _ _ => rfl).symm
  · have key (m n : ℕ) (e : m = n) (Q : Fin n → (ℂ → Vec) → ℝ) :
        (⟨m, fun i => Q (Fin.cast e i)⟩ : Σ n : ℕ, Fin n → (ℂ → Vec) → ℝ) = ⟨n, Q⟩ := by
      subst e
      rfl
    exact congrArg (fun Q => (C₀.frame, C₀.potential, Q)) (key _ _ hn C₀.forms)

/-- The term of order zero of the linearised equation at the image of a map. -/
theorem potential_lift (u : ℂ → Phase) (z : ℂ) (v : Vec) :
    (knotTarget K' (σ.carry J)).potential (fun w => σ.lift (u w)) z (σ.coordinates v) =
      σ.coordinates ((knotTarget K J).potential u z v) := by
  by_cases hz : z ∈ upperHalf
  · exact σ.linearPotential_lift u (uniqueDiffOn_upperHalf z hz) v
  · have hc : IsClosed upperHalf := isClosed_le continuous_const Complex.continuous_im
    have h : z ∉ closure upperHalf := by rwa [hc.closure_eq]
    simp [FramedTarget.potential, fderivWithin_zero_of_notMem_closure h]

variable {k : ℕ} (x : Fin k → ℝ) (u : ℂ → Phase)

/-- Velocities along the image of a map. -/
theorem field_lift {V V' : ℂ → Phase} (h : ∀ z ∈ upperHalf, V' z = σ.lift (V z)) :
    (knotTarget K' (σ.carry J)).field x (fun w => σ.lift (u w)) V' =
      valueEquiv σ.coordinates ((knotTarget K J).field x u V) := by
  funext z
  change (knotTarget K' (σ.carry J)).field x (fun w => σ.lift (u w)) V' z =
    σ.coordinates ((knotTarget K J).field x u V z)
  by_cases hz : z ∈ puncturedHalf x
  · rw [FramedTarget.field, FramedTarget.field, if_pos hz, if_pos hz, h z hz.1]
    exact σ.inverse_complexFrame_lift (u z) (V z)
  · rw [FramedTarget.field, FramedTarget.field, if_neg hz, if_neg hz, map_zero]

/-- The velocity of translation along the image of a map. -/
theorem translationField_lift :
    (knotTarget K' (σ.carry J)).translationField x (fun w => σ.lift (u w)) =
      valueEquiv σ.coordinates ((knotTarget K J).translationField x u) :=
  σ.field_lift x u fun _ hz => σ.fderivWithin_lift u hz 1

/-- The velocity of scaling along the image of a map. -/
theorem scalingField_lift :
    (knotTarget K' (σ.carry J)).scalingField x (fun w => σ.lift (u w)) =
      valueEquiv σ.coordinates ((knotTarget K J).scalingField x u) :=
  σ.field_lift x u fun z hz => σ.fderivWithin_lift u hz z

/-- The radial velocity along the image of a map. -/
theorem radialField_lift :
    (knotTarget K' (σ.carry J)).radialField x (fun w => σ.lift (u w)) =
      valueEquiv σ.coordinates ((knotTarget K J).radialField x u) :=
  σ.field_lift x u fun z _ => by simp [lift_apply]

/-- Variations at the punctures along the image of a map. -/
theorem endVariation_lift (j : Fin (k * 2)) :
    (knotTarget K' (σ.carry J)).endVariation x (fun w => σ.lift (u w)) j =
      valueEquiv σ.coordinates ((knotTarget K J).endVariation x u j) := by
  funext z
  change _ = σ.coordinates _
  rw [FramedTarget.endVariation, FramedTarget.endVariation, translationField_lift, radialField_lift]
  refine Eq.trans ?_ ((σ.coordinates.restrictScalars ℝ).map_smul _ _).symm
  split <;> rfl

/-- The linear problem at the image of a map. -/
theorem problem_lift (r : Vec) :
    (knotTarget K' (σ.carry J)).problem x (fun w => σ.lift (u w)) (σ.coordinates r) =
      { ((knotTarget K J).problem x u r).conj σ.coordinates σ.frameSigns with
        frame := (knotTarget K' (σ.carry J)).boundaryFrame fun w => σ.lift (u w) } := by
  have hB : (knotTarget K' (σ.carry J)).potential (fun w => σ.lift (u w)) =
      (((knotTarget K J).problem x u r).conj σ.coordinates σ.frameSigns).potential := by
    refine funext fun z => ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := σ.coordinates.surjective v
    refine (σ.potential_lift u z v).trans ?_
    exact (congrArg (fun w => σ.coordinates ((knotTarget K J).potential u z w))
      (σ.coordinates.symm_apply_apply v)).symm
  have hI : (fun j : Fin (k * 2) =>
      dbarOperator x ((knotTarget K' (σ.carry J)).potential fun w => σ.lift (u w))
        ((knotTarget K' (σ.carry J)).endVariation x (fun w => σ.lift (u w)) j)) =
      fun j => valueEquiv σ.coordinates (dbarOperator x ((knotTarget K J).potential u)
        ((knotTarget K J).endVariation x u j)) := by
    funext j
    rw [endVariation_lift]
    exact dbarOperator_valueEquiv σ.coordinates (fun z _ v => σ.potential_lift u z v) _
  exact congrArg₂ (fun B I => DiscProblem.mk k x _ B (σ.coordinates r) (k * 2) I) hB hI

variable {x u} (hu : ∀ s : ℝ, (∀ i, s ≠ x i) → u s ∈ conormalCone K) (r : Vec)
include hu

/-- The boundary condition at the image of a map, off the punctures. -/
theorem boundaryFrame_lift (s : ℝ) (hs : ∀ i, s ≠ x i) :
    (knotTarget K' (σ.carry J)).boundaryFrame (fun w => σ.lift (u w)) s =
      (((knotTarget K J).problem x u r).conj σ.coordinates σ.frameSigns).frame s :=
  ContinuousLinearMap.ext fun v => σ.coneCondition_lift (hu s hs) v

/-- Framings that are positive on the symmetries correspond. -/
theorem isPositiveFraming_lift_iff (Q : Fin 3 → (ℂ → Vec) → ℝ) :
    (knotTarget K' (σ.carry J)).IsPositiveFraming x (fun w => σ.lift (u w)) (σ.coordinates r)
        ((knotTarget K' (σ.carry J)).symmetryFields x fun w => σ.lift (u w))
        (fun i ξ => Q i fun z => σ.coordinates.symm (ξ z)) ↔
      (knotTarget K J).IsPositiveFraming x u r ((knotTarget K J).symmetryFields x u) Q := by
  have e (ξ : ℂ → Vec) : (fun z => σ.coordinates.symm (valueEquiv σ.coordinates ξ z)) = ξ :=
    (valueEquiv σ.coordinates).symm_apply_apply ξ
  refine and_congr (forall₂_congr fun i j => ?_) (and_congr ?_ ?_)
  · rw [endVariation_lift]
    exact iff_of_eq (congrArg (fun ξ => Q i ξ = 0) (e _))
  · rw [problem_lift]
    exact (DiscProblem.isFramedBy_frame_iff _ (σ.boundaryFrame_lift hu r) _).trans
      (DiscProblem.isFramedBy_conj_iff _ _ _ Q)
  · have hv (j : Fin 3) : (knotTarget K' (σ.carry J)).symmetryFields x (fun w => σ.lift (u w)) j =
        valueEquiv σ.coordinates ((knotTarget K J).symmetryFields x u j) := by
      fin_cases j
      exacts [σ.translationField_lift x u, σ.scalingField_lift x u, σ.radialField_lift x u]
    refine iff_of_eq (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => 0 < M.det) ?_)
    ext i j
    exact congrArg (Q i) ((congrArg (fun ξ z => σ.coordinates.symm (ξ z)) (hv j)).trans (e _))

omit hu

/-- **Regular discs** are carried to regular discs. -/
theorem isRegular_disc_iff (D : ConeDisc K J) : (σ.disc D).IsRegular ↔ D.IsRegular := by
  rw [ConeDisc.isRegular_iff, ConeDisc.isRegular_iff]
  change ((knotTarget K' (σ.carry J)).problem D.puncture (fun w => σ.lift (D.toFun w))
    (radialVector (σ.carry J) (σ.chord D.positive))).IsRegular ↔ _
  rw [radialVector_chord, problem_lift]
  exact (DiscProblem.isRegular_frame_iff _ (σ.boundaryFrame_lift D.boundary _)).trans
    (DiscProblem.isRegular_conj_iff _ _ _)

include σ in
/-- **Nondegenerate chords** are carried to nondegenerate chords. -/
theorem hasNondegenerateChords (h : HasNondegenerateChords K) : HasNondegenerateChords K' where
  encard_le_two := encard_le_two_iff_injective_start.2 fun c d hcd => by
    obtain ⟨c, rfl⟩ := σ.bijective_chord.2 c
    obtain ⟨d, rfl⟩ := σ.bijective_chord.2 d
    rw [h.start_injective (σ.lift.injective hcd)]
  det_ne_zero c := by
    obtain ⟨c, rfl⟩ := σ.bijective_chord.2 c
    rw [hessian_chord]
    exact h.det_ne_zero c

/-- **Generic structures** are carried to generic structures. -/
theorem isRegularStructure_carry (h : IsStandardRegular K J) :
    IsStandardRegular K' (σ.carry J) := by
  refine ⟨⟨σ.hasNondegenerateChords h.transverse.1, fun D => ?_⟩,
    σ.isAdmissible_carry h.admissible⟩
  obtain ⟨D, rfl⟩ := σ.surjective_disc D
  exact (σ.isRegular_disc_iff D).2 (h.transverse.2 D)

/-- **Signs of discs** are kept when the capping operators are carried along. -/
theorem hasSign_disc_iff {cap : ∀ c : ReebChord K, FramedCapping J c}
    {cap' : ∀ c : ReebChord K', FramedCapping (σ.carry J) c}
    (h : ∀ c, (cap' (σ.chord c)).toEndOperator =
      (cap c).toEndOperator.conj σ.coordinates σ.frameSigns)
    (D : ConeDisc K J) (s : ℤˣ) : (σ.disc D).HasFramedSign cap' s ↔ D.HasFramedSign cap s := by
  rw [ConeDisc.hasFramedSign_iff, ConeDisc.hasFramedSign_iff]
  change (knotTarget K' (σ.carry J)).HasSign D.puncture (fun w => σ.lift (D.toFun w))
    (radialVector (σ.carry J) (σ.chord D.positive))
    ((knotTarget K' (σ.carry J)).symmetryFields D.puncture fun w => σ.lift (D.toFun w))
    (cap' (σ.chord D.positive)).toEndOperator
    (fun i => (cap' (σ.chord (D.negative i))).toEndOperator) s ↔ _
  simp only [h, radialVector_chord]
  have hQ : Function.Surjective fun (Q : Fin 3 → (ℂ → Vec) → ℝ) i (ξ : ℂ → Vec) =>
      Q i fun z => σ.coordinates.symm (ξ z) := fun Q =>
    ⟨fun i ξ => Q i fun z => σ.coordinates (ξ z), by simp⟩
  refine and_congr (hQ.exists.trans (exists_congr fun Q => ?_))
    (hQ.forall.trans (forall_congr' fun Q => imp_congr ?_ ?_))
  · exact σ.isPositiveFraming_lift_iff D.boundary _ Q
  · exact σ.isPositiveFraming_lift_iff D.boundary _ Q
  · have key {P P' : DiscProblem} (e : P = P') (top : EndOperator) (C : Fin P'.arity → EndOperator)
        (Q : Fin 3 → (ℂ → Vec) → ℝ) : P.HasSign top (fun i => C (Fin.cast (by rw [e]) i)) Q s ↔
          P'.HasSign top C Q s := by
      subst e
      rfl
    let top := (cap D.positive).toEndOperator
    let C (i : Fin D.arity) : EndOperator := (cap (D.negative i)).toEndOperator
    let P := (knotTarget K J).problem D.puncture D.toFun (radialVector J D.positive)
    have h1 := P.hasSign_conj_iff σ.coordinates σ.frameSigns Q top C s
    have h2 := DiscProblem.hasSign_congr (P := P.conj σ.coordinates σ.frameSigns)
      (σ.boundaryFrame_lift D.boundary _) D.puncture_strictMono.injective
      (top.conj σ.coordinates σ.frameSigns) (fun i => (C i).conj σ.coordinates σ.frameSigns)
      (fun i ξ => Q i fun z => σ.coordinates.symm (ξ z)) s
    have h3 := key (σ.problem_lift (J := J) D.puncture D.toFun (radialVector J D.positive))
      (top.conj σ.coordinates σ.frameSigns) (fun i => (C i).conj σ.coordinates σ.frameSigns)
      (fun i ξ => Q i fun z => σ.coordinates.symm (ξ z))
    exact h3.trans (h2.trans h1)

end KnotIsometry

end KnotContact

end
