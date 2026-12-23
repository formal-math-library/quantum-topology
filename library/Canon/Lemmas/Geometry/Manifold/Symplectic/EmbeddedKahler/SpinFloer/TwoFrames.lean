/-
Two frames along one strip, both carried by spin structures on the edges.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.EvenChange
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.Regauge
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.StripGauge
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.TurnedFrames
import Canon.Lemmas.SpinTQFT.Rigid.Coordinates

/-!
# Two spin frames along one strip

Two frames that a spin structure carries along one curve, with the same ends, differ by an even loop
of matrices.  So two spin frames along one strip make the same number of full turns and give each
framing of its operator the same sign.

## Main definition

* `Manifold.RigidSpinStructure.fibreHom`: the transport around loops of frames at one point.

## Main results

* `SpinFloer.SpinSubmanifold.IsSpinEdge.exists_isEvenClass`: two frames along one curve.
* `SpinFloer.IsSpinFrame.isRealChange_div`: two frames along one strip.
* `SpinFloer.IsSpinFrame.sign_eq`: they give one sign.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Module
open Manifold (OrientedFrameBundle RigidSpinStructure)
open Manifold.OrientedFrameBundle (frameOfMatrix frameOfMatrix_one coordinates)
open Matrix (DetPos)
open SeidelSmith.StripIndex (IsEndBasis endLimit_gauge)
open unitInterval (sigmoid)
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.RigidSpinStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I₀ : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I₀ ∞ M]
  {o : Manifold.Orientation I₀ M} (q : RigidSpinStructure o) {f g : OrientedFrameBundle o}

/-- The transport around the loops of frames at one point, by the classes of their matrices. -/
def fibreHom (f : OrientedFrameBundle o) :
    FundamentalGroup ↥(DetPos (Fin (finrank ℝ E))) 1 →* ℤˣ where
  toFun x := q.onClasses (Path.Homotopic.Quotient.map x (frameOfMatrix f))
  map_one' := q.map_refl _
  map_mul' x y := by
    induction x using Path.Homotopic.Quotient.ind with | _ γ => ?_
    induction y using Path.Homotopic.Quotient.ind with | _ γ' => ?_
    refine Eq.trans ?_ ((q.map_trans (γ'.map (frameOfMatrix f).continuous)
      (γ.map (frameOfMatrix f).continuous)).trans (mul_comm _ _))
    exact q.toFun_congr fun s => by rw [← Path.map_trans]

/-- Turns of coordinate planes exchange the sheets. -/
theorem fibreHom_rotationClass (f : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (h : i ≠ j) :
    q.fibreHom f (Matrix.rotationClass i j h) = -1 :=
  (q.toFun_congr fun _ => OrientedFrameBundle.frameOfMatrix_rotationLoop f i j h _).trans
    (q.map_rotationLoop f i j h)

/-- The transport along a path of frames changed by a loop of matrices. -/
theorem toFun_eq_fibreHom_mul {γ γ' : Path f g}
    {P : Path (1 : ↥(DetPos (Fin (finrank ℝ E)))) 1} (h : ∀ s, frameOfMatrix (γ' s) (P s) = γ s) :
    q.toFun γ = q.fibreHom f (FundamentalGroup.fromPath (.mk P)) * q.toFun γ' := by
  let Φ : C(OrientedFrameBundle o × ↥(DetPos (Fin (finrank ℝ E))), OrientedFrameBundle o) :=
    ⟨_, FurtherNotions.SpinReduction.continuous_frameOfMatrix⟩
  have h1 : (γ'.prod P).Homotopic (((Path.refl f).trans γ').prod (P.trans (Path.refl 1))) :=
    ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.reflTrans γ').symm
      (Path.Homotopy.transRefl P).symm⟩
  calc q.toFun γ = q.toFun ((γ'.prod P).map Φ.continuous) := q.toFun_congr fun s => (h s).symm
    _ = q.toFun (((Path.refl f).prod P).map Φ.continuous) *
        q.toFun ((γ'.prod (Path.refl 1)).map Φ.continuous) := by
      rw [q.map_homotopic (h1.map Φ), ← q.map_trans, ← Path.map_trans,
        Path.trans_prod_eq_prod_trans]
    _ = _ := congrArg₂ _ rfl (q.toFun_congr fun s => frameOfMatrix_one (γ' s))

end Manifold.RigidSpinStructure

namespace SpinFloer

variable {d : ℕ}

/-- An even loop of matrices with renamed indices. -/
theorem exists_isEvenClass_cast {n : ℕ} (h : n = d) (P : Path (1 : ↥(DetPos (Fin n))) 1)
    (hP : IsEvenClass (FundamentalGroup.fromPath (.mk P))) :
    ∃ Q : Path (1 : ↥(DetPos (Fin d))) 1, IsEvenClass (FundamentalGroup.fromPath (.mk Q)) ∧
      ∀ s, (Q s).1 = (P s).1.submatrix (finCongr h).symm (finCongr h).symm := by
  subst h
  exact ⟨P, hP, fun _ => rfl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]

/-- **Two frames carried along one curve** by a spin structure, with the same ends, differ by an
even loop of matrices. -/
theorem SpinSubmanifold.IsSpinEdge.exists_isEvenClass {T : Set M} {A : SpinSubmanifold d T}
    {f g : A.Frame} {m : ℝ → M} {F F' : ℝ → (Fin d → ℂ) → Fin d → ℂ} (h : A.IsSpinEdge f g m F)
    (h' : A.IsSpinEdge f g m F') :
    ∃ P : Path (1 : ↥(DetPos (Fin d))) 1, IsEvenClass (FundamentalGroup.fromPath (.mk P)) ∧
      ∀ t v, F t v = F' t (ofRealMatrix d (P (sigmoid t)).1 v) := by
  obtain ⟨γ, hγ, hm⟩ := h
  obtain ⟨γ', hγ', hm'⟩ := h'
  have hproj (s : unitInterval) : OrientedFrameBundle.proj (γ' s) =
      OrientedFrameBundle.proj (γ s) := by
    obtain rfl | rfl | ⟨t, rfl⟩ := Supplements.eq_or_eq_or_exists_sigmoid s
    · rw [γ.source, γ'.source]
    · rw [γ.target, γ'.target]
    · exact A.isSmoothEmbedding.isEmbedding.injective ((hm' t).1.trans (hm t).1.symm)
  let P : Path (1 : ↥(DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))))) 1 :=
    { toFun s := coordinates ⟨(γ' s, γ s), hproj s⟩
      continuous_toFun := OrientedFrameBundle.continuous_coordinates.comp
        ((γ'.continuous.prodMk γ.continuous).subtype_mk _)
      source' := OrientedFrameBundle.coordinates_eq_of_frameOfMatrix_eq
        ((frameOfMatrix_one _).trans (γ'.source.trans γ.source.symm))
      target' := OrientedFrameBundle.coordinates_eq_of_frameOfMatrix_eq
        ((frameOfMatrix_one _).trans (γ'.target.trans γ.target.symm)) }
  have hP (s : unitInterval) : frameOfMatrix (γ' s) (P s) = γ s :=
    OrientedFrameBundle.frameOfMatrix_coordinates ⟨(γ' s, γ s), hproj s⟩
  have key := A.spin.toFun_eq_fibreHom_mul hP
  rw [hγ, hγ', mul_one] at key
  obtain ⟨Q, hQ, hPQ⟩ := exists_isEvenClass_cast (d := d) (by simp) P
    ⟨A.spin.fibreHom f, A.spin.fibreHom_rotationClass f, key.symm⟩
  refine ⟨Q, hQ, fun t v => ?_⟩
  rw [(hm t).2, (hm' t).2, ← hP, A.complexFrame_frameOfMatrix, hPQ]
  rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {r : StripRep d M} {k k' : ℤ}
  {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The limit at an end of the field by which two changes of frame differ. -/
theorem endLimit_div {x y z : M} {Tα Tβ : Set M} {φ : WhitneyClass Tα Tβ x y} (hr : r.IsOver φ)
    {σ : ℤˣ} (he : r.HasEnd z σ) {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB : IsUnit B)
    {θ θ' : Fin d → ℝ}
    (hG : EndLimit (fun p => r.frameInChart z p * G p) (fun s => B * TR.endRotation θ s) σ)
    (hG' : EndLimit (fun p => r.frameInChart z p * G' p) (fun s => B * TR.endRotation θ' s) σ) :
    EndLimit (fun p => Ring.inverse (G' p) * G p) (fun s => TR.endRotation (θ - θ') s) σ := by
  obtain ⟨R, l, hR, hlu, -, hl, -⟩ := exists_rep_end hr he
  have hu (s) (hs : s ∈ Icc (0 : ℝ) 1) : IsUnit (Ring.inverse (l s) * B * TR.endRotation θ' s) :=
    ((hlu s hs).ringInverse.mul hB).mul (isUnit_endRotation θ' s)
  refine (((endLimit_gauge hr ⟨R, hR⟩ hl hlu hG').inverse hu).mul
    (endLimit_gauge hr ⟨R, hR⟩ hl hlu hG)).congr_limit fun s hs => ?_
  have e : TR.endRotation θ s = TR.endRotation θ' s * TR.endRotation (θ - θ') s := by
    rw [← endRotation_add, add_sub_cancel]
  beta_reduce
  rw [e, ← mul_assoc (_ * B), Ring.inverse_mul_cancel_left _ _ (hu s hs)]

namespace IsSpinFrame

variable {T₀ T₁ : Set M} {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁} {c : Caps A₀ A₁}
  {x y : ↥(T₀ ∩ T₁)} {φ : WhitneyClass T₀ T₁ (x : M) y} (h : IsSpinFrame c r x y k G)
  (h' : IsSpinFrame c r x y k' G') (hr : r.IsOver φ)
include h hr

/-- A spin frame intertwines `i` with the complex structure read in the frame of the strip. -/
theorem frameStructure_mul {p : ℝ × ℝ} (hp : p ∈ strip) :
    frameStructure r p * G p = G p * Gauge.mulI d := ContinuousLinearMap.ext fun v =>
  (congrArg (r.coframe p) (h.map_smul_I p hp v).symm).trans
    (DFunLike.congr_fun (hr.2.1 p hp).2 _)

include h'

/-- Two spin frames along one strip differ by a complex linear field. -/
theorem commute_div {p : ℝ × ℝ} (hp : p ∈ strip) :
    Commute (Ring.inverse (G' p) * G p) (Gauge.mulI d) := by
  have hu := ContinuousLinearMap.isUnit_iff_bijective.2 (h'.bijective p hp)
  refine hu.mul_left_cancel ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul,
    ← h.frameStructure_mul hr hp, ← h'.frameStructure_mul hr hp, mul_assoc,
    Ring.mul_inverse_cancel_left _ _ hu]

/-- On the edges two spin frames along one strip differ by even loops of matrices. -/
theorem exists_isEvenClass {e : ℝ} (he : e = 0 ∨ e = 1) :
    ∃ x, HasEdgeClass (fun p => Ring.inverse (G' p) * G p) e x ∧ IsEvenClass x := by
  have key {T : Set M} {A : SpinSubmanifold d T} {f g : A.Frame} {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1)
      (h1 : A.IsSpinEdge f g (fun t => r.map (e, t)) fun t v => r.frame (e, t) (G (e, t) v))
      (h2 : A.IsSpinEdge f g (fun t => r.map (e, t)) fun t v => r.frame (e, t) (G' (e, t) v)) :
      ∃ x, HasEdgeClass (fun p => Ring.inverse (G' p) * G p) e x ∧ IsEvenClass x := by
    obtain ⟨P, hP, hF⟩ := h1.exists_isEvenClass h2
    refine ⟨_, ⟨P, rfl, fun t => ?_⟩, hP⟩
    have hp : ((e, t) : ℝ × ℝ) ∈ strip := ⟨he, mem_univ _⟩
    have h3 : G (e, t) = G' (e, t) * ofRealMatrix d (P (sigmoid t)).1 := ContinuousLinearMap.ext
      fun v => LeftInverse.injective (g := r.coframe (e, t))
        (fun w => DFunLike.congr_fun (hr.2.1 _ hp).2 w) (hF t v)
    beta_reduce
    rw [h3, Ring.inverse_mul_cancel_left _ _
      (ContinuousLinearMap.isUnit_iff_bijective.2 (h'.bijective _ hp))]
  rcases he with rfl | rfl
  · exact key (left_mem_Icc.2 zero_le_one) h.edge_snd h'.edge_snd
  · exact key (right_mem_Icc.2 zero_le_one) h.edge_fst h'.edge_fst

variable (hx : ∃ B θ, IsEndBasis (d := d) T₀ T₁ x B θ)
  (hy : ∃ B θ, IsEndBasis (d := d) T₀ T₁ y B θ)
include hx hy

/-- **Two spin frames along one strip** differ by a field that is real on the edges and one at the
ends, and make the same number of full turns. -/
theorem isRealChange_div : IsRealChange (fun p => Ring.inverse (G' p) * G p) ∧
    shiftEnd k (c.angle y) = shiftEnd k' (c.angle y) := by
  have hG := h.isStripGauge hr
  have hG' := h'.isStripGauge hr
  have hM := (contDiffOn_inverse hG'.contDiffOn hG'.isUnit).mul hG.contDiffOn
  have hu (p) (hp : p ∈ strip) : IsUnit (Ring.inverse (G' p) * G p) :=
    (hG'.isUnit p hp).ringInverse.mul (hG.isUnit p hp)
  have he (p) (hp : p ∈ strip) (he : p.1 = 0 ∨ p.1 = 1) :
      ∃ A ∈ DetPos (Fin d), Ring.inverse (G' p) * G p = ofRealMatrix d A := by
    obtain ⟨_, ⟨P, -, hP⟩, -⟩ := h.exists_isEvenClass h' hr he
    exact ⟨_, (P (sigmoid p.2)).2, hP p.2⟩
  have hl := (endLimit_div hr hr.2.2.2.2.2.1 (c.isEndBasis x hx 0).isUnit hG.left
    hG'.left).congr_limit (m := fun _ => 1) fun s _ => by ext v i; simp
  have hk : shiftEnd k (c.angle y) = shiftEnd k' (c.angle y) := by
    rcases d.eq_zero_or_pos with rfl | hd
    · exact Subsingleton.elim _ _
    · have h0 := eq_zero_of_real_edges hd (n := k' - k) hM.continuousOn
        (fun p hp => ⟨hu p hp, h.commute_div h' hr hp⟩) he hl
        ((endLimit_div hr hr.2.2.2.2.2.2 (c.isEndBasis y hy 0).isUnit hG.right
          hG'.right).congr_limit fun s _ => ?_)
      · rw [sub_eq_zero.1 h0]
      · show TR.endRotation _ s = TR.endRotation _ s
        congr 1
        rw [shiftEnd_eq_add k, shiftEnd_eq_add k']
        funext i
        simp only [shiftEnd, Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
        split_ifs <;> push_cast <;> ring
  refine ⟨⟨hM, hu, fun p hp => h.commute_div h' hr hp, fun p hp hs v hv => ?_, fun ς => ?_⟩, hk⟩
  · obtain ⟨A, -, e⟩ := he p hp hs
    exact e ▸ ofRealMatrix_mem_realVectors A hv
  · rcases Int.units_eq_one_or ς with rfl | rfl
    · exact (endLimit_div hr hr.2.2.2.2.2.2 (c.isEndBasis y hy 0).isUnit hG.right
        (hk ▸ hG'.right)).congr_limit fun s _ => by ext v i; simp
    · exact hl

/-- **Two spin frames along one strip** give each framing of its operator the same sign. -/
theorem sign_eq (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexPath d M))
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hs : IsModelSign (c.angle x) (shiftEnd k (c.angle y)) sgn) {f : StripBorder d}
    (hf : f.IsFraming (r.operator (complexPath d M)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    sgn (gaugePotential r G') (changeBorder G' (fun p => Ring.inverse (G' p)) f) =
      sgn (gaugePotential r G) (changeBorder G (fun p => Ring.inverse (G p)) f) := by
  obtain ⟨hM, -⟩ := h.isRealChange_div h' hr hx hy
  have hG := h.isStripGauge hr
  have hG' := h'.isStripGauge hr
  have hi := fun (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) => complexPath_apply (d := d) (X := M) s
  have hq : IsNormalStrip φ (c.angle x) (shiftEnd k (c.angle y)) (Links5.regauge r G) :=
    isNormalStrip_regauge hI hr hG (by simpa [shiftEnd_zero] using c.isEndBasis x hx 0)
      (c.isEndBasis y hy k)
  have hfr : IsModelFraming (changeBorder G (fun p => Ring.inverse (G p)) f)
      (gaugePotential r G) := by
    have := isFraming_changeBorder hi hr hq.isOver hG.contDiffOn hG.isUnit
      (fun _ _ => ⟨rfl, rfl, rfl⟩) hf hI
    rwa [hq.operator_eq hi] at this
  have key := hM.hasChangeSign_one hq.isGeneric_left hq.isGeneric_right hs
    (fun e he => h.exists_isEvenClass h' hr he) _ _ hq.isPotential hfr
  have e1 (p) (hp : p ∈ strip) : G' p * (Ring.inverse (G' p) * G p) = G p :=
    Ring.mul_inverse_cancel_left _ _ (hG'.isUnit p hp)
  have e2 : Links5.moveBorder (fun p => Ring.inverse (G' p) * G p)
      (changeBorder G (fun p => Ring.inverse (G p)) f) =
        changeBorder G' (fun p => Ring.inverse (G' p)) f := by
    rw [Links5.moveBorder, transport_transport]
    exact changeBorder_congr (G' := fun p => G p * Ring.inverse (Ring.inverse (G' p) * G p))
      (H' := fun p => Ring.inverse (G' p) * G p * Ring.inverse (G p)) hf.1 hf.2.1
      (fun p hp => (congrArg (· * _) (e1 p hp).symm).trans
        (Ring.mul_inverse_cancel_right _ _ (hM.isUnit p hp)))
      fun p hp => Ring.mul_inverse_cancel_right _ _ (hG.isUnit p hp)
  rw [one_mul, e2] at key
  exact (hs.congr hq.isGeneric_left hq.isGeneric_right (hM.isPotential hq.isPotential)
    (fun p hp => (intertwines_gaugePotential hG'.contDiffOn hG'.isUnit
      (fun p hp => h'.frameStructure_mul hr hp) hM.contDiffOn hM.isUnit hM.commute
      fun p hp => (e1 p hp).symm).eq_changePotential hp (hM.isUnit p hp))
    (e2 ▸ hM.isModelFraming hq.isGeneric_left hq.isGeneric_right hq.isPotential hfr)).trans key

end IsSpinFrame

end SpinFloer
