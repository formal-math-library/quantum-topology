import Canon.Topology.Knot.KhovanovRozansky.Cobordism
import Canon.Lemmas.KhovanovRozansky.CircleCorner
import Mathlib.Analysis.Complex.Basic

/-!
# Round circles in the ball and a disc below them

Tangles without end points for the tests of movies: the empty tangle and the images of the circle
of radius `1 / 2` under injective linear maps, together with the disc of radius `1 / 2` in the
plane and the horizontal homothety by `1 / 4`.
-/

open Set Topology OneCobordism

namespace KhovanovRozansky.MovieModels

/-- The orientation map on no points. -/
def noSigns : Empty → ℤˣ := Empty.elim

/-- The orientation map on no points is balanced. -/
theorem noSigns_balanced : IsBalanced noSigns := by
  simp only [IsBalanced, Nat.card_of_isEmpty]

instance : IsEmpty (zeroManifold noSigns noSigns_balanced).Pt := inferInstanceAs (IsEmpty Empty)

/-- The object made of one circle. -/
def loopObj : OneManifold Empty noSigns noSigns_balanced where
  arc := Equiv.equivOfIsEmpty _ _
  circles := 1

/-- The empty family of points of the unit circle. -/
def noEnds : Empty ↪ ℝ × ℝ := Function.Embedding.ofIsEmpty

/-- The object without points, without arcs and without circles. -/
def noObj : OneManifold Empty noSigns noSigns_balanced where
  arc := Equiv.equivOfIsEmpty _ _
  circles := 0

instance : IsEmpty noObj.space :=
  ⟨fun x => by
    rcases x with ⟨t, -⟩ | ⟨j, -⟩
    · exact isEmptyElim t
    · exact j.elim0⟩

/-- The tangle without components. -/
def noTangle : BallTangle noEnds noSigns noSigns_balanced where
  onCircle i := i.elim
  N := noObj
  emb := isEmptyElim
  isEmbedding := .of_subsingleton _
  boundary i := i.elim
  interior x := isEmptyElim x
  regular := ⟨fun t => isEmptyElim t, fun j => j.elim0⟩

/-- The tangle without end points that is the image of the circle of radius `1 / 2` under an
injective linear map that keeps it in the open ball. -/
noncomputable def circleImage (A : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ) (hA : Function.Injective A)
    (hin : ∀ θ, (A (CircleCorner.circlePoint θ)).1.1 ^ 2 + (A (CircleCorner.circlePoint θ)).1.2 ^ 2 +
      (A (CircleCorner.circlePoint θ)).2 ^ 2 < 1) :
    BallTangle noEnds noSigns noSigns_balanced where
  onCircle i := i.elim
  N := loopObj
  emb := Sum.elim (fun x => isEmptyElim x.1) fun x => A (CircleCorner.circlePoint x.2)
  isEmbedding := by
    refine (Continuous.isClosedEmbedding (Continuous.sumElim (continuous_sigma fun t =>
      isEmptyElim t) (continuous_sigma fun _ =>
        A.continuous.comp CircleCorner.continuous_circlePoint)) ?_).isEmbedding
    rintro (⟨t, -⟩ | ⟨j, θ⟩) (⟨t', -⟩ | ⟨j', θ'⟩) h
    · exact isEmptyElim t
    · exact isEmptyElim t
    · exact isEmptyElim t'
    · have hj : ∀ a b : Fin 1, a = b := fun a b => Subsingleton.elim a b
      obtain rfl : j = j' := hj j j'
      cases CircleCorner.circlePoint_injective (hA h)
      rfl
  boundary i := i.elim
  interior x _ := by
    rcases x with ⟨t, -⟩ | ⟨j, θ⟩
    · exact isEmptyElim t
    · exact hin θ
  regular := by
    refine ⟨fun t => isEmptyElim t, fun _ => ⟨fun u => A (CircleCorner.circlePath u),
      A.contDiff.comp CircleCorner.contDiff_circlePath, fun u h => ?_,
      fun θ => congrArg A (CircleCorner.circlePoint_coe θ)⟩⟩
    have hd : HasDerivAt (fun u => A (CircleCorner.circlePath u))
        (A (deriv CircleCorner.circlePath u)) u :=
      A.hasFDerivAt.comp_hasDerivAt u (CircleCorner.hasDerivAt_circlePath u).differentiableAt.hasDerivAt
    rw [hd.deriv] at h
    exact CircleCorner.deriv_circlePath_ne u (hA (h.trans (map_zero A).symm))

/-- The circle under the linear map `A`. -/
theorem range_circleImage {A : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ} (hA : Function.Injective A) (hin) :
    range (circleImage A hA hin).emb = A '' {v | v.1.1 ^ 2 + v.1.2 ^ 2 = 1 / 4 ∧ v.2 = 0} := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    rcases x with ⟨t, -⟩ | ⟨j, θ⟩
    · exact isEmptyElim t
    · exact ⟨_, ⟨CircleCorner.circlePoint_sq θ, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    obtain ⟨θ, hθ⟩ := CircleCorner.exists_circlePoint_eq h1 h2
    exact ⟨.inr ⟨(0 : Fin 1), θ⟩, congrArg A hθ⟩

/-- The homothety by `1 / 2`. -/
noncomputable def halfMap : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
  (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _

/-- The rotation about the first axis that takes the second axis to the third. -/
noncomputable def uprightMap : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))

/-- The reflection of the second axis. -/
noncomputable def flipMap : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
    (-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))).prod
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)

/-- The circle of radius `1 / 4` about the centre in the plane of the great circle. -/
noncomputable def smallCircle : BallTangle noEnds noSigns noSigns_balanced :=
  circleImage halfMap (fun v w h => smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h)
    fun θ => by
      have h := CircleCorner.circlePoint_sq θ
      show (1 / 2 * (CircleCorner.circlePoint θ).1.1) ^ 2 +
        (1 / 2 * (CircleCorner.circlePoint θ).1.2) ^ 2 + (1 / 2 * (0 : ℝ)) ^ 2 < 1
      nlinarith

/-- A circle in a vertical plane. -/
noncomputable def uprightCircle : BallTangle noEnds noSigns noSigns_balanced :=
  circleImage uprightMap
    (fun v w h => Prod.ext (Prod.ext (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2) h))
      (congrArg (fun x => x.1.2) h))
    fun θ => by
      have h := CircleCorner.circlePoint_sq θ
      show (CircleCorner.circlePoint θ).1.1 ^ 2 + (0 : ℝ) ^ 2 +
        (CircleCorner.circlePoint θ).1.2 ^ 2 < 1
      nlinarith

/-- The round circle run through the other way. -/
noncomputable def reversedCircle : BallTangle noEnds noSigns noSigns_balanced :=
  circleImage flipMap
    (fun v w h => Prod.ext (Prod.ext (congrArg (fun x => x.1.1) h)
      (neg_inj.1 (congrArg (fun x => x.1.2) h))) (congrArg (fun x => x.2) h))
    fun θ => by
      have h := CircleCorner.circlePoint_sq θ
      show (CircleCorner.circlePoint θ).1.1 ^ 2 + (-(CircleCorner.circlePoint θ).1.2) ^ 2 +
        (0 : ℝ) ^ 2 < 1
      nlinarith

/-- The small circle is the circle of radius `1 / 4`. -/
theorem range_smallCircle :
    range smallCircle.emb = {v | v.1.1 ^ 2 + v.1.2 ^ 2 = 1 / 16 ∧ v.2 = 0} := by
  refine (range_circleImage _ _).trans ?_
  ext v
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    exact ⟨by show (1 / 2 * w.1.1) ^ 2 + (1 / 2 * w.1.2) ^ 2 = 1 / 16; nlinarith,
      by show 1 / 2 * w.2 = 0; rw [h2, mul_zero]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(2 : ℝ) • v, ⟨?_, ?_⟩, ?_⟩
    · show (2 * v.1.1) ^ 2 + (2 * v.1.2) ^ 2 = 1 / 4
      nlinarith
    · show 2 * v.2 = 0
      rw [h2, mul_zero]
    · show (1 / 2 : ℝ) • (2 : ℝ) • v = v
      rw [smul_smul]
      norm_num

/-- The closed disc of radius `1 / 2` in the plane. -/
def halfDisc : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 ≤ 1 / 4}

/-- The plane as the complex numbers, the disc of radius `1 / 2` becoming the unit disc. -/
noncomputable def planeHomeomorph : ℝ × ℝ ≃ₜ ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.symm.trans (Homeomorph.mulLeft₀ 2 two_ne_zero)

theorem norm_planeHomeomorph (x : ℝ × ℝ) :
    ‖planeHomeomorph x‖ ^ 2 = 4 * (x.1 ^ 2 + x.2 ^ 2) := by
  show ‖(2 : ℂ) * (⟨x.1, x.2⟩ : ℂ)‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.norm_ofNat, Complex.sq_norm, Complex.normSq_mk]
  ring

theorem halfDisc_eq_preimage : halfDisc = planeHomeomorph ⁻¹' Metric.closedBall 0 1 := by
  ext x
  have h := norm_planeHomeomorph x
  rw [mem_preimage, mem_closedBall_zero_iff]
  show x.1 ^ 2 + x.2 ^ 2 ≤ 1 / 4 ↔ _
  constructor <;> intro h' <;> nlinarith [norm_nonneg (planeHomeomorph x)]

theorem interior_halfDisc : interior halfDisc = {x | x.1 ^ 2 + x.2 ^ 2 < 1 / 4} := by
  rw [halfDisc_eq_preimage, ← planeHomeomorph.preimage_interior,
    interior_closedBall _ one_ne_zero]
  ext x
  have h := norm_planeHomeomorph x
  rw [mem_preimage, mem_ball_zero_iff]
  show _ ↔ x.1 ^ 2 + x.2 ^ 2 < 1 / 4
  constructor <;> intro h' <;> nlinarith [norm_nonneg (planeHomeomorph x)]

/-- The horizontal homothety by `1 / 4`, the same at all times. -/
noncomputable def quarter (_ : ℝ) : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
  ((Homeomorph.mulLeft₀ (1 / 4 : ℝ) (by norm_num)).prodCongr
    (Homeomorph.mulLeft₀ (1 / 4 : ℝ) (by norm_num))).prodCongr (Homeomorph.refl ℝ)

/-- The circle of radius `1 / 2`. -/
noncomputable def roundCircle : BallTangle noEnds noSigns noSigns_balanced :=
  circleImage (ContinuousLinearMap.id ℝ _) (fun _ _ h => h) fun θ => by
    have h := CircleCorner.circlePoint_sq θ
    show (CircleCorner.circlePoint θ).1.1 ^ 2 + (CircleCorner.circlePoint θ).1.2 ^ 2 +
      (0 : ℝ) ^ 2 < 1
    nlinarith

end KhovanovRozansky.MovieModels
