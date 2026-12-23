/-
Annular bands in a surface and the official framed circles.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.AnnulusMap
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Manifold.FramedSphere
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap

/-!
# Annular bands and framed circles

The proofs describe a tube around a simple closed curve in a surface by an annular band: a smooth
map of the plane of period one in the first variable, injective modulo the period, with bijective
differentials.  The official tubes are the framed circles `Manifold.FramedSphere.Embedding o 1 1`,
the embeddings of `S¹ × D¹` that reverse orientation.  The covering `annulusPoint` of the annulus
`S¹ × ℝ` by the plane takes one to the other.

## Main results

* `Published2.Links.FramedCircle.exists_framedCircle`: a band, turned upside down if it preserves
  orientation, restricts to a framed circle.
* `Published2.Links.FramedCircle.exists_band`: a framed circle is a band, once its disc `D¹` is
  stretched to the line.
-/

open Function Metric Module Set
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Published2.Links.FramedCircle

/-- The point of the annulus `S¹ × ℝ` with angle `q.1` turns and height `q.2`. -/
def annulusPoint (q : ℝ × ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 × EuclideanSpace ℝ (Fin 1) :=
  (Manifold.anglePoint (EuclideanSpace.single 0 (2 * π * q.1)), EuclideanSpace.single 0 q.2)

/-- The point of the circle with angle `q.1` turns, multiplied by `q.2`, has the polar coordinates
`q`. -/
theorem smul_annulusPoint_fst (q : ℝ × ℝ) :
    q.2 • ((annulusPoint q).1 : EuclideanSpace ℝ (Fin (1 + 1))) = Canon.turnPolar q := by
  ext i
  fin_cases i
  · simp [-Complex.ofReal_mul, annulusPoint, Manifold.anglePoint, Canon.turnPolar,
      Complex.exp_ofReal_mul_I_re]
  · simp [-Complex.ofReal_mul, annulusPoint, Manifold.anglePoint, Canon.turnPolar,
      Complex.exp_ofReal_mul_I_im]

/-- The covering of the annulus by the plane is a local diffeomorphism. -/
theorem isLocalDiffeomorph_annulusPoint :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ annulusPoint := by
  have h1 : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ Manifold.anglePoint :=
    Manifold.Orientation.Preserves.isLocalDiffeomorph Manifold.preservesAt_anglePoint
      Manifold.contMDiff_anglePoint
  have hs : ContDiff ℝ ∞ fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t :=
    contDiff_piLp' _ fun i => by
      fin_cases i
      simpa using contDiff_fun_id
  have hp : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 1) => v 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  let L : Diffeomorph 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ∞ :=
    { toFun := fun q => (EuclideanSpace.single 0 (2 * π * q.1), EuclideanSpace.single 0 q.2)
      invFun := fun p => ((2 * π)⁻¹ * p.1 0, p.2 0)
      left_inv := fun q => by
        simp only [PiLp.single_apply, if_true]
        exact Prod.ext (inv_mul_cancel_left₀ Real.two_pi_pos.ne' _) rfl
      right_inv := fun p => by
        refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i
        · simpa using mul_inv_cancel_left₀ Real.two_pi_pos.ne' (p.1 0)
        · simp
      contMDiff_toFun := (hs.comp (contDiff_const.mul contDiff_fst)).contMDiff.prodMk
        (hs.comp contDiff_snd).contMDiff
      contMDiff_invFun := ((contDiff_const.mul hp).contMDiff.comp contMDiff_fst).prodMk_space
        (hp.contMDiff.comp contMDiff_snd) }
  intro q
  exact (L.isLocalDiffeomorph q).comp ((𝓡 1).prod (𝓡 1)) _
    ((h1.prodMap (Diffeomorph.refl (𝓡 1) (EuclideanSpace ℝ (Fin 1)) ∞).isLocalDiffeomorph) (L q))

/-- Every point of the annulus has an angle and a height. -/
theorem surjective_annulusPoint : Surjective annulusPoint := fun p => by
  obtain ⟨v, hv⟩ := Manifold.exists_anglePoint_eq p.1
  refine ⟨((2 * π)⁻¹ * v 0, p.2 0),
    Prod.ext (Eq.trans (congrArg Manifold.anglePoint ?_) hv) ?_⟩
  · ext i
    fin_cases i
    simpa using mul_inv_cancel_left₀ Real.two_pi_pos.ne' (v 0)
  · ext i
    fin_cases i
    simp [annulusPoint]

/-- Two angles and heights name one point of the annulus exactly when the heights agree and the
angles differ by whole turns. -/
theorem annulusPoint_eq_iff {p q : ℝ × ℝ} :
    annulusPoint p = annulusPoint q ↔ p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m := by
  constructor
  · intro h
    refine ⟨by simpa [annulusPoint] using congrArg (fun x => x.2 0) h, ?_⟩
    refine (Canon.turnPolar_eq (p := (p.1, 1)) (q := (q.1, 1)) one_pos one_pos ?_).2
    rw [← smul_annulusPoint_fst, ← smul_annulusPoint_fst]
    exact congrArg (fun x => (1 : ℝ) • (x.1 : EuclideanSpace ℝ (Fin (1 + 1)))) h
  · rintro ⟨h2, m, h1⟩
    refine Prod.ext (Subtype.ext ?_) (by simp [annulusPoint, h2])
    ext i
    have h : 2 * π * q.1 = 2 * π * p.1 + m * (2 * π) := by rw [h1]; ring
    fin_cases i <;> simp [annulusPoint, Manifold.anglePoint, h]

/-- The usual map of an inner product space onto its unit ball is a local diffeomorphism. -/
theorem isLocalDiffeomorph_univUnitBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (OpenPartialHomeomorph.univUnitBall : E → E) := fun _ =>
  ⟨{ toPartialEquiv := OpenPartialHomeomorph.univUnitBall.toPartialEquiv
     open_source := OpenPartialHomeomorph.univUnitBall.open_source
     open_target := OpenPartialHomeomorph.univUnitBall.open_target
     contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
     contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn },
    trivial, fun _ _ => rfl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {e : ℝ × ℝ → M}

/-- A band is a local diffeomorphism of the plane. -/
theorem isLocalDiffeomorph_band (he : Canon.IsAnnularBand (𝓡 2) e) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e := fun q =>
  (he.isBandOn (w := |q.2| + 1) (by positivity)).isLocalDiffeomorphAt
    (show |q.2| < |q.2| + 1 by linarith)

/-- A band factors through the annulus, by an injective local diffeomorphism. -/
theorem exists_annulusMap (he : Canon.IsAnnularBand (𝓡 2) e) :
    ∃ F : sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 × EuclideanSpace ℝ (Fin 1) → M,
      (∀ q, F (annulusPoint q) = e q) ∧ Injective F ∧
        IsLocalDiffeomorph ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ F := by
  have key : ∀ q, e (surjInv surjective_annulusPoint (annulusPoint q)) = e q := fun q => by
    obtain ⟨h2, m, h1⟩ :=
      annulusPoint_eq_iff.1 (surjInv_eq surjective_annulusPoint (annulusPoint q))
    set p := surjInv surjective_annulusPoint (annulusPoint q)
    rw [show q = (p.1 + m, p.2) from Prod.ext h1 h2.symm, he.apply_add_int]
  refine ⟨fun p => e (surjInv surjective_annulusPoint p), key, fun p p' h => ?_, fun p => ?_⟩
  · rw [← surjInv_eq surjective_annulusPoint p, ← surjInv_eq surjective_annulusPoint p']
    exact annulusPoint_eq_iff.2 (he.injective_mod _ _ h)
  · obtain ⟨q, rfl⟩ := surjective_annulusPoint p
    exact Manifold.isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_annulusPoint q)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorph_band he q)
        (.of_forall fun q => (key q).symm))

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

/-- For every orientation of the surface there is a framed circle which is the restriction of a
given band, or of the band turned upside down. -/
theorem exists_framedCircle (he : Canon.IsAnnularBand (𝓡 2) e)
    (o : Manifold.Orientation (𝓡 2) M) :
    ∃ T : Manifold.FramedSphere.Embedding o 1 1,
      (∀ p q, annulusPoint q = (p.1, (p.2 : EuclideanSpace ℝ (Fin 1))) → T.toFun p = e q) ∨
      ∀ p q, annulusPoint q = (p.1, (p.2 : EuclideanSpace ℝ (Fin 1))) →
        T.toFun p = e (q.1, -q.2) := by
  obtain ⟨F, hFe, hFi, hF⟩ := exists_annulusMap he
  have hconn : IsPreconnected (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×
      EuclideanSpace ℝ (Fin 1))) := by
    rw [← surjective_annulusPoint.range_eq]
    exact isPreconnected_range isLocalDiffeomorph_annulusPoint.contMDiff.continuous
  have hval : Injective fun p : sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 => (p.1, (p.2 : EuclideanSpace ℝ (Fin 1))) :=
    injective_id.prodMap Subtype.val_injective
  rcases ((Manifold.sphereOrientation 1).prod
    (Manifold.Orientation.euclidean 1)).forall_preservesAt_or_forall_neg o (n := ∞) (by simp) hconn
    fun p _ => hF p with h | h
  · let r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y => 0 + (-1 : ℝ) • y
    have hr : ContDiff ℝ ∞ r := contDiff_const.add (contDiff_id.const_smul _)
    have hri : Injective r := fun y z hyz => by simpa [r] using hyz
    refine ⟨{ toFun := fun p => F (p.1, r p.2)
              injective' := hFi.comp ((injective_id.prodMap hri).comp hval)
              exists_extension' := ⟨fun p => F (p.1, r p.2),
                hF.contMDiff.comp (contMDiff_id.prodMap hr.contMDiff), fun _ => rfl,
                fun p => ?_⟩ }, .inr fun p q hq => ?_⟩
    · have h1 := (Manifold.Orientation.preservesAt_id (Manifold.sphereOrientation 1) p.1).prodMap
        (p := (p.1, (p.2 : EuclideanSpace ℝ (Fin 1))))
        (Manifold.Orientation.euclidean_one_preservesAt_neg_affine_of_neg 0 (b := -1) (by norm_num)
          (p.2 : EuclideanSpace ℝ (Fin 1))) mdifferentiableAt_id
          (hr.contMDiff.mdifferentiableAt (by simp))
      rw [Manifold.Orientation.prod_neg] at h1
      exact (Manifold.Orientation.preservesAt_neg_neg_iff.2
        (h (Prod.map id r (p.1, (p.2 : EuclideanSpace ℝ (Fin 1)))) trivial)).comp h1
        (hF.contMDiff.mdifferentiable (by simp) _)
        ((contMDiff_id.prodMap hr.contMDiff).mdifferentiable (n := ∞) (by simp) _)
    · show F (p.1, r p.2) = _
      rw [← hFe]
      refine congrArg F (Prod.ext (congrArg Prod.fst hq).symm ?_)
      refine (congrArg (fun x => r x.2) hq).symm.trans ?_
      ext i
      fin_cases i
      simp [r, annulusPoint]
  · exact ⟨{ toFun := fun p => F (p.1, p.2)
             injective' := hFi.comp hval
             exists_extension' := ⟨F, hF.contMDiff, fun _ => rfl, fun p => h _ trivial⟩ },
      .inl fun p q hq => by rw [← hFe, hq]⟩

/-- Every framed circle is a band, once its disc `D¹` is stretched to the line by the inverse of
`OpenPartialHomeomorph.univUnitBall`. -/
theorem exists_band {o : Manifold.Orientation (𝓡 2) M}
    (T : Manifold.FramedSphere.Embedding o 1 1) :
    ∃ e : ℝ × ℝ → M, Canon.IsAnnularBand (𝓡 2) e ∧ ∀ p q,
      Prod.map id OpenPartialHomeomorph.univUnitBall (annulusPoint q) =
        (p.1, (p.2 : EuclideanSpace ℝ (Fin 1))) → e q = T.toFun p := by
  obtain ⟨F, hF, hFT, hFo⟩ := T.exists_extension'
  let G : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun q =>
    ((annulusPoint q).1, ⟨OpenPartialHomeomorph.univUnitBall (annulusPoint q).2,
      ball_subset_closedBall (OpenPartialHomeomorph.univUnitBall.map_source trivial)⟩)
  have hG : ∀ p q, G p = G q ↔ p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m := fun p q => by
    rw [← annulusPoint_eq_iff]
    refine ⟨fun h => Prod.ext (congrArg Prod.fst h :) ?_, fun h => ?_⟩
    · exact OpenPartialHomeomorph.univUnitBall.injOn trivial trivial
        (congrArg (fun x => (x.2 : EuclideanSpace ℝ (Fin 1))) h)
    · simp only [G, h]
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun q => T.toFun (G q) := fun q => by
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ (.of_forall fun q => hFT (G q))
    have h1 := (isLocalDiffeomorph_annulusPoint q).comp ((𝓡 1).prod (𝓡 1)) _
      ((Diffeomorph.refl (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)
        ∞).isLocalDiffeomorph.prodMap isLocalDiffeomorph_univUnitBall (annulusPoint q))
    exact h1.comp (𝓡 2) M ((hFo (G q)).isLocalDiffeomorphAt
      (BoundarylessManifold.isInteriorPoint' _) (.of_forall fun p => hF p))
  refine ⟨fun q => T.toFun (G q), ⟨hl.contMDiff, fun x s => ?_, fun p q h => ?_, fun q => ?_⟩,
    fun p q h => ?_⟩
  · exact congrArg T.toFun ((hG _ _).2 ⟨rfl, -1, by simp⟩)
  · exact (hG _ _).1 (T.injective' h)
  · exact ((hl q).mfderivToContinuousLinearEquiv (by simp)).bijective
  · exact congrArg T.toFun (Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg Prod.snd h :)))

end Published2.Links.FramedCircle

end
