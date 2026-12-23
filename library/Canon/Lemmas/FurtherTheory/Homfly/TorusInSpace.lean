/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.CoreBand
import Canon.Lemmas.Homfly.FramedSkein.DegreeGrading
import Canon.Lemmas.Homfly.FramedSkein.LinkingFunctional
import Canon.Lemmas.Homfly.FramedSkein.StackedSlopes
import Canon.Lemmas.Homfly.FramedSkein.TorusPlacement
import Canon.Lemmas.Homfly.PlaneValue.ClosedBraid
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Skein.LensSpace.Shell
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Bridge
import Canon.Lemmas.SkeinStructure.SolidTorus.PlaneMap
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.PowerSumValue

/-!
# The standard torus in space

The thickened torus lies in space around the unknot, the first circle running along it and the
second around it.  The annulus around the first circle is isotopic to the planar annulus, so a
closed braid decorating the first circle has the value of its closure in the plane.

## Main definitions and results

* `FurtherTheory.torusInSpace`: the embedding.
* `FurtherTheory.mk_shell_slopeEmbedding_one`: the isotopy of the annuli.
* `FurtherTheory.exists_axisValue`: the values of closed braids decorating the first circle.
* `FurtherTheory.mk_slopeBand_notMem_degreePiece`: the class of a curve on the torus is seen.
-/

open scoped Manifold ContDiff
open Function Homfly Homfly.TorusPlacement Set Skein SkeinStructure SkeinStructure.BandBridge

noncomputable section

namespace FurtherTheory

section Isotopy

variable {n : ℕ} {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}

/-- A path of embeddings of the plane which starts at the identity moves a link of the solid torus
by an isotopy. -/
theorem exists_mk_planeMap_eq (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    {P Q : ℝ → ℝ × ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => P q.1 q.2)
    (hQ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Q q.1 q.2) (hQP : ∀ u, LeftInverse (Q u) (P u))
    (h0 : ∀ q, P 0 q = q) :
    ∃ h : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun i p => planeMap (P 1) (b i p),
      OrientedLinkClass.mk _ h = OrientedLinkClass.mk b hb := by
  have h : ∀ u, IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun i p => planeMap (P u) (b i p) := fun u =>
    isBandFamily_planeMap hb (hP.comp (contDiff_const.prodMk contDiff_id)) (hQP u) fun q =>
      (hQ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  exact ⟨h 1, (mk_comp_planeMap_eq hb hP h
    (funext fun i => funext fun p => by simp [planeMap, h0]) rfl hb (h 1)).symm⟩

/-- The annulus around the first circle of the torus in the coordinates of the solid torus. -/
theorem shell_slopeEmbedding_one (q : (Circle × ℝ) × ℝ) :
    Lens.shell (slopeEmbedding 1 q) =
      ((q.1.1, Real.exp (q.2 - 1 / 2 * Real.log (1 + q.1.2 ^ 2))),
        -(q.1.2 * Real.exp (q.2 - 1 / 2 * Real.log (1 + q.1.2 ^ 2)))) := by
  obtain ⟨⟨l, r⟩, t⟩ := q
  have hp : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have he : Real.exp (t - 1 / 2 * Real.log (1 + r ^ 2)) =
      Real.exp t * (Real.sqrt (1 + r ^ 2))⁻¹ := by
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_log (Real.sqrt_pos.2 hp), Real.log_sqrt hp.le,
      one_div_mul_eq_div]
  have hs : slopeEmbedding 1 ((l, r), t) = ((l, Circle.exp (Real.arctan r)), t) := by
    simp [slopeEmbedding, thickMatrix, axisAnnulus]
  simp only [hs, he, Lens.shell, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_arctan, Real.sin_arctan]
  exact Prod.ext (Prod.ext rfl (by simp only; ring)) (by simp only; ring)

/-- The annulus around the first circle of the torus is isotopic, in the solid torus, to the
standard one. -/
theorem mk_shell_slopeEmbedding_one
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    (h : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun i p => Lens.shell (slopeEmbedding 1 (b i p))) :
    OrientedLinkClass.mk (fun i p => Lens.shell (slopeEmbedding 1 (b i p))) h =
      OrientedLinkClass.mk b hb := by
  have hlog : ContDiff ℝ ∞ fun r : ℝ => Real.log (1 + r ^ 2) :=
    ContDiff.log (by fun_prop) fun r => by positivity
  obtain ⟨h1, e1⟩ := exists_mk_planeMap_eq hb
    (P := fun u q => (q.1, q.2 - u / 2 * Real.log (1 + q.1 ^ 2)))
    (Q := fun u q => (q.1, q.2 + u / 2 * Real.log (1 + q.1 ^ 2)))
    ((contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).sub
      ((contDiff_fst.div_const 2).mul (hlog.comp (contDiff_fst.comp contDiff_snd)))))
    ((contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).add
      ((contDiff_fst.div_const 2).mul (hlog.comp (contDiff_fst.comp contDiff_snd)))))
    (fun u q => by simp) fun q => by simp
  obtain ⟨h2, e2⟩ := exists_mk_planeMap_eq h1
    (P := fun u q => (q.1 * Real.exp (u * q.2), q.2))
    (Q := fun u q => (q.1 * Real.exp (-(u * q.2)), q.2)) (by fun_prop) (by fun_prop)
    (fun u q => by simp [mul_assoc, ← Real.exp_add]) fun q => by simp
  have hexp : ∀ t, 0 < deriv Real.exp t := fun t => by rw [Real.deriv_exp]; exact Real.exp_pos t
  obtain ⟨h4, e4⟩ := exists_mk_planeMap_eq (h2.prodMap_id Real.contDiff_exp hexp)
    (P := fun u q => (Real.cos (u * (Real.pi / 2)) * q.1 + Real.sin (u * (Real.pi / 2)) * q.2,
      -Real.sin (u * (Real.pi / 2)) * q.1 + Real.cos (u * (Real.pi / 2)) * q.2))
    (Q := fun u q => (Real.cos (u * (Real.pi / 2)) * q.1 - Real.sin (u * (Real.pi / 2)) * q.2,
      Real.sin (u * (Real.pi / 2)) * q.1 + Real.cos (u * (Real.pi / 2)) * q.2))
    (by fun_prop) (by fun_prop) (fun u q => by
      have hcs := Real.sin_sq_add_cos_sq (u * (Real.pi / 2))
      exact Prod.ext (by linear_combination q.1 * hcs) (by linear_combination q.2 * hcs))
    fun q => by simp
  rw [← e1, ← e2, ← FramedSkeinAlgebra.mk_heightChange h2 Real.contDiff_exp hexp, ← e4]
  refine OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => funext fun p => ?_
  rw [shell_slopeEmbedding_one]
  simp [planeMap, sub_eq_add_neg]

end Isotopy

/-- The thickened torus in space: the first circle runs along the planar annulus `1 ≤ |w| ≤ 2`
and the second around it. -/
def torusInSpace : (Circle × Circle) × ℝ → EuclideanSpace ℝ (Fin 3) :=
  annulusPlane ∘ Lens.shell

/-- The embedding of the torus is smooth. -/
theorem contMDiff_torusInSpace :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ torusInSpace :=
  contMDiff_annulusPlane.comp Lens.contMDiff_shell

/-- The embedding of the torus is injective. -/
theorem injective_torusInSpace : Injective torusInSpace :=
  injective_annulusPlane.comp Lens.injective_shell

/-- The embedding of the torus preserves orientation. -/
theorem preserves_torusInSpace : (thickenedOrientation Surface.torusOrientation).Preserves
    (Manifold.Orientation.euclidean 3) torusInSpace := fun x =>
  Manifold.Orientation.PreservesAt.comp (preserves_annulusPlane (Lens.shell x))
    (Lens.preserves_shell x) (contMDiff_annulusPlane.mdifferentiableAt (by simp))
    (Lens.contMDiff_shell.mdifferentiableAt (by simp))

/-- A decoration of the first circle is, in space, the decoration of the planar annulus. -/
theorem map_torusInSpace_slopeEmbedding_one {R : Type*} [CommRing R] (a z δ : R)
    (x : FramedSkeinAlgebra annulusOrientation a z δ) :
    FramedSkein.map a z δ contMDiff_torusInSpace injective_torusInSpace preserves_torusInSpace
        (FramedSkein.map a z δ (contMDiff_slopeEmbedding 1) (injective_slopeEmbedding 1)
          (preserves_slopeEmbedding 1) x) =
      FramedSkein.map a z δ contMDiff_annulusPlane injective_annulusPlane preserves_annulusPlane
        x := by
  refine LinearMap.congr_fun (FramedSkein.hom_ext
    (f := (FramedSkein.map a z δ contMDiff_torusInSpace injective_torusInSpace
      preserves_torusInSpace).comp (FramedSkein.map a z δ (contMDiff_slopeEmbedding 1)
        (injective_slopeEmbedding 1) (preserves_slopeEmbedding 1))) fun n b hb => ?_) x
  have h := (hb.comp_of_preserves (contMDiff_slopeEmbedding 1) (injective_slopeEmbedding 1)
    (preserves_slopeEmbedding 1)).comp_of_preserves Lens.contMDiff_shell Lens.injective_shell
      Lens.preserves_shell
  rw [LinearMap.comp_apply, FramedSkein.map_mk, FramedSkein.map_mk,
    ← FramedSkein.mk_congr _ a z δ (mk_shell_slopeEmbedding_one hb h), FramedSkein.map_mk]
  rfl

/-- Three-space lies over the whole plane. -/
theorem isPlacement_id : IsPlacement (univ : Set ℂ) (Manifold.Orientation.euclidean 3)
    (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
  ⟨contMDiff_id, injective_id, fun p => Manifold.Orientation.preservesAt_id _ p,
    fun p _ => by simp [thickening]⟩

variable {K : Type*} [Field K] {v s : Kˣ}

/-- A linear form on the skein of space takes the empty link to `1` and a closed braid over the
planar annulus to its trace. -/
theorem exists_spaceTrace (hs : (s : K) - ↑s⁻¹ ≠ 0) (hv : (v : K) ^ 2 ≠ 1) :
    ∃ e : FramedSkein (Manifold.Orientation.euclidean 3) (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
        (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) →ₗ[K] K,
      e (FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _)) = 1 ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        e (FramedSkein.map _ _ _ contMDiff_annulusPlane injective_annulusPlane
            preserves_annulusPlane (FramedAnnulus.closure _ _ _ w)) =
          skeinTrace 1 v s n
            (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk n (FreeGroup.mk w))) := by
  have hz : IsUnit ((s : K) - ↑s⁻¹) := isUnit_iff_ne_zero.2 hs
  obtain ⟨L, hL⟩ := exists_planeMap isPlacement_id hz (circle_value_mul v hs)
  refine ⟨(planeValue (F := (univ : Set ℂ)) 1 v hz).comp L, ?_, fun n w => ?_⟩
  · rw [LinearMap.comp_apply, hL]
    refine Eq.trans (congrArg _ (bandValue_eq_mk rfl)) ?_
    rw [← planeValue_empty (F := (univ : Set ℂ)) 1 v hz]
    refine congrArg _ (congrArg _ (Subtype.ext ?_))
    show closedCurves _ _ = _
    exact congrArg₂ (fun a b => (⟨0, 0, a, b⟩ : FramedCurves))
      (funext fun i => i.elim0) (funext fun i => i.elim0)
  · have hin := isBandsIn_annulusPlane (FramedAnnulus.isBandFamily_braidBands w)
    have hz' : IsUnit ((s : K) - (s : K)⁻¹) := by rwa [← Units.val_inv_eq_inv_val]
    rw [FramedAnnulus.closure, FramedSkein.map_mk, LinearMap.comp_apply, hL, bandValue_eq_mk rfl,
      planeValue_mk]
    simp only [Units.val_inv_eq_inv_val]
    exact planeInvariant_of_mk_eq_braidClass 1 v s hz' hv _ _
      (L := ⟨_, (hin.isCurvesIn_level abs_zero_le_one).isSurfaceTangle⟩)
      ((bandClass_annulusPlane_braidBands w hin).trans (Annulus.closureClass_eq_braidClass _))

/-- The trivial braid on `n` strands has the trace `δ ^ n`. -/
theorem skeinTrace_ofBraid_one (n : ℕ) :
    skeinTrace 1 v s n (SkeinAlgebra.ofBraid _ _ 1) = circleValue v s ^ n := by
  have : Invertible (1 : K) := invertibleOne
  obtain ⟨tr, htr⟩ := HeckeAlgebraB.exists_isOcneanuTrace ((s : K) - (s : K)⁻¹) 1
    (((s : K) - (s : K)⁻¹) / (1 - (v : K) ^ 2))
  rw [skeinTrace_ofBraid 1 v s htr, map_one (HeckeAlgebraB.braidHom _ _ n), htr.map_one]
  simp

/-- **The values of the closed braids which decorate the first circle**: a linear form on the skein
of space takes the empty link to `1`, the curve with `i` positive and `j` negative crossings to
`δ v^(j - i)`, and `n` parallel copies of the circle to `δ^n`. -/
theorem exists_axisValue (hs : (s : K) - ↑s⁻¹ ≠ 0) (hv : (v : K) ^ 2 ≠ 1) :
    ∃ e : FramedSkein (Manifold.Orientation.euclidean 3) (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
        (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) →ₗ[K] K,
      e (FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _)) = 1 ∧
      (∀ i j : ℕ,
        e (FramedSkein.map _ _ _ contMDiff_torusInSpace injective_torusInSpace
            preserves_torusInSpace (FramedSkein.map _ _ _ (contMDiff_slopeEmbedding 1)
              (injective_slopeEmbedding 1) (preserves_slopeEmbedding 1)
              (FramedAnnulus.closure _ _ _ (FramedAnnulus.crossingWord (i + j + 1) i)))) =
          circleValue v s * ((v : K)⁻¹ ^ i * (v : K) ^ j)) ∧
      ∀ n : ℕ,
        e (FramedSkein.map _ _ _ contMDiff_torusInSpace injective_torusInSpace
            preserves_torusInSpace (FramedSkein.map _ _ _ (contMDiff_slopeEmbedding 1)
              (injective_slopeEmbedding 1) (preserves_slopeEmbedding 1)
              (FramedAnnulus.closure (n := n) _ _ _ []))) = circleValue v s ^ n := by
  obtain ⟨e, h1, he⟩ := exists_spaceTrace hs hv
  refine ⟨e, h1, fun i j => ?_, fun n => ?_⟩ <;> rw [map_torusInSpace_slopeEmbedding_one, he]
  · refine (UnknotEvaluation.skeinTrace_ofFn (by simpa using hs) hv (i + j)
      fun l => decide ((l : ℕ) < i)).trans (congrArg _ ?_)
    simp only [decide_eq_true_eq]
    rw [Fin.prod_univ_eq_prod_range (fun l => if l < i then (v : K)⁻¹ else v),
      Finset.prod_range_add,
      Finset.prod_congr rfl fun l hl => if_pos (Finset.mem_range.1 hl),
      Finset.prod_congr rfl fun l (_ : l ∈ Finset.range j) => if_neg (show ¬ i + l < i by omega)]
    simp
  · exact skeinTrace_ofBraid_one n

section Slopes

open Braid Braid.ClosedBraid

/-- The core of the annulus decorates a curve of the torus with the vertical band over it. -/
theorem map_slopeEmbedding_closure_nil {R : Type*} [CommRing R] (a z δ : R)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hγ : IsCoprime (γ 0 0) (γ 1 0)) :
    FramedSkein.map a z δ (contMDiff_slopeEmbedding γ) (injective_slopeEmbedding γ)
        (preserves_slopeEmbedding γ)
        (FramedAnnulus.closure a z δ ([] : List (Fin (1 - 1) × Bool))) =
      FramedSkein.mk _ a z δ (slopeBand (γ 0 0) (γ 1 0)) (isBandFamily_slopeBand hγ) := by
  have hn : numCycles (strandPerm ([] : List (Fin (1 - 1) × Bool))) = 1 := by decide
  have hm : ∀ k, minimalPeriod (strandPerm ([] : List (Fin (1 - 1) × Bool))) k = 1 :=
    fun k => minimalPeriod_eq_one_iff_isFixedPt.2 (Subsingleton.elim _ _)
  have hb := FramedAnnulus.isBandFamily_braidBands ([] : List (Fin (1 - 1) × Bool))
  rw [FramedAnnulus.closure,
    FramedSkein.mk_congr _ a z δ (hb' := isBandFamily_coreTurn 1 hb) (mk_coreTurn_eq hb),
    FramedSkein.map_mk]
  refine FramedSkein.mk_congr _ a z δ
    (OrientedLinkClass.mk_eq_of_reindex _ _ (finCongr hn) fun i => funext fun p => ?_)
  simp [coreTurn_one, slopeEmbedding, thickMatrix, axisAnnulus, FramedAnnulus.braidBands,
    ClosedBraidBand.band, ClosedBraidBand.angle, hm, strandPos, strand, pagePos, slopeBand,
    Torus.slopeParam, ← Circle.exp_intCast_mul]
  constructor <;> congr 1 <;> ring

/-- The band over the curve of class `(p, q)` winds `q` times around the second circle. -/
theorem hasDegree_slopeBand (p q : ℤ) (i : Fin 1) :
    HasDegree (fun u => (slopeBand p q i (u, 0)).1.2) q :=
  ⟨fun u => q * (2 * Real.pi * u), by fun_prop,
    fun u => by simp [slopeBand, Torus.slopeParam, mul_comm, mul_left_comm], fun u => by ring⟩

/-- The band over the curve of class `(p, q)` has degree `q` around the second circle. -/
theorem mk_slopeBand_mem_degreePiece {R : Type*} [CommRing R] (a z δ : R) {p q : ℤ}
    (h : IsCoprime p q) :
    FramedSkein.mk (thickenedOrientation Surface.torusOrientation) a z δ (slopeBand p q)
        (isBandFamily_slopeBand h) ∈
      FramedSkein.degreePiece _ (fun x : (Circle × Circle) × ℝ => x.1.2) a z δ q :=
  Submodule.subset_span ⟨1, _, isBandFamily_slopeBand h, _, hasDegree_slopeBand p q, by simp, rfl⟩

/-- At `(a, z, δ) = (i, 2 i, 1)` no link of space vanishes. -/
theorem mk_ne_zero_at_I {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) :
    FramedSkein.mk (Manifold.Orientation.euclidean 3) Complex.I (2 * Complex.I) 1 b hb ≠ 0 := by
  obtain ⟨Ψ, hΨ⟩ := FramedSkein.exists_linking_hom
  obtain ⟨k, hk⟩ := hb.exists_int_totalLinkingIntegral
  intro h
  have e := hΨ n b hb k hk
  rw [h, map_zero] at e
  exact zpow_ne_zero k Complex.I_ne_zero e.symm

/-- At `(a, z, δ) = (i, 2 i, 1)` the band over the curve of class `(p, q)` has no degree but `q`
around the second circle. -/
theorem mk_slopeBand_notMem_degreePiece {a z δ : ℂ} (ha : a = Complex.I) (hz : z = 2 * Complex.I)
    (hδ : δ = 1) {p q k : ℤ} (h : IsCoprime p q) (hk : k ≠ q) :
    FramedSkein.mk (thickenedOrientation Surface.torusOrientation) a z δ (slopeBand p q)
        (isBandFamily_slopeBand h) ∉
      FramedSkein.degreePiece _ (fun x : (Circle × Circle) × ℝ => x.1.2) _ _ _ k := fun h' => by
  subst ha hz hδ
  have h0 := Submodule.disjoint_def.1 ((FramedSkein.isInternal_degreePiece
    (o := thickenedOrientation Surface.torusOrientation) (a := Complex.I) (z := 2 * Complex.I)
    (δ := 1) (p := fun x : (Circle × Circle) × ℝ => x.1.2)
    (continuous_snd.comp continuous_fst)).submodule_iSupIndep.pairwiseDisjoint hk) _ h'
      (mk_slopeBand_mem_degreePiece _ _ _ h)
  have h1 := congrArg (FramedSkein.map _ _ _ contMDiff_torusInSpace injective_torusInSpace
    preserves_torusInSpace) h0
  rw [FramedSkein.map_mk, map_zero] at h1
  exact mk_ne_zero_at_I _ h1

end Slopes

end FurtherTheory
