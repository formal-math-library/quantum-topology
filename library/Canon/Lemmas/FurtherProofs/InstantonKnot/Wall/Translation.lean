/-
Translations along the torus of connections over the product of a sphere and a torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineBundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SmallTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.TorusShift

/-!
# Translations along the torus

The translations of the flat torus are isometries of its product with a sphere.  They carry the line
bundle of constant curvature to its product with a flat one, so they are maps of the bundle of
quaternion algebras.

## Main definition

* `FurtherProofs.InstantonKnot.wallShift`: the translations.

## Main results

* `FurtherProofs.InstantonKnot.isIdentification_wallShift`: they are isometries.
* `FurtherProofs.InstantonKnot.isBundleMap_wallShift`: they are maps of the bundle.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Metric Real

noncomputable section

namespace FurtherProofs.InstantonKnot

open FlatTorus

/-- Translations of the torus depend smoothly on the vector. -/
theorem contMDiff_add_proj : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 2)) (𝓡 2) ∞
    fun z : EuclideanSpace ℝ (Fin 2) × FlatTorus 2 => z.2 + proj z.1 := by
  rintro ⟨τ, q⟩
  have h1 : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 2)) (𝓡 2) ∞
      (fun z : EuclideanSpace ℝ (Fin 2) × FlatTorus 2 => extChartAt (𝓡 2) q z.2 + z.1) (τ, q) :=
    ((contMDiffAt_extChartAt (I := 𝓡 2) (x := q) (n := ∞)).comp (τ, q) contMDiffAt_snd).add
      contMDiffAt_fst
  refine ((contMDiff_proj ∞).contMDiffAt.comp (τ, q) h1).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓡 2) q)] with z hz
  rw [Function.comp_apply, proj_add, proj_extChartAt q hz]

/-- **The translation along the torus.** -/
def wallShift (τ : EuclideanSpace ℝ (Fin 2)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 :=
  (Homeomorph.refl _).prodCongr (Homeomorph.addRight (proj τ))

variable {τ : EuclideanSpace ℝ (Fin 2)}
  {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2}

theorem wallShift_apply : wallShift τ x = (x.1, x.2 + proj τ) := rfl

theorem contMDiff_wallShift : ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ (wallShift τ) :=
  contMDiff_fst.prodMk (contMDiff_add_proj.comp (contMDiff_const.prodMk contMDiff_snd))

theorem contMDiff_wallShift_symm :
    ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ (wallShift τ).symm := by
  have h : ⇑(wallShift τ).symm = wallShift (-τ) := by
    funext x
    rw [Homeomorph.symm_apply_eq]
    refine Prod.ext rfl ?_
    show x.2 = x.2 + proj (-τ) + proj τ
    rw [add_assoc, ← proj_add, neg_add_cancel, proj_zero, add_zero]
  rw [h]
  exact contMDiff_wallShift

/-- The translations preserve the frames of the torus. -/
theorem mfderiv_add_proj (q : FlatTorus 2) (v : TangentSpace (𝓡 2) q) :
    mfderiv (𝓡 2) (𝓡 2) (fun q => q + proj τ) q v = (v : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) (fun q => q + proj τ) (proj x) :=
    (contMDiff_add_proj.comp (contMDiff_const (c := τ) |>.prodMk contMDiff_id)).mdifferentiableAt
      (by simp)
  have hp (x : EuclideanSpace ℝ (Fin 2)) : MDifferentiableAt (𝓡 2) (𝓡 2) proj x :=
    (contMDiff_proj 1 x).mdifferentiableAt one_ne_zero
  have h2 := mfderiv_comp x h1 (hp x)
  have h3 := mfderiv_comp x (hp (x + τ)) (f := fun y => y + τ)
    (differentiableAt_id.add_const τ).mdifferentiableAt
  have h4 : (fun q => q + proj τ) ∘ proj = proj ∘ fun y => y + τ := funext fun y =>
    (proj_add y τ).symm
  have h5 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => y + τ) x = .id ℝ _ := by simp
  rw [h4, h3, mfderiv_proj, mfderiv_proj, mfderiv_eq_fderiv, h5] at h2
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) h2).symm

/-- The translations preserve the coordinates of tangent vectors. -/
private theorem mfderiv_wallShift (v : TangentSpace ((𝓡 2).prod (𝓡 2)) x) :
    mfderiv ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) (wallShift τ) x v =
      (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) (fun q => q + proj τ) x.2 :=
    (contMDiff_add_proj.comp (contMDiff_const (c := τ) |>.prodMk contMDiff_id)).mdifferentiableAt
      (by simp)
  have h2 := mfderiv_prodMap (p := x) (f := id) (mdifferentiableAt_id (I := 𝓡 2)) h1
  refine (congrArg (fun L : TangentSpace ((𝓡 2).prod (𝓡 2)) x →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => L v) h2).trans ?_
  refine Prod.ext ?_ (mfderiv_add_proj x.2 v.2)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v.1)
    (mfderiv_id (I := 𝓡 2) (x := x.1))

/-- **The translations are isometries.** -/
theorem isIdentification_wallShift (r : ℝ) (τ : EuclideanSpace ℝ (Fin 2)) :
    (wallMetric r).IsIdentification (wallMetric r) (wallShift τ).toOpenPartialHomeomorph where
  contMDiffOn := contMDiff_wallShift.contMDiffOn
  contMDiffOn_symm := contMDiff_wallShift_symm.contMDiffOn
  mfderiv_frame _ _ _ := mfderiv_wallShift _

/-- The difference of the connections of the line bundle and of its translate, for the torus of
equal area. -/
private def baseShift (τ : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ := ![0, 0, √π * τ 1, -(√π * τ 0)]

/-- Derivatives of products along the frames of a product. -/
private theorem frameDeriv_mul_prod {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ}
    {g : FlatTorus 2 → ℂ} (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ f x.1)
    (hg : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ g x.2) {ρ : Fin 2 → ℝ} {σ : Fin 2 → ℝ}
    (hf' : ∀ i, frameDeriv roundSphere.frame i f x.1 = (ρ i : ℂ) * Complex.I * f x.1)
    (hg' : ∀ i, frameDeriv squareTorus.frame i g x.2 = (σ i : ℂ) * Complex.I * g x.2) :
    ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 => f y.1 * g y.2) x ∧
    ∀ i, frameDeriv wallFrame.frame i (fun y => f y.1 * g y.2) x =
      ((Fin.append ρ σ i : ℝ) : ℂ) * Complex.I * (f x.1 * g x.2) := by
  have h : ContDiff ℝ ∞ fun z : ℂ × ℂ => z.1 * z.2 := contDiff_mul
  have h3 : ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 => f y.1 * g y.2) x :=
    h.contMDiff.contMDiffAt.comp x ((hf.comp x contMDiffAt_fst).prodMk_space
      (hg.comp x contMDiffAt_snd))
  refine ⟨h3, fun i => Fin.addCases (m := 2) (n := 2) (fun i => ?_) (fun i => ?_) i⟩
  · refine (frameDeriv_productFrame_castAdd (h3.mdifferentiableAt (by simp)) i).trans
      ((frameDeriv_clm_apply roundSphere.frame i ((ContinuousLinearMap.mul ℝ ℂ).flip (g x.2))
        (hf.mdifferentiableAt (by simp))).trans ?_)
    rw [hf', Fin.append_left, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
    ring
  · refine (frameDeriv_productFrame_natAdd (h3.mdifferentiableAt (by simp)) i).trans
      ((frameDeriv_clm_apply squareTorus.frame i (ContinuousLinearMap.mul ℝ ℂ (f x.1))
        (hg.mdifferentiableAt (by simp))).trans ?_)
    rw [hg', Fin.append_right, ContinuousLinearMap.mul_apply']
    ring

/-- The derivatives along the frame of the other metric. -/
theorem frameDeriv_wallMetric (r : ℝ) (i : Fin 4)
    (f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℂ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    frameDeriv (wallMetric r).frame i f x =
      ((![1, 1, exp r, exp r] : Fin 4 → ℝ) i : ℂ) * frameDeriv wallFrame.frame i f x := by
  have h : (wallStretch r).toFun x = Matrix.diagonal ![1, 1, exp r, exp r] := rfl
  refine (frameDeriv_stretch (T := wallFrame) (wallStretch r) i f x).trans ?_
  simp [h, Matrix.diagonal_apply, ite_smul]

/-- The potentials along the frame of the other metric. -/
private theorem rate_wallLine (r : ℝ) (k : (wallMetric r).Index) (i : Fin 4)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    (wallLine r).rate k i x =
      (![1, 1, exp r, exp r] : Fin 4 → ℝ) i * (hopfLine.prod squareLine).rate k i x := by
  have h : (wallStretch r).toFun x = Matrix.diagonal ![1, 1, exp r, exp r] := rfl
  have h1 : (wallLine r).rate k i x =
    ∑ j, (wallStretch r).toFun x i j * (hopfLine.prod squareLine).rate k j x := rfl
  rw [h1]
  simp [h, Matrix.diagonal_apply, ite_mul]

/-- The difference of the potentials at a point and at its translate. -/
private theorem append_rate (k l : roundSphere.Index × squareTorus.Index) (i : Fin (2 + 2)) :
    Fin.append (fun i => hopfLine.rate k.1 i x.1 - hopfLine.rate l.1 i x.1)
      (fun i => squareLine.rate k.2 i (x.2 + proj τ) - squareLine.rate l.2 i x.2 -
        2 * (√π * ![τ 1, -τ 0] i)) i = (hopfLine.prod squareLine).rate k i (wallShift τ x) -
          (hopfLine.prod squareLine).rate l i x - 2 * baseShift τ i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have e (k : roundSphere.Index × squareTorus.Index)
        (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
        (hopfLine.prod squareLine).rate k (Fin.castAdd 2 i) y = hopfLine.rate k.1 i y.1 :=
      congrFun (Fin.append_left
        (fun i (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) =>
          hopfLine.rate k.1 i p.1) (fun j p => squareLine.rate k.2 j p.2) i) y
    rw [Fin.append_left, e, e]
    fin_cases i <;> simp [baseShift, wallShift_apply]
  · have e (k : roundSphere.Index × squareTorus.Index)
        (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
        (hopfLine.prod squareLine).rate k (Fin.natAdd 2 i) y = squareLine.rate k.2 i y.2 :=
      congrFun (Fin.append_right
        (fun i (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) =>
          hopfLine.rate k.1 i p.1) (fun j p => squareLine.rate k.2 j p.2) i) y
    rw [Fin.append_right, e, e]
    fin_cases i <;> simp [baseShift, wallShift_apply]

/-- **The rotations of the fibres** in the gauges. -/
private theorem shiftPhase_wallLine {r : ℝ} {k l : (wallMetric r).Index}
    (hl : x ∈ (wallMetric r).source l) (hk : wallShift τ x ∈ (wallMetric r).source k) :
    ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun y => ((shiftPhase τ y.2 *
      (wallLine r).phase l y / (wallLine r).phase k (wallShift τ y) : Circle) : ℂ)) x ∧
    ∀ i, frameDeriv (wallMetric r).frame i (fun y => ((shiftPhase τ y.2 *
      (wallLine r).phase l y / (wallLine r).phase k (wallShift τ y) : Circle) : ℂ)) x =
        (((wallLine r).rate k i (wallShift τ x) - (wallLine r).rate l i x -
          2 * ((![1, 1, exp r, exp r] : Fin 4 → ℝ) i * baseShift τ i) : ℝ) : ℂ) * Complex.I *
            ((shiftPhase τ x.2 * (wallLine r).phase l x /
              (wallLine r).phase k (wallShift τ x) : Circle) : ℂ) := by
  have h0 (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
      ((shiftPhase τ y.2 * (wallLine r).phase l y / (wallLine r).phase k (wallShift τ y) : Circle) :
        ℂ) = ((hopfLine.phase l.1 y.1 / hopfLine.phase k.1 y.1 : Circle) : ℂ) *
        ((shiftPhase τ y.2 * squareLine.phase l.2 y.2 / squareLine.phase k.2 (y.2 + proj τ) :
          Circle) : ℂ) := by
    rw [← Circle.coe_mul]
    refine congrArg _ ?_
    show shiftPhase τ y.2 * (hopfLine.phase l.1 y.1 * squareLine.phase l.2 y.2) /
      (hopfLine.phase k.1 y.1 * squareLine.phase k.2 (y.2 + proj τ)) = _
    rw [mul_left_comm, mul_div_mul_comm]
  simp only [h0]
  have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun p => ((hopfLine.phase l.1 p / hopfLine.phase k.1 p : Circle) : ℂ)) x.1 :=
    (hopfLine.contMDiffOn_phase l.1 k.1).contMDiffAt (((roundSphere.isOpen_source l.1).inter
      (roundSphere.isOpen_source k.1)).mem_nhds ⟨hl.1, hk.1⟩)
  have h2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun q => ((shiftPhase τ q * squareLine.phase l.2 q /
      squareLine.phase k.2 (q + proj τ) : Circle) : ℂ)) x.2 :=
    (contMDiffAt_shiftPhase hl.2 hk.2).comp x.2 (contMDiffAt_const.prodMk contMDiffAt_id)
  obtain ⟨h3, h4⟩ := frameDeriv_mul_prod h1 h2
    (fun i => hopfLine.frameDeriv_phase l.1 k.1 i x.1 hl.1 hk.1) (frameDeriv_shiftPhase hl.2 hk.2)
  refine ⟨h3, fun i => ?_⟩
  have h5 := append_rate k l (x := x) (τ := τ) i
  rw [frameDeriv_wallMetric, h4, h5, rate_wallLine, rate_wallLine]
  push_cast
  ring

/-- **The translations are maps of the bundle.** -/
theorem isBundleMap_wallShift (r : ℝ) (τ : EuclideanSpace ℝ (Fin 2)) :
    QuaternionBundle.IsBundleMap (wallLine r).toQuaternionBundle (wallLine r).toQuaternionBundle
      (wallShift τ).toOpenPartialHomeomorph (fun x => (lineTurn (shiftPhase τ x.2)).symm)
        (fun _ => 1) (wallForm (exp r * √π * τ 1, -(exp r * √π * τ 0))) := by
  have h := LineBundle.isBundleMap (L := wallLine r) (L' := wallLine r)
    (j := (wallShift τ).toOpenPartialHomeomorph) (c := fun x => shiftPhase τ x.2) (B := fun _ => 1)
    (β := fun _ i => (![1, 1, exp r, exp r] : Fin 4 → ℝ) i * baseShift τ i)
    contMDiff_wallShift.contMDiffOn contMDiff_wallShift_symm.contMDiffOn (fun x _ i => ?_)
    fun k l x _ hk hl => ?_
  · convert h using 1
    funext x
    refine PiLp.ext fun i => ?_
    fin_cases i <;> ext <;> simp [wallForm, baseShift, mul_assoc]
  · refine ((isIdentification_wallShift r τ).mfderiv_frame i x (mem_univ x)).trans ?_
    simp [Matrix.one_apply, ite_smul]
  · obtain ⟨h1, h2⟩ := shiftPhase_wallLine hl hk
    refine ⟨h1, fun i => (h2 i).trans ?_⟩
    simp [Matrix.one_apply, ite_mul]

end FurtherProofs.InstantonKnot
