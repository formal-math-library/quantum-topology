/-
Maps of the plane as maps of products with the plane.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Maps of the plane and cylinders over cylinders

The cylinder over the cylinder over an orbifold is its product with the plane: the first coordinate
is the imaginary part, the second one is the real part.  A local diffeomorphism of the plane which
keeps the orientation gives one of the product, and it keeps bundles which come from the orbifold.

## Main definitions

* `FurtherProofs.Orbifold.toPlane p`: the point of the plane.
* `FurtherProofs.Orbifold.planeMap g`: the map `g` of the plane, times the identity.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.agreesAt_planeMap`: local diffeomorphisms.
* `FurtherProofs.Orbifold.MetricBundle.agreesAt_planeMap_of_analyticAt`: holomorphic maps.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The point of the plane.  The first coordinate is the imaginary part. -/
def toPlane {X : Type*} (p : ℝ × ℝ × X) : ℂ := ⟨p.2.1, p.1⟩

theorem continuous_toPlane {X : Type*} [TopologicalSpace X] :
    Continuous (toPlane : ℝ × ℝ × X → ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.fst.prodMk continuous_fst)

/-- Compact parts of the plane give compact parts of the product. -/
theorem isCompact_preimage_toPlane {X : Type*} [TopologicalSpace X] [CompactSpace X] {K : Set ℂ}
    (hK : IsCompact K) : IsCompact (toPlane ⁻¹' K : Set (ℝ × ℝ × X)) := by
  convert (hK.prod (isCompact_univ (X := X))).image (f := fun q : ℂ × X => (q.1.im, q.1.re, q.2))
    (by fun_prop) using 1
  ext p
  exact ⟨fun hp => ⟨(toPlane p, p.2.2), ⟨hp, mem_univ _⟩, rfl⟩, fun ⟨q, hq, h⟩ => h ▸ hq.1⟩

/-- The map `g` of the plane, times the identity. -/
def planeMap {X : Type*} (g : ℂ → ℂ) (p : ℝ × ℝ × X) : ℝ × ℝ × X :=
  ((g (toPlane p)).im, (g (toPlane p)).re, p.2.2)

@[simp]
theorem toPlane_planeMap {X : Type*} (g : ℂ → ℂ) (p : ℝ × ℝ × X) :
    toPlane (planeMap g p) = g (toPlane p) := rfl

/-- A partial homeomorphism of the plane, times the identity. -/
private def planeHomeo (X : Type*) [TopologicalSpace X] (g : OpenPartialHomeomorph ℂ ℂ) :
    OpenPartialHomeomorph (ℝ × ℝ × X) (ℝ × ℝ × X) where
  toFun := planeMap g
  invFun := planeMap g.symm
  source := toPlane ⁻¹' g.source
  target := toPlane ⁻¹' g.target
  map_source' _ hp := g.map_source hp
  map_target' _ hp := g.map_target hp
  left_inv' _ hp := Prod.ext (congrArg Complex.im (g.left_inv hp))
    (Prod.ext (congrArg Complex.re (g.left_inv hp)) rfl)
  right_inv' _ hp := Prod.ext (congrArg Complex.im (g.right_inv hp))
    (Prod.ext (congrArg Complex.re (g.right_inv hp)) rfl)
  open_source := g.open_source.preimage continuous_toPlane
  open_target := g.open_target.preimage continuous_toPlane
  continuousOn_toFun := by
    have h := g.continuousOn.comp (continuous_toPlane (X := X)).continuousOn fun _ hp => hp
    exact (Complex.continuous_im.comp_continuousOn h).prodMk
      ((Complex.continuous_re.comp_continuousOn h).prodMk continuous_snd.snd.continuousOn)
  continuousOn_invFun := by
    have h := g.continuousOn_symm.comp (continuous_toPlane (X := X)).continuousOn fun _ hp => hp
    exact (Complex.continuous_im.comp_continuousOn h).prodMk
      ((Complex.continuous_re.comp_continuousOn h).prodMk continuous_snd.snd.continuousOn)

/-- The determinant of a linear map of the plane. -/
private theorem det_eq (L : ℂ →L[ℝ] ℂ) :
    L.det = (L Complex.I).im * (L 1).re - (L Complex.I).re * (L 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {g : OpenPartialHomeomorph ℂ ℂ}

private theorem contMDiffOn_planeHomeo (hg : ContDiffOn ℝ ∞ g g.source) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) ∞ (planeHomeo M g)
      (planeHomeo M g).source := by
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℂ) ∞ (toPlane : ℝ × ℝ × M → ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
      ((contMDiff_fst.comp contMDiff_snd).prodMk_space contMDiff_fst)
  have h : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × ℝ × M => g (toPlane p)) (toPlane ⁻¹' g.source) :=
    hg.contMDiffOn.comp h0.contMDiffOn fun _ hp => hp
  exact (Complex.imCLM.contDiff.contMDiff.comp_contMDiffOn h).prodMk
    ((Complex.reCLM.contDiff.contMDiff.comp_contMDiffOn h).prodMk
      (contMDiff_snd.comp contMDiff_snd).contMDiffOn)

/-- Maps of the plane keep the orientation of the product. -/
private theorem isPositive_planeHomeo [IsManifold I ∞ M] (T : InstantonKnot.MetricFrame I M n)
    (hg : ContDiffOn ℝ ∞ g g.source) (hg' : ContDiffOn ℝ ∞ g.symm g.target)
    (h : ∀ z ∈ g.source, 0 < (fderiv ℝ g z).det) :
    T.cylinder.cylinder.IsPositive T.cylinder.cylinder (planeHomeo M g) where
  contMDiffOn := contMDiffOn_planeHomeo hg
  contMDiffOn_symm := contMDiffOn_planeHomeo (g := g.symm) (by simpa using hg')
  exists_matrix p hp := by
    set L := fderiv ℝ g (toPlane p)
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (toPlane p) L :=
      ((hg.contDiffAt (g.open_source.mem_nhds hp)).differentiableAt
        (by simp)).hasFDerivAt.hasMFDerivAt
    obtain ⟨P, hP, h2⟩ : ∃ P : ℝ × ℝ × E →L[ℝ] ℂ, (∀ v, P v = ⟨v.2.1, v.1⟩) ∧
        HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℂ) (toPlane : ℝ × ℝ × M → ℂ) p P := by
      refine ⟨_, fun v => ?_, HasMFDerivAt.congr_of_eventuallyEq
        ((Complex.ofRealCLM.hasMFDerivAt.comp p
          ((hasMFDerivAt_fst _).comp p (hasMFDerivAt_snd _))).add
            ((ContinuousLinearMap.toSpanSingleton ℝ Complex.I).hasMFDerivAt.comp p
              (hasMFDerivAt_fst _))) (.of_forall fun q => ?_)⟩
      · show ((v.2.1 : ℝ) : ℂ) + v.1 • Complex.I = _
        apply Complex.ext <;> simp
      · apply Complex.ext <;> simp [toPlane]
    have h3 := h1.comp p h2
    have h4 := (((Complex.imCLM.hasMFDerivAt (x := g (toPlane p))).comp p h3).prodMk
      (((Complex.reCLM.hasMFDerivAt (x := g (toPlane p))).comp p h3).prodMk
        ((hasMFDerivAt_snd _).comp p (hasMFDerivAt_snd _)))).mfderiv
    have h5 (v : ℝ × ℝ × E) : (mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I))
        (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (planeHomeo M g) p v : ℝ × ℝ × E) =
          ((L ⟨v.2.1, v.1⟩).im, (L ⟨v.2.1, v.1⟩).re, v.2.2) := by
      rw [← hP]
      exact congrArg (fun A : ℝ × ℝ × E →L[ℝ] ℝ × ℝ × E => A v) h4
    let B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
      Matrix.of (Fin.cons (Fin.cons (L Complex.I).im (Fin.cons (L Complex.I).re 0))
        (Fin.cons (Fin.cons (L 1).im (Fin.cons (L 1).re 0))
          fun i => Fin.cons 0 (Fin.cons 0 ((1 : Matrix (Fin n) (Fin n) ℝ) i))))
    refine ⟨B, ?_, fun i => ?_⟩
    · have h6 (a : ℝ) : (Matrix.of (Fin.cons (Fin.cons a 0) fun i : Fin n =>
          Fin.cons 0 ((1 : Matrix (Fin n) (Fin n) ℝ) i)) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = a := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have h7 : (Matrix.of (Fin.cons (Fin.cons a 0) fun i : Fin n =>
          Fin.cons 0 ((1 : Matrix (Fin n) (Fin n) ℝ) i)) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).submatrix Fin.succ (Fin.succAbove 0) = 1 := rfl
        rw [h7]
        simp
      have h8 : B.submatrix Fin.succ (Fin.succAbove 1) = Matrix.of (Fin.cons (Fin.cons (L 1).im 0)
          fun i : Fin n => Fin.cons 0 ((1 : Matrix (Fin n) (Fin n) ℝ) i)) := by
        ext i j
        refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun i => ?_) i <;> rfl
      have h9 : B.submatrix Fin.succ (Fin.succAbove 0) = Matrix.of (Fin.cons (Fin.cons (L 1).re 0)
          fun i : Fin n => Fin.cons 0 ((1 : Matrix (Fin n) (Fin n) ℝ) i)) := by
        ext i j
        refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun i => ?_) i <;> rfl
      refine (h _ hp).trans_eq ?_
      rw [det_eq, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
      rw [h9]
      erw [h8]
      rw [h6, h6]
      simp only [B, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_zero,
        zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
        zero_add, pow_one, neg_mul]
      exact sub_eq_add_neg _ _
    · have h6 (c : Fin (n + 2) → ℝ) (q : ℝ × ℝ × M) : ∑ l, c l • T.cylinder.cylinder.frame l q =
          ((c 0, c 1, (∑ l, c l.succ.succ • T.frame l q.2.2 : E)) : ℝ × ℝ × E) :=
        (InstantonKnot.sum_smul_cylinderFrame _ _).trans
          (Prod.ext rfl (InstantonKnot.sum_smul_cylinderFrame (fun l => c l.succ) q.2))
      have h7 (v : Fin n → E) : 0 = ∑ l, (0 : ℝ) • v l := by simp
      refine (h5 _).trans (Eq.trans ?_ (h6 _ _).symm)
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · refine Prod.ext rfl (Prod.ext rfl ?_)
        exact h7 fun l => T.frame l p.2.2
      · refine Prod.ext rfl (Prod.ext rfl ?_)
        exact h7 fun l => T.frame l p.2.2
      · have h7 : L ⟨0, 0⟩ = 0 := map_zero L
        refine Prod.ext (congrArg Complex.im h7) (Prod.ext (congrArg Complex.re h7) ?_)
        show (T.frame i p.2.2 : E) = ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • (T.frame l p.2.2 : E)
        simp [Matrix.one_apply]

end Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {g : OpenPartialHomeomorph ℂ ℂ}

/-- **Maps of the plane keep bundles which come from the orbifold.** -/
private theorem agreesAlong_planeHomeo (F : MetricBundle T V) (hg : ContDiffOn ℝ ∞ g g.source)
    (hg' : ContDiffOn ℝ ∞ g.symm g.target) (h : ∀ z ∈ g.source, 0 < (fderiv ℝ g z).det) :
    F.cylinder.cylinder.AgreesAlong F.cylinder.cylinder (planeHomeo X g) := by
  have h1 := isPositive_planeHomeo T.cover hg hg' h
  have h2 (p : ℝ × ℝ × X) (hp : p ∈ (planeHomeo X g).source) :
      OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I))
        (I' := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (planeHomeo X g) p (planeHomeo (Cover I X) g) :=
    ⟨h1.contMDiffOn, h1.contMDiffOn_symm, hp, rfl, fun hy => hy, fun _ => rfl, fun _ => Iff.rfl⟩
  have h3 : F.cover.IsCovered F.cover (.refl (Cover I X)) fun _ => .refl ℝ V :=
    fun _ _ _ _ hk hl => F.cover.contMDiffAt_change hk hl
  have h4 : F.cover.cylinder.cylinder.IsCovered F.cover.cylinder.cylinder (planeHomeo (Cover I X) g)
      fun _ => .refl ℝ V := fun k l q _ hk hl => by
    have h5 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) I ∞
        (fun q : ℝ × ℝ × Cover I X => q.2.2) q := contMDiffAt_snd.comp q contMDiffAt_snd
    exact ((h3 k l q.2.2 (mem_univ _) hk hl).comp q h5 :)
  exact ⟨fun p hp => ⟨_, h2 p hp, h1⟩, fun p hp => ⟨_, _, h2 p hp, h4, fun _ _ => rfl⟩⟩

namespace MetricBundle

variable (F : MetricBundle T V) {f : ℂ → ℂ} {p : ℝ × ℝ × X}

/-- **Local diffeomorphisms of the plane** keep bundles which come from the orbifold. -/
theorem agreesAt_planeMap (hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (toPlane p))
    (h : 0 < (fderiv ℝ f (toPlane p)).det) :
    F.cylinder.cylinder.AgreesAt F.cylinder.cylinder (planeMap f) p := by
  obtain ⟨Φ, hp, hΦ⟩ := hf
  have h1 : ContDiffOn ℝ ∞ Φ Φ.source := Φ.contMDiffOn_toFun.contDiffOn
  have h2 : IsOpen (Φ.source ∩ fderiv ℝ Φ ⁻¹' {L | 0 < L.det}) :=
    (h1.continuousOn_fderiv_of_isOpen Φ.open_source (by simp)).isOpen_inter_preimage Φ.open_source
      (isOpen_lt continuous_const ContinuousLinearMap.continuous_det)
  have h3 : f =ᶠ[𝓝 (toPlane p)] Φ := by
    filter_upwards [Φ.open_source.mem_nhds hp] with z hz using hΦ hz
  let e := Φ.toOpenPartialHomeomorph.restrOpen _ h2
  have he : e.source ⊆ Φ.source := inter_subset_left
  refine ⟨planeHomeo X e, ⟨hp, hp, ?_⟩, ?_, agreesAlong_planeHomeo F (h1.mono he)
    (Φ.contMDiffOn_invFun.contDiffOn.mono inter_subset_left) fun z hz => hz.2.2⟩
  · rwa [mem_preimage, mem_ofPred_eq, ← h3.fderiv_eq]
  · filter_upwards [continuous_toPlane.continuousAt.eventually h3] with q hq
    exact Prod.ext (congrArg Complex.im hq.symm) (Prod.ext (congrArg Complex.re hq.symm) rfl)

theorem agreesAt_planeMap_of_analyticAt (hf : AnalyticAt ℂ f (toPlane p))
    (h : _root_.deriv f (toPlane p) ≠ 0) :
    F.cylinder.cylinder.AgreesAt F.cylinder.cylinder (planeMap f) p := by
  refine F.agreesAt_planeMap (Manifold.isLocalDiffeomorphAt_of_analyticAt hf h) ?_
  rw [hf.differentiableAt.hasDerivAt.complexToReal_fderiv.fderiv, det_eq]
  have h1 := Complex.normSq_pos.2 h
  rw [Complex.normSq_apply] at h1
  simpa using by linarith

end MetricBundle

end FurtherProofs.Orbifold
