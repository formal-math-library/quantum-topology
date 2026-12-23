/-
Exact subsets of a manifold in a Hermitian space are isotropic.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Liouville
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Motions
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Setting

/-!
# Exact subsets are isotropic

Two tangent vectors of a subset that is flat in smooth charts are the velocities of a surface in it.
So where the Liouville form restricts to such a subset as a differential the Kähler form restricts
as zero, and an exact motion moves the subset through isotropic subsets.

## Main results

* `SeidelSmith.exists_surface`: two tangent vectors span a surface.
* `SeidelSmith.symplecticForm_eq_zero_of_isFlattened`: exact subsets are isotropic.
* `SeidelSmith.IsExactMotion.symplecticForm_eq_zero`: exact motions.
-/

open Filter HeegaardFloer Set EmbeddedKahler FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {T : Set X} {x : X}
  {v w : Fin d → ℂ}

/-- In a chart that flattens a subset its tangent vectors are real. -/
theorem mfderiv_mem_realVectors {φ : OpenPartialHomeomorph X (Fin d → ℂ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) X) (hx : x ∈ φ.source)
    (hT : ∀ z ∈ φ.source, z ∈ T ↔ φ z ∈ realVectors d) (hv : v ∈ tangentVectors T x) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ x v : Fin d → ℂ) ∈ realVectors d := by
  obtain ⟨c, hc, hcT, rfl, rfl⟩ := hv
  have hφd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ (c 0) :=
    ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  let A : (Fin d → ℂ) →L[ℝ] Fin d → ℂ := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ (c 0)
  let D : ℝ →L[ℝ] Fin d → ℂ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) c 0
  have h1 : HasFDerivAt (fun τ => φ (c τ)) (A.comp D) 0 :=
    (hφd.hasMFDerivAt.comp (0 : ℝ) (hc.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  intro k
  have h2 : HasDerivAt (fun τ => (φ (c τ) k).im) (A (D 1) k).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pi.1 h1.hasDerivAt k)
  refine h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [hc.continuous.continuousAt.eventually (φ.open_source.mem_nhds hx)] with τ hτ
  exact (hT _ hτ).1 (hcT ⟨τ, rfl⟩) k

/-- Two tangent vectors of a flattened subset are the velocities of a surface in it. -/
theorem exists_surface (hT : GLUB.IsFlattened (d := d) T) (hx : x ∈ T) (hv : v ∈ tangentVectors T x)
    (hw : w ∈ tangentVectors T x) :
    ∃ G : ℝ × ℝ → X, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ G ∧ (∀ q, G q ∈ T) ∧ G 0 = x ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) G 0 ((1 : ℝ), (0 : ℝ)) : Fin d → ℂ) = v ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) G 0 ((0 : ℝ), (1 : ℝ)) : Fin d → ℂ) = w := by
  obtain ⟨φ, hφ, hxφ, hφT⟩ := hT x hx
  let A : (Fin d → ℂ) →L[ℝ] Fin d → ℂ := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ x
  have hAv : A v ∈ realVectors d := mfderiv_mem_realVectors hφ hxφ hφT hv
  have hAw : A w ∈ realVectors d := mfderiv_mem_realVectors hφ hxφ hφT hw
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ x) (φ.map_source hxφ)
  set δ : ℝ := ε / (‖A v‖ + ‖A w‖ + 1) with hδ
  have h0 : 0 < ‖A v‖ + ‖A w‖ + 1 := by positivity
  have hδ0 : 0 < δ := div_pos hε h0
  let θ : ℝ → ℝ := fun t => δ * Real.sin (t / δ)
  have hθs : ContDiff ℝ ∞ θ :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const δ))
  have hθ0 : θ 0 = 0 := by simp [θ]
  have hθd : HasDerivAt θ 1 0 := by
    have h := ((Real.hasDerivAt_sin (0 / δ)).comp 0
      ((hasDerivAt_id (0 : ℝ)).div_const δ)).const_mul δ
    refine h.congr_deriv ?_
    simp [hδ0.ne']
  have hθb : ∀ t, |θ t| ≤ δ := fun t => by
    rw [show θ t = δ * Real.sin (t / δ) from rfl, abs_mul, abs_of_pos hδ0]
    exact mul_le_of_le_one_right hδ0.le (Real.abs_sin_le_one _)
  let P : ℝ × ℝ → Fin d → ℂ := fun q => φ x + (θ q.1 • A v + θ q.2 • A w)
  have hP : ContDiff ℝ ∞ P := by
    have h1 := hθs.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞))
    have h2 := hθs.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞))
    exact contDiff_const.add ((h1.smul contDiff_const).add (h2.smul contDiff_const))
  have hPt : ∀ q, P q ∈ φ.target := fun q => hball (by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    calc ‖θ q.1 • A v + θ q.2 • A w‖ ≤ δ * ‖A v‖ + δ * ‖A w‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs] <;>
            exact mul_le_mul_of_nonneg_right (hθb _) (norm_nonneg _)
      _ < δ * (‖A v‖ + ‖A w‖ + 1) := by linarith
      _ = ε := by rw [hδ]; field_simp)
  have hPr : ∀ q, P q ∈ realVectors d := fun q k => by
    have h1 := (hφT x hxφ).1 hx k
    simp [P, h1, hAv k, hAw k]
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun q => φ.symm (P q) :=
    contMDiffOn_univ.1 ((contMDiffOn_symm_of_mem_maximalAtlas hφ).comp hP.contMDiff.contMDiffOn
      fun q _ => hPt q)
  have hP0 : P 0 = φ x := by simp [P, hθ0]
  have hφs : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ.symm (φ x) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hxφ))).mdifferentiableAt (by simp)
  have hφd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ x :=
    ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_source.mem_nhds hxφ)).mdifferentiableAt (by simp)
  let A' : (Fin d → ℂ) →L[ℝ] Fin d → ℂ := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ.symm (φ x)
  have hA' : ∀ u, A' (A u) = u := fun u => by
    have h1 := (hφs.hasMFDerivAt.comp x hφd.hasMFDerivAt).congr_of_eventuallyEq (f₁ := id) (by
      filter_upwards [φ.open_source.mem_nhds hxφ] with z hz using (φ.left_inv hz).symm)
    exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => L u)
      (hasMFDerivAt_unique h1 (hasMFDerivAt_id x))
  have hPd : HasFDerivAt P ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (A v) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (A w)) 0 := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => θ q.1) _ 0 :=
      HasDerivAt.comp_hasFDerivAt (h₂ := θ) (f := fun q : ℝ × ℝ => q.1) (0 : ℝ × ℝ) hθd
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => θ q.2) _ 0 :=
      HasDerivAt.comp_hasFDerivAt (h₂ := θ) (f := fun q : ℝ × ℝ => q.2) (0 : ℝ × ℝ) hθd
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    refine (((h1.smul_const (A v)).add (h2.smul_const (A w))).const_add (φ x)).congr_fderiv ?_
    rw [one_smul, one_smul]
  have key : ∀ a b : ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (fun q => φ.symm (P q)) 0 (a, b) :
      Fin d → ℂ) = a • v + b • w := fun a b => by
    have h1 := HasMFDerivAt.comp (0 : ℝ × ℝ) (g := φ.symm) (f := P)
      (by rw [hP0]; exact hφs.hasMFDerivAt) hPd.hasMFDerivAt
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] Fin d → ℂ => L (a, b)) h1.mfderiv).trans ?_
    change A' (a • A v + b • A w) = _
    rw [map_add, map_smul, map_smul, hA', hA']
  refine ⟨fun q => φ.symm (P q), hG, fun q => (hφT _ (φ.map_target (hPt q))).2 ?_, ?_, ?_, ?_⟩
  · rw [φ.right_inv (hPt q)]
    exact hPr q
  · beta_reduce
    rw [hP0, φ.left_inv hxφ]
  · rw [key, one_smul, zero_smul, add_zero]
  · rw [key, one_smul, zero_smul, zero_add]

/-- Smooth maps carry tangent vectors to tangent vectors. -/
theorem mfderiv_mem_tangentVectors {d' : ℕ} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (Fin d' → ℂ) Y] {S : Set Y} {f : X → Y}
    (hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) ∞ f) (hTS : ∀ z ∈ T, f z ∈ S)
    (hv : v ∈ tangentVectors T x) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) f x v : Fin d' → ℂ) ∈ tangentVectors S (f x) := by
  obtain ⟨c, hc, hcT, rfl, rfl⟩ := hv
  refine ⟨fun τ => f (c τ), hf.comp hc, ?_, rfl, ?_⟩
  · rintro _ ⟨τ, rfl⟩
    exact hTS _ (hcT ⟨τ, rfl⟩)
  · have h1 := ((hf.mdifferentiableAt (by simp)).hasMFDerivAt (x := c 0)).comp (0 : ℝ)
      (hc.mdifferentiableAt (by simp)).hasMFDerivAt
    exact congrArg (fun L : ℝ →L[ℝ] Fin d' → ℂ => L 1) h1.mfderiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Exact subsets are isotropic.**  Where the pull back of the Liouville form to a flattened
subset is a differential, that of the symplectic form vanishes. -/
theorem symplecticForm_eq_zero_of_isFlattened (hT : GLUB.IsFlattened (d := d) T) {f : X → E}
    (hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ f) {k : X → ℝ}
    (hk : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ k) (h : ∀ x ∈ T, ∀ v ∈ tangentVectors (d := d) T x,
      liouvilleForm (f x) (differentialAt (d := d) f x v) = derivAt k x v) (hx : x ∈ T)
    (hv : v ∈ tangentVectors T x) (hw : w ∈ tangentVectors T x) :
    symplecticForm (differentialAt (d := d) f x v) (differentialAt (d := d) f x w) = 0 := by
  obtain ⟨G, hG, hGT, rfl, rfl, rfl⟩ := exists_surface hT hx hv hw
  have hu : ContDiff ℝ ∞ fun q => f (G q) := (hf.comp hG).contDiff
  have hk' : ContDiff ℝ ∞ fun q => k (G q) := (hk.comp hG).contDiff
  let D : ∀ q, ℝ × ℝ →L[ℝ] Fin d → ℂ := fun q => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) G q
  have hd : ∀ q a, fderiv ℝ (fun q => f (G q)) q a = differentialAt f (G q) (D q a) := fun q a => by
    have h1 : HasFDerivAt (fun q => f (G q)) ((differentialAt f (G q)).comp (D q)) q :=
      (((hf.mdifferentiableAt (by simp)).hasMFDerivAt (x := G q)).comp q
        (hG.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] E => L a) h1.fderiv
  have hkd : ∀ q a, fderiv ℝ (fun q => k (G q)) q a = derivAt k (G q) (D q a) := fun q a => by
    have h1 : HasFDerivAt (fun q => k (G q))
        ((derivAt k (G q) : (Fin d → ℂ) →L[ℝ] ℝ).comp (D q)) q :=
      (((hk.mdifferentiableAt (by simp)).hasMFDerivAt (x := G q)).comp q
        (hG.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L a) h1.fderiv
  have hGv : ∀ q (a : ℝ × ℝ), D q a ∈ tangentVectors T (G q) := fun q a => by
    have hl : ContDiff ℝ ∞ fun τ : ℝ => q + τ • a := by fun_prop
    refine ⟨fun τ => G (q + τ • a), hG.comp hl.contMDiff, by rintro _ ⟨τ, rfl⟩; exact hGT _,
      by simp, ?_⟩
    have h1 : HasDerivAt (fun τ : ℝ => q + τ • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q
    have h2 : ∀ q', q' = q → HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) G q' (D q) := by
      rintro _ rfl
      exact (hG.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := HasMFDerivAt.comp (0 : ℝ) (h2 (q + (0 : ℝ) • a) (by simp))
      h1.hasFDerivAt.hasMFDerivAt
    refine (congrArg (fun L : ℝ →L[ℝ] Fin d → ℂ => L 1) h3.mfderiv).trans ?_
    exact congrArg (D q) (one_smul ℝ a)
  have h1 := im_inner_eq_of_exact (u := fun _ : ℝ × ℝ => (0 : E)) (k := fun q => k (G q)) (p := 0)
    contDiffAt_const (hu.contDiffAt.of_le (by norm_cast)) (hk'.contDiffAt.of_le (by norm_cast))
    (.of_forall fun q a => by
      rw [hd, hkd, ← h _ (hGT q) _ (hGv q a)]
      simp [liouvilleForm, symplecticForm]) (1, 0) (0, 1)
  rw [hd, hd] at h1
  exact h1.trans (by simp)

/-- The chain rule for maps into a vector space. -/
theorem mfderiv_comp_apply {d' : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin d' → ℂ) Y]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Y → W} {g : X → Y}
    (hf : ContMDiff 𝓘(ℝ, Fin d' → ℂ) 𝓘(ℝ, W) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) ∞ g) (x : X) (v : Fin d → ℂ) :
    derivAt (fun x => f (g x)) x v =
      derivAt f (g x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) g x v) := by
  have h1 := ((hf.mdifferentiableAt (by simp)).hasMFDerivAt (x := g x)).comp x
    (hg.mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] W => L v) h1.mfderiv

/-- **Exact motions move a subset through isotropic subsets.** -/
theorem IsExactMotion.symplecticForm_eq_zero {ι : X → E} {F F' : ℝ → X → X}
    (hF : IsExactMotion (d := d) ι F F' T) (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (hT : GLUB.IsFlattened (d := d) (F 0 '' T)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hx : x ∈ T)
    (hv : v ∈ tangentVectors T x) (hw : w ∈ tangentVectors T x) :
    symplecticForm (derivAt (fun x => ι (F r x)) x v) (derivAt (fun x => ι (F r x)) x w) = 0 := by
  obtain ⟨k, hk, hkF⟩ := hF.exact
  have hFs : ∀ r, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (F r) := fun r =>
    hF.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hFs' : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (F' 0) :=
    hF.contMDiff_inv.comp (contMDiff_const.prodMk contMDiff_id)
  have hks : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ (k r) :=
    hk.comp (contMDiff_const.prodMk contMDiff_id)
  have hιF : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ fun x => ι (F r x) := hι.comp (hFs r)
  have h1 := symplecticForm_eq_zero_of_isFlattened hT (f := fun x => ι (F r (F' 0 x)))
    (k := fun x => k r (F' 0 x)) (hιF.comp hFs') (hks.comp hFs') (fun y hy u hu => ?_)
    (mem_image_of_mem (F 0) hx)
    (mfderiv_mem_tangentVectors (hFs 0) (fun z hz => mem_image_of_mem (F 0) hz) hv)
    (mfderiv_mem_tangentVectors (hFs 0) (fun z hz => mem_image_of_mem (F 0) hz) hw)
  · have h2 : ∀ u : Fin d → ℂ, derivAt (fun x => ι (F r (F' 0 x))) (F 0 x)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (F 0) x u) =
          derivAt (fun x => ι (F r x)) x u := fun u =>
      (mfderiv_comp_apply (f := fun x => ι (F r (F' 0 x))) (hιF.comp hFs') (hFs 0) x u).symm.trans
        (by simp only [hF.leftInverse 0 _])
    exact (congrArg₂ symplecticForm (h2 v) (h2 w)).symm.trans h1
  · have h2 : ∀ z ∈ F 0 '' T, F' 0 z ∈ T := by
      rintro _ ⟨z, hz, rfl⟩
      rwa [hF.leftInverse 0 z]
    have h3 := hkF r hr _ (h2 y hy) _ (mfderiv_mem_tangentVectors hFs' h2 hu)
    refine ((congrArg (liouvilleForm _) ?_).trans h3).trans ?_
    · exact mfderiv_comp_apply (f := fun x => ι (F r x)) hιF hFs' y u
    · exact (mfderiv_comp_apply (f := k r) hks hFs' y u).symm

end SeidelSmith
