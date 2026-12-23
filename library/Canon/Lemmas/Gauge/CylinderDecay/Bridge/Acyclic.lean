/-
Acyclicity of the flat structures of the coordinate model of a bundle.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Glue

/-!
# Acyclic flat structures

Frames of a flat structure on the bundle of the coordinate model define a flat connection on the
bundle, and closed forms with values in the flat structure define closed forms with values in the
adjoint bundle.  If the first cohomology of every flat connection vanishes, every flat structure of
the model is therefore acyclic.

## Main results

* `Gauge.CylinderDecay.IsPresentation.hasAcyclicFlat`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter Set

set_option maxSynthPendingDepth 3

noncomputable section

universe u w

namespace Gauge.CylinderDecay

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- A form that vanishes in coordinates at a point vanishes there. -/
theorem IsSmoothSystem.eq_zero_of_coordForm_eq_zero {ψ : OpenPartialHomeomorph M Coord}
    (h : IsSmoothSystem ψ) {k : ℕ} (η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin k]→L[ℝ] 𝔸)
    {x : Coord} (hx : x ∈ ψ.target) (h0 : coordForm ψ η x = 0) : η (ψ.symm x) = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h1 : η (ψ.symm x) (fun j => mfderiv 𝓘(ℝ, Coord) (𝓡 3) ψ.symm x
      (mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ (ψ.symm x) (v j))) = 0 :=
    congrArg (fun T : Coord [⋀^Fin k]→L[ℝ] 𝔸 =>
      T fun j => mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ (ψ.symm x) (v j)) h0
  refine Eq.trans (congrArg (η (ψ.symm x)) (funext fun j => ?_)) h1
  have h2 := h.mfderiv_symm_mfderiv (ψ.map_target hx) (v j)
  rw [ψ.right_inv hx] at h2
  exact h2.symm

/-- Covariant derivatives depend only on the germ of the section. -/
theorem covd_congr {a : Fin 3 → Coord → Fib} {v v' : Coord → Fib} {x : Coord}
    (h : v =ᶠ[𝓝 x] v') (i : Fin 3) : covd a i v x = covd a i v' x := by
  rw [covd, covd, pd_congr h, h.eq_of_nhds]

/-- The connection for which a frame of rotations is parallel. -/
def frameForm (k : Coord → (Fib →L[ℝ] Fib)) (i : Fin 3) (x : Coord) : Fib :=
  -rotVec (pd i k x ∘L star (k x))

/-- A frame of rotations is parallel for its connection. -/
theorem pd_add_br_frameForm {k : Coord → (Fib →L[ℝ] Fib)} {s : Set Coord} (hs : IsOpen s)
    (hk : ContDiffOn ℝ ∞ k s) (hr : ∀ y ∈ s, IsRot (k y)) {x : Coord} (hx : x ∈ s) (i : Fin 3)
    (v : Fib) : pd i k x v + br (frameForm k i x) (k x v) = 0 := by
  have hskew : ∀ a c, ⟪pd i k x a, k x c⟫ + ⟪k x a, pd i k x c⟫ = 0 := fun a c => by
    have hd := differentiableAt_of_contDiffOn hs hk hx
    have ha : ∀ u : Fib, pd i (fun y => k y u) x = pd i k x u := fun u => by
      rw [pd_frame (w := fun _ => u) hd (differentiableAt_const _)]
      simp [pd]
    have h1 := pd_inner (v := fun y => k y a) (w := fun y => k y c)
      (hd.clm_apply (differentiableAt_const _)) (hd.clm_apply (differentiableAt_const _)) i
    rw [pd_congr (f' := fun _ => ⟪a, c⟫)
      (Filter.eventuallyEq_of_mem (hs.mem_nhds hx) fun y hy => (hr y hy).inner_map a c),
      ha, ha] at h1
    rw [← h1]
    simp [pd]
  have hsk : ∀ a c, ⟪(pd i k x ∘L star (k x)) a, c⟫ + ⟪a, (pd i k x ∘L star (k x)) c⟫ = 0 := by
    intro a c
    obtain ⟨a, rfl⟩ := (hr x hx).surjective a
    obtain ⟨c, rfl⟩ := (hr x hx).surjective c
    simpa [(hr x hx).star_apply_apply] using hskew a c
  rw [frameForm, map_neg, _root_.neg_apply, br_rotVec hsk, ContinuousLinearMap.comp_apply,
    (hr x hx).star_apply_apply, add_neg_cancel]

/-- The connection of a smooth frame is smooth. -/
theorem contDiffOn_frameForm {k : Coord → (Fib →L[ℝ] Fib)} {s : Set Coord} (hs : IsOpen s)
    (hk : ContDiffOn ℝ ∞ k s) (i : Fin 3) : ContDiffOn ℝ ∞ (frameForm k i) s :=
  (rotVec.contDiff.comp_contDiffOn ((contDiffOn_pd hs hk i).clm_comp
    ((starL' ℝ : (Fib →L[ℝ] Fib) ≃L[ℝ] (Fib →L[ℝ] Fib)).contDiff.comp_contDiffOn hk))).neg

/-- The laws of two parallel frames whose change is constant give the law of a connection. -/
theorem Model.frameForm_trans {ι : Type*} [Fintype ι] {Y : Model ι}
    {c : ι → ι → (Fib →L[ℝ] Fib)} {h : ι → Coord → (Fib →L[ℝ] Fib)} (hp : Y.Presents c h)
    {γ δ : ι} {x : Coord} (hx : x ∈ Y.innerBox γ) (hxO : x ∈ Y.O γ δ)
    (hxδ : Y.τ γ δ x ∈ Y.innerBox δ) (l : Fin 3) (v : Fib) :
    pd l (Y.g γ δ) x v + br (frameForm (h γ) l x) (Y.g γ δ x v) =
      Y.g γ δ x (br (∑ j, jac (Y.τ γ δ) x l j • frameForm (h δ) j (Y.τ γ δ x)) v) := by
  obtain ⟨hhs, hhr, hhc⟩ := hp
  have hI : ∀ ε, IsOpen (Y.innerBox ε) := fun ε => isOpen_openBox _ _
  obtain ⟨v, rfl⟩ := (hhr δ _ hxδ).surjective v
  have hdg := differentiableAt_of_contDiffOn (Y.isOpen_O γ δ) (Y.g_smooth γ δ) hxO
  have hdτ := differentiableAt_of_contDiffOn (Y.isOpen_O γ δ) (Y.τ_smooth γ δ) hxO
  have hdh := differentiableAt_of_contDiffOn (hI δ) (hhs δ) hxδ
  have hev : (fun y => h γ y (c γ δ v)) =ᶠ[𝓝 x] fun y => Y.g γ δ y (h δ (Y.τ γ δ y) v) := by
    filter_upwards [(hI γ).mem_nhds hx, (Y.isOpen_O γ δ).mem_nhds hxO,
      hdτ.continuousAt.preimage_mem_nhds ((hI δ).mem_nhds hxδ)] with y hy hyO hyδ
    exact (congr($(hhc γ δ y hy hyO hyδ) v)).symm
  have h1 : pd l (fun y => Y.g γ δ y (h δ (Y.τ γ δ y) v)) x = pd l (Y.g γ δ) x (h δ (Y.τ γ δ x) v) +
      Y.g γ δ x (∑ j, jac (Y.τ γ δ) x l j • pd j (h δ) (Y.τ γ δ x) v) := by
    rw [pd_frame (w := fun y => h δ (Y.τ γ δ y) v) hdg
      (show DifferentiableAt ℝ (fun y => h δ (Y.τ γ δ y) v) x from
        (hdh.clm_apply (differentiableAt_const v)).comp x hdτ)]
    congr 2
    rw [pd_comp_eq_sum (h := fun z => h δ z v) (hdh.clm_apply (differentiableAt_const _)) hdτ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pd_frame (w := fun _ => v) hdh (differentiableAt_const _)]
    simp [pd]
  rw [← pd_congr hev, pd_frame (differentiableAt_of_contDiffOn (hI γ) (hhs γ) hx)
    (differentiableAt_const _)] at h1
  have h2 := fun j => eq_neg_of_add_eq_zero_left
    (pd_add_br_frameForm (hI δ) (hhs δ) (hhr δ) hxδ j v)
  have h3 := eq_neg_of_add_eq_zero_left
    (pd_add_br_frameForm (hI γ) (hhs γ) (hhr γ) hx l (c γ δ v))
  have h4 : h γ x (c γ δ v) = Y.g γ δ x (h δ (Y.τ γ δ x) v) :=
    (congr($(hhc γ δ x hx hxO hxδ) v)).symm
  have h5 : pd l (fun _ : Coord => c γ δ v) x = 0 := by simp [pd]
  simp only [h5, map_zero, add_zero, h2, h3, h4] at h1
  simp only [smul_neg, Finset.sum_neg_distrib, map_neg] at h1
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply]
  simp only [map_sum, map_smul] at h1
  linear_combination (norm := module) -h1

variable [IsManifold (𝓡 3) ∞ M] {G : Submonoid 𝔸} {P : MatrixBundle.{w} (𝓡 3) M G}
  {o : Manifold.Orientation (𝓡 3) M} {ι : Type} [Fintype ι] {C : Charts o P.baseSet ι}
  {L : LieFrame G} [CompleteSpace 𝔸]

/-- The frames of a flat structure are parallel for a flat connection of the bundle. -/
theorem IsPresentation.exists_flat_connection {Y : Model ι} (hY : IsPresentation Y C L)
    {c : ι → ι → (Fib →L[ℝ] Fib)} {h : ι → Coord → (Fib →L[ℝ] Fib)} (hp : Y.Presents c h) :
    ∃ A : P.Connection, A.IsFlat ∧ ∀ γ, ∀ y ∈ Y.innerBox γ, ∀ i v,
      pd i (h γ) y v + br (localForm L (C.ψ γ) (A.form (C.index γ)) i y) (h γ y v) = 0 := by
  obtain ⟨hhs, hhr, hhc⟩ := id hp
  have hI : ∀ γ, IsOpen (Y.innerBox γ) := fun γ => isOpen_openBox _ _
  have hIs : ∀ γ, Y.innerBox γ ⊆ (C.ψ γ).target := fun γ =>
    hY.Q_eq γ ▸ Y.innerBox_subset_Q γ
  have hcov : ∀ p, ∃ γ, p ∈ (C.ψ γ).source ∧ C.ψ γ p ∈ Y.innerBox γ := fun p => by
    simpa [Model.innerBox, hY.lo_eq, hY.hi_eq] using C.exists_mem_innerBox p
  have hmem : ∀ γ, ∀ x ∈ Y.innerBox γ, (C.ψ γ).symm x ∈ P.baseSet (C.index γ) := fun γ x hx =>
    C.source_subset γ ((C.ψ γ).map_target (hIs γ hx))
  obtain ⟨A, hA⟩ := C.exists_connection_of_components L hI hIs hcov (fun γ => frameForm (h γ))
    (fun γ l => contDiffOn_frameForm (hI γ) (hhs γ) l) (fun γ δ x hx hxo hxδ l v => by
      have hxO : x ∈ Y.O γ δ := by rw [hY.O_eq]; exact hxo
      have h1 := Y.frameForm_trans hp hx hxO (by rw [hY.τ_eq]; exact hxδ) l v
      rw [hY.pd_g_apply L hxO, hY.g_eq γ δ x hxO, hY.τ_eq] at h1
      exact h1)
  have hpar : ∀ γ, ∀ y ∈ Y.innerBox γ, ∀ i v,
      pd i (h γ) y v + br (localForm L (C.ψ γ) (A.form (C.index γ)) i y) (h γ y v) = 0 :=
    fun γ y hy i v => by
      rw [hA γ i y hy, pd_add_br_frameForm (hI γ) (hhs γ) (hhr γ) hy]
  refine ⟨A, C.isFlat_of_curv_eq_zero L hI hIs hcov A fun γ l x hx => ?_, hpar⟩
  rw [curv_frame (a' := fun _ _ => 0) (hI γ)
    (fun i => (contDiffOn_localForm L (C.smooth γ) A _ i).mono fun y hy =>
      ⟨hIs γ hy, hmem γ y hy⟩)
    (fun _ => contDiffOn_const) (hhs γ)
    (fun y hy => ⟨hhr γ y hy, fun i v => by simpa using hpar γ y hy i v⟩) hx l]
  simp [curv, pd]

/-- Components with values in a flat structure come from a one-form with values in the adjoint
bundle. -/
theorem IsPresentation.exists_adjointForm {Y : Model ι} (hY : IsPresentation Y C L)
    {c : ι → ι → (Fib →L[ℝ] Fib)} {h : ι → Coord → (Fib →L[ℝ] Fib)} (hp : Y.Presents c h)
    {wf : ι → Fin 3 → Coord → Fib} (hws : ∀ γ i, ContDiffOn ℝ ∞ (wf γ i) (Y.innerBox γ))
    (hwt : ∀ γ δ, ∀ x ∈ Y.innerBox γ, x ∈ Y.O γ δ → Y.τ γ δ x ∈ Y.innerBox δ → ∀ i,
      wf γ i x = c γ δ (∑ j, jac (Y.τ γ δ) x i j • wf δ j (Y.τ γ δ x))) :
    ∃ η, η ∈ P.adjointForms 1 ∧
      ∀ m γ l, ∀ x ∈ Y.innerBox γ, (C.ψ γ).symm x ∈ P.baseSet m →
        coordOneForm (C.ψ γ) (η m) l x = transitionIn P (C.ψ γ) m (C.index γ) x *
          L.toAlg (h γ x (wf γ l x)) * transitionIn P (C.ψ γ) (C.index γ) m x := by
  obtain ⟨hhs, hhr, hhc⟩ := id hp
  have hI : ∀ γ, IsOpen (Y.innerBox γ) := fun γ => isOpen_openBox _ _
  have hIs : ∀ γ, Y.innerBox γ ⊆ (C.ψ γ).target := fun γ =>
    hY.Q_eq γ ▸ Y.innerBox_subset_Q γ
  have hcov : ∀ p, ∃ γ, p ∈ (C.ψ γ).source ∧ C.ψ γ p ∈ Y.innerBox γ := fun p => by
    simpa [Model.innerBox, hY.lo_eq, hY.hi_eq] using C.exists_mem_innerBox p
  have hmem : ∀ γ, ∀ x ∈ Y.innerBox γ, (C.ψ γ).symm x ∈ P.baseSet (C.index γ) := fun γ x hx =>
    C.source_subset γ ((C.ψ γ).map_target (hIs γ hx))
  let F : P.ι → ι → Fin 3 → Coord → 𝔸 := fun m γ l x =>
    transitionIn P (C.ψ γ) m (C.index γ) x * L.toAlg (h γ x (wf γ l x)) *
      transitionIn P (C.ψ γ) (C.index γ) m x
  have hpair : ∀ γ i j, IsGaugePair G (transitionIn P (C.ψ γ) i j) (transitionIn P (C.ψ γ) j i)
      ((C.ψ γ).target ∩ (C.ψ γ).symm ⁻¹' (P.baseSet i ∩ P.baseSet j)) :=
    fun γ i j => isGaugePair_transitionIn (C.smooth γ) i j
  have hFs : ∀ m γ l,
      ContDiffOn ℝ ∞ (F m γ l) (Y.innerBox γ ∩ (C.ψ γ).symm ⁻¹' P.baseSet m) := by
    intro m γ l
    have hss : Y.innerBox γ ∩ (C.ψ γ).symm ⁻¹' P.baseSet m ⊆ (C.ψ γ).target ∩
        (C.ψ γ).symm ⁻¹' (P.baseSet (C.index γ) ∩ P.baseSet m) :=
      fun x hx => ⟨hIs γ hx.1, hmem γ x hx.1, hx.2⟩
    exact (((hpair γ _ m).smooth_inv.mono hss).mul (L.toAlg.contDiff.comp_contDiffOn
      (((hhs γ).clm_apply (hws γ l)).mono inter_subset_left))).mul
        ((hpair γ _ m).smooth.mono hss)
  have hFc : ∀ m γ δ, ∀ x ∈ Y.innerBox γ, (C.ψ γ).symm x ∈ P.baseSet m →
      (C.ψ γ).symm x ∈ (C.ψ δ).source → chartChange (C.ψ γ) (C.ψ δ) x ∈ Y.innerBox δ → ∀ l,
      F m γ l x = ∑ j, jac (chartChange (C.ψ γ) (C.ψ δ)) x l j •
        F m δ j (chartChange (C.ψ γ) (C.ψ δ) x) := by
    intro m γ δ x hx hxm hxs hxδ l
    have ho : x ∈ chartOverlap (C.ψ γ) (C.ψ δ) := ⟨hIs γ hx, hxs⟩
    have hxO : x ∈ Y.O γ δ := by rw [hY.O_eq]; exact ho
    have hτ : Y.τ γ δ x ∈ Y.innerBox δ := by rw [hY.τ_eq]; exact hxδ
    have h1 : h γ x (wf γ l x) = Y.g γ δ x (h δ (Y.τ γ δ x)
        (∑ j, jac (Y.τ γ δ) x l j • wf δ j (Y.τ γ δ x))) := by
      rw [hwt γ δ x hx hxO hτ l]
      exact (congr($(hhc γ δ x hx hxO hτ) _)).symm
    rw [hY.g_eq γ δ x hxO, hY.τ_eq, Charts.bundleRot] at h1
    have hxk : (C.ψ γ).symm x ∈ P.baseSet (C.index δ) := C.source_subset δ hxs
    simp only [F, h1, (C.isGaugePair_overlap γ δ).toAlg_adjoint L ho]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      transitionIn, C.symm_chartChange ho, ← mul_assoc,
      P.transition_mul _ _ _ _ ⟨⟨hxm, hmem γ x hx⟩, hxk⟩]
    simp only [mul_assoc, P.transition_mul _ _ _ _ ⟨⟨hxk, hmem γ x hx⟩, hxm⟩]
  choose η hη0 hηs hηc using fun m => exists_oneForm_of_components C.smooth (P.isOpen_baseSet m)
    hI hIs (fun p _ => hcov p) (F m) (hFs m) (hFc m)
  have hval : ∀ m p, p ∈ P.baseSet m → ∀ γ, p ∈ (C.ψ γ).source → C.ψ γ p ∈ Y.innerBox γ →
      ∀ v : TangentSpace (𝓡 3) p, η m p ![v] =
        ∑ l, (show Coord from mfderiv (𝓡 3) 𝓘(ℝ, Coord) (C.ψ γ) p v) l • F m γ l (C.ψ γ p) := by
    intro m p hp γ hs hV v
    rw [(C.smooth γ).apply_eq_sum_coordOneForm (η m) hs]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hηc m γ l _ hV (by rw [(C.ψ γ).left_inv hs]; exact hp)]
  have hFmem : ∀ m γ l x, x ∈ Y.innerBox γ → (C.ψ γ).symm x ∈ P.baseSet m →
      F m γ l x ∈ lieAlgebra G := fun m γ l x hx hxm => by
    have hp := (hpair γ (C.index γ) m).symm
    have hs : x ∈ (C.ψ γ).target ∩ (C.ψ γ).symm ⁻¹' (P.baseSet (C.index γ) ∩ P.baseSet m) :=
      ⟨hIs γ hx, hmem γ x hx, hxm⟩
    exact LieFrame.conj_mem (hp.mem x hs) (hp.mem_inv x hs) (hp.mul_inv x hs) (hp.inv_mul x hs)
      (L.toAlg_mem _)
  have hηmem : η ∈ P.adjointForms 1 := by
    refine ⟨fun m p₀ => hηs m p₀, fun m p v => ?_, hη0, fun i j p hp v => ?_⟩
    · by_cases hpm : p ∈ P.baseSet m
      · obtain ⟨γ, hs, hV⟩ := hcov p
        rw [show v = ![v 0] from funext fun t => by fin_cases t; rfl, hval m p hpm γ hs hV]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span
          (hFmem m γ l _ hV (by rw [(C.ψ γ).left_inv hs]; exact hpm)))
      · rw [hη0 m p hpm]
        exact Submodule.zero_mem _
    · obtain ⟨γ, hs, hV⟩ := hcov p
      have hk : p ∈ P.baseSet (C.index γ) := C.source_subset γ hs
      rw [show v = ![v 0] from funext fun t => by fin_cases t; rfl, hval j p hp.2 γ hs hV,
        hval i p hp.1 γ hs hV]
      simp only [F, transitionIn, (C.ψ γ).left_inv hs, Finset.mul_sum, Finset.sum_mul,
        mul_smul_comm, smul_mul_assoc, ← mul_assoc, P.transition_mul _ _ _ p ⟨⟨hp.2, hp.1⟩, hk⟩]
      simp only [mul_assoc, P.transition_mul _ _ _ p ⟨⟨hk, hp.1⟩, hp.2⟩]
  exact ⟨η, hηmem, hηc⟩

/-- A form whose components are closed is closed for the connection of the frames. -/
theorem IsPresentation.covariantExtDeriv_eq_zero {Y : Model ι} (hY : IsPresentation Y C L)
    {c : ι → ι → (Fib →L[ℝ] Fib)} {h : ι → Coord → (Fib →L[ℝ] Fib)} (hp : Y.Presents c h)
    {wf : ι → Fin 3 → Coord → Fib} (hws : ∀ γ i, ContDiffOn ℝ ∞ (wf γ i) (Y.innerBox γ))
    (hwc : ∀ γ i j, ∀ x ∈ Y.innerBox γ, pd i (wf γ j) x = pd j (wf γ i) x)
    {A : P.Connection} (hpar : ∀ γ, ∀ y ∈ Y.innerBox γ, ∀ i v,
      pd i (h γ) y v + br (localForm L (C.ψ γ) (A.form (C.index γ)) i y) (h γ y v) = 0)
    {η : P.ι → (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] 𝔸} (hη : η ∈ P.adjointForms 1)
    (hηc : ∀ m γ l, ∀ x ∈ Y.innerBox γ, (C.ψ γ).symm x ∈ P.baseSet m →
      coordOneForm (C.ψ γ) (η m) l x = transitionIn P (C.ψ γ) m (C.index γ) x *
        L.toAlg (h γ x (wf γ l x)) * transitionIn P (C.ψ γ) (C.index γ) m x) :
    A.covariantExtDerivLinear 1 ⟨η, hη⟩ = 0 := by
  obtain ⟨hhs, hhr, hhc⟩ := id hp
  have hI : ∀ γ, IsOpen (Y.innerBox γ) := fun γ => isOpen_openBox _ _
  have hIs : ∀ γ, Y.innerBox γ ⊆ (C.ψ γ).target := fun γ =>
    hY.Q_eq γ ▸ Y.innerBox_subset_Q γ
  have hcov : ∀ p, ∃ γ, p ∈ (C.ψ γ).source ∧ C.ψ γ p ∈ Y.innerBox γ := fun p => by
    simpa [Model.innerBox, hY.lo_eq, hY.hi_eq] using C.exists_mem_innerBox p
  have hmem : ∀ γ, ∀ x ∈ Y.innerBox γ, (C.ψ γ).symm x ∈ P.baseSet (C.index γ) := fun γ x hx =>
    C.source_subset γ ((C.ψ γ).map_target (hIs γ hx))
  have hpair : ∀ γ i j, IsGaugePair G (transitionIn P (C.ψ γ) i j) (transitionIn P (C.ψ γ) j i)
      ((C.ψ γ).target ∩ (C.ψ γ).symm ⁻¹' (P.baseSet i ∩ P.baseSet j)) :=
    fun γ i j => isGaugePair_transitionIn (C.smooth γ) i j
  funext m p
  show A.covariantExtDeriv η m p = 0
  rw [MatrixBundle.Connection.covariantExtDeriv]
  split_ifs with hpm
  swap
  · rfl
  obtain ⟨γ, hs, hV⟩ := hcov p
  set x := C.ψ γ p with hx
  have hxt : x ∈ (C.ψ γ).target := hIs γ hV
  have hxs : (C.ψ γ).symm x = p := (C.ψ γ).left_inv hs
  have hxm : (C.ψ γ).symm x ∈ P.baseSet m := by rw [hxs]; exact hpm
  set W := Y.innerBox γ ∩ ((C.ψ γ).target ∩
    (C.ψ γ).symm ⁻¹' (P.baseSet (C.index γ) ∩ P.baseSet m)) with hW
  have hWo : IsOpen W := (hI γ).inter (hpair γ _ m).isOpen
  have hxW : x ∈ W := ⟨hV, hxt, hmem γ x hV, hxm⟩
  have hKW : IsGaugePair G (transitionIn P (C.ψ γ) (C.index γ) m)
      (transitionIn P (C.ψ γ) m (C.index γ)) W :=
    (hpair γ _ m).mono hWo inter_subset_right
  set a := localForm L (C.ψ γ) (A.form m) with ha
  set U := fun j => localForm L (C.ψ γ) (η m) j with hU
  have hmU : ∀ j, ∀ y ∈ W, L.toAlg (U j y) = coordOneForm (C.ψ γ) (η m) j y := fun j y hy =>
    L.toAlg_coord (L.mem_lieAlgebra_of_mem_span (hη.2.1 m _ _))
  have hUs : ∀ j, ContDiffOn ℝ ∞ (U j) W := fun j => L.coord.contDiff.comp_contDiffOn
    ((contDiffOn_coordOneForm ((C.smooth γ).contDiffOn_coordForm (P.isOpen_baseSet m)
      (hη.1 m)) j).mono fun y hy => ⟨hy.2.1, hy.2.2.2⟩)
  have hKU : ∀ j, ∀ y ∈ W, L.adjoint (transitionIn P (C.ψ γ) (C.index γ) m y)
      (transitionIn P (C.ψ γ) m (C.index γ) y) (U j y) = h γ y (wf γ j y) := fun j y hy => by
    refine L.toAlg_injective ?_
    rw [hKW.toAlg_adjoint L hy, hmU j y hy, hηc m γ j y hy.1 hy.2.2.2]
    simp only [← mul_assoc, hKW.mul_inv y hy, one_mul]
    rw [mul_assoc, hKW.mul_inv y hy, mul_one]
  have hcov' : ∀ i j, L.adjoint (transitionIn P (C.ψ γ) (C.index γ) m x)
      (transitionIn P (C.ψ γ) m (C.index γ) x) (covd a i (U j) x) =
        h γ x (pd i (wf γ j) x) := fun i j => by
    rw [← covd_frame (differentiableAt_of_contDiffOn hWo (hKW.contDiffOn_adjoint L) hxW)
      (differentiableAt_of_contDiffOn hWo (hUs j) hxW) i
      (a := localForm L (C.ψ γ) (A.form (C.index γ))) (fun v => hKW.frame_identity L hxW i (by
        rw [toAlg_localForm L A hxm, toAlg_localForm L A (hmem γ x hV)]
        exact coordOneForm_transition (C.smooth γ) A hxt (hmem γ x hV) hxm i) v),
      covd_congr (Filter.eventuallyEq_of_mem (hWo.mem_nhds hxW) (hKU j)),
      covd_frame (differentiableAt_of_contDiffOn (hI γ) (hhs γ) hV)
        (differentiableAt_of_contDiffOn (hI γ) (hws γ j) hV) i
          (a' := fun _ _ => 0) (fun v => by simpa using hpar γ x hV i v)]
    simp [covd]
  have hzero : ∀ l, covd a (l + 1) (U (l + 2)) x - covd a (l + 2) (U (l + 1)) x = 0 := fun l => by
    refine (hKW.isRot_adjoint L hxW).injective ?_
    rw [map_sub, hcov', hcov', hwc γ (l + 1) (l + 2) x hV, sub_self, map_zero]
  have hT : coordForm (C.ψ γ) (Manifold.extDeriv (𝓡 3) (η m) +
      Manifold.wedgeOne (𝓡 3) (commutator 𝔸) (A.form m) (η m)) x = 0 := by
    refine twoForm_eq_zero _ fun l => ?_
    have h1 := congrFun (Manifold.pullback_add (I := 𝓘(ℝ, Coord)) (I' := 𝓡 3) (C.ψ γ).symm
      (Manifold.extDeriv (𝓡 3) (η m))
      (Manifold.wedgeOne (𝓡 3) (commutator 𝔸) (A.form m) (η m))) x
    refine (congrArg (fun T : Coord [⋀^Fin 2]→L[ℝ] 𝔸 =>
      T ![Pi.single (l + 1) 1, Pi.single (l + 2) 1]) h1).trans ?_
    have hpdU : ∀ i j, L.toAlg (pd i (U j) x) = pd i (coordOneForm (C.ψ γ) (η m) j) x :=
      fun i j => by
        rw [← pd_clm_comp L.toAlg (differentiableAt_of_contDiffOn hWo (hUs j) hxW)]
        exact pd_congr (Filter.eventuallyEq_of_mem (hWo.mem_nhds hxW) (hmU j)) i
    refine Eq.trans (congrArg₂ (· + ·)
      (coordForm_extDeriv_single (C.smooth γ) (P.isOpen_baseSet m) (hη.1 m) hxt hxm _ _)
      (coordForm_wedgeOne_single (ψ := C.ψ γ) (commutator 𝔸) (A.form m) (η m) x _ _)) ?_
    refine Eq.trans ?_ ((congrArg L.toAlg (hzero l)).trans (map_zero _))
    simp only [covd, map_sub, map_add, L.toAlg_br, hpdU, ha, toAlg_localForm L A hxm,
      hmU _ x hxW, commutator, _root_.sub_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply]
    abel
  have h2 := (C.smooth γ).eq_zero_of_coordForm_eq_zero _ hxt hT
  rw [hxs] at h2
  exact h2

/-- A primitive of a closed form gives a primitive of its components. -/
theorem IsPresentation.exists_section {Y : Model ι} (hY : IsPresentation Y C L)
    {c : ι → ι → (Fib →L[ℝ] Fib)} {h : ι → Coord → (Fib →L[ℝ] Fib)} (hp : Y.Presents c h)
    {wf : ι → Fin 3 → Coord → Fib}
    {A : P.Connection} (hpar : ∀ γ, ∀ y ∈ Y.innerBox γ, ∀ i v,
      pd i (h γ) y v + br (localForm L (C.ψ γ) (A.form (C.index γ)) i y) (h γ y v) = 0)
    {η : P.ι → (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] 𝔸}
    (hηc : ∀ m γ l, ∀ x ∈ Y.innerBox γ, (C.ψ γ).symm x ∈ P.baseSet m →
      coordOneForm (C.ψ γ) (η m) l x = transitionIn P (C.ψ γ) m (C.index γ) x *
        L.toAlg (h γ x (wf γ l x)) * transitionIn P (C.ψ γ) (C.index γ) m x)
    (ξ : P.adjointForms 0) (hξ : A.covariantExtDerivLinear 0 ξ = η) :
    ∃ ζ : ι → Coord → Fib, (∀ γ, ContDiffOn ℝ ∞ (ζ γ) (Y.innerBox γ)) ∧
      (∀ γ i, ∀ x ∈ Y.innerBox γ, wf γ i x = pd i (ζ γ) x) ∧
      ∀ γ δ, ∀ x ∈ Y.innerBox γ, x ∈ Y.O γ δ → Y.τ γ δ x ∈ Y.innerBox δ →
        ζ γ x = c γ δ (ζ δ (Y.τ γ δ x)) := by
  obtain ⟨hhs, hhr, hhc⟩ := id hp
  have hI : ∀ γ, IsOpen (Y.innerBox γ) := fun γ => isOpen_openBox _ _
  have hIs : ∀ γ, Y.innerBox γ ⊆ (C.ψ γ).target := fun γ =>
    hY.Q_eq γ ▸ Y.innerBox_subset_Q γ
  have hmem : ∀ γ, ∀ x ∈ Y.innerBox γ, (C.ψ γ).symm x ∈ P.baseSet (C.index γ) := fun γ x hx =>
    C.source_subset γ ((C.ψ γ).map_target (hIs γ hx))
  let Z : ι → Coord → 𝔸 := fun γ y => ξ.1 (C.index γ) ((C.ψ γ).symm y) ![]
  have hZmem : ∀ γ y, L.toAlg (L.coord (Z γ y)) = Z γ y := fun γ y =>
    L.toAlg_coord (L.mem_lieAlgebra_of_mem_span (ξ.2.2.1 _ _ _))
  have hZs : ∀ γ, ContDiffOn ℝ ∞ (coordForm (C.ψ γ) (ξ.1 (C.index γ))) (Y.innerBox γ) := fun γ =>
    ((C.smooth γ).contDiffOn_coordForm (P.isOpen_baseSet _) (ξ.2.1 _)).mono fun y hy =>
      ⟨hIs γ hy, hmem γ y hy⟩
  have hZc : ∀ γ y, coordForm (C.ψ γ) (ξ.1 (C.index γ)) y ![] = Z γ y := fun γ y => by
    rw [coordForm_apply]
    exact congrArg (ξ.1 (C.index γ) ((C.ψ γ).symm y)) (Subsingleton.elim _ _)
  have hZd : ∀ γ, ContDiffOn ℝ ∞ (Z γ) (Y.innerBox γ) := fun γ =>
    ((ContinuousAlternatingMap.apply ℝ Coord 𝔸 (![] : Fin 0 → Coord)).contDiff.comp_contDiffOn
      (hZs γ)).congr fun y _ => (hZc γ y).symm
  let ζ : ι → Coord → Fib := fun γ y => star (h γ y) (L.coord (Z γ y))
  have hhζ : ∀ γ, ∀ y ∈ Y.innerBox γ, h γ y (ζ γ y) = L.coord (Z γ y) := fun γ y hy =>
    (hhr γ y hy).apply_star_apply _
  have hζs : ∀ γ, ContDiffOn ℝ ∞ (ζ γ) (Y.innerBox γ) := fun γ =>
    ((starL' ℝ : (Fib →L[ℝ] Fib) ≃L[ℝ] (Fib →L[ℝ] Fib)).contDiff.comp_contDiffOn
      (hhs γ)).clm_apply (L.coord.contDiff.comp_contDiffOn (hZd γ))
  refine ⟨ζ, hζs, fun γ l x hx => (hhr γ x hx).injective ?_,
    fun γ δ x hx hxO hτ => (hhr γ x hx).injective ?_⟩
  · -- the differential
    have hxt := hIs γ hx
    have hxk := hmem γ x hx
    have hev : (fun y => h γ y (ζ γ y)) =ᶠ[𝓝 x] fun y => L.coord (Z γ y) :=
      Filter.eventuallyEq_of_mem ((hI γ).mem_nhds hx) (hhζ γ)
    have hdZ := differentiableAt_of_contDiffOn (hI γ) (hZd γ) hx
    have hcf := covd_frame (a := localForm L (C.ψ γ) (A.form (C.index γ)))
      (differentiableAt_of_contDiffOn (hI γ) (hhs γ) hx)
      (differentiableAt_of_contDiffOn (hI γ) (hζs γ) hx) l (a' := fun _ _ => 0)
      (fun v => by simpa using hpar γ x hx l v)
    rw [covd_congr hev] at hcf
    simp only [covd, map_zero, _root_.zero_apply, add_zero] at hcf
    rw [← hcf]
    refine L.toAlg_injective ?_
    have hpZ : L.toAlg (pd l (fun y => L.coord (Z γ y)) x) = pd l (Z γ) x := by
      rw [← pd_clm_comp L.toAlg (f := fun y => L.coord (Z γ y))
        (differentiableAt_of_contDiffOn (hI γ) (L.coord.contDiff.comp_contDiffOn (hZd γ)) hx)]
      simp only [hZmem]
    rw [map_add, L.toAlg_br, hpZ, toAlg_localForm L A hxk, hZmem]
    have h1 : coordOneForm (C.ψ γ) (η (C.index γ)) l x = L.toAlg (h γ x (wf γ l x)) := by
      rw [hηc _ γ l x hx hxk]
      simp only [transitionIn, P.transition_self _ _ hxk, one_mul, mul_one]
    rw [← h1]
    have h2 : η (C.index γ) ((C.ψ γ).symm x) = (Manifold.extDeriv (𝓡 3) (ξ.1 (C.index γ)) +
        Manifold.wedgeOne (𝓡 3) (commutator 𝔸) (A.form (C.index γ)) (ξ.1 (C.index γ)))
          ((C.ψ γ).symm x) := by
      rw [← hξ]
      exact if_pos hxk
    have h3 : coordOneForm (C.ψ γ) (η (C.index γ)) l x =
        coordForm (C.ψ γ) (Manifold.extDeriv (𝓡 3) (ξ.1 (C.index γ))) x ![Pi.single l 1] +
          coordForm (C.ψ γ) (Manifold.wedgeOne (𝓡 3) (commutator 𝔸) (A.form (C.index γ))
            (ξ.1 (C.index γ))) x ![Pi.single l 1] := by
      rw [coordOneForm_apply, h2, coordForm_apply_one, coordForm_apply_one]
      rfl
    rw [h3]
    have he : coordForm (C.ψ γ) (Manifold.extDeriv (𝓡 3) (ξ.1 (C.index γ))) x ![Pi.single l 1] =
        pd l (Z γ) x := by
      rw [(C.smooth γ).coordForm_extDeriv (P.isOpen_baseSet _) (ξ.2.1 _) hxt hxk,
        _root_.extDeriv_apply (differentiableAt_of_contDiffOn (hI γ) (hZs γ) hx), Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, pd,
        show (0 : Fin 1).removeNth (![Pi.single l 1] : Fin 1 → Coord) = ![] from
          Subsingleton.elim _ _, hZc]
    have hwd : coordForm (C.ψ γ) (Manifold.wedgeOne (𝓡 3) (commutator 𝔸) (A.form (C.index γ))
        (ξ.1 (C.index γ))) x ![Pi.single l 1] =
          commutator 𝔸 (coordOneForm (C.ψ γ) (A.form (C.index γ)) l x) (Z γ x) := by
      have h4 := congrFun (Manifold.pullback_wedgeOne (I := 𝓘(ℝ, Coord)) (I' := 𝓡 3) (C.ψ γ).symm
        (commutator 𝔸) (A.form (C.index γ)) (ξ.1 (C.index γ))) x
      refine (congrArg (fun T : Coord [⋀^Fin 1]→L[ℝ] 𝔸 => T ![Pi.single l 1]) h4).trans ?_
      refine (Manifold.wedgeOne_apply_zero (I := 𝓘(ℝ, Coord)) _ _ _ x
        (Pi.single l 1 : Coord)).trans ?_
      exact congrArg (commutator 𝔸 (coordOneForm (C.ψ γ) (A.form (C.index γ)) l x)) (hZc γ x)
    rw [he, hwd]
    simp [commutator]
  · -- the change of the sections
    have ho : x ∈ chartOverlap (C.ψ γ) (C.ψ δ) := by rw [← hY.O_eq]; exact hxO
    have hδ : (C.ψ γ).symm x ∈ P.baseSet (C.index δ) := C.source_subset δ ho.2
    have h1 : h γ x (c γ δ (ζ δ (Y.τ γ δ x))) = Y.g γ δ x (h δ (Y.τ γ δ x) (ζ δ (Y.τ γ δ x))) :=
      (congr($(hhc γ δ x hx hxO hτ) _)).symm
    rw [h1, hhζ δ _ hτ, hhζ γ x hx, hY.g_eq γ δ x hxO]
    refine L.toAlg_injective ?_
    rw [Charts.bundleRot, (C.isGaugePair_overlap γ δ).toAlg_adjoint L ho, hZmem, hZmem]
    have key : ∀ q, q = (C.ψ γ).symm x →
        ξ.1 (C.index δ) q ![] = ξ.1 (C.index δ) ((C.ψ γ).symm x) ![] := by rintro q rfl; rfl
    simp only [Z, transitionIn, hY.τ_eq]
    rw [key _ (C.symm_chartChange ho)]
    exact ξ.2.2.2.2 _ _ _ ⟨hδ, hmem γ x hx⟩ _

/-- **Vanishing cohomology of flat connections makes the flat structures of the model acyclic.** -/
theorem IsPresentation.hasAcyclicFlat {Y : Model ι} (hY : IsPresentation Y C L)
    (hP : ∀ A : P.Connection, A.IsFlat → Subsingleton (A.twistedCohomology 1)) :
    Y.HasAcyclicFlat := by
  intro c h _ hp wf hws hwc hwt
  obtain ⟨A, hflat, hpar⟩ := hY.exists_flat_connection hp
  obtain ⟨η, hη, hηc⟩ := hY.exists_adjointForm hp hws hwt
  have hclosed := hY.covariantExtDeriv_eq_zero hp hws hwc hpar hη hηc
  obtain ⟨ξ, hξ⟩ : η ∈ LinearMap.range (A.covariantExtDerivLinear 0) :=
    (Submodule.Quotient.mk_eq_zero ((A.coboundaries 1).comap ((P.adjointForms 1).subtype ∘ₗ
      (LinearMap.ker (A.covariantExtDerivLinear 1)).subtype))).1
      (@Subsingleton.elim (A.twistedCohomology 1) (hP A hflat)
        (Submodule.Quotient.mk ⟨⟨η, hη⟩, LinearMap.mem_ker.2 hclosed⟩) 0)
  exact hY.exists_section hp hpar hηc ξ hξ

end Gauge.CylinderDecay

end
