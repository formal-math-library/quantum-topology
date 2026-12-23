/-
A field near the surface which raises the heights of the three pieces.
-/
import Canon.Lemmas.HandleCalculus.Corner.Rise
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.FaceFunctions
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Follow.Tangent
import Canon.Lemmas.HandleCalculus.Trisection.CornerForms
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.FaceMap

/-!
# The field at the surface

In a trisection chart the derivatives of face functions at the surface are one positive multiple
of the three block forms. So a field along which the last two increase at the rate one points down
in the plane of the sectors, in every chart, and raises each height which has the rate of its
sector in a corner chart of its piece.

## Main results

* `HandleCalculus.Trisect.exists_fderiv_faceFunctions_eq`: one multiple of the forms.
* `HandleCalculus.Trisect.exists_surfaceField`: the field.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- Independent differentials stay independent when read through a local diffeomorphism. -/
theorem linearIndependent_fderiv_comp {G₁ G₂ : M → ℝ} {φ : EuclideanSpace ℝ (Fin 4) → M}
    {z : EuclideanSpace ℝ (Fin 4)} (hφ : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ φ z)
    (h₁ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) G₁ (φ z)) (h₂ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) G₂ (φ z))
    (h : LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) G₁ (φ z), differential (𝓡 4) 𝓘(ℝ, ℝ) G₂ (φ z)]) :
    LinearIndependent ℝ ![fderiv ℝ (G₁ ∘ φ) z, fderiv ℝ (G₂ ∘ φ) z] := by
  have hd : MDifferentiableAt (𝓡 4) (𝓡 4) φ z := hφ.contMDiffAt.mdifferentiableAt (by simp)
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  refine h s t (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨w, rfl⟩ := (hφ.mfderivToContinuousLinearEquiv (by simp)).surjective v
  have : s * fderiv ℝ (G₁ ∘ φ) z w + t * fderiv ℝ (G₂ ∘ φ) z w = 0 := DFunLike.congr_fun hst w
  exact (congrArg₂ (fun a b => s * a + t * b) (fderiv_comp_apply_differential h₁ hd w)
    (fderiv_comp_apply_differential h₂ hd w)).symm.trans this

variable [T2Space M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M} {u : Fin 3 → M → ℝ}

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- In a trisection chart face functions have at the surface one positive multiple of the block
forms as derivatives. -/
theorem exists_fderiv_faceFunctions_eq (hu : IsFaceFunctions T u)
    {φ : EuclideanSpace ℝ (Fin 4) → M} (hφ : IsTrisectionChart T φ) :
    ∃ a : ℝ, 0 < a ∧ ∀ c v, fderiv ℝ (u c ∘ φ) 0 v = a * blockForm c v := by
  obtain ⟨-, hl, hT⟩ := hφ
  have hd : MDifferentiableAt (𝓡 4) (𝓡 4) φ 0 := (hl 0).contMDiffAt.mdifferentiableAt (by simp)
  have hmd : ∀ c z, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (u c) z := fun c z =>
    (hu.contMDiff c z).mdifferentiableAt (by simp)
  have hG : ∀ c, DifferentiableAt ℝ (u c ∘ φ) 0 := fun c =>
    mdifferentiableAt_iff_differentiableAt.1 ((hmd c _).comp 0 hd)
  have hmem : ∀ c z, φ z ∈ T c ↔ z ∈ sectorBlock c := fun c z => by rw [← hT c]; rfl
  have h0 : ∀ d, (0 : EuclideanSpace ℝ (Fin 4)) ∈ sectorBlock d := fun d => by
    simp [mem_sectorBlock_iff_blockForm]
  have hS : φ 0 ∈ ⋂ d, T d := mem_iInter.2 fun d => (hmem d 0).2 (h0 d)
  have hsum : ∀ v, fderiv ℝ (u 0 ∘ φ) 0 v + fderiv ℝ (u 1 ∘ φ) 0 v + fderiv ℝ (u 2 ∘ φ) 0 v = 0 :=
    fun v => by
      have h := (((hG 0).hasFDerivAt.add (hG 1).hasFDerivAt).add
        (hG 2).hasFDerivAt).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ))
          (Eventually.of_forall fun z => (hu.sum_eq_zero (φ z)).symm)
      exact DFunLike.congr_fun (h.unique (hasFDerivAt_const 0 0)) v
  have hind := linearIndependent_fderiv_comp (hl 0) (hmd 1 _) (hmd 2 _) (hu.indep _ hS)
  have hne : ∀ c, fderiv ℝ (u c ∘ φ) 0 ≠ 0 := by
    intro c hc
    rw [LinearIndependent.pair_iff] at hind
    fin_cases c
    · have := hind 1 1 (ContinuousLinearMap.ext fun v => by
        have h := hsum v
        simp only [Fin.zero_eta] at hc
        rw [hc] at h
        simpa using h)
      simp at this
    · simpa using hind 1 0 (by simp only [Fin.mk_one] at hc; simp [hc])
    · simpa using hind 0 1 (by simp only [Fin.reduceFinMk] at hc; simp [hc])
  have hder := fun c => derivative_of_blockSigns (c := c) (hG c)
    ((hu.eq_zero_iff c (φ 0) ((hmem c 0).2 (h0 c))).2 ((hmem _ 0).2 (h0 _)))
    (Eventually.of_forall fun z hz => hu.nonneg c (φ z) ((hmem c z).2 hz))
    (Eventually.of_forall fun z hz => by
      have := hu.succ_nonpos (c + 2) (φ z) ((hmem _ z).2 hz)
      rwa [(by decide : ∀ d : Fin 3, d + 2 + 1 = d) c] at this)
  have hker : ∀ c v, planeCoords v = 0 → fderiv ℝ (u c ∘ φ) 0 v = 0 := fun c v hv => by
    refine ((hG c).hasFDerivAt.hasLineDerivAt v).unique ?_
    refine ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)).hasDerivWithinAt.hasDerivAt Filter.univ_mem
    have hb : ∀ d, (0 : EuclideanSpace ℝ (Fin 4)) + t • v ∈ sectorBlock d := fun d => by
      simp only [mem_sectorBlock_iff_blockForm, zero_add, map_smul, smul_eq_mul]
      obtain ⟨a0, a1, a2⟩ := blockForm_apply v
      fin_cases d <;> simp [a0, a1, a2, hv]
    exact (hu.eq_zero_iff c _ ((hmem c _).2 (hb c))).2 ((hmem _ _).2 (hb _))
  obtain ⟨r0, r1, r2⟩ := planeCoords_faceRay
  have hdec : ∀ c v, fderiv ℝ (u c ∘ φ) 0 v = (planeCoords v 1 - planeCoords v 0) *
      fderiv ℝ (u c ∘ φ) 0 (faceRay 1) + planeCoords v 1 * fderiv ℝ (u c ∘ φ) 0 (faceRay 2) :=
    fun c v => by
      have := hker c (v - (planeCoords v 1 - planeCoords v 0) • faceRay 1 -
        planeCoords v 1 • faceRay 2) (by
          ext i
          fin_cases i <;> simp [r1, r2, Matrix.vecHead, Matrix.vecTail])
      simp only [map_sub, map_smul, smul_eq_mul] at this
      linarith
  obtain ⟨a, ha⟩ : ∃ a, a = fderiv ℝ (u 1 ∘ φ) 0 (faceRay 2) := ⟨_, rfl⟩
  have e11 : fderiv ℝ (u 1 ∘ φ) 0 (faceRay 1) = 0 := (hder 1).1
  have e22 : fderiv ℝ (u 2 ∘ φ) 0 (faceRay 2) = 0 := (hder 2).1
  have e00 : fderiv ℝ (u 0 ∘ φ) 0 (faceRay 0) = 0 := (hder 0).1
  have hr : ∀ c, fderiv ℝ (u c ∘ φ) 0 (faceRay 0) =
      -fderiv ℝ (u c ∘ φ) 0 (faceRay 1) - fderiv ℝ (u c ∘ φ) 0 (faceRay 2) := fun c => by
    have := congrArg (fderiv ℝ (u c ∘ φ) 0) faceRay_sum
    simp only [map_add, map_zero] at this
    linarith
  have e21 : fderiv ℝ (u 2 ∘ φ) 0 (faceRay 1) = -a := by
    linarith [hsum (faceRay 1), hsum (faceRay 2), hr 0]
  refine ⟨a, ha ▸ (hder 1).2.2 (hne 1), fun c v => ?_⟩
  obtain ⟨f0, f1, f2⟩ := blockForm_apply v
  have h1 := hdec 1 v
  have h2 := hdec 2 v
  rw [e11, ← ha] at h1
  rw [e22, e21] at h2
  fin_cases c
  · have := hsum v
    simp only [Fin.zero_eta, f0]
    linarith
  · simp only [Fin.mk_one, f1]
    linarith
  · simp only [Fin.reduceFinMk, f2]
    linarith

omit [T2Space M] in
/-- A smooth field of vectors of four-space is carried by a chart to a smooth field. -/
theorem exists_pushField {φ : EuclideanSpace ℝ (Fin 4) → M} (hφ : Topology.IsOpenEmbedding φ)
    (hl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ) {U : Set (EuclideanSpace ℝ (Fin 4))}
    {w : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hw : ContDiffOn ℝ ∞ w U) :
    ∃ V : (y : M) → TangentSpace (𝓡 4) y,
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 4) M)) (φ '' U) ∧
      ∀ z ∈ U, ∀ G : M → ℝ, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) G (φ z) →
        differential (𝓡 4) 𝓘(ℝ, ℝ) G (φ z) (V (φ z)) = fderiv ℝ (G ∘ φ) z (w z) := by
  refine ⟨fun y => mfderiv (𝓡 4) (𝓡 4) φ (invFun φ y) (w (invFun φ y)), ?_, fun z hz G hG => ?_⟩
  · have hinv : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (invFun φ) (φ '' U) := by
      rintro _ ⟨z, -, rfl⟩
      exact (PieceSplitting.contMDiffAt_invFun hl hφ.injective z).contMDiffWithinAt
    have hsec : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun z : EuclideanSpace ℝ (Fin 4) =>
        (⟨z, w z⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) U :=
      contMDiffOn_vectorSpace_iff_contDiffOn.2 hw
    refine (((hl.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hsec).comp
      hinv ?_).congr fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩
      rwa [mem_preimage, leftInverse_invFun hφ.injective]
    · obtain ⟨z, -, rfl⟩ := hy
      exact Bundle.TotalSpace.ext (congrArg φ (leftInverse_invFun hφ.injective z).symm) HEq.rfl
  · have e : invFun φ (φ z) = z := leftInverse_invFun hφ.injective z
    rw [fderiv_comp_apply_differential hG ((hl z).contMDiffAt.mdifferentiableAt (by simp))]
    exact congrArg (fun x => differential (𝓡 4) 𝓘(ℝ, ℝ) G (φ z)
      (mfderiv (𝓡 4) (𝓡 4) φ x (w x))) e

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- Near a point where two functions are independent some smooth field raises both at the rate
one. -/
theorem exists_unit_field {A B : EuclideanSpace ℝ (Fin 4) → ℝ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (h : LinearIndependent ℝ ![fderiv ℝ A 0, fderiv ℝ B 0]) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 4))) (w : EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4)), IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ ∞ w U ∧
        ∀ z ∈ U, fderiv ℝ A z (w z) = 1 ∧ fderiv ℝ B z (w z) = 1 := by
  obtain ⟨p, q, hpA, hpB, hqA, hqB⟩ := exists_dual_of_linearIndependent_pair h
  have hAd : ∀ v, ContDiff ℝ ∞ fun z => fderiv ℝ A z v := fun v =>
    (hA.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hBd : ∀ v, ContDiff ℝ ∞ fun z => fderiv ℝ B z v := fun v =>
    (hB.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  set D := fun z => fderiv ℝ A z p * fderiv ℝ B z q - fderiv ℝ A z q * fderiv ℝ B z p with hD
  have hDc : ContDiff ℝ ∞ D := ((hAd p).mul (hBd q)).sub ((hAd q).mul (hBd p))
  refine ⟨{z | D z ≠ 0}, fun z => ((fderiv ℝ B z q - fderiv ℝ A z q) / D z) • p +
    ((fderiv ℝ A z p - fderiv ℝ B z p) / D z) • q, isOpen_ne_fun hDc.continuous continuous_const,
    by simp [hD, hpA, hpB, hqA, hqB], ?_, fun z hz => ?_⟩
  · exact (((((hBd q).sub (hAd q)).contDiffOn).div hDc.contDiffOn fun z hz => hz).smul
      contDiffOn_const).add (((((hAd p).sub (hBd p)).contDiffOn).div hDc.contDiffOn
        fun z hz => hz).smul contDiffOn_const)
  · have hz' : D z ≠ 0 := hz
    constructor <;> simp only [map_add, map_smul, smul_eq_mul] <;> field_simp <;>
      simp only [hD] <;> ring

/-- **A field at the surface** with the rate one along the last two face functions raises, inside
each piece, a height which has in a corner chart at each point the rate of its sector. -/
theorem exists_surfaceField (hT : IsTrisection g k T) (hu : IsFaceFunctions T u)
    {f : Fin 3 → EuclideanSpace ℝ (Fin 4) → M}
    (hfs : ∀ c, ContinuousOn (f c) (Trisection.model (k c)))
    (hinj : ∀ c, InjOn (f c) (Trisection.model (k c)))
    (himg : ∀ c, f c '' Trisection.model (k c) = T c)
    (hfl : ∀ c, IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (f c)
      (Trisection.model (k c) \ f c ⁻¹' ⋂ c', T c'))
    {h : Fin 3 → EuclideanSpace ℝ (Fin 4) → ℝ} (hh : ∀ c, ContDiff ℝ ∞ (h c))
    (hcorner : ∀ c, ∀ q ∈ Trisection.model (k c), f c q ∈ ⋂ c', T c' →
      ∃ a φ, Topology.IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
        a ⁻¹' Trisection.model (k c) = {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3} ∧
        IsTrisectionChart T φ ∧ (∀ x, 0 ≤ x 3 → f c (a x) = φ (cornerMap c x)) ∧
        ∃ μ : ℝ, 0 < μ ∧ ∀ v, fderiv ℝ (h c ∘ a) 0 v = μ * cornerRate c ⟨v 2, v 3⟩)
    (hH : ∀ c, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun y => h c (invFunOn (f c) (Trisection.model (k c)) y)) (interior (T c))) :
    ∀ x ∈ ⋂ c, T c, ∃ N ∈ 𝓝 x, ∃ V : (y : M) → TangentSpace (𝓡 4) y,
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 4) M)) N ∧
      ∀ y ∈ N, differential (𝓡 4) 𝓘(ℝ, ℝ) (u 1) y (V y) = 1 ∧
        differential (𝓡 4) 𝓘(ℝ, ℝ) (u 2) y (V y) = 1 ∧
        ∀ c, y ∈ interior (T c) → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ)
          (fun y => h c (invFunOn (f c) (Trisection.model (k c)) y)) y (V y) := by
  intro x hx
  have hq : ∀ c, ∃ q ∈ Trisection.model (k c), f c q = x := fun c =>
    (himg c).symm.subset (mem_iInter.1 hx c)
  choose q hqm hqx using hq
  choose a φ ha hal ha0 hpre hφ hcm μ hμ hrate using fun c =>
    hcorner c (q c) (hqm c) ((hqx c).symm ▸ hx)
  have hφ0 : ∀ c, φ c 0 = x := fun c => by
    rw [← cornerMap_zero c, ← hcm c 0 (by simp), ha0, hqx]
  obtain ⟨ho, hl, -⟩ := hφ 0
  have hmd : ∀ c z, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (u c) z := fun c z =>
    (hu.contMDiff c z).mdifferentiableAt (by simp)
  obtain ⟨U, w, hU, h0U, hw, hwu⟩ := exists_unit_field
    ((hu.contMDiff 1).comp hl.contMDiff).contDiff ((hu.contMDiff 2).comp hl.contMDiff).contDiff
    (linearIndependent_fderiv_comp (hl 0) (hmd 1 _) (hmd 2 _)
      (hu.indep _ ((hφ0 0).symm ▸ hx)))
  obtain ⟨V, hV, hVd⟩ := exists_pushField ho hl hw
  have hrise : ∀ c, ∀ᶠ y in 𝓝 x, y ∈ interior (T c) → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ)
      (fun y => h c (invFunOn (f c) (Trisection.model (k c)) y)) y (V y) := fun c => by
    obtain ⟨hoc, hlc, -⟩ := hφ c
    -- the change from the chart of the piece `0` to that of the piece `c`
    set ψ := fun z => invFun (φ 0) (φ c z)
    set ψ' := fun z => invFun (φ c) (φ 0 z)
    have hψ0 : ψ 0 = 0 := by simp only [ψ, hφ0 c, ← hφ0 0, leftInverse_invFun ho.injective 0]
    have hψ'd : ∀ z, φ 0 z ∈ range (φ c) → ContMDiffAt (𝓡 4) (𝓡 4) ∞ ψ' z := fun z ⟨z', hz'⟩ =>
      ((hz' ▸ PieceSplitting.contMDiffAt_invFun hlc hoc.injective z' :
        ContMDiffAt (𝓡 4) (𝓡 4) ∞ (invFun (φ c)) (φ 0 z))).comp z (hl z).contMDiffAt
    have hψc : ContinuousAt ψ 0 :=
      ((by rw [hφ0 c, ← hφ0 0]; exact
        (PieceSplitting.contMDiffAt_invFun hl ho.injective 0).continuousAt :
          ContinuousAt (invFun (φ 0)) (φ c 0))).comp (hlc 0).contMDiffAt.continuousAt
    set W := fun z => fderiv ℝ ψ' (ψ z) (w (ψ z))
    have hWc : ContinuousAt W 0 := by
      have h1 : ContinuousAt (fun z => fderiv ℝ ψ' z (w z)) (ψ 0) := by
        rw [hψ0]
        exact (((hψ'd 0 ⟨0, (hφ0 c).trans (hφ0 0).symm⟩).contDiffAt.fderiv_right
          (m := 0) (by simp)).continuousAt).clm_apply
          (hw.continuousOn.continuousAt (hU.mem_nhds h0U))
      exact h1.comp hψc
    -- derivatives read in the two charts
    have hread : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)), ψ z ∈ U ∧ φ 0 (ψ z) = φ c z ∧
        ∀ G : M → ℝ, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) G (φ c z) →
          differential (𝓡 4) 𝓘(ℝ, ℝ) G (φ c z) (V (φ c z)) = fderiv ℝ (G ∘ φ c) z (W z) := by
      filter_upwards [hψc.preimage_mem_nhds (hU.mem_nhds (by rw [hψ0]; exact h0U)),
        (hlc 0).contMDiffAt.continuousAt.preimage_mem_nhds (ho.isOpen_range.mem_nhds
          ⟨0, (hφ0 0).trans (hφ0 c).symm⟩)] with z hzU hzr
      have e0 : φ 0 (ψ z) = φ c z := invFun_eq hzr
      refine ⟨hzU, e0, fun G hG => ?_⟩
      rw [← e0, hVd _ hzU G (e0 ▸ hG)]
      have ez : ψ' (ψ z) = z := by simp only [ψ', e0, leftInverse_invFun hoc.injective z]
      have heq : (G ∘ φ c) ∘ ψ' =ᶠ[𝓝 (ψ z)] G ∘ φ 0 := by
        filter_upwards [(hl (ψ z)).contMDiffAt.continuousAt.preimage_mem_nhds
          (hoc.isOpen_range.mem_nhds ⟨z, e0.symm⟩)] with z' hz'
        exact congrArg G (invFun_eq hz')
      have hGd : DifferentiableAt ℝ (G ∘ φ c) (ψ' (ψ z)) := ez.symm ▸
        mdifferentiableAt_iff_differentiableAt.1
          (hG.comp z ((hlc z).contMDiffAt.mdifferentiableAt (by simp)))
      rw [← heq.fderiv_eq, fderiv_comp _ hGd
        ((hψ'd _ ⟨z, e0.symm⟩).mdifferentiableAt (by simp)).differentiableAt,
        ContinuousLinearMap.comp_apply, ez]
    obtain ⟨b, hb, hbf⟩ := exists_fderiv_faceFunctions_eq hu (hφ c)
    have hW0 : b * blockForm 1 (W 0) = 1 ∧ b * blockForm 2 (W 0) = 1 := by
      obtain ⟨h0', e0, hG⟩ := hread.self_of_nhds
      rw [← hbf, ← hbf, ← hG _ (hmd 1 _), ← hG _ (hmd 2 _), ← e0, hVd _ h0' _ (hmd 1 _),
        hVd _ h0' _ (hmd 2 _)]
      exact hwu _ h0'
    have hW23 : W 0 2 = 0 ∧ W 0 3 < 0 := by
      obtain ⟨-, f1, f2⟩ := blockForm_apply (W 0)
      have hP : planeCoords (W 0) 0 = -(2 * W 0 3 / √3) ∧
          planeCoords (W 0) 1 = -W 0 2 - W 0 3 / √3 := by
        constructor <;> simp [planeCoords, pairEquiv, splitPlane]
      rw [f1, f2, hP.1, hP.2] at hW0
      obtain ⟨h1, h2⟩ := hW0
      have h3 : (0 : ℝ) < √3 := by positivity
      have hw2 : W 0 2 = 0 := by
        have : b * (W 0 2 * 2) = 0 := by linear_combination h2 - h1
        rcases mul_eq_zero.1 this with hb0 | h20
        · exact absurd hb0 hb.ne'
        · linarith
      refine ⟨hw2, ?_⟩
      rw [hw2, neg_zero, zero_sub] at h1
      by_contra hcon
      have : 0 ≤ W 0 3 / √3 := div_nonneg (not_lt.1 hcon) h3.le
      nlinarith
    have hk : ContDiffAt ℝ 1 (h c ∘ a c) 0 :=
      ((hh c).contDiffAt.of_le (by simp)).comp 0 ((hal c).contMDiff.contDiff.contDiffAt.of_le
        (by simp))
    have hR := exists_rise_of_cornerMap c hk (hμ c) (hrate c) hWc hW23.1 hW23.2
    -- back through the chart of the piece
    have hlim : Tendsto (invFun (φ c)) (𝓝 x) (𝓝 0) := by
      have := (PieceSplitting.contMDiffAt_invFun hlc hoc.injective 0).continuousAt
      rw [ContinuousAt, hφ0, ← hφ0 c, leftInverse_invFun hoc.injective, hφ0] at this
      exact this
    have hpre' : ∀ᶠ y in 𝓝 x, y ∈ T c →
        invFunOn (f c) (Trisection.model (k c)) y ∈ range (a c) := by
      have hcont := Jordan.continuousOn_invFunOn (Model.isCompact_model (k c)) (hfs c) (hinj c)
      rw [himg c] at hcont
      have hm : invFunOn (f c) (Trisection.model (k c)) x = q c :=
        (congrArg _ (hqx c).symm).trans ((hinj c).leftInvOn_invFunOn (hqm c))
      exact eventually_nhdsWithin_iff.1 ((hcont x (mem_iInter.1 hx c)).eventually_mem
        ((ha c).isOpen_range.mem_nhds (hm ▸ ⟨0, ha0 c⟩)))
    filter_upwards [hlim.eventually (hread.and hR), hpre',
      (hoc.isOpen_range.mem_nhds ⟨0, hφ0 c⟩ : range (φ c) ∈ 𝓝 x)]
      with y hy hyq ⟨z, hz⟩ hyi
    rw [← hz, leftInverse_invFun hoc.injective] at hy
    obtain ⟨⟨-, -, hG⟩, hzR⟩ := hy
    set H := fun y => h c (invFunOn (f c) (Trisection.model (k c)) y)
    have hHd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) H (φ c z) := hz.symm ▸
      ((hH c).contMDiffAt (isOpen_interior.mem_nhds hyi)).mdifferentiableAt (by simp)
    rw [← hz, hG H hHd]
    obtain ⟨y₄, hy₄⟩ := hyq (interior_subset hyi)
    have hym : a c y₄ ∈ Trisection.model (k c) ∧ f c (a c y₄) = y := by
      rw [hy₄]; exact invFunOn_pos ((himg c).symm.subset (interior_subset hyi))
    have h3 : 0 ≤ y₄ 3 := (hpre c).subset hym.1
    have hcmz : cornerMap c y₄ = z := hoc.injective (by rw [← hcm c y₄ h3, hym.2, hz])
    have hint : a c y₄ ∈ interior (Trisection.model (k c)) := by
      by_contra hn
      have := (hT.mem_frontier_model_iff (hfs c) (hinj c) (himg c) (hfl c)
        (fun q hq hqS => let ⟨a', φ', h1, h2, h3, h4, h5, h6, _⟩ := hcorner c q hq hqS
          ⟨a', φ', h1, h2, h3, h4, h5, h6⟩) hym.1).1 ⟨subset_closure hym.1, hn⟩
      rw [hym.2] at this
      rcases this with h' | h'
      · exact disjoint_left.1 (hT.disjoint_interior
          ((by decide : ∀ c : Fin 3, c ≠ c + 1) c)) hyi h'
      · exact disjoint_left.1 (hT.disjoint_interior
          ((by decide : ∀ c : Fin 3, c ≠ c + 2) c)) hyi h'
    have hev : ∀ᶠ y' in 𝓝 y₄, 0 ≤ y' 3 ∧ a c y' ∈ Trisection.model (k c) := by
      filter_upwards [(hal c).contMDiff.continuous.continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds hint)] with y' hy'
      exact ⟨(hpre c).subset (interior_subset (s := Trisection.model (k c)) hy'),
        interior_subset hy'⟩
    have hpos : 0 < y₄ 3 := h3.lt_of_ne fun h0 => by
      have hlim : Tendsto (fun t : ℝ => y₄ - t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
          (𝓝[>] 0) (𝓝 y₄) :=
        ((continuous_const.sub (continuous_id.smul continuous_const)).tendsto' 0 y₄
          (by simp)).mono_left nhdsWithin_le_nhds
      obtain ⟨t, ⟨ht, -⟩, ht0⟩ := ((hlim.eventually hev).and self_mem_nhdsWithin).exists
      simp [← h0] at ht
      exact absurd ht (not_le.2 ht0)
    refine hzR y₄ hpos hcmz (H ∘ φ c) (mdifferentiableAt_iff_differentiableAt.1
      (hHd.comp z ((hlc z).contMDiffAt.mdifferentiableAt (by simp)))) ?_
    filter_upwards [hev] with y' hy'
    show h c (invFunOn (f c) _ (φ c (cornerMap c y'))) = h c (a c y')
    rw [← hcm c y' hy'.1]
    exact congrArg (h c) ((hinj c).leftInvOn_invFunOn hy'.2)
  refine ⟨{y | y ∈ φ 0 '' U ∧ ∀ c, y ∈ interior (T c) → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ)
      (fun y => h c (invFunOn (f c) (Trisection.model (k c)) y)) y (V y)},
    Filter.inter_mem ((ho.isOpenMap U hU).mem_nhds ⟨0, h0U, hφ0 0⟩) (eventually_all.2 hrise),
    V, hV.mono fun y hy => hy.1, ?_⟩
  rintro y ⟨⟨z, hz, rfl⟩, hy⟩
  exact ⟨(hVd z hz _ (hmd 1 _)).trans (hwu z hz).1, (hVd z hz _ (hmd 2 _)).trans (hwu z hz).2, hy⟩

end HandleCalculus.Trisect

end
