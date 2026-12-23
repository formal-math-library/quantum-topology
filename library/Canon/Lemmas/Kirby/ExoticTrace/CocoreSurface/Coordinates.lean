/-
Coordinates of the plane in which a sphere passes a transverse cocore linearly.
-/
import Canon.Lemmas.FloerAnalysis.MOV.PlaneGerms
import Canon.Lemmas.Kirby.ExoticTrace.CocoreSurface.SignedCount
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.RingTheory.Complex

/-!
# Coordinates adapted to the points on a cocore

A sphere meets a cocore transversally in `2 r + 1` points.  The sphere less the first of them is
parametrised by the plane so that near each of the other points, and near infinity, the first
coordinate of the handle is a translate of the identity or of the conjugation, or of these after
inversion at infinity.  The points have the sheets of the sphere over a neighbourhood of the
cocore as graphs.

## Main results

* `Kirby.ExoticTrace.exists_cocoreCoordinates`: the parametrisation.
-/

open Set Metric Function Filter
open scoped Topology ContDiff Manifold ComplexConjugate

noncomputable section

namespace Kirby.ExoticTrace

/-- The identity at a point of the set, the conjugation elsewhere. -/
def signedCoord {ι : Type*} [DecidableEq ι] (R : Finset ι) (l : ι) : ℂ ≃L[ℝ] ℂ :=
  if l ∈ R then ContinuousLinearEquiv.refl ℝ ℂ else Complex.conjCLE

/-- The signed coordinate keeps the modulus. -/
theorem norm_signedCoord {ι : Type*} [DecidableEq ι] (R : Finset ι) (l : ι) (v : ℂ) :
    ‖signedCoord R l v‖ = ‖v‖ := by
  rw [signedCoord]
  split
  · rfl
  · exact Complex.norm_conj v

/-- The Jacobian of the inverse of a complex coordinate is positive. -/
theorem jacobian_inv_pos {f : ℂ → ℂ} {z d : ℂ} (hf : HasDerivAt f d z) (hd : d ≠ 0) :
    0 < jacobian f z := by
  rw [jacobian, (hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  have e : ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det =
      Complex.normSq d := by
    rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
    refine congrArg LinearMap.det (LinearMap.ext fun v => ?_)
    simp [mul_comm]
  rw [e]
  exact Complex.normSq_pos.2 hd

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] (G : TraceGluing T W)

include G in
/-- The inverse of the first coordinate at a regular point on the cocore, and the sheet over it. -/
theorem exists_localSheet (S : InteriorSphere W) {a₀ z : ℂ}
    (hz : ∃ b, ‖b‖ < 1 ∧ G.handle (a₀, b) = S.toFun z) (ha : ‖a₀‖ < 1)
    (hd : jacobian (cocoreCoord G S) z ≠ 0) :
    ∃ (l h : ℂ → ℂ), l a₀ = z ∧ (∀ᶠ a in 𝓝 a₀, ContDiffAt ℝ ∞ l a ∧ ContDiffAt ℝ ∞ h a ∧
        ‖h a‖ < 1 ∧ G.handle (a, h a) = S.toFun (l a)) ∧
      (∀ b, ‖b‖ ≤ 1 → G.handle (a₀, b) = S.toFun z → h a₀ = b) ∧
      jacobian l a₀ * jacobian (cocoreCoord G S) z = 1 := by
  have := G.t2Space
  obtain ⟨b₀, hb₀, e₀⟩ := hz
  set g := cocoreCoord G S
  have hzo : S.toFun z ∈ G.handle '' openBox :=
    ⟨(a₀, b₀), ⟨mem_ball_zero_iff.2 ha, mem_ball_zero_iff.2 hb₀⟩, e₀⟩
  have hgz : g z = a₀ := by
    show (handleInv G (S.toFun z)).1 = a₀
    rw [← e₀, handleInv_handle G ha.le hb₀.le]
  have hev : ∀ᶠ w : ℂ in 𝓝 z, S.toFun w ∈ G.handle '' openBox :=
    (S.goodAt_coe z).1.continuousAt.preimage_mem_nhds ((isOpen_image_openBox G).mem_nhds hzo)
  have hgd : ContDiffAt ℝ ∞ g z := contDiffAt_cocoreCoord G S hzo
  have hbij : Bijective (fderiv ℝ g z) :=
    ((fderiv ℝ g z).toContinuousLinearEquivOfDetNeZero hd).bijective
  have hld : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (hev.mono fun w hw => (contDiffAt_cocoreCoord G S hw).contMDiffAt)
      (by rw [mfderiv_eq_fderiv]; exact hbij)
  let li := hld.localInverse
  have hsrc : li.source ∈ 𝓝 a₀ :=
    li.open_source.mem_nhds (hgz ▸ hld.localInverse_mem_source)
  have hlz : li a₀ = z := by
    rw [← hgz]
    exact hld.localInverse_left_inv hld.localInverse_mem_target
  have hlc : ∀ a ∈ li.source, ContDiffAt ℝ ∞ li a := fun a hax =>
    (li.contMDiffOn_toFun.contMDiffAt (li.open_source.mem_nhds hax)).contDiffAt
  have hlo : ∀ᶠ a in 𝓝 a₀, S.toFun (li a) ∈ G.handle '' openBox := by
    have h := (hlc a₀ (hgz ▸ hld.localInverse_mem_source)).continuousAt
    rw [ContinuousAt, hlz] at h
    exact h.eventually hev
  refine ⟨li, fun a => (handleInv G (S.toFun (li a))).2, hlz, ?_, fun b hb e => ?_, ?_⟩
  · filter_upwards [hsrc, hlo] with a has hao
    have hg : g (li a) = a := hld.localInverse_right_inv has
    have hh : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun y => handleInv G (S.toFun (li y))) a :=
      ((isLocalDiffeomorphAt_handleInv G hao).contMDiffAt.comp (li a)
        (S.goodAt_coe (li a)).1).comp a (hlc a has).contMDiffAt
    obtain ⟨q, ⟨h1, h2⟩, hq⟩ := hao
    have hq' : handleInv G (S.toFun (li a)) = q := by
      rw [← hq, handleInv_handle G (mem_ball_zero_iff.1 h1).le (mem_ball_zero_iff.1 h2).le]
    refine ⟨hlc a has, contDiffAt_snd.comp a hh.contDiffAt, by rw [hq']; exact mem_ball_zero_iff.1 h2,
      ?_⟩
    show G.handle (a, (handleInv G (S.toFun (li a))).2) = S.toFun (li a)
    rw [hq', ← hq, show a = q.1 from hg.symm.trans (congrArg Prod.fst hq')]
  · show (handleInv G (S.toFun (li a₀))).2 = b
    rw [hlz, ← e, handleInv_handle G ha.le hb]
  · have he : g ∘ li =ᶠ[𝓝 a₀] id := by
      filter_upwards [hsrc] with a has
      exact hld.localInverse_right_inv has
    have h := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp a₀ (by rw [hlz]; exact hgd.differentiableAt (by simp))
      ((hlc a₀ (mem_of_mem_nhds hsrc)).differentiableAt (by simp)), fderiv_id, hlz] at h
    have h' := congrArg ContinuousLinearMap.det h
    rw [show (fderiv ℝ g z).comp (fderiv ℝ li a₀) = fderiv ℝ g z * fderiv ℝ li a₀ from rfl] at h'
    rw [jacobian, jacobian, mul_comm]
    exact (LinearMap.det_comp (fderiv ℝ g z : ℂ →ₗ[ℝ] ℂ) (fderiv ℝ li a₀ : ℂ →ₗ[ℝ] ℂ)).symm.trans
      (h'.trans LinearMap.det_id)

/-- The sphere less one point, read through two changes of coordinates of the plane. -/
def punctured (S : InteriorSphere W) (φ φ₂ : ℂ → ℂ) (u : ℂ) : W :=
  S.toFun (OnePoint.map φ (infChart (φ₂ u)))

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The punctured sphere off the point over infinity. -/
theorem punctured_of_ne_zero (S : InteriorSphere W) (φ : ℂ → ℂ) {φ₂ : ℂ → ℂ} {u : ℂ}
    (hu : φ₂ u ≠ 0) : punctured S φ φ₂ u = S.toFun (φ (φ₂ u)⁻¹ : ℂ) := by
  rw [punctured, infChart_of_ne_zero hu, OnePoint.map_some]

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The punctured sphere is immersed if the changes of coordinates are immersions and the first
is the identity outside a compact set. -/
theorem goodAt_punctured (S : InteriorSphere W) {φ φ₂ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφd : ∀ v, Injective (fderiv ℝ φ v)) {C : Set ℂ} (hC : IsCompact C)
    (hCid : ∀ x ∉ C, φ x = x) (hφ₂ : ContDiff ℝ ∞ φ₂) (hφ₂d : ∀ v, Injective (fderiv ℝ φ₂ v))
    (u : ℂ) : GoodAt (punctured S φ φ₂) u := by
  by_cases hu : φ₂ u = 0
  · have hnear : ∀ᶠ w in 𝓝 (0 : ℂ), OnePoint.map φ (infChart w) = infChart w := by
      obtain ⟨b, hb, hbC⟩ := hC.isBounded.subset_closedBall_lt 0 0
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
        (show ‖(0 : ℂ)‖ < b⁻¹ by simp [hb])] with w hw
      rcases eq_or_ne w 0 with rfl | hw0
      · simp [infChart_zero, OnePoint.map_infty]
      · rw [infChart_of_ne_zero hw0, OnePoint.map_some, hCid]
        intro hmem
        have h1 := mem_closedBall_zero_iff.1 (hbC hmem)
        rw [norm_inv] at h1
        exact hw.not_ge (inv_le_of_inv_le₀ (norm_pos_iff.2 hw0) h1)
    refine (GoodAt.comp (g := S.toFun ∘ infChart) (h := φ₂) (by rw [hu]; exact S.goodAt_inf)
      hφ₂.contDiffAt (hφ₂d u)).congr ?_
    have ht : Tendsto φ₂ (𝓝 u) (𝓝 0) := by
      have h := hφ₂.continuous.continuousAt (x := u)
      rwa [ContinuousAt, hu] at h
    filter_upwards [ht.eventually hnear] with y hy
    show S.toFun (OnePoint.map φ (infChart (φ₂ y))) = _
    rw [hy]
    rfl
  · have hinv : ContDiffAt ℝ ∞ (fun y => (φ₂ y)⁻¹) u := hφ₂.contDiffAt.inv hu
    refine (GoodAt.comp (g := fun w : ℂ => S.toFun w) (h := fun y => φ (φ₂ y)⁻¹)
      (S.goodAt_coe _) (hφ.contDiffAt.comp u hinv) ?_).congr ?_
    · have hi : DifferentiableAt ℝ (fun y : ℂ => y⁻¹) (φ₂ u) :=
        (differentiableAt_inv (𝕜 := ℂ) hu).restrictScalars ℝ
      have h2 : DifferentiableAt ℝ φ₂ u := hφ₂.differentiable (by simp) u
      rw [show (fun y => φ (φ₂ y)⁻¹) = φ ∘ ((fun y : ℂ => y⁻¹) ∘ φ₂) from rfl,
        fderiv_comp u (hφ.differentiable (by simp) _) (hi.comp u h2), fderiv_comp u hi h2]
      exact (hφd _).comp ((injective_fderiv_inv hu).comp (hφ₂d u))
    · filter_upwards [hφ₂.continuous.continuousAt.eventually_ne hu] with y hy
      exact punctured_of_ne_zero S φ hy

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The punctured sphere is injective if the changes of coordinates are. -/
theorem injective_punctured (S : InteriorSphere W) {φ φ₂ : ℂ → ℂ} (hφ : Injective φ)
    (hφ₂ : Injective φ₂) : Injective (punctured S φ φ₂) := fun u u' e => by
  have h1 := Option.map_injective hφ (S.injective e)
  have h2 : Injective infChart := fun w w' ew => by
    rcases eq_or_ne w 0 with rfl | hw <;> rcases eq_or_ne w' 0 with rfl | hw'
    · rfl
    · simp [infChart_zero, infChart_of_ne_zero hw'] at ew
    · simp [infChart_zero, infChart_of_ne_zero hw] at ew
    · simpa [infChart_of_ne_zero hw, infChart_of_ne_zero hw'] using ew
  exact hφ₂ (h2 h1)

/-- Linearising changes of coordinates for germs `ψ i`: after the first the germs are the
translations by `i`, after the second, in the inverted coordinate, those by `1 / i`, `i ≠ 0`. -/
theorem exists_linearisingChanges {n : ℕ} {ψ : Fin (n + 1) → ℂ → ℂ}
    (hψ : ∀ i, ∀ᶠ v in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (ψ i) v)
    (hdet : ∀ i, 0 < jacobian (ψ i) 0) (hinj : Injective fun i => ψ i 0) :
    ∃ (φ φ₂ : ℂ → ℂ) (C : Set ℂ),
      ContDiff ℝ ∞ φ ∧ (∀ v, Injective (fderiv ℝ φ v)) ∧ Bijective φ ∧ IsOpenMap φ ∧
      IsCompact C ∧ (∀ x ∉ C, φ x = x) ∧
      ContDiff ℝ ∞ φ₂ ∧ (∀ v, Injective (fderiv ℝ φ₂ v)) ∧ Injective φ₂ ∧
      (∀ u : ℂ, 2 ≤ ‖u‖ → φ₂ u = u) ∧
      (∀ i : Fin (n + 1), ∀ᶠ v in 𝓝 (0 : ℂ), φ (((i : ℕ) : ℂ) + v) = ψ i v) ∧
      ∀ j : Fin n, ∀ᶠ v in 𝓝 (0 : ℂ), ((j.succ : ℕ) : ℂ) + v ≠ 0 ∧
        φ₂ (((j.succ : ℕ) : ℂ)⁻¹ + v) = (((j.succ : ℕ) : ℂ) + v)⁻¹ := by
  set A : Fin (n + 1) → ℂ := fun i => ((i : ℕ) : ℂ)
  have hAi : Injective A := Nat.cast_injective.comp Fin.val_injective
  obtain ⟨R₁, hR₁, hR₁e⟩ := FloerAnalysis.MOV.exists_supportedFamily_translationGerms
    isOpen_univ isPreconnected_univ hψ hdet hinj hAi (fun _ => mem_univ _) fun _ => mem_univ _
  obtain ⟨R₁', hR₁', hinv₁⟩ := hR₁.exists_inverse
  have hA1 : ∀ j : Fin n, 1 ≤ ‖A j.succ‖ := fun j => by
    simp only [A, Complex.norm_natCast, Fin.val_succ]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hA0 : ∀ j : Fin n, A j.succ ≠ 0 := fun j => norm_pos_iff.1 (one_pos.trans_le (hA1 j))
  have hne : ∀ j : Fin n, ∀ᶠ v in 𝓝 (0 : ℂ), A j.succ + v ≠ 0 := fun j =>
    (continuous_const.add continuous_id).continuousAt.eventually_ne
      (show A j.succ + 0 ≠ 0 by rw [add_zero]; exact hA0 j)
  have hc1 : ∀ j : Fin n, ‖(A j.succ)⁻¹‖ ≤ 1 := fun j => by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hA1 j)
  have hci : Injective fun j : Fin n => (A j.succ)⁻¹ := fun i j e =>
    Fin.succ_injective _ (hAi (inv_injective e))
  obtain ⟨R₂, hR₂, hR₂e⟩ := FloerAnalysis.MOV.exists_supportedFamily_translationGerms
    (ψ := fun (j : Fin n) v => (A j.succ + v)⁻¹) (O := ball (0 : ℂ) 2) isOpen_ball
    (convex_ball 0 2).isPreconnected
    (fun j => (hne j).mono fun v hv => (contDiffAt_const.add contDiffAt_id).inv hv)
    (fun j => jacobian_inv_pos (((hasDerivAt_id (0 : ℂ)).const_add (A j.succ)).inv
      (show A j.succ + 0 ≠ 0 by rw [add_zero]; exact hA0 j))
      (by rw [neg_div, neg_ne_zero, one_div, id_eq, add_zero]
          exact inv_ne_zero (pow_ne_zero 2 (hA0 j))))
    (fun i j e => hci (by simpa only [add_zero] using e)) hci
    (fun j => mem_ball_zero_iff.2 (by simpa only [add_zero] using (hc1 j).trans_lt one_lt_two))
    fun j => mem_ball_zero_iff.2 ((hc1 j).trans_lt one_lt_two)
  obtain ⟨R₂', hR₂', hinv₂⟩ := hR₂.exists_inverse
  obtain ⟨-, -, -, C, hC, -, hid⟩ := id hR₁'
  have hdinj : ∀ {O : Set ℂ} {Θ : ℝ → ℂ → ℂ}, Manifold.IsSupportedFamily O Θ → ∀ v,
      Injective (fderiv ℝ (Θ 1) v) := fun h v =>
    ((fderiv ℝ _ v).toContinuousLinearEquivOfDetNeZero (h.det_fderiv_pos 1 v).ne').injective
  refine ⟨R₁' 1, R₂' 1, C, hR₁'.contDiff 1, hdinj hR₁', hR₁'.bijective 1, fun U hU => ?_, hC,
    hid 1, hR₂'.contDiff 1, hdinj hR₂', (hR₂'.bijective 1).1,
    fun u hu => hR₂'.eq_of_notMem 1 fun h => (mem_ball_zero_iff.1 h).not_ge hu,
    fun i => ?_, fun j => ?_⟩
  · have e : R₁' 1 '' U = R₁ 1 ⁻¹' U :=
      congrFun (image_eq_preimage_of_inverse (fun x => (hinv₁ 1 x).2) fun x => (hinv₁ 1 x).1) U
    rw [e]
    exact hU.preimage (hR₁.contDiff 1).continuous
  · filter_upwards [hR₁e i] with v hv
    rw [← hv]
    exact (hinv₁ 1 _).1
  · filter_upwards [hne j, hR₂e j] with v hv0 hv
    refine ⟨hv0, ?_⟩
    rw [← hv]
    exact (hinv₂ 1 _).1

omit [IsManifold (𝓡∂ 4) ∞ W] in
include G in
/-- A point of a sphere outside an open set which holds the points on a cocore is not near the
cocore. -/
theorem exists_cocore_gap (S : InteriorSphere W) {a₀ : ℂ} (ha : ‖a₀‖ < 1) {N : Set (OnePoint ℂ)}
    (hN : IsOpen N) (honly : ∀ x b, ‖b‖ ≤ 1 → G.handle (a₀, b) = S.toFun x → x ∈ N) :
    ∃ η > 0, ∀ x a b, ‖a - a₀‖ < η → ‖b‖ ≤ 1 → S.toFun x = G.handle (a, b) → x ∈ N := by
  have := G.t2Space
  set Kc : Set W := (G.handle '' closedBox) ∩ S.toFun '' Nᶜ
  have hKc : IsCompact Kc :=
    (((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).image_of_continuousOn
      G.continuousOn_handle).inter (hN.isClosed_compl.isCompact.image S.continuous)
  have hpos : ∀ x ∈ Kc, 0 < ‖(handleInv G x).1 - a₀‖ := fun x hx => by
    obtain ⟨⟨q, ⟨h1, h2⟩, rfl⟩, y, hy, ey⟩ := hx
    rw [handleInv_handle G (mem_closedBall_zero_iff.1 h1) (mem_closedBall_zero_iff.1 h2),
      norm_pos_iff, sub_ne_zero]
    rintro rfl
    exact hy (honly y q.2 (mem_closedBall_zero_iff.1 h2) ey.symm)
  obtain ⟨η, hη, hηle⟩ : ∃ η > 0, ∀ x ∈ Kc, η ≤ ‖(handleInv G x).1 - a₀‖ := by
    rcases Kc.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => absurd hx (by simp [h])⟩
    · obtain ⟨x, hx, hmin⟩ := hKc.exists_isMinOn h
        (((continuous_fst.comp_continuousOn (continuousOn_handleInv G)).mono
          inter_subset_left).sub continuousOn_const).norm
      exact ⟨_, hpos x hx, fun y hy => hmin hy⟩
  refine ⟨min η (1 - ‖a₀‖), lt_min hη (sub_pos.2 ha), fun x a b ha' hb' e => ?_⟩
  have ha1 : ‖a‖ ≤ 1 := by
    have := norm_sub_norm_le a a₀
    linarith [ha'.trans_le (min_le_right _ _)]
  by_contra hn
  have h := hηle _ ⟨⟨(a, b), ⟨mem_closedBall_zero_iff.2 ha1, mem_closedBall_zero_iff.2 hb'⟩,
    e.symm⟩, x, hn, rfl⟩
  rw [e, handleInv_handle G ha1 hb'] at h
  exact (ha'.trans_le (min_le_left _ _)).not_ge h

/-- A local inverse of a map of Jacobian determinant of the given sign, read in the signed
coordinate, keeps the orientation. -/
theorem jacobian_signed_pos {ι : Type*} [DecidableEq ι] (R : Finset ι) (i : ι) {l : ℂ → ℂ}
    {a₀ : ℂ} (hl : DifferentiableAt ℝ l a₀) {j : ℝ} (hj : jacobian l a₀ * j = 1)
    (hs : 0 < j ↔ i ∈ R) : 0 < jacobian (fun v => l (a₀ + signedCoord R i v)) 0 := by
  have hd : HasFDerivAt (fun v => l (a₀ + signedCoord R i v))
      ((fderiv ℝ l a₀).comp (signedCoord R i : ℂ →L[ℝ] ℂ)) 0 := by
    refine HasFDerivAt.comp (g := l) (0 : ℂ) ?_ ((signedCoord R i).hasFDerivAt.const_add a₀)
    rw [map_zero, add_zero]
    exact hl.hasFDerivAt
  rw [jacobian, hd.fderiv]
  show 0 < LinearMap.det ((fderiv ℝ l a₀ : ℂ →ₗ[ℝ] ℂ) ∘ₗ
    ((signedCoord R i : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))
  rw [LinearMap.det_comp]
  change jacobian l a₀ * j = 1 at hj
  by_cases hi : i ∈ R
  · have e : ((signedCoord R i : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = LinearMap.id := by
      simp [signedCoord, hi]
    rw [e, LinearMap.det_id, mul_one]
    exact pos_of_mul_pos_left (hj ▸ one_pos) (hs.2 hi).le
  · have e : ((signedCoord R i : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
      simp only [signedCoord, if_neg hi]
      rfl
    rw [e, Complex.det_conjLIE]
    show 0 < jacobian l a₀ * -1
    have hn : j ≤ 0 := not_lt.1 fun h => hi (hs.1 h)
    nlinarith

include G in
/-- **The adapted parametrisation.** -/
theorem exists_cocoreCoordinates (S : InteriorSphere W) {a₀ : ℂ} (ha : ‖a₀‖ < 1) {r : ℕ}
    {z : Fin (2 * r + 1) → ℂ} (hz : Injective z) {R : Finset (Fin (2 * r + 1))} (h0 : 0 ∉ R)
    (hsign : ∀ l, jacobian (cocoreCoord G S) (z l) ≠ 0 ∧
      (0 < jacobian (cocoreCoord G S) (z l) ↔ l ∈ R))
    (hhit : ∀ l, ∃ b, ‖b‖ < 1 ∧ G.handle (a₀, b) = S.toFun (z l))
    (honly : ∀ x b, ‖b‖ ≤ 1 → G.handle (a₀, b) = S.toFun x →
      ∃ l, x = (z l : OnePoint ℂ)) :
    ∃ (γ : ℂ → W) (c : Fin (2 * r) → ℂ) (h : Fin (2 * r + 1) → ℂ → ℂ) (ρ : ℝ),
      0 < ρ ∧ ρ ≤ 1 / 2 ∧ Injective c ∧ (∀ j, ‖c j‖ ≤ 1) ∧
      (∀ u, GoodAt γ u) ∧ Injective γ ∧ range γ ⊆ range S.toFun ∧
      (Injective fun l => h l a₀) ∧ (∀ l, ∀ᶠ a in 𝓝 a₀, ContDiffAt ℝ ∞ (h l) a) ∧
      (∀ l (v : ℂ), ‖v‖ < ρ → ‖a₀ + v‖ < 1 ∧ ‖h l (a₀ + v)‖ < 1) ∧
      (∀ j v, ‖v‖ < ρ → γ (c j + v) = G.handle
        (a₀ + signedCoord R j.succ v, h j.succ (a₀ + signedCoord R j.succ v))) ∧
      (∀ u : ℂ, 1 / ρ < ‖u‖ → γ u = G.handle (a₀ + conj u⁻¹, h 0 (a₀ + conj u⁻¹))) ∧
      ∃ η₀ > 0, ∀ u a b, ‖a - a₀‖ < η₀ → ‖b‖ ≤ 1 → γ u = G.handle (a, b) →
        (∃ j, ‖u - c j‖ < ρ) ∨ 1 / ρ < ‖u‖ := by
  choose l h hlz hev hb hjac using fun i => exists_localSheet G S (hhit i) ha (hsign i).1
  have hhinj : Injective fun i => h i a₀ := fun i j e => by
    obtain ⟨b, hb1, e1⟩ := hhit i
    obtain ⟨b', hb1', e1'⟩ := hhit j
    have e' : h i a₀ = h j a₀ := e
    rw [hb i b hb1.le e1, hb j b' hb1'.le e1'] at e'
    subst e'
    exact hz (OnePoint.coe_injective (S.injective (e1.symm.trans e1')))
  set σ : Fin (2 * r + 1) → ℂ ≃L[ℝ] ℂ := signedCoord R with hσ
  have hc : ∀ i, Tendsto (fun v => a₀ + σ i v) (𝓝 0) (𝓝 a₀) := fun i =>
    (continuous_const.add (σ i).continuous).tendsto' 0 a₀ (by simp)
  obtain ⟨φ, φ₂, C, hφ, hφd, hφb, hφo, hC, hCid, hφ₂, hφ₂d, hφ₂i, hφ₂f, hφe, hφ₂e⟩ :=
    exists_linearisingChanges (n := 2 * r) (ψ := fun i v => l i (a₀ + σ i v))
      (fun i => ((hc i).eventually (hev i)).mono fun v hv =>
        hv.1.comp v (contDiffAt_const.add (σ i).contDiff.contDiffAt))
      (fun i => jacobian_signed_pos R i ((hev i).self_of_nhds.1.differentiableAt (by simp))
        (hjac i) (hsign i).2)
      (fun i j e => hz (by simpa [hlz] using e))
  -- the radius
  have hall : ∀ i, ∀ᶠ v in 𝓝 (0 : ℂ), ‖a₀ + v‖ < 1 ∧ ‖h i (a₀ + v)‖ < 1 ∧
      φ (((i : ℕ) : ℂ) + v) = l i (a₀ + σ i v) ∧
      G.handle (a₀ + σ i v, h i (a₀ + σ i v)) = S.toFun (l i (a₀ + σ i v)) := fun i => by
    have ht : Tendsto (fun v => a₀ + v) (𝓝 0) (𝓝 a₀) :=
      (continuous_const.add continuous_id).tendsto' 0 a₀ (add_zero a₀)
    exact (ht.norm.eventually (gt_mem_nhds ha)).and (((ht.eventually (hev i)).mono fun v hv =>
      hv.2.2.1).and ((hφe i).and (((hc i).eventually (hev i)).mono fun v hv => hv.2.2.2)))
  obtain ⟨ρ₀, hρ₀, hρe⟩ :=
    Metric.eventually_nhds_iff.1 ((eventually_all.2 hall).and (eventually_all.2 hφ₂e))
  set ρ := min ρ₀ (1 / 2)
  have hρ : 0 < ρ := lt_min hρ₀ one_half_pos
  have hρv : ∀ {v : ℂ}, ‖v‖ < ρ → _ := fun {v} hv =>
    hρe (y := v) (by simpa using hv.trans_le (min_le_left _ _))
  have hlarge : ∀ {u : ℂ}, 1 / ρ < ‖u‖ → φ₂ u = u ∧ u ≠ 0 ∧ ‖u⁻¹‖ < ρ := fun {u} hu => by
    have h2 : 2 ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith [min_le_right ρ₀ (1 / 2 : ℝ)]
    refine ⟨hφ₂f u (by linarith), norm_pos_iff.1 (by linarith), ?_⟩
    rw [norm_inv, inv_lt_comm₀ (by linarith) hρ, inv_eq_one_div]
    exact hu
  set c : Fin (2 * r) → ℂ := fun j => (((j.succ : ℕ) : ℂ))⁻¹
  refine ⟨punctured S φ φ₂, c, h, ρ, hρ, min_le_right _ _, fun i j e => ?_, fun j => ?_,
    goodAt_punctured S hφ hφd hC hCid hφ₂ hφ₂d, injective_punctured S hφb.1 hφ₂i,
    fun _ ⟨u, e⟩ => e ▸ mem_range_self _, hhinj, fun i => (hev i).mono fun a ha => ha.2.1,
    fun i v hv => ⟨((hρv hv).1 i).1, ((hρv hv).1 i).2.1⟩, fun j v hv => ?_, fun u hu => ?_, ?_⟩
  · exact Fin.succ_injective _ (Fin.val_injective (Nat.cast_injective (R := ℂ) (inv_injective e)))
  · simp only [c, norm_inv, Complex.norm_natCast, Fin.val_succ]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
  · obtain ⟨h1, h2⟩ := (hρv hv).2 j
    obtain ⟨-, -, h3, h4⟩ := (hρv hv).1 j.succ
    rw [punctured_of_ne_zero S φ (by rw [h2]; exact inv_ne_zero h1), h2, inv_inv, h3, ← h4]
  · obtain ⟨h1, h2, h3⟩ := hlarge hu
    obtain ⟨-, -, h4, h5⟩ := (hρv h3).1 0
    rw [show ((((0 : Fin (2 * r + 1)) : ℕ) : ℂ)) + u⁻¹ = u⁻¹ by simp] at h4
    rw [punctured_of_ne_zero S φ (by rw [h1]; exact h2), h1, h4, ← h5,
      show σ 0 u⁻¹ = conj u⁻¹ by simp [hσ, signedCoord, h0]]
  -- other points stay away from the cocore
  obtain ⟨η, hη, hgap⟩ := exists_cocore_gap G S ha
    (N := ⋃ i : Fin (2 * r + 1), ((↑) : ℂ → OnePoint ℂ) '' (φ '' ball ((i : ℕ) : ℂ) ρ))
    (isOpen_iUnion fun i => OnePoint.isOpenEmbedding_coe.isOpenMap _ (hφo _ isOpen_ball))
    fun x b hb' e => by
      obtain ⟨i, rfl⟩ := honly x b hb' e
      refine mem_iUnion.2 ⟨i, z i, ⟨_, mem_ball_self hρ, ?_⟩, rfl⟩
      have h := (hφe i).self_of_nhds
      rwa [add_zero, map_zero, add_zero, hlz] at h
  refine ⟨η, hη, fun u a b ha' hb' e => ?_⟩
  by_contra hcon
  rw [not_or, not_exists, not_lt] at hcon
  obtain ⟨i, y, ⟨p, hp, rfl⟩, hy⟩ := mem_iUnion.1 (hgap _ a b ha' hb' e)
  have hu0 : φ₂ u ≠ 0 := fun h => by simp [h, infChart_zero, OnePoint.map_infty] at hy
  rw [infChart_of_ne_zero hu0, OnePoint.map_some, OnePoint.coe_eq_coe] at hy
  have hp' : (φ₂ u)⁻¹ = p := hφb.1 hy.symm
  obtain ⟨v, hv, rfl⟩ : ∃ v, ‖v‖ < ρ ∧ p = ((i : ℕ) : ℂ) + v := ⟨p - ((i : ℕ) : ℂ), by
    simpa [dist_eq_norm] using hp, by abel⟩
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [show ((((0 : Fin (2 * r + 1)) : ℕ) : ℂ)) + v = v by simp] at hp'
    have hu : φ₂ u = v⁻¹ := by rw [← hp', inv_inv]
    have hv0 : v ≠ 0 := fun h => hu0 (by rw [hu, h, inv_zero])
    have hbig : 1 / ρ < ‖v⁻¹‖ := by
      rw [norm_inv, one_div]
      exact inv_strictAnti₀ (norm_pos_iff.2 hv0) hv
    have huv : u = v⁻¹ := hφ₂i (hu.trans (hlarge hbig).1.symm)
    rw [huv] at hcon
    exact hbig.not_ge hcon.2
  · obtain ⟨-, h2⟩ := (hρv hv).2 j
    have huv : u = c j + v := hφ₂i (by rw [h2, ← hp', inv_inv])
    exact hcon.1 j (by rw [huv, add_sub_cancel_left]; exact hv)

end Kirby.ExoticTrace

end
