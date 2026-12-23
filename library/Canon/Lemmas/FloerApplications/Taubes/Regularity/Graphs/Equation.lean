/-
The equation for the maps near a holomorphic curve as graphs over it.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.Boxes
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.FrameBounds
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.PlanePair

/-!
# The equation of a graph over a holomorphic curve

A map near a holomorphic curve is a graph over it: each of its points is a point of the curve, moved
along a small multiple of a transverse section.  In small coordinates near each point the equation
for these points and multiples has exactly one small solution, with uniform bounds.

## Main definitions

* `FarFloer.Taubes.HasGraphBounds`: the uniform bounds of the curve and the section.
* `FarFloer.Taubes.IsGraphEquation`: the data of the equation.
* `FarFloer.Taubes.IsSmallRadius K ρ R`: the size of the coordinates.

## Main results

* `FarFloer.Taubes.HasGraphBounds.le_norm_difference`: solutions are stable, so there is only one.
* `FarFloer.Taubes.HasGraphBounds.exists_solution`: solutions exist.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

/-- Functions of two maps to vector spaces. -/
theorem hasMFDerivAt_comp_prodMk {D U V W : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : D → U} {m : D → V} {G : U × V → W} {y : D}
    {f' : ℂ →L[ℝ] U} {m' : ℂ →L[ℝ] V} {G' : U × V →L[ℝ] W} (hG : HasFDerivAt G G' (f y, m y))
    (hf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, U) f y f') (hm : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) m y m') :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, W) (fun y => G (f y, m y)) y (G'.comp (f'.prod m')) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, U × V) (fun y => (f y, m y)) y (f'.prod m') :=
    ⟨hf.1.prodMk hm.1, hf.2.prodMk hm.2⟩
  exact hG.hasMFDerivAt.comp y h1

variable {N : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : M → EuclideanSpace ℝ (Fin N)} {E : TangentBundle (𝓡 3) M → M}
  {G : (ℝ × EuclideanSpace ℝ (Fin N)) × ℝ × EuclideanSpace ℝ (Fin N) →
    ℝ × EuclideanSpace ℝ (Fin N)}
  {P : M → ℝ × EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N)} {K ρ : ℝ}

section Addition

variable (hG : IsLineAddition ι E G P K ρ)
include hG

omit [IsManifold (𝓡 3) ∞ M] in
theorem IsLineAddition.mono {K' : ℝ} (hK : K ≤ K') : IsLineAddition ι E G P K' ρ where
  pos := hG.pos
  one_le := hG.one_le.trans hK
  apply_eq := hG.apply_eq
  contDiffAt := hG.contDiffAt
  norm_fderiv_sub_le s x _ hm q := (hG.norm_fderiv_sub_le s x hm q).trans (by gcongr)
  norm_le x := (hG.norm_le x).trans hK
  apply_vector := hG.apply_vector
  exists_eq := hG.exists_eq
  eq_of_apply_eq_zero := hG.eq_of_apply_eq_zero

theorem IsLineAddition.apply_zero (hE : IsLocalAddition E) (s : ℝ) (x : M) :
    G ((s, ι x), 0) = (s, ι x) := by
  have h := hG.apply_eq s x 0
  rw [map_zero] at h
  rw [h]
  exact Prod.ext (add_zero s) (congrArg ι (hE.apply_zero x))

/-- Local additions are nearly linear in the vector. -/
theorem IsLineAddition.norm_sub_sub_le (hE : IsLocalAddition E) (s : ℝ) (x : M)
    {m : ℝ × EuclideanSpace ℝ (Fin N)} (hm : ‖m‖ < ρ) :
    ‖G ((s, ι x), m) - (s, ι x) - P x m‖ ≤ K * ‖m‖ * ‖m‖ := by
  have hK := zero_le_one.trans hG.one_le
  have h1 (m' : ℝ × EuclideanSpace ℝ (Fin N)) (hm' : m' ∈ closedBall 0 ‖m‖) :
      HasFDerivWithinAt (fun m => G ((s, ι x), m) - P x m)
        ((fderiv ℝ G ((s, ι x), m')).comp (.inr ℝ _ _) - P x) (closedBall 0 ‖m‖) m' := by
    have h2 := (mem_closedBall_zero_iff.1 hm').trans_lt hm
    exact ((((hG.contDiffAt s x h2).differentiableAt (by simp)).hasFDerivAt.comp m'
      (hasFDerivAt_prodMk_right _ _)).sub (P x).hasFDerivAt).hasFDerivWithinAt
  have h2 := (convex_closedBall (0 : ℝ × EuclideanSpace ℝ (Fin N))
    ‖m‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := K * ‖m‖) h1 (fun m' hm' => ?_)
    (mem_closedBall_self (norm_nonneg m)) (mem_closedBall_zero_iff.2 le_rfl)
  · rw [hG.apply_zero hE, map_zero, sub_zero, sub_zero] at h2
    rwa [sub_right_comm]
  · have h3 := mem_closedBall_zero_iff.1 hm'
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
    have h4 := hG.norm_fderiv_sub_le s x (h3.trans_lt hm) (0, q)
    rw [zero_add] at h4
    refine h4.trans ?_
    rw [show ‖((0, q) : (ℝ × EuclideanSpace ℝ (Fin N)) × ℝ × EuclideanSpace ℝ (Fin N))‖ = ‖q‖ by
      simp [Prod.norm_mk]]
    gcongr

/-- The curve moved by a small vector differs little from the curve. -/
theorem IsLineAddition.isTameAt (hE : IsLocalAddition E)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) {v : Parametrisation M}
    {m : v.Domain → ℝ × EuclideanSpace ℝ (Fin N)} {s : ℝ} {y : v.Domain}
    (hv : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map y) (hm : IsTameAt ι v m s y)
    (hs : s < ρ) (hs1 : s ≤ 1) :
    IsTameAt ι v (fun y => G (ambientCurve ι v y, m y) - ambientCurve ι v y) (2 * K * s) y := by
  have hK := zero_le_one.trans hG.one_le
  have hs0 := (norm_nonneg _).trans hm.norm_le
  have hmρ := hm.norm_le.trans_lt hs
  have hf := hasMFDerivAt_ambientCurve hι hv
  obtain ⟨m', hm', hm1⟩ := hm.exists_hasMFDerivAt hf
  have h1 := (hasMFDerivAt_comp_prodMk ((hG.contDiffAt (v.map y).1 (v.map y).2
    hmρ).differentiableAt (by simp)).hasFDerivAt hf hm').sub hf
  refine .of_hasMFDerivAt hf h1 ?_ fun a => ?_
  · have h2 := hG.norm_sub_sub_le hE (v.map y).1 (v.map y).2 hmρ
    have h3 := ContinuousLinearMap.le_of_opNorm_le _ (hG.norm_le (v.map y).2) (m y)
    have h4 : K * ‖m y‖ * ‖m y‖ ≤ K * s * 1 := by
      gcongr
      exacts [hm.norm_le, hm.norm_le.trans hs1]
    have h5 : K * ‖m y‖ ≤ K * s := by gcongr; exact hm.norm_le
    have h6 := norm_add_le (G (ambientCurve ι v y, m y) - ambientCurve ι v y -
      P (v.map y).2 (m y)) (P (v.map y).2 (m y))
    rw [sub_add_cancel] at h6
    refine h6.trans ?_
    change ‖G (((v.map y).1, ι (v.map y).2), m y) - ((v.map y).1, ι (v.map y).2) -
      P (v.map y).2 (m y)‖ + _ ≤ _
    linarith
  · set w := ambientVector ι (v.map y).2 (curveDeriv v y a)
    have h2 : ‖fderiv ℝ G (((v.map y).1, ι (v.map y).2), m y) (w, m' a) - w -
        P (v.map y).2 (m' a)‖ ≤ K * ‖m y‖ * ‖(w, m' a)‖ := by
      have h := hG.norm_fderiv_sub_le (v.map y).1 (v.map y).2 hmρ (w, m' a)
      rwa [map_add, hG.apply_vector, ← sub_sub] at h
    have h3 := ContinuousLinearMap.le_of_opNorm_le _ (hG.norm_le (v.map y).2) (m' a)
    have h4 : ‖m' a‖ ≤ s * ‖w‖ := hm1 a
    have h5 : ‖(w, m' a)‖ ≤ ‖w‖ := max_le le_rfl (h4.trans (mul_le_of_le_one_left
      (norm_nonneg _) hs1))
    have h6 : K * ‖m y‖ * ‖(w, m' a)‖ ≤ K * s * ‖w‖ := by
      gcongr
      exact hm.norm_le
    have h7 : K * ‖m' a‖ ≤ K * (s * ‖w‖) := by gcongr
    have h8 := norm_add_le (fderiv ℝ G (((v.map y).1, ι (v.map y).2), m y) (w, m' a) - w -
      P (v.map y).2 (m' a)) (P (v.map y).2 (m' a))
    rw [sub_add_cancel] at h8
    refine h8.trans ?_
    change _ ≤ 2 * K * s * ‖w‖
    linarith

end Addition

variable {n : ℕ} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Parametrisation M}
  {e : v.Domain → ℝ × Space} {j : v.Domain → EuclideanSpace ℝ (Fin n)} {Z : Finset v.Domain}
  {B : Set v.Domain} {δ t c : ℝ} {D m : v.Domain → ℝ × EuclideanSpace ℝ (Fin N)}
  {U : v.Domain → ℂ}

variable (ι α J v e E j Z B G P) in
/-- There are small coordinates near all points at which the curve is immersed, and the section `e`
is transverse to the curve, with the uniform bounds `K`. -/
structure HasGraphBounds (K ρ δ : ℝ) : Prop where
  isLineAddition : IsLineAddition ι E G P K ρ
  coe_eq : (Z : Set v.Domain) = (immersedPart v)ᶜ
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior
  contMDiffOn_frame (u : ℂ) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞
    (fun z => ambientFrame ι α J v e z u) v.interior
  isOpen : IsOpen v.interior
  nonneg : 0 ≤ δ
  hasBox (z : v.Domain) : z ∈ immersedPart v → HasBox ι v j Z B K δ z
  isTameAt (z : v.Domain) : z ∈ v.interior → ∀ u : ℂ,
    IsTameAt ι v (fun z => ambientFrame ι α J v e z u) (K * ‖u‖) z
  le_norm (z : v.Domain) : z ∈ immersedPart v → ∀ a u,
    ‖ambientVector ι (v.map z).2 (curveDeriv v z a)‖ + ‖u‖ ≤
      K * ‖ambientVector ι (v.map z).2 (curveDeriv v z a) + ambientFrame ι α J v e z u‖

variable (ι α J v e G) in
/-- The curve `v` is changed by the small map `D` and translated by `c`, and it is moved along the
small section `m`.  At the critical points the changed curve is the moved one, for the multiples `U`
of the section `e`. -/
structure IsGraphEquation (δ t c : ℝ) (D m : v.Domain → ℝ × EuclideanSpace ℝ (Fin N))
    (U : v.Domain → ℂ) : Prop where
  abs_le : |c| ≤ t
  contMDiffOn_left : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞ D v.interior
  contMDiffOn_right : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞ m v.interior
  isTameAt_left (z : v.Domain) : z ∈ v.interior → IsTameAt ι v D (t * heightWeight v δ z) z
  isTameAt_right (z : v.Domain) : z ∈ v.interior → IsTameAt ι v m (t * heightWeight v δ z) z
  exists_eq_left (z : v.Domain) : ∃ q : ℝ × M, ambientCurve ι v z + D z + (c, 0) = (q.1, ι q.2)
  exists_eq_right (z : v.Domain) : ∃ w, m z = ambientVector ι (v.map z).2 w
  norm_le (x : v.Domain) : x ∈ v.interior \ immersedPart v → ‖U x‖ ≤ t
  apply_eq (x : v.Domain) : x ∈ v.interior \ immersedPart v →
    ambientCurve ι v x + D x + (c, 0) =
      G (ambientCurve ι v x, ambientFrame ι α J v e x (U x) + m x)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem heightWeight_le_one (hδ : 0 ≤ δ) (z : v.Domain) : heightWeight v δ z ≤ 1 :=
  Real.exp_le_one_iff.2 (by linarith [mul_nonneg hδ (abs_nonneg (v.map z).1)])

section Motion

variable (h : HasGraphBounds ι E G P α J v e j Z B K ρ δ)
  (hq : IsGraphEquation ι G α J v e δ t c D m U) {z : v.Domain} (hz : z ∈ v.interior)
include h hq hz

/-- The motions are small. -/
theorem HasGraphBounds.norm_motion_le (u : ℂ) :
    ‖ambientFrame ι α J v e z u + m z‖ ≤ K * ‖u‖ + t * heightWeight v δ z :=
  (norm_add_le _ _).trans (add_le_add (h.isTameAt z hz u).norm_le (hq.isTameAt_right z hz).norm_le)

/-- The derivative of the moved point. -/
theorem HasGraphBounds.norm_fderiv_motion_sub_le {u : ℂ} (hu : K * ‖u‖ + t < ρ) :
    DifferentiableAt ℝ
      (fun u => G (ambientCurve ι v z, ambientFrame ι α J v e z u + m z)) u ∧
      ‖fderiv ℝ (fun u => G (ambientCurve ι v z, ambientFrame ι α J v e z u + m z)) u -
        ambientFrame ι α J v e z‖ ≤ K ^ 2 * (K * ‖u‖ + t) := by
  have hG := h.isLineAddition
  have hK := zero_le_one.trans hG.one_le
  have ht := (abs_nonneg c).trans hq.abs_le
  have h1 : ‖ambientFrame ι α J v e z u + m z‖ ≤ K * ‖u‖ + t :=
    (h.norm_motion_le hq hz u).trans (add_le_add_right (mul_le_of_le_one_right ht
      (heightWeight_le_one h.nonneg z)) _)
  have h2 := h1.trans_lt hu
  have h3 : HasFDerivAt (fun u => G (ambientCurve ι v z, ambientFrame ι α J v e z u + m z))
      ((fderiv ℝ G (((v.map z).1, ι (v.map z).2), ambientFrame ι α J v e z u + m z)).comp
        ((ContinuousLinearMap.inr ℝ _ _).comp (ambientFrame ι α J v e z))) u :=
    ((hG.contDiffAt _ _ h2).differentiableAt (by simp)).hasFDerivAt.comp u
      ((hasFDerivAt_prodMk_right _ _).comp u ((ambientFrame ι α J v e z).hasFDerivAt.add_const _))
  refine ⟨h3.differentiableAt, ?_⟩
  rw [h3.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  have h4 := hG.norm_fderiv_sub_le (v.map z).1 (v.map z).2 h2 (0, ambientFrame ι α J v e z a)
  have h5 : P (v.map z).2 (ambientFrame ι α J v e z a) = ambientFrame ι α J v e z a :=
    hG.apply_vector _ _
  rw [zero_add, h5] at h4
  refine h4.trans ?_
  have h6 := (h.isTameAt z hz a).norm_le
  have h7 : ‖((0, ambientFrame ι α J v e z a) : (ℝ × EuclideanSpace ℝ (Fin N)) × ℝ ×
      EuclideanSpace ℝ (Fin N))‖ ≤ K * ‖a‖ := by simpa [Prod.norm_mk] using h6
  calc _ ≤ K * (K * ‖u‖ + t) * (K * ‖a‖) := by gcongr
    _ = _ := by ring

omit hz in
/-- Solutions in the tangent space at a point nearby are solutions. -/
theorem HasGraphBounds.eq_of_apply_eq_zero_of_lt (x : M) {y y' : v.Domain} {u : ℂ}
    (h1 : ‖(ambientCurve ι v y' + D y' + (c, 0)).2 - ι x‖ < ρ)
    (h2 : ‖(G (ambientCurve ι v y, ambientFrame ι α J v e y u + m y)).2 - ι x‖ < ρ)
    (h0 : P x (ambientCurve ι v y' + D y' + (c, 0) -
      G (ambientCurve ι v y, ambientFrame ι α J v e y u + m y)) = 0) :
    ambientCurve ι v y' + D y' + (c, 0) =
      G (ambientCurve ι v y, ambientFrame ι α J v e y u + m y) := by
  have hG := h.isLineAddition
  obtain ⟨q, hq1⟩ := hq.exists_eq_left y'
  obtain ⟨q', hq2⟩ : ∃ q' : ℝ × M,
      G (ambientCurve ι v y, ambientFrame ι α J v e y u + m y) = (q'.1, ι q'.2) := by
    obtain ⟨w, hw⟩ := hq.exists_eq_right y
    have h1 := hG.apply_eq (v.map y).1 (v.map y).2 (complexLine α J (v.map y).2 (e y) u + w)
    rw [map_add, ← hw] at h1
    exact ⟨(_, _), h1⟩
  rw [hq1] at h1
  rw [hq2] at h2
  rw [hq1, hq2] at h0 ⊢
  rw [hG.eq_of_apply_eq_zero _ h1 h2 h0]

end Motion

section Point

variable (h : HasGraphBounds ι E G P α J v e j Z B K ρ δ)
  (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) {z : v.Domain}
  (hz : z ∈ immersedPart v) {b : ℂ → v.Domain} {l : ℝ} (hb : IsSurfaceBox j Z K z b)
  (hl : IsCurveBox ι v K l b)
include h hι hb

/-- The derivative of the curve in a coordinate. -/
theorem HasGraphBounds.hasFDerivAt {ξ : ℂ} (hξ : ‖ξ‖ < 1) : ∃ L : ℂ →L[ℝ] ℂ,
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b ξ L ∧ b ξ ∈ immersedPart v ∧
    HasFDerivAt (fun ξ => ambientCurve ι v (b ξ))
      ((ambientVector ι (v.map (b ξ)).2).comp ((curveDeriv v (b ξ)).comp L)) ξ := by
  have h1 := hb.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hξ))
  have h2 : b ξ ∈ immersedPart v := by
    have h3 := hb.mapsTo (mem_ball_zero_iff.2 hξ)
    rwa [h.coe_eq, compl_compl] at h3
  refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b ξ, (h1.mdifferentiableAt (by simp)).hasMFDerivAt, h2, ?_⟩
  have h3 := (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds h2.1)).mdifferentiableAt (by simp)
  exact ((hasMFDerivAt_ambientCurve hι h3).comp ξ
    (h1.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt

/-- Tame maps in a coordinate. -/
theorem HasGraphBounds.exists_hasFDerivAt {ξ : ℂ} (hξ : ‖ξ‖ < 1) {s : ℝ}
    (hD : IsTameAt ι v D s (b ξ)) : ∃ D' : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N),
      HasFDerivAt (fun ξ => D (b ξ)) D' ξ ∧
        ∀ a, ‖D' a‖ ≤ s * ‖fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) ξ a‖ := by
  obtain ⟨L, hL, hbξ, h1⟩ := h.hasFDerivAt hι hb hξ
  obtain ⟨D', h2, h3⟩ := hD.exists_hasMFDerivAt (hasMFDerivAt_ambientCurve hι
    ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hbξ.1)).mdifferentiableAt (by simp)))
  exact ⟨D'.comp L, (h2.comp ξ hL).hasFDerivAt, fun a => h1.fderiv ▸ h3 (L a)⟩

include hl

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  h hι hb in
theorem IsCurveBox.norm_fderiv_apply_le {ξ : ℂ} (hξ : ‖ξ‖ < 1) (a : ℂ) :
    ‖fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) ξ a‖ ≤ 2 * K * l * ‖a‖ := by
  have h1 := hl.norm_fderiv_sub_le hξ (ξ' := 0) (by simp)
  have h2 := (norm_nonneg _).trans hl.norm_fderiv_le
  rw [sub_zero] at h1
  have h3 := norm_add_le (fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) ξ -
    fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0) (fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0)
  rw [sub_add_cancel] at h3
  refine ContinuousLinearMap.le_of_opNorm_le _ (h3.trans ?_) a
  linarith [h1.trans (mul_le_of_le_one_right h2 hξ.le), hl.norm_fderiv_le]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  h hι hb in
theorem IsCurveBox.norm_sub_le (hK : 0 ≤ K) {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    ‖ambientCurve ι v (b ξ) - ambientCurve ι v (b 0)‖ ≤ 2 * K * ‖ξ‖ := by
  have h1 := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun ξ => ambientCurve ι v (b ξ)) (C := 2 * K) (fun ξ hξ =>
      hl.differentiableAt (mem_ball_zero_iff.1 hξ)) (fun ξ hξ =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a =>
          (hl.norm_fderiv_apply_le (mem_ball_zero_iff.1 hξ) a).trans (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (by positivity) hl.le_one) (norm_nonneg a)))
    (mem_ball_self one_pos) (mem_ball_zero_iff.2 hξ)
  rwa [sub_zero] at h1

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  h hι hb in
/-- The weights are comparable in a box. -/
theorem IsCurveBox.heightWeight_le (hK : 0 ≤ K) (hδ : 0 ≤ δ) {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    heightWeight v δ (b ξ) ≤ Real.exp (2 * K * δ) * heightWeight v δ (b 0) := by
  have h2 : |(v.map (b ξ)).1 - (v.map (b 0)).1| ≤ 2 * K :=
    (norm_fst_le (ambientCurve ι v (b ξ) - ambientCurve ι v (b 0))).trans
      ((hl.norm_sub_le hK hξ).trans (mul_le_of_le_one_right (by positivity) hξ.le))
  rw [heightWeight, heightWeight, ← Real.exp_add, Real.exp_le_exp]
  have h3 := mul_le_mul_of_nonneg_left ((abs_sub_abs_le_abs_sub (v.map (b 0)).1
    (v.map (b ξ)).1).trans ((abs_sub_comm _ _).trans_le h2)) hδ
  linarith

/-- The derivative of the changed curve. -/
theorem HasGraphBounds.norm_fderiv_sub_le (hq : IsGraphEquation ι G α J v e δ t c D m U) {ξ : ℂ}
    (hξ : ‖ξ‖ < 1) :
    DifferentiableAt ℝ (fun ξ => ambientCurve ι v (b ξ) + D (b ξ) + (c, 0)) ξ ∧
      ‖fderiv ℝ (fun ξ => ambientCurve ι v (b ξ) + D (b ξ) + (c, 0)) ξ -
        fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0‖ ≤ (K * ‖ξ‖ + 2 * K * t) * l := by
  obtain ⟨-, -, h0, -⟩ := h.hasFDerivAt hι hb hξ
  obtain ⟨D', h1, h2⟩ := h.exists_hasFDerivAt hι hb hξ (hq.isTameAt_left _ h0.1)
  have h3 : HasFDerivAt (fun ξ => ambientCurve ι v (b ξ) + D (b ξ) + (c, 0))
      (fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) ξ + D') ξ :=
    ((hl.differentiableAt hξ).hasFDerivAt.add h1).add_const (c, 0)
  refine ⟨h3.differentiableAt, ?_⟩
  have ht := (abs_nonneg c).trans hq.abs_le
  have hK := zero_le_one.trans h.isLineAddition.one_le
  have hW := heightWeight_le_one h.nonneg (b ξ)
  have h4 : ‖D'‖ ≤ t * (2 * K * l) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := hl.pos; positivity) fun a => ?_
    refine (h2 a).trans ?_
    rw [mul_assoc t (2 * K * l)]
    exact mul_le_mul (mul_le_of_le_one_right ht hW) (hl.norm_fderiv_apply_le hξ a)
      (norm_nonneg _) ht
  have h5 := hl.norm_fderiv_sub_le hξ (ξ' := 0) (by simp)
  rw [sub_zero] at h5
  rw [h3.fderiv, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  linarith

include hz
/-- The curve and the section are transverse. -/
theorem HasGraphBounds.isPlanePair :
    IsPlanePair (fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0) (ambientFrame ι α J v e z)
      (P (v.map z).2) l (K ^ 2) := by
  have hG := h.isLineAddition
  have hK := hG.one_le
  obtain ⟨L, -, -, h1⟩ := h.hasFDerivAt hι hb (ξ := 0) (by simp)
  rw [hb.apply_zero] at h1
  have hA (a : ℂ) : fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0 a =
      ambientVector ι (v.map z).2 (curveDeriv v z (L a)) := by
    rw [h1.fderiv]
    rfl
  have h2 (a u : ℂ) : l * ‖a‖ + ‖u‖ ≤ K ^ 2 * ‖fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0 a +
      ambientFrame ι α J v e z u‖ := by
    have h3 := h.le_norm z hz (L a) u
    rw [← hA] at h3
    have h4 := hl.le_norm_fderiv a
    have h5 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hK)
    have h6 := mul_le_mul_of_nonneg_right hK (norm_nonneg u)
    linarith
  refine ⟨hl.pos, h2, fun a => ?_, fun u => hG.apply_vector _ _, fun q => ?_,
    (hG.norm_le _).trans (le_self_pow₀ hK two_ne_zero)⟩
  · rw [hA, hG.apply_vector]
  · obtain ⟨w, hw⟩ := hG.exists_eq (v.map z).2 q
    let Φ : ℂ × ℂ →ₗ[ℝ] ℝ × Space :=
      ((curveDeriv v z).comp L).toLinearMap.coprod (complexLine α J (v.map z).2 (e z)).toLinearMap
    have hΦ (a u : ℂ) : ambientVector ι (v.map z).2 (Φ (a, u)) =
        fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0 a + ambientFrame ι α J v e z u := by
      rw [hA]
      exact map_add _ _ _
    have h3 : Function.Injective Φ := by
      refine (injective_iff_map_eq_zero Φ).2 fun x hx => ?_
      have h4 := h2 x.1 x.2
      rw [← hΦ, Prod.mk.eta, hx, map_zero, norm_zero, mul_zero] at h4
      have h5 := mul_nonneg hl.pos.le (norm_nonneg x.1)
      have h6 := norm_nonneg x.2
      have h7 : ‖x.1‖ = 0 := by nlinarith [hl.pos, norm_nonneg x.1]
      exact Prod.ext (norm_eq_zero.1 h7) (norm_eq_zero.1 (by linarith))
    have h4 : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (ℝ × Space) := by
      simp [Module.finrank_prod, Complex.finrank_real_complex]
    obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h4).1 h3 w
    exact ⟨x.1, x.2, by rw [hw, ← hx, ← hΦ]⟩

end Point

/-- **Approximate solutions** of the equation, in small coordinates. -/
theorem HasGraphBounds.exists_near_solution (h : HasGraphBounds ι E G P α J v e j Z B K ρ δ)
    (hE : IsLocalAddition E) (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
    (hq : IsGraphEquation ι G α J v e δ t c D m U) {z : v.Domain} (hz : z ∈ immersedPart v)
    (ht : 2 * K * t < 1) (ht' : 2 * K * t < ρ) {C : ℝ}
    (hC : 5 * K ^ 4 + K * (3 * K + Real.exp (2 * K * δ)) ≤ C) :
    ∃ (b : ℂ → v.Domain) (l : ℝ), IsSurfaceBox j Z K z b ∧ IsCurveBox ι v K l b ∧
      (z ∈ B → 1 ≤ K * l) ∧ ∃ ξ u : ℂ, ‖ξ‖ ≤ K * t ∧ ‖u‖ ≤ K * (t * heightWeight v δ z) ∧
        ‖ambientCurve ι v (b ξ) + D (b ξ) + (c, 0) -
          G (ambientCurve ι v z, ambientFrame ι α J v e z u + m z)‖ ≤
            C * (t * heightWeight v δ z) * l ∧
        ‖fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) ξ -
          fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0‖ ≤ K ^ 2 * (t * heightWeight v δ z) * l := by
  have hG := h.isLineAddition
  have hK1 := hG.one_le
  have hK := zero_le_one.trans hK1
  have ht0 := (abs_nonneg c).trans hq.abs_le
  have hW0 (y : v.Domain) : 0 < heightWeight v δ y := Real.exp_pos _
  have hW1 (y : v.Domain) := heightWeight_le_one h.nonneg y
  obtain ⟨b, l, hb, hl, h1⟩ := h.hasBox z hz
  have hl0 := hl.pos
  refine ⟨b, l, hb, hl, fun hzB => h1.elim And.left fun h1 => absurd hzB h1.1, ?_⟩
  obtain ⟨h1, h2⟩ | ⟨-, x, hx, h1, h2⟩ := h1
  · -- translates of the curve
    have hct : K * |c| ≤ K * t := mul_le_mul_of_nonneg_left hq.abs_le hK
    obtain ⟨ξ, h3, h4, h5⟩ := h2 c (by linarith)
    have hξ : ‖ξ‖ < 1 := by linarith
    obtain ⟨-, -, hbξ, -⟩ := h.hasFDerivAt hι hb hξ
    set s := t * heightWeight v δ z
    have hs0 : 0 ≤ s := mul_nonneg ht0 (hW0 z).le
    have hst : s ≤ t := mul_le_of_le_one_right ht0 (hW1 z)
    have h6 : ‖D (b ξ)‖ ≤ Real.exp (2 * K * δ) * s := by
      refine (hq.isTameAt_left _ hbξ.1).norm_le.trans ?_
      have h7 := mul_le_mul_of_nonneg_left (hl.heightWeight_le hK h.nonneg hξ) ht0
      rw [hb.apply_zero] at h7
      linarith
    have h7 : ‖G (ambientCurve ι v z, m z) - ambientCurve ι v z‖ ≤ 2 * K * s :=
      (hG.isTameAt hE hι ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hz.1)).mdifferentiableAt
        (by simp)) (hq.isTameAt_right z hz.1) (by nlinarith) (by nlinarith)).norm_le
    have h8 : K * heightWeight v δ z * |c| ≤ K * s := by
      rw [mul_assoc, mul_comm _ |c|]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq.abs_le (hW0 z).le) hK
    have h9 : K * s ≤ K ^ 2 * s * l := by nlinarith [mul_nonneg hK hs0]
    refine ⟨ξ, 0, h3.trans hct, by rw [norm_zero]; positivity, ?_, h5.trans (h8.trans h9)⟩
    rw [map_zero, zero_add]
    rw [hb.apply_zero] at h4
    have h10 := (norm_sub_le (ambientCurve ι v (b ξ) + (c, 0) - ambientCurve ι v z + D (b ξ))
      (G (ambientCurve ι v z, m z) - ambientCurve ι v z)).trans (add_le_add_left
        (norm_add_le _ _) _)
    rw [show ambientCurve ι v (b ξ) + (c, 0) - ambientCurve ι v z + D (b ξ) -
      (G (ambientCurve ι v z, m z) - ambientCurve ι v z) =
        ambientCurve ι v (b ξ) + D (b ξ) + (c, 0) - G (ambientCurve ι v z, m z) by abel] at h10
    have h11 : (3 * K + Real.exp (2 * K * δ)) * s ≤ C * s * l := by
      have h12 : (3 * K + Real.exp (2 * K * δ)) * s * 1 ≤
          (3 * K + Real.exp (2 * K * δ)) * s * (K * l) := by gcongr
      have h13 : K * (3 * K + Real.exp (2 * K * δ)) * (s * l) ≤ C * (s * l) := by
        gcongr
        exact le_trans (le_add_of_nonneg_left (by positivity)) hC
      linarith
    linarith
  · -- near a critical point
    set s := t * heightWeight v δ z
    have hs0 : 0 ≤ s := mul_nonneg ht0 (hW0 z).le
    have hts : t ≤ K * s := by nlinarith
    have hU := hq.norm_le x hx
    have h3 (y : v.Domain) (hy : y ∈ v.interior) : IsTameAt ι v (fun y =>
        G (ambientCurve ι v y, ambientFrame ι α J v e y (U x) + m y) - ambientCurve ι v y)
        (2 * K * (K * t + t)) y := by
      refine hG.isTameAt hE hι ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hy)).mdifferentiableAt
        (by simp)) (((h.isTameAt y hy (U x)).add (hq.isTameAt_right y hy)).mono ?_)
          (by nlinarith) (by nlinarith)
      exact add_le_add (mul_le_mul_of_nonneg_left hU hK) (mul_le_of_le_one_right ht0 (hW1 y))
    have h4 : IsRelativelySmall ι v (t + 2 * K * (K * t + t)) (D - fun y =>
        G (ambientCurve ι v y, ambientFrame ι α J v e y (U x) + m y) - ambientCurve ι v y) := by
      intro y hy
      have h5 := ((hq.isTameAt_left y hy).mono (mul_le_of_le_one_right ht0 (hW1 y))).sub (h3 y hy)
      exact ⟨h5.mdifferentiableAt, h5.norm_mfderiv_le⟩
    have h5 := h2 _ _ (by positivity) h4
    have h6 : (D - fun y => G (ambientCurve ι v y, ambientFrame ι α J v e y (U x) + m y) -
        ambientCurve ι v y) x = -(c, 0) := by
      rw [Pi.sub_apply, ← hq.apply_eq x hx]
      abel
    refine ⟨0, U x, by rw [norm_zero]; positivity, hU.trans hts, ?_, ?_⟩
    · rw [h6, sub_neg_eq_add, Pi.sub_apply] at h5
      rw [hb.apply_zero, show ambientCurve ι v z + D z + (c, 0) -
        G (ambientCurve ι v z, ambientFrame ι α J v e z (U x) + m z) = D z -
          (G (ambientCurve ι v z, ambientFrame ι α J v e z (U x) + m z) - ambientCurve ι v z) +
            (c, 0) by abel]
      refine h5.trans (mul_le_mul_of_nonneg_right ?_ hl0.le)
      have h7 : 5 * K ^ 4 * s ≤ C * s := by
        gcongr
        exact le_trans (le_add_of_nonneg_right (by positivity)) hC
      have h8 : K ≤ K ^ 3 := le_self_pow₀ hK1 (by norm_num)
      have h9 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK1 (by norm_num)
      calc _ = (K + 2 * K ^ 3 + 2 * K ^ 2) * t := by ring
        _ ≤ 5 * K ^ 3 * t := by gcongr; linarith
        _ ≤ 5 * K ^ 3 * (K * s) := by gcongr
        _ = 5 * K ^ 4 * s := by ring
        _ ≤ _ := h7
    · rw [sub_self, norm_zero]
      positivity

/-- The radius `R` is small compared with the bounds `K` and `ρ`. -/
structure IsSmallRadius (K ρ R : ℝ) : Prop where
  pos : 0 < R
  le_one : 12 * K ^ 7 * R ≤ 1
  lt : 4 * K ^ 2 * R < ρ

section Solutions

variable {R : ℝ} (hR : IsSmallRadius K ρ R) (h : HasGraphBounds ι E G P α J v e j Z B K ρ δ)
  (hE : IsLocalAddition E) (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
  (hq : IsGraphEquation ι G α J v e δ t c D m U) (ht : t ≤ R) {z : v.Domain}
  (hz : z ∈ immersedPart v) {b : ℂ → v.Domain} {l : ℝ} (hb : IsSurfaceBox j Z K z b)
  (hl : IsCurveBox ι v K l b)
include hR h hq ht

omit hq ht in
theorem HasGraphBounds.radius_lt_one : R < 1 := by
  have hK := h.isLineAddition.one_le
  have h1 : 1 ≤ K ^ 7 := one_le_pow₀ hK
  nlinarith [hR.le_one, hR.pos]

include hz in
theorem HasGraphBounds.norm_fderiv_motion_sub_le' {u : ℂ} (hu : u ∈ ball (0 : ℂ) R) :
    DifferentiableAt ℝ
      (fun u => G (ambientCurve ι v z, ambientFrame ι α J v e z u + m z)) u ∧
      ‖fderiv ℝ (fun u => G (ambientCurve ι v z, ambientFrame ι α J v e z u + m z)) u -
        ambientFrame ι α J v e z‖ ≤ 3 * K ^ 3 * R := by
  have hK := h.isLineAddition.one_le
  have hu' := (mem_ball_zero_iff.1 hu).le
  have h1 : K * ‖u‖ ≤ K * R := by gcongr
  have h2 : K ≤ K ^ 2 := le_self_pow₀ hK two_ne_zero
  have h3 := h.norm_fderiv_motion_sub_le hq hz.1 (u := u) (by nlinarith [hR.lt, hR.pos])
  refine ⟨h3.1, h3.2.trans ?_⟩
  have h4 : K ^ 2 * (K * ‖u‖ + t) ≤ K ^ 2 * (K * R + K * R) := by
    gcongr
    exact ht.trans (le_mul_of_one_le_left hR.pos.le hK)
  have h5 := hR.pos
  have h6 : 0 ≤ K ^ 3 * R := by positivity
  linarith

include hι hb hl in
theorem HasGraphBounds.norm_fderiv_sub_le' {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) R) :
    DifferentiableAt ℝ (fun ξ => ambientCurve ι v (b ξ) + D (b ξ) + (c, 0)) ξ ∧
      ‖fderiv ℝ (fun ξ => ambientCurve ι v (b ξ) + D (b ξ) + (c, 0)) ξ -
        fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0‖ ≤ 3 * K ^ 3 * R * l := by
  have hK := h.isLineAddition.one_le
  have hξ' := mem_ball_zero_iff.1 hξ
  have h3 := h.norm_fderiv_sub_le hι hb hl hq (hξ'.trans (h.radius_lt_one hR))
  refine ⟨h3.1, h3.2.trans (mul_le_mul_of_nonneg_right ?_ hl.pos.le)⟩
  have h4 : K * ‖ξ‖ + 2 * K * t ≤ K * R + 2 * K * R := by gcongr
  have h5 : K * R ≤ K ^ 3 * R := mul_le_mul_of_nonneg_right (le_self_pow₀ hK three_ne_zero)
    hR.pos.le
  linarith

include hE hι hz in
theorem HasGraphBounds.norm_motion_sub_le {u : ℂ} (hu : u ∈ ball (0 : ℂ) R) :
    ‖G (ambientCurve ι v z, ambientFrame ι α J v e z u + m z) - ambientCurve ι v z‖ ≤
      4 * K ^ 2 * R := by
  have hG := h.isLineAddition
  have hK := hG.one_le
  have ht0 := (abs_nonneg c).trans hq.abs_le
  have h1 : K * ‖u‖ + t * heightWeight v δ z ≤ 2 * K * R := by
    have h2 : K * ‖u‖ ≤ K * R := by gcongr; exact (mem_ball_zero_iff.1 hu).le
    have h3 := mul_le_of_le_one_right ht0 (heightWeight_le_one h.nonneg z)
    linarith [le_mul_of_one_le_left hR.pos.le hK]
  have h2 : 2 * K * R ≤ 1 := by
    have h3 : K * R ≤ K ^ 7 * R := mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by norm_num))
      hR.pos.le
    have h4 : 0 ≤ K ^ 7 * R := mul_nonneg (by positivity) hR.pos.le
    linarith [hR.le_one]
  have h3 : 2 * K * R ≤ 4 * K ^ 2 * R := by
    have h4 := mul_le_mul_of_nonneg_right (le_self_pow₀ hK two_ne_zero) hR.pos.le
    have h5 : 0 ≤ K ^ 2 * R := mul_nonneg (by positivity) hR.pos.le
    linarith
  refine ((hG.isTameAt hE hι ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds
    hz.1)).mdifferentiableAt (by simp)) ((h.isTameAt z hz.1 u).add (hq.isTameAt_right z hz.1))
      ((h1.trans h3).trans_lt hR.lt) (h1.trans h2)).norm_le).trans ?_
  calc 2 * K * (K * ‖u‖ + t * heightWeight v δ z) ≤ 2 * K * (2 * K * R) := by gcongr
    _ = _ := by ring

include hE hι hz hb hl

/-- Solutions in the tangent space are solutions. -/
theorem HasGraphBounds.eq_of_apply_eq_zero {ξ u : ℂ} (hξ : ξ ∈ ball (0 : ℂ) R)
    (hu : u ∈ ball (0 : ℂ) R) (h0 : P (v.map z).2 (ambientCurve ι v (b ξ) + D (b ξ) + (c, 0) -
      G (ambientCurve ι v z, ambientFrame ι α J v e z u + m z)) = 0) :
    ambientCurve ι v (b ξ) + D (b ξ) + (c, 0) =
      G (ambientCurve ι v z, ambientFrame ι α J v e z u + m z) := by
  have hK := h.isLineAddition.one_le
  have ht0 := (abs_nonneg c).trans hq.abs_le
  have h2 := h.norm_motion_sub_le hR hE hι hq ht hz hu
  have hξ1 := (mem_ball_zero_iff.1 hξ).trans (h.radius_lt_one hR)
  obtain ⟨-, -, hbξ, -⟩ := h.hasFDerivAt hι hb hξ1
  have h3 : ‖ambientCurve ι v (b ξ) - ambientCurve ι v z + D (b ξ)‖ ≤ 4 * K ^ 2 * R := by
    have h4 := hl.norm_sub_le (zero_le_one.trans hK) hξ1
    have h5 := (hq.isTameAt_left _ hbξ.1).norm_le.trans (mul_le_of_le_one_right ht0
      (heightWeight_le_one h.nonneg _))
    have h6 : K * ‖ξ‖ ≤ K * R := by gcongr; exact (mem_ball_zero_iff.1 hξ).le
    have h7 := mul_le_mul_of_nonneg_right (le_self_pow₀ hK two_ne_zero) hR.pos.le
    have h8 := le_mul_of_one_le_left hR.pos.le hK
    rw [hb.apply_zero] at h4
    refine (norm_add_le _ _).trans ?_
    linarith [mul_nonneg (zero_le_one.trans hK) hR.pos.le]
  refine h.eq_of_apply_eq_zero_of_lt hq (v.map z).2 (lt_of_le_of_lt ?_ hR.lt)
    (((norm_snd_le _).trans h2).trans_lt hR.lt) h0
  refine le_trans (le_of_eq ?_) ((norm_snd_le _).trans h3)
  simp only [Prod.snd_add, Prod.snd_sub, ambientCurve]
  congr 1
  abel

omit hE in
/-- **Solutions are stable.** -/
theorem HasGraphBounds.le_norm_difference {ξ ξ' u u' : ℂ} (hξ : ξ ∈ ball (0 : ℂ) R)
    (hξ' : ξ' ∈ ball (0 : ℂ) R) (hu : u ∈ ball (0 : ℂ) R) (hu' : u' ∈ ball (0 : ℂ) R) :
    l * ‖ξ - ξ'‖ + ‖u - u'‖ ≤ 2 * K ^ 2 * ‖ambientCurve ι v (b ξ) + D (b ξ) + (c, 0) -
      G (ambientCurve ι v z, ambientFrame ι α J v e z u + m z) -
        (ambientCurve ι v (b ξ') + D (b ξ') + (c, 0) -
          G (ambientCurve ι v z, ambientFrame ι α J v e z u' + m z))‖ := by
  have hK := h.isLineAddition.one_le
  refine (h.isPlanePair hι hz hb hl).le_norm_difference
    (fun ξ hξ => h.norm_fderiv_sub_le' hR hι hq ht hb hl hξ)
    (fun u hu => h.norm_fderiv_motion_sub_le' hR hq ht hz hu) ?_ hξ hξ' hu hu'
  have h1 : K ^ 5 * R ≤ K ^ 7 * R :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) hR.pos.le
  have h2 := hR.le_one
  have h3 : 0 ≤ K ^ 7 * R := mul_nonneg (by positivity) hR.pos.le
  linarith

end Solutions

/-- **Solutions exist**, with bounds. -/
theorem HasGraphBounds.exists_solution {R C : ℝ} (hR : IsSmallRadius K ρ R)
    (h : HasGraphBounds ι E G P α J v e j Z B K ρ δ)
    (hE : IsLocalAddition E) (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
    (hC : 5 * K ^ 4 + K * (3 * K + Real.exp (2 * K * δ)) ≤ C) (ht : 8 * K ^ 6 * C * t < R)
    (hq : IsGraphEquation ι G α J v e δ t c D m U) {z : v.Domain} (hz : z ∈ immersedPart v) :
    ∃ (b : ℂ → v.Domain) (l : ℝ), IsSurfaceBox j Z K z b ∧ IsCurveBox ι v K l b ∧
      (z ∈ B → 1 ≤ K * l) ∧ ∃ ξ u : ℂ, K ^ 2 * ‖ξ‖ < R ∧ ‖u‖ < R ∧
        ambientCurve ι v (b ξ) + D (b ξ) + (c, 0) =
          G (ambientCurve ι v z, ambientFrame ι α J v e z u + m z) ∧
        ‖u‖ ≤ 3 * K ^ 5 * C * (t * heightWeight v δ z) ∧
        ‖fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) ξ -
          fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0‖ ≤
            3 * K ^ 5 * C * (t * heightWeight v δ z) * l := by
  have hG := h.isLineAddition
  have hK1 := hG.one_le
  have hK := zero_le_one.trans hK1
  have hR0 := hR.pos
  have hR1 := h.radius_lt_one hR
  have ht0 := (abs_nonneg c).trans hq.abs_le
  have hW1 := heightWeight_le_one h.nonneg z
  have hW0 : 0 < heightWeight v δ z := Real.exp_pos _
  -- the number `t` is small
  have hKC : K ≤ C := by
    have h1 : K ≤ K ^ 4 := le_self_pow₀ hK1 (by norm_num)
    have h2 : 0 ≤ K * (3 * K + Real.exp (2 * K * δ)) := by positivity
    have h3 : 0 ≤ K ^ 4 := by positivity
    linarith
  have hC0 := hK.trans hKC
  have hC1 := hK1.trans hKC
  have h1 : K * t ≤ K ^ 6 * C * t := by
    refine mul_le_mul_of_nonneg_right (hKC.trans (le_mul_of_one_le_left hC0 (one_le_pow₀ hK1))) ht0
  have h2 : R ≤ 4 * K ^ 2 * R := by
    have h3 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
    nlinarith
  have h0 : 0 ≤ K * t := mul_nonneg hK ht0
  have htR : t ≤ R := by linarith [le_mul_of_one_le_left ht0 hK1]
  obtain ⟨b, l, hb, hl, hB, ξ₀, u₀, h3, h4, h5, h6⟩ := h.exists_near_solution hE hι hq hz
    (by linarith) (by linarith [hR.lt]) hC
  set s := t * heightWeight v δ z
  have hs0 : 0 ≤ s := mul_nonneg ht0 hW0.le
  have hst : s ≤ t := mul_le_of_le_one_right ht0 hW1
  have hl0 := hl.pos
  have hCs : 0 ≤ C * s := mul_nonneg hC0 hs0
  have hCs1 : K ^ 4 * (C * s) ≤ K ^ 6 * C * t := by
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_right₀ hK1 (by norm_num)) (mul_le_mul_of_nonneg_left hst hC0) hCs
      (by positivity)
  obtain ⟨ξ, hξ, u, hu, h7, h8, h9⟩ := (h.isPlanePair hι hz hb hl).exists_solution
    (fun ξ hξ => h.norm_fderiv_sub_le' hR hι hq htR hb hl hξ)
    (fun u hu => h.norm_fderiv_motion_sub_le' hR hq htR hz hu) hl.le_one
    (by linarith [hR.le_one]) (ξ₀ := ξ₀) (u₀ := u₀) (by linarith)
    (by linarith [mul_le_mul_of_nonneg_left hst hK]) (by
      calc 8 * (K ^ 2) ^ 2 * _ ≤ 8 * (K ^ 2) ^ 2 * (C * s * l) := by gcongr
        _ = 8 * (K ^ 4 * (C * s)) * l := by ring
        _ ≤ 8 * (K ^ 6 * C * t) * l := by gcongr
        _ < R * l := by gcongr; linarith
        _ = l * R := mul_comm _ _)
  have h10 : ‖ξ - ξ₀‖ ≤ 2 * K ^ 4 * (C * s) := by
    refine le_of_mul_le_mul_left (h8.trans ?_) hl0
    calc 2 * (K ^ 2) ^ 2 * _ ≤ 2 * (K ^ 2) ^ 2 * (C * s * l) := by gcongr
      _ = _ := by ring
  have h11 : ‖u - u₀‖ ≤ 2 * K ^ 4 * (C * s) := by
    refine h9.trans ?_
    calc 2 * (K ^ 2) ^ 2 * _ ≤ 2 * (K ^ 2) ^ 2 * (C * s * l) := by gcongr
      _ = 2 * K ^ 4 * (C * s) * l := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hl.le_one
  have h12 : K ^ 4 * (C * s) ≤ K ^ 5 * (C * s) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 (by norm_num)) hCs
  refine ⟨b, l, hb, hl, hB, ξ, u, ?_, mem_ball_zero_iff.1 hu,
    h.eq_of_apply_eq_zero hR hE hι hq htR hz hb hl hξ hu h7, ?_, ?_⟩
  · have h13 := norm_add_le (ξ - ξ₀) ξ₀
    rw [sub_add_cancel] at h13
    have h14 : 2 * K ^ 4 * (C * s) ≤ 2 * K ^ 4 * (C * t) := by gcongr
    have h15 : K ^ 2 * (K * t) ≤ K ^ 6 * C * t := by
      calc K ^ 2 * (K * t) = K ^ 3 * 1 * t := by ring
        _ ≤ K ^ 6 * C * t := by gcongr; norm_num
    calc K ^ 2 * ‖ξ‖ ≤ K ^ 2 * (2 * K ^ 4 * (C * t) + K * t) := by gcongr; linarith
      _ = 2 * (K ^ 6 * C * t) + K ^ 2 * (K * t) := by ring
      _ < R := by linarith
  · have h13 := norm_add_le (u - u₀) u₀
    rw [sub_add_cancel] at h13
    have h14 : K * s ≤ K ^ 5 * (C * s) := by
      calc K * s = K ^ 1 * (1 * s) := by ring
        _ ≤ K ^ 5 * (C * s) := by gcongr; norm_num
    linarith
  · have h13 := hl.norm_fderiv_sub_le ((mem_ball_zero_iff.1 hξ).trans hR1) (ξ' := ξ₀) (by linarith)
    have h14 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) ξ)
      (fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) ξ₀) (fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0)
    refine h14.trans ((add_le_add h13 h6).trans ?_)
    calc K * l * ‖ξ - ξ₀‖ + K ^ 2 * s * l ≤ K * l * (2 * K ^ 4 * (C * s)) + K ^ 5 * C * s * l := by
          gcongr
          calc K ^ 2 = K ^ 2 * 1 := (mul_one _).symm
            _ ≤ K ^ 5 * C := by gcongr; norm_num
      _ = 3 * K ^ 5 * C * s * l := by ring

end FarFloer.Taubes
