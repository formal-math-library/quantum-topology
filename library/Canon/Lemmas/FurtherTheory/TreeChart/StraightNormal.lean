/-
Lasagna diagrams whose framing is constant along the rays of a cone.
-/
import Canon.Lemmas.Lasagna.SupportedIsotopy
import Canon.Lemmas.Lasagna.Twist.Collar
import Canon.Lemmas.Lasagna.Twist.Turn
import Canon.Lemmas.Manifold.ImmersionFactor
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straight framings near the inner boundary

Where the surface of a lasagna diagram is a cone, its tangent planes are constant along the rays.
So its framing may be pulled back along them: near the inner boundary of the cone it becomes the
framing of the boundary, scaled along the rays, and the value of the diagram does not change.

## Main results

* `FurtherTheory.TreeChart.range_mfderiv_eq_of_ray`: the tangent planes along a ray.
* `FurtherTheory.TreeChart.exists_straightNormal`: the diagram with the straight framing.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module Lasagna Filter

noncomputable section

namespace FurtherTheory.TreeChart

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section Ray

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {i : X → E4}

/-- A map that scales the points of an embedded compact surface by a smooth function of the
distance from the origin, and carries the surface into itself, is smooth on the surface. -/
theorem exists_scaling (hi : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ i) (hii : Injective i)
    (hid : ∀ s, Injective (mfderiv (𝓡∂ 2) (𝓡 4) i s)) (h0 : ∀ s, i s ≠ 0) {κ : ℝ → ℝ}
    (hκ : ContDiffOn ℝ ∞ κ (Ioi 0)) (hm : ∀ s, κ ‖i s‖ • i s ∈ range i) :
    ∃ Φ : X → X, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ Φ ∧ ∀ s, i (Φ s) = κ ‖i s‖ • i s := by
  choose Φ hΦ using hm
  refine ⟨Φ, Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hi hii hid (fun s => ?_) hΦ, hΦ⟩
  have h1 : ContDiffAt ℝ ∞ (fun x : E4 => κ ‖x‖) (i s) :=
    (hκ.contDiffAt (Ioi_mem_nhds (norm_pos_iff.2 (h0 s)))).comp (i s) (contDiffAt_norm ℝ (h0 s))
  have h2 : ContDiffAt ℝ ∞ (fun x : E4 => κ ‖x‖ • x) (i s) := h1.smul contDiffAt_id
  exact h2.contMDiffAt.comp s (hi s)

/-- **Tangent planes along a ray.**  If an embedded compact surface is a union of segments
`t • p`, `a ≤ t ≤ b`, inside the ball of radius `b`, then its tangent planes at two points of one
ray inside the ball are equal. -/
theorem range_mfderiv_eq_of_ray (hi : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ i) (hii : Injective i)
    (hid : ∀ s, Injective (mfderiv (𝓡∂ 2) (𝓡 4) i s)) {a b : ℝ} (ha : 0 < a)
    (hray : ∀ s, ‖i s‖ ≤ b → ∀ μ : ℝ, a ≤ μ * ‖i s‖ → μ * ‖i s‖ ≤ b → μ • i s ∈ range i)
    (hnorm : ∀ s, a ≤ ‖i s‖) {s s' : X} {μ : ℝ} (hμ : 1 ≤ μ) (hs : i s = μ • i s')
    (hb : ‖i s‖ < b) :
    range (mfderiv (𝓡∂ 2) (𝓡 4) i s) = range (mfderiv (𝓡∂ 2) (𝓡 4) i s') := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have hr : ‖i s‖ = μ * ‖i s'‖ := by rw [hs, norm_smul, Real.norm_of_nonneg hμ0.le]
  have hr' : ‖i s'‖ < b / μ := by rwa [lt_div_iff₀ hμ0, mul_comm, ← hr]
  -- a factor which is `μ` near `s'` and `1` away from it
  let β : ContDiffBump ‖i s'‖ := ⟨(b / μ - ‖i s'‖) / 2, b / μ - ‖i s'‖,
    half_pos (sub_pos.2 hr'), half_lt_self (sub_pos.2 hr')⟩
  let κ : ℝ → ℝ := fun t => 1 + (μ - 1) * β t
  have hκ : ContDiff ℝ ∞ κ := contDiff_const.add (contDiff_const.mul β.contDiff)
  have hne : ∀ σ, i σ ≠ 0 := fun σ => norm_pos_iff.1 (ha.trans_le (hnorm σ))
  obtain ⟨Φ, hΦ, hiΦ⟩ := exists_scaling hi hii hid hne hκ.contDiffOn fun σ => by
    by_cases h : β ‖i σ‖ = 0
    · exact ⟨σ, by simp [κ, h]⟩
    have ht : ‖i σ‖ ∈ ball ‖i s'‖ (b / μ - ‖i s'‖) := by
      rw [← β.support_eq]
      exact h
    have hlt : ‖i σ‖ < b / μ := by
      rw [Real.ball_eq_Ioo] at ht
      linarith [ht.2]
    have hle : ‖i σ‖ * μ < b := (lt_div_iff₀ hμ0).1 hlt
    have h1 : 1 ≤ κ ‖i σ‖ := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hμ) β.nonneg)
    have h2 : κ ‖i σ‖ ≤ μ := by
      have := mul_le_mul_of_nonneg_left (β.le_one (x := ‖i σ‖)) (sub_nonneg.2 hμ)
      simp only [κ]
      linarith
    refine hray σ (le_of_lt ?_) _ ?_ ?_
    · nlinarith [norm_nonneg (i σ)]
    · nlinarith [hnorm σ, norm_nonneg (i σ)]
    · nlinarith [norm_nonneg (i σ)]
  have hβ : ∀ᶠ t in 𝓝 ‖i s'‖, κ t = μ := by
    filter_upwards [β.eventuallyEq_one] with t ht
    simp [κ, show β t = 1 from ht]
  have hΦs : Φ s' = s := hii (by rw [hiΦ, hβ.self_of_nhds, hs])
  have hev : i ∘ Φ =ᶠ[𝓝 s'] fun σ => μ • i σ := by
    filter_upwards [(hi.continuous.norm.continuousAt (x := s')).eventually hβ] with σ hσ
    rw [comp_apply, hiΦ, hσ]
  subst hΦs
  have hmi : ∀ σ, MDifferentiableAt (𝓡∂ 2) (𝓡 4) i σ := fun σ => hi.mdifferentiableAt (by simp)
  have hmΦ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) Φ s' := hΦ.mdifferentiableAt (by simp)
  have hd : ∀ w : TangentSpace (𝓡∂ 2) s', (mfderiv (𝓡∂ 2) (𝓡 4) i (Φ s')
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ s' w) : E4) = μ • (mfderiv (𝓡∂ 2) (𝓡 4) i s' w : E4) := fun w => by
    have e := mfderiv_comp s' (hmi (Φ s')) hmΦ
    rw [hev.mfderiv_eq, show (fun σ => μ • i σ) = μ • i from rfl, const_smul_mfderiv (hmi s')] at e
    exact (congrArg (fun D => (D w : E4)) e).symm
  have hinj : Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ s') := fun v w h => hid s' <|
    smul_right_injective E4 hμ0.ne' <|
      (hd v).symm.trans ((congrArg (mfderiv (𝓡∂ 2) (𝓡 4) i (Φ s')) h).trans (hd w))
  have hsurj : Surjective (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ s') := (LinearMap.injective_iff_surjective
    (f := (show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) from
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ s').toLinearMap))).1 hinj
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := hsurj v
    exact ⟨μ • w, (map_smul _ μ w).trans (hd w).symm⟩
  · rintro _ ⟨w, rfl⟩
    refine ⟨mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ s' (μ⁻¹ • w), (hd (μ⁻¹ • w)).trans ?_⟩
    rw [map_smul]
    exact smul_inv_smul₀ hμ0.ne' _

end Ray

/-- The step of a straightening: a smooth function which is `t - a` up to the radius `c`, vanishes
from some radius below `b` on, and lies between `0` and `t - a` elsewhere. -/
theorem exists_step {a b c : ℝ} (hcb : c < b) : ∃ (e : ℝ → ℝ) (b' : ℝ), ContDiff ℝ ∞ e ∧
    c < b' ∧ b' < b ∧ (∀ t ≤ c, e t = t - a) ∧ (∀ t, b' ≤ t → e t = 0) ∧
    ∀ t, a ≤ t → 0 ≤ e t ∧ e t ≤ t - a := by
  refine ⟨fun t => (t - a) * (1 - Real.smoothTransition ((t - c) / ((b - c) / 2))),
    c + (b - c) / 2, ?_, by linarith, by linarith, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ⟨?_, ?_⟩⟩
  · exact (contDiff_id.sub contDiff_const).mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  · dsimp only
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)), sub_zero, mul_one]
  · dsimp only
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), sub_self,
      mul_zero]
  · exact mul_nonneg (by linarith) (sub_nonneg.2 (Real.smoothTransition.le_one _))
  · exact mul_le_of_le_one_right (by linarith)
      (sub_le_self _ (Real.smoothTransition.nonneg _))

variable {R : Type} [CommRing R] {N : ℕ}

/-- **Straight framings.**  If inside the radius `b` the surface of a diagram is the cone of
segments `t • p`, `a ≤ t ≤ b`, over a set `M` of the unit sphere, with boundary at the radius `a`,
then the diagram has the value of one with the same surface whose framing is constant along the
segments up to a given radius `c`, up to the scaling. -/
theorem exists_straightNormal (A : Theory.{0} R N) {ι : Type} [Fintype ι] [LinearOrder ι]
    {L : ι → SphereLink} {T : SphereLink} (D : Lasagna.Diagram L T)
    {M : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {a b c : ℝ} (ha : 0 < a) (hac : a < c)
    (hcb : c < b)
    (hcone : D.surface.carrier ∩ closedBall 0 b =
      {x | ∃ p ∈ M, ∃ t ∈ Icc a b, x = t • (p : EuclideanSpace ℝ (Fin 4))})
    (hbd : D.surface.boundary ∩ closedBall 0 b =
      {x | ∃ p ∈ M, x = a • (p : EuclideanSpace ℝ (Fin 4))}) :
    ∃ D' : Lasagna.Diagram L T, D'.ball = D.ball ∧
      D'.surface.carrier = D.surface.carrier ∧ D'.surface.boundary = D.surface.boundary ∧
      D'.surface.frames = D.surface.frames ∧
      (∀ p ∈ M, ∀ v : EuclideanSpace ℝ (Fin 4),
        (⟨a • (p : EuclideanSpace ℝ (Fin 4)), v⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∈ D.surface.normal →
        ∀ t ∈ Icc a c, (⟨t • (p : EuclideanSpace ℝ (Fin 4)), (t / a) • v⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∈ D'.surface.normal) ∧
      ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d v) =
          DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  set S := D.surface with hS
  obtain ⟨n, hnc, hn, -⟩ := S.exists_framingField
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, hii, hid, hν, hνp, hνt, hc, hbX, hf, hnX⟩ :=
    S.exists_parametrization'
  have hνn : ∀ s, fibreVec (ν s) = n (i s) := fun s => by
    have h := mem_range_self (f := ν) s
    rw [← hnX, hn] at h
    obtain ⟨x, -, hx⟩ := h
    have hxs : x = i s := (congrArg Bundle.TotalSpace.proj hx).trans (hνp s)
    rw [← hx, ← hxs]
  have hmem : ∀ s, i s ∈ S.carrier := fun s => hc ▸ mem_range_self s
  obtain ⟨e, b', he, -, hbb, he1, he0, hele⟩ := exists_step (a := a) hcb
  have hsph : ∀ p : sphere (0 : E4) 1, ‖(p : E4)‖ = 1 := fun p => mem_sphere_zero_iff_norm.1 p.2
  -- the surface near the origin is a cone
  have hpt : ∀ x ∈ S.carrier, ‖x‖ ≤ b → ∃ p ∈ M, a ≤ ‖x‖ ∧ x = ‖x‖ • (p : E4) := by
    intro x hx hxb
    obtain ⟨p, hp, t, ht, rfl⟩ := hcone.subset ⟨hx, mem_closedBall_zero_iff.2 hxb⟩
    have ht0 : ‖t • (p : E4)‖ = t := by
      rw [norm_smul, hsph, mul_one, Real.norm_of_nonneg (ha.le.trans ht.1)]
    exact ⟨p, hp, ht0.symm ▸ ht.1, by rw [ht0]⟩
  have hnorm : ∀ x ∈ S.carrier, a ≤ ‖x‖ := fun x hx => by
    by_cases hxb : ‖x‖ ≤ b
    · exact (hpt x hx hxb).choose_spec.2.1
    · exact (hac.trans hcb).le.trans (not_le.1 hxb).le
  have hray : ∀ x ∈ S.carrier, ‖x‖ ≤ b → ∀ μ : ℝ, a ≤ μ * ‖x‖ → μ * ‖x‖ ≤ b →
      μ • x ∈ S.carrier := by
    intro x hx hxb μ h1 h2
    obtain ⟨p, hp, -, hxp⟩ := hpt x hx hxb
    refine (hcone.superset ⟨p, hp, μ * ‖x‖, ⟨h1, h2⟩, ?_⟩).1
    rw [mul_smul, ← hxp]
  -- the pulled back framings
  let κ : ℝ → ℝ → ℝ := fun u t => 1 - u * (e t / t)
  let V : ℝ → E4 → E4 := fun u x => (κ u ‖x‖)⁻¹ • n (κ u ‖x‖ • x)
  have hκ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, a ≤ t → a ≤ κ u t * t ∧ κ u t ≤ 1 ∧ 0 < κ u t := by
    intro u hu t ht
    have ht0 : 0 < t := ha.trans_le ht
    have h1 : κ u t * t = t - u * e t := by
      simp only [κ]
      field_simp
    have h2 := mul_le_mul_of_nonneg_right hu.2 (hele t ht).1
    have h3 : a ≤ κ u t * t := by linarith [(hele t ht).2]
    exact ⟨h3, sub_le_self _ (mul_nonneg hu.1 (div_nonneg (hele t ht).1 ht0.le)),
      (mul_pos_iff_of_pos_right ht0).1 (ha.trans_le h3)⟩
  have hκ1 : ∀ u t, e t = 0 → κ u t = 1 := fun u t h => by simp [κ, h]
  have hκm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.carrier, κ u ‖x‖ • x ∈ S.carrier := by
    intro u hu x hx
    obtain ⟨h1, h2, h3⟩ := hκ u hu _ (hnorm x hx)
    by_cases hxb : ‖x‖ ≤ b
    · exact hray x hx hxb _ h1 ((mul_le_of_le_one_left (norm_nonneg x) h2).trans hxb)
    · rwa [hκ1 u _ (he0 _ (hbb.trans (not_le.1 hxb)).le), one_smul]
  have hVb : ∀ u, ∀ x ∈ S.boundary, V u x = n x := by
    intro u x hx
    have h : e ‖x‖ = 0 := by
      by_cases hxb : ‖x‖ ≤ b
      · obtain ⟨p, -, rfl⟩ := hbd.subset ⟨hx, mem_closedBall_zero_iff.2 hxb⟩
        rw [norm_smul, hsph, mul_one, Real.norm_of_nonneg ha.le, he1 a hac.le, sub_self]
      · exact he0 _ (hbb.trans (not_le.1 hxb)).le
    simp only [V, hκ1 u _ h, inv_one, one_smul]
  have hnt : ∀ s (w : TangentSpace (𝓡∂ 2) s), n (i s) ≠ (mfderiv (𝓡∂ 2) (𝓡 4) i s w : E4) :=
    fun s w h => hνt s w (Bundle.TotalSpace.ext (hνp s) (heq_of_eq ((hνn s).trans h)))
  have hVt : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s (w : TangentSpace (𝓡∂ 2) s),
      V u (i s) ≠ (mfderiv (𝓡∂ 2) (𝓡 4) i s w : E4) := by
    intro u hu s w h
    obtain ⟨h1, h2, h3⟩ := hκ u hu _ (hnorm _ (hmem s))
    have h' : n (κ u ‖i s‖ • i s) =
        (mfderiv (𝓡∂ 2) (𝓡 4) i s (κ u ‖i s‖ • w) : E4) := by
      rw [map_smul]
      exact ((inv_smul_eq_iff₀ h3.ne').1 h)
    by_cases he' : e ‖i s‖ = 0
    · rw [hκ1 u _ he', one_smul, one_smul] at h'
      exact hnt s w h'
    have hsb : ‖i s‖ < b := by
      by_contra hle
      exact he' (he0 _ (hbb.le.trans (not_lt.1 hle)))
    obtain ⟨s', hs'⟩ := hc.subset (hκm u hu _ (hmem s))
    have hr := range_mfderiv_eq_of_ray hi hii hid ha (b := b)
      (fun σ hσ μ h1 h2 => hc.subset (hray _ (hmem σ) hσ μ h1 h2)) (fun σ => hnorm _ (hmem σ))
      (s := s) (s' := s') ((one_le_inv₀ h3).2 h2) (by rw [hs', inv_smul_smul₀ h3.ne']) hsb
    obtain ⟨w', hw'⟩ := hr.subset (mem_range_self (κ u ‖i s‖ • w))
    exact hnt s' w' (by rw [hs', h']; exact hw'.symm)
  have hVc : ContinuousOn (uncurry V) (Icc 0 1 ×ˢ S.carrier) := by
    have hk : ContinuousOn (fun q : ℝ × E4 => κ q.1 ‖q.2‖) (Icc 0 1 ×ˢ S.carrier) :=
      continuousOn_const.sub (continuousOn_fst.mul
        ((he.continuous.comp continuous_snd.norm).continuousOn.div continuous_snd.norm.continuousOn
          fun q hq => (ha.trans_le (hnorm _ hq.2)).ne'))
    exact (hk.inv₀ fun q hq => (hκ _ hq.1 _ (hnorm _ hq.2)).2.2.ne').smul
      (hnc.comp (hk.smul continuousOn_snd) fun q hq => hκm _ hq.1 _ hq.2)
  have hVs : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ fun s => V 1 (i s) := by
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hks : ContDiffOn ℝ ∞ (κ 1) (Ioi 0) := contDiffOn_const.sub (contDiffOn_const.mul
      (he.contDiffOn.div contDiffOn_id fun t ht => (mem_Ioi.1 ht).ne'))
    have hne : ∀ s, i s ≠ 0 := fun s => norm_pos_iff.1 (ha.trans_le (hnorm _ (hmem s)))
    obtain ⟨Φ, hΦ, hiΦ⟩ := exists_scaling hi hii hid hne hks fun s =>
      hc.subset (hκm 1 h1 _ (hmem s))
    have h2 : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ fun s => fibreVec (ν (Φ s)) :=
      ((contMDiff_snd_tangentBundle_modelSpace E4 (𝓡 4)).comp hν).comp hΦ
    have h3 : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ fun s => (κ 1 ‖i s‖)⁻¹ := fun s => by
      have h4 : ContDiffAt ℝ ∞ (fun x : E4 => (κ 1 ‖x‖)⁻¹) (i s) :=
        ((hks.contDiffAt (Ioi_mem_nhds (norm_pos_iff.2 (hne s)))).comp (i s)
          (contDiffAt_norm ℝ (hne s))).inv (hκ 1 h1 _ (hnorm _ (hmem s))).2.2.ne'
      exact h4.contMDiffAt.comp s (hi s)
    refine (h3.smul h2).congr fun s => ?_
    simp only [V, ← hiΦ, ← hνn]
    rfl
  let S' : Surface (𝓡 4) E4 :=
    { carrier := S.carrier
      boundary := S.boundary
      frames := S.frames
      normal := (fun x => (⟨x, V 1 x⟩ : TangentBundle (𝓡 4) E4)) '' S.carrier
      exists_parametrization' := ⟨X, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, oX, i, fun s => ⟨i s, V 1 (i s)⟩, hi, hii, hid,
        fun s => Bundle.contMDiffAt_totalSpace.2 ⟨hi s, (hVs s).congr_of_eventuallyEq
          (Eventually.of_forall fun y => by simp)⟩, fun _ => rfl,
        fun s w h => hVt 1 (right_mem_Icc.2 zero_le_one) s w
          (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2),
        hc, hbX, hf, by rw [hc, ← range_comp]; rfl⟩ }
  have hcr : ∀ {φ : Ball (Manifold.Orientation.euclidean 4)} {K : SphereLink},
      φ.sphereMap '' K.carrier ⊆ S.boundary → S.Crosses φ K → S'.Crosses φ K := by
    intro φ K hsub h
    refine h.congr_normal rfl rfl fun v hv hvr => ?_
    have hvb : v.proj ∈ S.boundary :=
      hsub (h.1 ▸ ⟨S.proj_mem_carrier_of_mem_normal hv, hvr⟩)
    rw [hn] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    exact ⟨x, hx, congrArg (fun w : E4 => (⟨x, w⟩ : TangentBundle (𝓡 4) E4)) (hVb 1 x hvb)⟩
  let D' : Lasagna.Diagram L T :=
    { ball := D.ball
      surface := S'
      disjoint' := D.disjoint'
      inter_image' := D.inter_image'
      crosses' := fun j => hcr (fun x hx => D.boundary_eq' ▸ Or.inr (mem_iUnion.2 ⟨j, hx⟩))
        (D.crosses' j)
      image_subset' := D.image_subset'
      carrier_subset' := D.carrier_subset'
      crosses_standard' := hcr (fun x hx => D.boundary_eq' ▸ Or.inl hx) D.crosses_standard'
      boundary_eq' := D.boundary_eq' }
  have hV0 : ∀ x, V 0 x = n x := fun x => by simp [V, κ]
  refine ⟨D', rfl, rfl, rfl, rfl, fun p hp v hv t ht => ?_, fun d v => ?_⟩
  · have ht0 : 0 < t := ha.trans_le ht.1
    have hv' : v = n (a • (p : E4)) := by
      rw [hn] at hv
      obtain ⟨x, -, hx⟩ := hv
      obtain rfl : x = a • (p : E4) := congrArg Bundle.TotalSpace.proj hx
      exact (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp hx).2).symm
    have htn : ‖t • (p : E4)‖ = t := by
      rw [norm_smul, hsph, mul_one, Real.norm_of_nonneg ht0.le]
    have hk : κ 1 t = a / t := by
      simp only [κ, he1 t ht.2]
      field_simp
      ring
    refine ⟨t • (p : E4), (hcone.superset ⟨p, hp, t, ⟨ht.1, ht.2.trans hcb.le⟩, rfl⟩).1,
      congrArg (fun w : E4 => (⟨t • (p : E4), w⟩ : TangentBundle (𝓡 4) E4)) ?_⟩
    simp only [V, htn, hk, inv_div, smul_smul, div_mul_cancel₀ _ ht0.ne', hv']
  · refine A.evaluate_isotopic' D D' (D.isIsotopicRel_of_fields D' (fun _ _ _ => rfl) rfl rfl V hVc
      ?_ rfl ?_ ?_) d v
    · simp only [hV0]
      exact hn
    · intro u hu q hq h
      rw [← hS, hf] at hq
      obtain ⟨s, β, -, rfl⟩ := hq
      obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 h
      refine hVt u hu s (x • β 0 + y • β 1) (hxy.symm.trans ?_)
      rw [map_add, map_smul, map_smul]
      rfl
    · intro u _ x hx
      rw [hVb u x hx, hV0]

end FurtherTheory.TreeChart

end
