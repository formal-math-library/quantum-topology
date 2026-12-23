/-
A Jordan curve with one point at infinity is straightened to the real axis.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Topology.HalfPlanes
import Canon.Lemmas.Jordan.ArcChain

/-!
# Jordan curves through infinity

A map which is continuous and injective on a Jordan curve without one point, and tends to infinity
at this point, carries the curve without the point to a closed line, and a homeomorphism of the
plane carries this line to the real axis.

## Main results

* `Jordan.IsJordanCurve.exists_homeomorph_axis`.
-/

open Set Filter Topology Complex

namespace Jordan

/-- A Jordan curve with one point sent to infinity becomes the real axis, and two other points of
the curve become `-1` and `1`. -/
theorem IsJordanCurve.exists_homeomorph_axis {J : Set ℂ} (hJ : IsJordanCurve J) {o p q : ℂ}
    (ho : o ∈ J) {f : ℂ → ℂ} (hf : ContinuousOn f (J \ {o})) (hi : InjOn f (J \ {o}))
    (hlim : Tendsto f (𝓝[J \ {o}] o) (cocompact ℂ)) (hp : p ∈ J \ {o}) (hq : q ∈ J \ {o})
    (hpq : p ≠ q) :
    ∃ G : ℂ ≃ₜ ℂ, G '' (f '' (J \ {o})) = range ((↑) : ℝ → ℂ) ∧ G (f p) = -1 ∧ G (f q) = 1 := by
  obtain ⟨γ, hγ, hγi, rfl⟩ := hJ
  obtain ⟨ζ, rfl⟩ := ho
  let u : ℝ → Circle := fun t =>
    ⟨BorderedFloer.CodeGluing.lineTurn t,
      mem_sphere_zero_iff_norm.2 (BorderedFloer.CodeGluing.lineTurn_spec t).1⟩
  have hu1 : ∀ t, u t ≠ 1 := fun t h =>
    (BorderedFloer.CodeGluing.lineTurn_spec t).2.1 (congrArg Subtype.val h)
  have huc : Continuous u := by
    refine Continuous.subtype_mk ?_ _
    unfold BorderedFloer.CodeGluing.lineTurn
    refine Continuous.div (by fun_prop) (by fun_prop) fun t h => ?_
    simpa using congrArg Complex.im h
  have hmem : ∀ t, γ (u t * ζ) ∈ range γ \ {γ ζ} := fun t =>
    ⟨mem_range_self _, fun h => hu1 t (by simpa using hγi h)⟩
  have hc : Continuous fun t => γ (u t * ζ) := hγ.comp (huc.mul continuous_const)
  have hLc : Continuous fun t => f (γ (u t * ζ)) := hf.comp_continuous hc hmem
  have hLi : Function.Injective fun t => f (γ (u t * ζ)) := by
    intro s t h
    have h1 : u s = u t := mul_right_cancel (hγi (hi (hmem s) (hmem t) h))
    have h2 := congrArg (fun v : Circle => BorderedFloer.CodeGluing.turnLine v) h1
    rwa [show BorderedFloer.CodeGluing.turnLine (u s) = s from
        (BorderedFloer.CodeGluing.lineTurn_spec s).2.2.1,
      show BorderedFloer.CodeGluing.turnLine (u t) = t from
        (BorderedFloer.CodeGluing.lineTurn_spec t).2.2.1] at h2
  have hu : Tendsto u (cocompact ℝ) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => (t : ℂ) - I) (cocompact ℝ) (Bornology.cobounded ℂ) := by
      rw [Metric.cobounded_eq_cocompact]
      exact (Homeomorph.subRight I).isClosedEmbedding.tendsto_cocompact.comp
        isometry_ofReal.isClosedEmbedding.tendsto_cocompact
    refine tendsto_subtype_rng.2 ?_
    have h2 := ((tendsto_inv₀_cobounded.comp h1).const_mul (2 * I)).add_const 1
    rw [mul_zero, zero_add] at h2
    refine h2.congr fun t => ?_
    rw [Function.comp_apply, ← (BorderedFloer.CodeGluing.lineTurn_spec t).2.2.2,
      mul_div_cancel₀ _ (by simp : (2 : ℂ) * I ≠ 0), sub_add_cancel]
  have hL : IsClosedEmbedding fun t => f (γ (u t * ζ)) := by
    refine .of_continuous_injective_isClosedMap hLc hLi (IsProperMap.isClosedMap
      (isProperMap_iff_tendsto_cocompact.2 ⟨hLc, hlim.comp (tendsto_nhdsWithin_iff.2
        ⟨?_, Eventually.of_forall hmem⟩)⟩))
    have := (hγ.tendsto (1 * ζ)).comp (hu.mul_const ζ)
    rwa [one_mul] at this
  obtain ⟨G, hG⟩ := BorderedFloer.CodeGluing.exists_homeomorph_straighten hL
  have him : G '' (f '' (range γ \ {γ ζ})) = range ((↑) : ℝ → ℂ) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨_, ⟨⟨ξ, rfl⟩, hξ⟩, rfl⟩, rfl⟩
      have h1 : ((ξ * ζ⁻¹ : Circle) : ℂ) ≠ 1 := fun h =>
        hξ (congrArg γ (mul_inv_eq_one.1 (Circle.ext h)))
      have h2 : u (BorderedFloer.CodeGluing.turnLine (ξ * ζ⁻¹ : Circle)) * ζ = ξ := by
        rw [← eq_mul_inv_iff_mul_eq]
        exact Circle.ext (BorderedFloer.CodeGluing.lineTurn_turnLine (Circle.norm_coe _) h1)
      exact ⟨_, by rw [← hG, h2]⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, ⟨_, hmem t, rfl⟩, hG t⟩
  obtain ⟨a, ha⟩ := him.le ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  obtain ⟨b, hb⟩ := him.le ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  have hab : b - a ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    exact hpq (hi hp hq (G.injective (by rw [← ha, ← hb, h])))
  have hk : ((2 / (b - a) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (div_ne_zero two_ne_zero hab)
  set K := (Homeomorph.subRight (((a + b) / 2 : ℝ) : ℂ)).trans (Homeomorph.mulRight₀ _ hk)
  have hK : ∀ t : ℝ, K t = ((t - (a + b) / 2) * (2 / (b - a)) : ℝ) := fun t => by
    rw [ofReal_mul, ofReal_sub]
    rfl
  refine ⟨G.trans K, ?_, ?_, ?_⟩
  · rw [show ⇑(G.trans K) = K ∘ G from rfl, image_comp, him, ← range_comp]
    refine subset_antisymm (range_subset_iff.2 fun t => ⟨_, (hK t).symm⟩) ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨t * ((b - a) / 2) + (a + b) / 2, (hK _).trans (congrArg _ ?_)⟩
    field_simp
    ring
  · rw [show (G.trans K) (f p) = K (G (f p)) from rfl, ← ha, hK, ← ofReal_one, ← ofReal_neg]
    congr 1
    field_simp
    ring
  · rw [show (G.trans K) (f q) = K (G (f q)) from rfl, ← hb, hK, ← ofReal_one]
    congr 1
    field_simp
    ring

end Jordan
