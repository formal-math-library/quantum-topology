/-
The topology of the total space of an orbibundle.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Action
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ProductAtlas

/-!
# The topology of the total space of an orbibundle

The total space of an orbibundle over a Hausdorff space is Hausdorff, the complex numbers act on
it continuously, and it has orbifold charts, with the vectors as the first coordinates.

## Main definitions

* `GromovWitten.OrbibundleChart.total`: a chart of the total space as an orbifold.

## Main results

* `GromovWitten.Orbibundle.exists_toFun_eq`: a chart contains the vectors over its part of the base.
* `GromovWitten.Orbibundle.t2Space`: the total space is Hausdorff.
* `GromovWitten.Orbibundle.continuous_scale`: the action is continuous.
* `GromovWitten.Orbibundle.isClosed_range_zero`: the zero section is closed.
-/

open Set Topology StableMappingClass.Moduli

universe u

noncomputable section

namespace GromovWitten

variable {D v : ℕ} {B : Type u} [TopologicalSpace B]

namespace OrbibundleChart

variable {V : Type u} [TopologicalSpace V] {proj : V → B} {c : OrbifoldChart D B}

/-- **A chart of the total space as an orbifold**; the first coordinates are those of the vector. -/
def total (e : OrbibundleChart proj c v) : OrbifoldChart (v + D) V where
  G := c.G
  act :=
    { toFun := fun γ =>
        ((splitCoord v D).trans ((e.rep γ).prodCongr (c.act γ))).trans (splitCoord v D).symm
      map_one' := ContinuousLinearEquiv.ext (funext fun x => by
        simp only [map_one]
        exact (splitCoord v D).symm_apply_apply x)
      map_mul' := fun γ γ' => ContinuousLinearEquiv.ext (funext fun x => by
        simp only [map_mul]
        exact congrArg (splitCoord v D).symm (congrArg (Prod.map (e.rep γ) (c.act γ))
          ((splitCoord v D).apply_symm_apply (e.rep γ' (splitCoord v D x).1,
            c.act γ' (splitCoord v D x).2)).symm)) }
  source := splitCoord v D ⁻¹' (univ ×ˢ e.source)
  isOpen_source := (isOpen_univ.prod e.isOpen_source).preimage (splitCoord v D).continuous
  convex_source := (convex_univ.prod e.convex_source).linear_preimage
    ((splitCoord v D).toLinearEquiv.toLinearMap.restrictScalars ℝ)
  zero_mem := by simp [e.zero_mem]
  act_mem γ x hx := by simpa using e.act_mem γ _ hx.2
  toFun x := e.toFun ((splitCoord v D x).2, (splitCoord v D x).1)
  continuousOn := e.continuousOn.comp
    ((splitCoord v D).continuous.snd.prodMk (splitCoord v D).continuous.fst).continuousOn
      fun _ hx => ⟨hx.2, mem_univ _⟩
  isOpen_image U hU hUo := by
    have h := e.isOpen_image ((fun q => (splitCoord v D).symm (q.2, q.1)) ⁻¹' U) (fun q hq => by
      have := hU hq
      simp only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] at this
      exact ⟨this.2, mem_univ _⟩) (hUo.preimage ((splitCoord v D).symm.continuous.comp
        (continuous_snd.prodMk continuous_fst)))
    convert h using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, by simpa using hx, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hq, by simp⟩
  eq_iff x hx x' hx' := by
    rw [e.eq_iff _ hx.2 _ hx'.2]
    refine exists_congr fun γ => ?_
    change _ ↔ (splitCoord v D).symm (_, _) = x'
    rw [ContinuousLinearEquiv.symm_apply_eq, Prod.ext_iff, and_comm]
    exact Iff.rfl

end OrbibundleChart

namespace Orbibundle

variable {chart : B → OrbifoldChart D B} {w : Fin v → ℕ} (E : Orbibundle chart w)

/-- The chart at a point contains all vectors over its part of the base. -/
theorem exists_toFun_eq {b : B} {u : Fin D → ℂ} (hu : u ∈ (E.chartAt b).source) {x : E.Total}
    (hx : E.proj x = (chart b).toFun u) : ∃ y, (E.chartAt b).toFun (u, y) = x := by
  obtain ⟨y, hy⟩ := E.exists_eq x
  have h0 := (E.chartAt (E.proj x)).zero_mem
  obtain ⟨A, hA⟩ := E.exists_linear _ b 0 h0 u hu ((E.apply_zero _).trans hx)
  exact ⟨A y, (hA y).symm.trans hy⟩

/-- The part of a chart near an open set of points and vectors. -/
theorem mem_nhds_image {b : B} {q : (Fin D → ℂ) × (Fin v → ℂ)} (hq : q.1 ∈ (E.chartAt b).source)
    {O : Set ((Fin D → ℂ) × (Fin v → ℂ))} (hO : O ∈ 𝓝 q) :
    (E.chartAt b).toFun '' (O ∩ (E.chartAt b).source ×ˢ univ) ∈ 𝓝 ((E.chartAt b).toFun q) := by
  obtain ⟨O', hO', hO'o, hqO'⟩ := mem_nhds_iff.1 hO
  refine Filter.mem_of_superset (((E.chartAt b).isOpen_image (O' ∩ (E.chartAt b).source ×ˢ univ)
    inter_subset_right (hO'o.inter ((E.chartAt b).isOpen_source.prod isOpen_univ))).mem_nhds
      ⟨q, ⟨hqO', hq, mem_univ _⟩, rfl⟩) (image_mono (inter_subset_inter_left _ hO'))

/-- **The total space is Hausdorff.** -/
theorem t2Space [T2Space B] : T2Space E.Total := by
  refine ⟨fun x x' hne => ?_⟩
  by_cases hp : E.proj x = E.proj x'
  · set e := E.chartAt (E.proj x)
    obtain ⟨y, hy⟩ := E.exists_eq x
    obtain ⟨y', hy'⟩ := E.exists_toFun_eq e.zero_mem (hp.symm.trans (E.apply_zero _).symm)
    -- separate the vector from the translates of the other one
    have hsep : ∀ γ : (chart (E.proj x)).G, ∃ O ∈ 𝓝 ((0 : Fin D → ℂ), y),
        ∃ O' ∈ 𝓝 ((0 : Fin D → ℂ), y'), ∀ q ∈ O, ∀ q' ∈ O',
          ((chart (E.proj x)).act γ q.1, e.rep γ q.2) ≠ q' := by
      intro γ
      have hγ : (((chart (E.proj x)).act γ (0 : Fin D → ℂ), e.rep γ y) :
          (Fin D → ℂ) × (Fin v → ℂ)) ≠ (0, y') := fun h => hne (by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        rw [← hy, ← hy']
        exact (e.eq_iff 0 e.zero_mem 0 e.zero_mem y y').2 ⟨γ, h1, h2⟩)
      obtain ⟨P, P', hP, hP', hyP, hyP', hd⟩ := t2_separation hγ
      have hc : Continuous fun q : (Fin D → ℂ) × (Fin v → ℂ) =>
          ((chart (E.proj x)).act γ q.1, e.rep γ q.2) := by fun_prop
      exact ⟨_, (hP.preimage hc).mem_nhds hyP, P', hP'.mem_nhds hyP', fun q hq q' hq' h =>
        disjoint_left.1 hd (h ▸ hq : q' ∈ P) hq'⟩
    choose O hO O' hO' hOO' using hsep
    have h1 := E.mem_nhds_image (b := E.proj x) (q := (0, y)) e.zero_mem (Filter.iInter_mem.2 hO)
    have h2 := E.mem_nhds_image (b := E.proj x) (q := (0, y')) e.zero_mem
      (Filter.iInter_mem.2 hO')
    rw [hy] at h1
    rw [hy'] at h2
    obtain ⟨N, hN, hNo, hxN⟩ := mem_nhds_iff.1 h1
    obtain ⟨N', hN', hN'o, hxN'⟩ := mem_nhds_iff.1 h2
    refine ⟨N, N', hNo, hN'o, hxN, hxN', disjoint_left.2 fun z hz hz' => ?_⟩
    obtain ⟨q, ⟨hq, hqs⟩, hqz⟩ := hN hz
    obtain ⟨q', ⟨hq', hqs'⟩, hqz'⟩ := hN' hz'
    obtain ⟨γ, h3, h4⟩ := (e.eq_iff q.1 hqs.1 q'.1 hqs'.1 q.2 q'.2).1 (hqz.trans hqz'.symm)
    exact hOO' γ q (mem_iInter.1 hq γ) q' (mem_iInter.1 hq' γ) (Prod.ext h3 h4)
  · obtain ⟨P, P', hP, hP', hxP, hxP', hd⟩ := t2_separation hp
    exact ⟨_, _, hP.preimage E.proj.continuous, hP'.preimage E.proj.continuous, hxP, hxP',
      hd.preimage _⟩

/-- **The action of the complex numbers is continuous.** -/
theorem continuous_scale : Continuous fun q : ℂ × E.Total => E.scale q.1 q.2 := by
  refine continuous_of_chart fun b => ?_
  have h : ContinuousOn (fun q : ℂ × (Fin D → ℂ) × (Fin v → ℂ) =>
      (E.chartAt b).toFun (q.2.1, weightScale w q.1 q.2.2))
      (univ ×ˢ (E.chartAt b).source ×ˢ univ) := by
    refine (E.chartAt b).continuousOn.comp (Continuous.continuousOn ?_)
      fun q hq => ⟨hq.2.1, mem_univ _⟩
    unfold weightScale
    fun_prop
  exact h.congr fun q hq => E.scale_apply b _ hq.2.1 _ _

/-- The projection of the zero section. -/
theorem proj_zero (b : B) : E.proj (E.zero b) = b := by
  have h0 := (E.chartAt b).zero_mem
  conv_lhs => rw [← E.apply_zero b]
  rw [E.zero_apply b 0 h0, (E.chartAt b).proj_apply 0 h0, E.apply_zero b]

/-- The centre of a chart of the total space is a zero vector. -/
theorem total_toFun_zero (b : B) : (E.chartAt b).total.toFun 0 = E.zero b := by
  conv_rhs => rw [← E.apply_zero b]
  exact (E.zero_apply b 0 (E.chartAt b).zero_mem).symm

/-- A vector of a chart lies on the zero section only when it vanishes. -/
theorem toFun_mem_range_zero {b : B} {u : Fin D → ℂ} (hu : u ∈ (E.chartAt b).source)
    {y : Fin v → ℂ} : (E.chartAt b).toFun (u, y) ∈ range E.zero ↔ y = 0 := by
  constructor
  · rintro ⟨b', hb'⟩
    have h1 : b' = (chart b).toFun u := by
      rw [← (E.chartAt b).proj_apply u hu y, ← hb', E.proj_zero]
    rw [h1, E.zero_apply b u hu] at hb'
    obtain ⟨γ, -, h⟩ := ((E.chartAt b).eq_iff u hu u hu 0 y).1 hb'
    rw [← h, map_zero]
  · rintro rfl
    exact ⟨_, E.zero_apply b u hu⟩

/-- A scalar other than zero maps only the zero section to the zero section. -/
theorem scale_mem_range_zero {t : ℂ} (ht : t ≠ 0) {x : E.Total} :
    E.scale t x ∈ range E.zero ↔ x ∈ range E.zero := by
  obtain ⟨q, hq, hx⟩ := E.exists_mem_source x
  rw [← hx, E.scale_apply _ _ hq.1, E.toFun_mem_range_zero hq.1, E.toFun_mem_range_zero hq.1]
  simp only [funext_iff, weightScale, Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff', ht, false_and,
    false_or]

/-- **The zero section is closed.** -/
theorem isClosed_range_zero [T2Space B] : IsClosed (range E.zero) := by
  have := E.t2Space
  have h : range E.zero = {x | E.zero (E.proj x) = x} := by
    ext x
    exact ⟨fun ⟨b, hb⟩ => by rw [mem_ofPred_eq, ← hb, E.proj_zero], fun h => ⟨_, h⟩⟩
  rw [h]
  exact isClosed_eq (E.zero.continuous.comp E.proj.continuous) continuous_id

end Orbibundle

end GromovWitten
