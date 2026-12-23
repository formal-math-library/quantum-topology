import Canon.Lemmas.FactorizationHomology.IntervalSqueeze
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.InversionReverses
import Canon.Lemmas.Topology.OrientedCurveCount.Sum
import Canon.TopManifold.ROrientation

/-!
# Oriented curves

The proofs orient a curve `Z` by one-sided filters: `Topology.IsOrientedCurve L R` says that near
every point a chart from the line carries the punctured left neighbourhoods to `L` and the right
ones to `R`.  Officially an orientation of a manifold without boundary is a locally consistent
choice of generators of its local homology, `TopManifold.ROrientation ℤ 1 Z`.  For Hausdorff curves
these are the same: once the line is oriented, each pair of filters that orients `Z` agrees with
exactly one orientation of `Z`, and each orientation with exactly one such pair.

## Main definitions and results

* `Published2.Links.OrientedCurve.map_of_strictMono`,
  `Published2.Links.OrientedCurve.map_of_strictAnti`: increasing functions keep the local
  orientations of the line and decreasing ones reverse them.
* `Published2.Links.OrientedCurve.Agrees`: the charts that keep the orientation are those that carry
  the left neighbourhoods to `L` and the right ones to `R`.
* `Published2.Links.OrientedCurve.existsUnique_orientation`: from the filters to the orientation.
* `Published2.Links.OrientedCurve.existsUnique_isOrientedCurve`: from the orientation to the
  filters.
-/

open AlgebraicTopology Filter Set Topology TopManifold

namespace Published2.Links.OrientedCurve

/-- Equal maps carry a class to the value of a family at the image point simultaneously. -/
theorem map_eq_iff_of_eq {W X : Type} [TopologicalSpace W] [TopologicalSpace X] {f g : W → X}
    (h : f = g) (hf : Continuous f) (hfi : Function.Injective f) (hg : Continuous g)
    (hgi : Function.Injective g) {i : ℕ} (ν : ∀ x : X, homologyAlong ℤ ({x} : Set X) i) {w : W}
    (α : homologyAlong ℤ ({w} : Set W) i) :
    (homologyAlong.map ℤ f hf hfi w i).hom α = ν (f w) ↔
      (homologyAlong.map ℤ g hg hgi w i).hom α = ν (g w) := by
  subst h
  rfl

/-! ### The line -/

section Line

variable {i : ℕ} {ν : ∀ x : ℝ, homologyAlong ℤ ({x} : Set ℝ) i} {f g : ℝ → ℝ}

/-- Two increasing functions with the same value at a point do the same to a class there. -/
theorem map_eq_iff_of_strictMono (hf : Continuous f) (hfm : StrictMono f) (hg : Continuous g)
    (hgm : StrictMono g) {x : ℝ} (h : f x = g x) (α : homologyAlong ℤ ({x} : Set ℝ) i) :
    (homologyAlong.map ℤ f hf hfm.injective x i).hom α = ν (f x) ↔
      (homologyAlong.map ℤ g hg hgm.injective x i).hom α = ν (g x) := by
  let H : C(ℝ × unitInterval, ℝ) :=
    ⟨fun p => (1 - p.2) * f p.1 + p.2 * g p.1, by fun_prop⟩
  refine homologyAlong.map_eq_iff_of_homotopy ν f g hf hfm.injective hg hgm.injective h H
    (fun p => by simp [H]) (fun p => by simp [H]) (fun p hp t => ?_) α
  have ht := sub_nonneg.2 t.2.2
  rcases lt_or_gt_of_ne hp with hp | hp
  · exact (convex_Iio (f x) (hfm hp) (h ▸ hgm hp) ht t.2.1 (sub_add_cancel _ _)).ne
  · exact (convex_Ioi (f x) (hfm hp) (h ▸ hgm hp) ht t.2.1 (sub_add_cancel _ _)).ne'

/-- An open embedding of the line which carries a locally consistent family to another one at one
point does so at every point. -/
theorem map_eq_of_map_eq {X : Type} [TopologicalSpace X] [T1Space X] [RegularSpace X]
    {μ : ∀ x : X, homologyAlong ℤ ({x} : Set X) i} (hν : IsLocallyConsistent ℤ i ν)
    (hμ : IsLocallyConsistent ℤ i μ) {φ : ℝ → X} (hφ : IsOpenEmbedding φ) {x₀ : ℝ}
    (h : (homologyAlong.map ℤ φ hφ.continuous hφ.injective x₀ i).hom (ν x₀) = μ (φ x₀)) (x : ℝ) :
    (homologyAlong.map ℤ φ hφ.continuous hφ.injective x i).hom (ν x) = μ (φ x) := by
  obtain ⟨κ, hκ⟩ := homologyAlong.exists_map_eq φ hφ μ
  have hκν : κ x₀ = ν x₀ := homologyAlong.map_injective φ hφ x₀ i ((hκ x₀).trans h.symm)
  rw [← (hμ.of_map_eq φ hφ hκ).eq_of_eq
    (fun x => ⟨OpenPartialHomeomorph.refl ℝ, mem_univ x⟩) hν hκν x, hκ]

/-- **Increasing functions keep the orientations of the line.** -/
theorem map_of_strictMono (hν : IsLocallyConsistent ℤ i ν) (hg : Continuous g) (hgm : StrictMono g)
    (x : ℝ) : (homologyAlong.map ℤ g hg hgm.injective x i).hom (ν x) = ν (g x) := by
  -- an increasing function that agrees with `g` at `x` and fixes a point
  obtain ⟨y, hyx, hyg⟩ : ∃ y, y < x ∧ y < g x := (exists_lt _).imp fun y => lt_min_iff.1
  let f : ℝ → ℝ := fun t => y + (g x - y) / (x - y) * (t - y)
  have hf : Continuous f := by fun_prop
  have hfm : StrictMono f := by
    intro s t hst
    have : 0 < (g x - y) / (x - y) := div_pos (by linarith) (by linarith)
    simp only [f]
    gcongr
  have hfx : f x = g x := by
    have : x - y ≠ 0 := by linarith
    simp only [f]
    field_simp
    ring
  refine (map_eq_iff_of_strictMono hf hfm hg hgm hfx _).1 ?_
  refine map_eq_of_map_eq hν hν (IntervalSqueeze.isOpenEmbedding_of_strictMono hf hfm)
    (x₀ := y) ?_ x
  refine (map_eq_iff_of_strictMono continuous_id strictMono_id hf hfm (by simp [f]) _).1 ?_
  exact homologyAlong.map_eq_of_eq_id ℤ id continuous_id Function.injective_id (fun _ => rfl) ν y

/-- The reflection of the line in the origin reverses its orientations. -/
theorem map_reflection {ν : ∀ x : ℝ, homologyAlong ℤ ({x} : Set ℝ) 1}
    (hν : IsLocallyConsistent ℤ 1 ν) (x : ℝ) :
    (homologyAlong.map ℤ (fun x : ℝ => -x) continuous_neg neg_injective x 1).hom (ν x) =
      -ν (-x) := by
  let h : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hh : IsOpenEmbedding h := h.toHomeomorph.isOpenEmbedding
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_map_eq h hh ν
  have hr := (hν.of_map_eq h hh hμ).map_reflect
  obtain ⟨w, rfl⟩ := h.surjective x
  have he : (fun x : ℝ => -x) ∘ h = h ∘ DoubleModels.reflect 1 := by
    funext v
    have : DoubleModels.reflect 1 v = -v := by
      ext i
      rw [Subsingleton.elim i 0, DoubleModels.reflect_apply_zero]
      rfl
    rw [Function.comp_apply, Function.comp_apply, this, map_neg]
  have hc := DoubleModels.continuous_reflect 1
  rw [← hμ w, homologyAlong.map_map]
  refine (map_eq_iff_of_eq he _ _ (hh.continuous.comp hc)
    (hh.injective.comp (reflect_injective 1)) (fun z => -ν z) _).2 ?_
  rw [← homologyAlong.map_map ℤ _ hc (reflect_injective 1) h hh.continuous hh.injective, hr,
    map_neg, hμ]
  rfl

/-- Decreasing functions reverse the orientations of the line. -/
theorem map_of_strictAnti {ν : ∀ x : ℝ, homologyAlong ℤ ({x} : Set ℝ) 1}
    (hν : IsLocallyConsistent ℤ 1 ν) (hg : Continuous g) (hga : StrictAnti g) (x : ℝ) :
    (homologyAlong.map ℤ g hg hga.injective x 1).hom (ν x) = -ν (g x) := by
  have hm : StrictMono fun x => -g x := hga.neg
  have hc : Continuous fun x => -g x := hg.neg
  have he : g = (fun x : ℝ => -x) ∘ fun x => -g x := funext fun x => (neg_neg (g x)).symm
  refine (map_eq_iff_of_eq he _ _ (continuous_neg.comp hc) (neg_injective.comp hm.injective)
    (fun z => -ν z) _).2 ?_
  rw [← homologyAlong.map_map ℤ _ hc hm.injective _ continuous_neg neg_injective,
    map_of_strictMono hν hc hm, map_reflection hν]
  rfl

/-- Increasing functions keep the one-sided neighbourhoods. -/
theorem map_nhds_of_strictMono (hg : IsOpenEmbedding g) (hgm : StrictMono g) (x : ℝ) :
    map g (𝓝[<] x) = 𝓝[<] (g x) ∧ map g (𝓝[>] x) = 𝓝[>] (g x) := by
  rw [← hg.map_nhdsWithin_preimage_eq, ← hg.map_nhdsWithin_preimage_eq]
  constructor <;> congr <;> ext y <;> simp [hgm.lt_iff_lt]

/-- Decreasing functions exchange the one-sided neighbourhoods. -/
theorem map_nhds_of_strictAnti (hg : IsOpenEmbedding g) (hga : StrictAnti g) (x : ℝ) :
    map g (𝓝[<] x) = 𝓝[>] (g x) ∧ map g (𝓝[>] x) = 𝓝[<] (g x) := by
  rw [← hg.map_nhdsWithin_preimage_eq, ← hg.map_nhdsWithin_preimage_eq]
  constructor <;> congr <;> ext y <;> simp [hga.lt_iff_gt]

end Line

/-! ### Charts of a curve -/

section Curve

variable {Z : Type} [TopologicalSpace Z] {φ ψ : ℝ → Z}

/-- The line embeds increasingly into every neighbourhood of a point. -/
theorem exists_small {s : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 s) :
    ∃ e : ℝ → ℝ, IsOpenEmbedding e ∧ StrictMono e ∧ e s = s ∧ ∀ x, e x ∈ U := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  let e : ℝ → ℝ := fun x => s + r / 2 * Real.arctan (x - s)
  have hem : StrictMono e := fun x y hxy => by
    have := Real.arctan_strictMono (sub_lt_sub_right hxy s)
    simp only [e]
    gcongr
  refine ⟨e, IntervalSqueeze.isOpenEmbedding_of_strictMono (by fun_prop) hem, hem, by simp [e],
    fun x => hrU ?_⟩
  have := IntervalSqueeze.squeezed_mem s (half_pos hr) x
  rw [Real.ball_eq_Ioo]
  rwa [mul_div_cancel₀ r two_ne_zero] at this

/-- Near a common point two charts of a curve differ by a monotone change of the parameter. -/
theorem exists_transition (hφ : IsOpenEmbedding φ) (hψ : IsOpenEmbedding ψ) {s t : ℝ}
    (h : φ s = ψ t) : ∃ e g : ℝ → ℝ, IsOpenEmbedding e ∧ StrictMono e ∧ IsOpenEmbedding g ∧
      (StrictMono g ∨ StrictAnti g) ∧ φ ∘ e = ψ ∘ g ∧ ∃ x, e x = s ∧ g x = t := by
  obtain ⟨e, he, hem, hes, heU⟩ := exists_small (hφ.continuous.continuousAt.preimage_mem_nhds
    (h ▸ hψ.isOpen_range.mem_nhds (mem_range_self t)))
  choose g hg using heU
  have hge : φ ∘ e = ψ ∘ g := funext fun x => (hg x).symm
  have hgo : IsOpenEmbedding g := .of_comp _ hψ (hge ▸ hφ.comp he)
  exact ⟨e, g, he, hem, hgo, hgo.continuous.strictMono_of_inj hgo.injective, hge, s, hes,
    hψ.injective ((hg s).trans (hes.symm ▸ h))⟩

/-- Two charts of a curve through a common point run there in the same direction or in opposite
directions, and they do so for the one-sided neighbourhoods and for the local orientations. -/
theorem compare_charts {ω : ∀ x : ℝ, homologyAlong ℤ ({x} : Set ℝ) 1}
    (hω : IsLocallyConsistent ℤ 1 ω) (hφ : IsOpenEmbedding φ) (hψ : IsOpenEmbedding ψ) {s t : ℝ}
    (h : φ s = ψ t) (ν : ∀ z : Z, homologyAlong ℤ ({z} : Set Z) 1) :
    (map φ (𝓝[<] s) = map ψ (𝓝[<] t) ∧ map φ (𝓝[>] s) = map ψ (𝓝[>] t) ∧
      ((homologyAlong.map ℤ φ hφ.continuous hφ.injective s 1).hom (ω s) = ν (φ s) ↔
        (homologyAlong.map ℤ ψ hψ.continuous hψ.injective t 1).hom (ω t) = ν (ψ t))) ∨
    (map φ (𝓝[<] s) = map ψ (𝓝[>] t) ∧ map φ (𝓝[>] s) = map ψ (𝓝[<] t) ∧
      ((homologyAlong.map ℤ φ hφ.continuous hφ.injective s 1).hom (ω s) = ν (φ s) ↔
        (homologyAlong.map ℤ ψ hψ.continuous hψ.injective t 1).hom (ω t) = -ν (ψ t))) := by
  obtain ⟨e, g, he, hem, hgo, hg, hge, x, rfl, rfl⟩ := exists_transition hφ hψ h
  have h1 := map_nhds_of_strictMono he hem x
  have h2 : (homologyAlong.map ℤ φ hφ.continuous hφ.injective (e x) 1).hom (ω (e x)) = ν (φ (e x)) ↔
      (homologyAlong.map ℤ ψ hψ.continuous hψ.injective (g x) 1).hom
        ((homologyAlong.map ℤ g hgo.continuous hgo.injective x 1).hom (ω x)) = ν (ψ (g x)) := by
    rw [← map_of_strictMono hω he.continuous hem, homologyAlong.map_map, homologyAlong.map_map]
    exact map_eq_iff_of_eq hge _ _ _ _ ν _
  rw [h2, ← h1.1, ← h1.2, map_map, map_map, hge, ← map_map, ← map_map]
  rcases hg with hg | hg
  · have h3 := map_nhds_of_strictMono hgo hg x
    rw [h3.1, h3.2, map_of_strictMono hω hgo.continuous hg]
    exact Or.inl ⟨rfl, rfl, Iff.rfl⟩
  · have h3 := map_nhds_of_strictAnti hgo hg x
    rw [h3.1, h3.2, map_of_strictAnti hω hgo.continuous hg, map_neg, neg_eq_iff_eq_neg]
    exact Or.inr ⟨rfl, rfl, Iff.rfl⟩

/-- The two sides of a point of a chart are different. -/
theorem map_nhdsLT_ne_map_nhdsGT (hφ : IsOpenEmbedding φ) (s : ℝ) :
    map φ (𝓝[<] s) ≠ map φ (𝓝[>] s) := fun h => by
  have h' : Ioi s ∈ 𝓝[<] s := (map_injective hφ.injective h).symm ▸ self_mem_nhdsWithin
  obtain ⟨x, hx, hx'⟩ := Filter.nonempty_of_mem (inter_mem h' (self_mem_nhdsWithin (s := Iio s)))
  exact lt_asymm (mem_Ioi.1 hx) (mem_Iio.1 hx')

/-- A local orientation of the line is not its own negative. -/
theorem val_ne_neg (ω : ROrientation ℤ 1 ℝ) (s : ℝ) : (ω.toFun s).val ≠ -(ω.toFun s).val := by
  obtain ⟨μ, h⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ
    (OpenPartialHomeomorph.refl ℝ) (mem_univ s) (Module.finrank_self ℝ)
  exact (neg_ne_self_of_bijective_smul ((span_singleton_eq_top_iff_bijective_smul h _).1
    (ω.toFun s).span_eq_top) (by decide)).symm

/-- Two generators of a free module of rank one are equal or opposite if the ring has only the units
`1` and `-1`. -/
private theorem eq_or_eq_neg_of_span {R H : Type*} [CommRing R] (hR : ∀ u : Rˣ, u = 1 ∨ u = -1)
    [AddCommGroup H] [Module R H] {μ α β : H} (h : Function.Bijective fun r : R => r • μ)
    (hα : Submodule.span R {α} = ⊤) (hβ : Submodule.span R {β} = ⊤) : α = β ∨ α = -β := by
  obtain ⟨u, rfl⟩ := (span_singleton_eq_top_iff_exists_units_smul h α).1 hα
  obtain ⟨v, rfl⟩ := (span_singleton_eq_top_iff_exists_units_smul h β).1 hβ
  rcases hR u with rfl | rfl <;> rcases hR v with rfl | rfl <;> simp

/-- Orientations with the same values are equal. -/
theorem orientation_ext {o o' : ROrientation ℤ 1 Z}
    (h : ∀ z, (o.toFun z).val = (o'.toFun z).val) : o = o' := by
  obtain ⟨f, hf⟩ := o
  obtain ⟨f', hf'⟩ := o'
  obtain rfl : f = f' := funext fun z => by
    have := h z
    cases hz : f z
    cases hz' : f' z
    simp_all
  rfl

/-- A chart on a part of the line gives a chart on the whole line through the same point. -/
theorem exists_isOpenEmbedding (φ : OpenPartialHomeomorph ℝ Z) {z : Z} (hz : z ∈ φ.target) :
    ∃ e : ℝ → ℝ, IsOpenEmbedding e ∧ StrictMono e ∧ (∀ x, e x ∈ φ.source) ∧
      IsOpenEmbedding (φ ∘ e) ∧ ∃ s, (φ ∘ e) s = z := by
  obtain ⟨e, he, hem, hes, heU⟩ := exists_small (φ.open_source.mem_nhds (φ.map_target hz))
  refine ⟨e, he, hem, heU, ?_, φ.symm z, by rw [Function.comp_apply, hes, φ.right_inv hz]⟩
  exact ((he.toOpenPartialHomeomorph e).trans φ).isOpenEmbedding (by
    ext x
    simp [heU])

/-- The orientation `o` of the curve `Z` **agrees** with the one-sided filters `L` and `R`, for a
fixed orientation `ω` of the line: a chart keeps the local orientation at a point exactly when it
carries the left neighbourhoods of the point to `L` and the right ones to `R`. -/
def Agrees (ω : ROrientation ℤ 1 ℝ) (o : ROrientation ℤ 1 Z) (L R : Z → Filter Z) : Prop :=
  ∀ ⦃φ : ℝ → Z⦄ (hφ : IsOpenEmbedding φ) (s : ℝ),
    (homologyAlong.map ℤ φ hφ.continuous hφ.injective s 1).hom (ω.toFun s).val =
        (o.toFun (φ s)).val ↔
      map φ (𝓝[<] s) = L (φ s) ∧ map φ (𝓝[>] s) = R (φ s)

/-- A curve oriented by one-sided filters has exactly one orientation that agrees with them. -/
theorem existsUnique_orientation [T2Space Z] (ω : ROrientation ℤ 1 ℝ) {L R : Z → Filter Z}
    (hZ : IsOrientedCurve L R) : ∃! o : ROrientation ℤ 1 Z, Agrees ω o L R := by
  have hω := ω.isLocallyConsistent
  have hchart : ∀ z, ∃ φ : ℝ → Z, IsOpenEmbedding φ ∧ (∃ s, φ s = z) ∧
      ∀ s, map φ (𝓝[<] s) = L (φ s) ∧ map φ (𝓝[>] s) = R (φ s) := fun z => by
    obtain ⟨φ, hz, hφ⟩ := hZ z
    obtain ⟨e, he, hem, heU, heφ, hs⟩ := exists_isOpenEmbedding φ hz
    refine ⟨φ ∘ e, heφ, hs, fun s => ?_⟩
    have h := map_nhds_of_strictMono he hem s
    rw [← map_map, ← map_map, h.1, h.2]
    exact hφ _ (heU s)
  have hval : ∀ z, ∃ μ : homologyAlong ℤ ({z} : Set Z) 1,
      ∀ ν : ∀ z : Z, homologyAlong ℤ ({z} : Set Z) 1, ν z = μ →
        ∀ ⦃ψ : ℝ → Z⦄ (hψ : IsOpenEmbedding ψ) (t : ℝ), ψ t = z →
          map ψ (𝓝[<] t) = L (ψ t) ∧ map ψ (𝓝[>] t) = R (ψ t) →
            (homologyAlong.map ℤ ψ hψ.continuous hψ.injective t 1).hom (ω.toFun t).val =
              ν (ψ t) := fun z => by
    obtain ⟨φ, hφ, ⟨s, rfl⟩, hLR⟩ := hchart z
    refine ⟨(homologyAlong.map ℤ φ hφ.continuous hφ.injective s 1).hom (ω.toFun s).val,
      fun ν hν ψ hψ t hts hψLR => ?_⟩
    rcases compare_charts hω hψ hφ hts ν with ⟨-, -, h⟩ | ⟨h, -, -⟩
    · exact h.2 hν.symm
    · exact absurd ((hLR s).1.trans (by rw [← hts, ← hψLR.1, h])) (map_nhdsLT_ne_map_nhdsGT hφ s)
  choose ν hν using hval
  replace hν : ∀ ⦃ψ : ℝ → Z⦄ (hψ : IsOpenEmbedding ψ) (t : ℝ),
      map ψ (𝓝[<] t) = L (ψ t) ∧ map ψ (𝓝[>] t) = R (ψ t) →
        (homologyAlong.map ℤ ψ hψ.continuous hψ.injective t 1).hom (ω.toFun t).val = ν (ψ t) :=
    fun ψ hψ t => hν (ψ t) ν rfl hψ t rfl
  obtain ⟨o, ho⟩ := ROrientation.exists_of_isLocallyConsistent ν (fun z => by
    obtain ⟨φ, hφ, ⟨s, rfl⟩, hLR⟩ := hchart z
    rw [← hν hφ s (hLR s)]
    exact (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ φ hφ s 1) _).2
      (ω.toFun s).span_eq_top) fun z => by
    obtain ⟨φ, hφ, ⟨s, rfl⟩, hLR⟩ := hchart z
    exact hω.exists_of_map_eq φ hφ (fun t => hν hφ t (hLR t)) s
  refine ⟨o, fun ψ hψ t => ⟨fun h => ?_, fun h => (hν hψ t h).trans (ho _).symm⟩, fun o' ho' => ?_⟩
  · obtain ⟨φ, hφ, ⟨s, hs⟩, hLR⟩ := hchart (ψ t)
    rcases compare_charts hω hψ hφ hs.symm ν with ⟨h1, h2, -⟩ | ⟨-, -, h'⟩
    · rw [h1, h2, ← hs]
      exact hLR s
    · have h1 := h'.1 (h.trans (ho _))
      rw [← hν hφ s (hLR s), ← map_neg] at h1
      exact absurd (homologyAlong.map_injective φ hφ s 1 h1) (val_ne_neg ω s)
  · refine orientation_ext fun z => ?_
    obtain ⟨φ, hφ, ⟨s, rfl⟩, hLR⟩ := hchart z
    exact ((ho' hφ s).2 (hLR s)).symm.trans ((hν hφ s (hLR s)).trans (ho _).symm)

/-- An orientation of a curve agrees with exactly one pair of one-sided filters, and these orient
the curve. -/
theorem existsUnique_isOrientedCurve [T2Space Z] (ω : ROrientation ℤ 1 ℝ)
    (hZ : ∀ z : Z, ∃ φ : OpenPartialHomeomorph ℝ Z, z ∈ φ.target) (o : ROrientation ℤ 1 Z) :
    ∃! p : (Z → Filter Z) × (Z → Filter Z), IsOrientedCurve p.1 p.2 ∧ Agrees ω o p.1 p.2 := by
  have hω := ω.isLocallyConsistent
  have hchart : ∀ z, ∃ (φ : ℝ → Z) (hφ : IsOpenEmbedding φ) (s : ℝ), φ s = z ∧
      (homologyAlong.map ℤ φ hφ.continuous hφ.injective s 1).hom (ω.toFun s).val =
        (o.toFun (φ s)).val := fun z => by
    obtain ⟨φ, hz⟩ := hZ z
    obtain ⟨e, -, -, -, hψ, s, rfl⟩ := exists_isOpenEmbedding φ hz
    obtain ⟨μ, h⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ φ.symm hz
      (Module.finrank_self ℝ)
    have hs := (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ _ hψ s 1) _).2
      (ω.toFun s).span_eq_top
    have hu := eq_or_eq_neg_of_span Int.units_eq_one_or h hs (o.toFun _).span_eq_top
    generalize φ ∘ e = ψ at *
    rcases hu with hu | hu
    · exact ⟨ψ, hψ, s, rfl, hu⟩
    · obtain ⟨s, rfl⟩ := neg_surjective s
      have hψ' : IsOpenEmbedding (ψ ∘ fun x => -x) := hψ.comp (Homeomorph.neg ℝ).isOpenEmbedding
      refine ⟨_, hψ', s, rfl, ?_⟩
      rw [← homologyAlong.map_map ℤ _ continuous_neg neg_injective _ hψ.continuous hψ.injective,
        map_reflection hω, map_neg]
      exact neg_eq_iff_eq_neg.2 hu
  choose φ hφ σ hσ hφo using hchart
  have hag : Agrees ω o (fun z => map (φ z) (𝓝[<] σ z)) fun z => map (φ z) (𝓝[>] σ z) := by
    intro ψ hψ t
    have ht := hφo (ψ t)
    rcases compare_charts hω hψ (hφ (ψ t)) (hσ (ψ t)).symm fun z => (o.toFun z).val with
      ⟨h1, h2, h3⟩ | ⟨h1, -, h3⟩
    · exact iff_of_true (h3.2 ht) ⟨h1, h2⟩
    · refine iff_of_false (fun h => ?_) fun h => ?_
      · have h' := h3.1 h
        rw [← ht, ← map_neg] at h'
        exact val_ne_neg ω _ (homologyAlong.map_injective _ (hφ (ψ t)) _ 1 h')
      · exact map_nhdsLT_ne_map_nhdsGT (hφ (ψ t)) _ (h.1.symm.trans h1)
  have : WeaklyLocallyCompactSpace Z := ⟨fun z => ⟨φ z '' Icc (σ z - 1) (σ z + 1),
    isCompact_Icc.image (hφ z).continuous, by
      have := (hφ z).image_mem_nhds.2 (Icc_mem_nhds (sub_one_lt (σ z)) (lt_add_one (σ z)))
      rwa [hσ z] at this⟩⟩
  refine ⟨(_, _), ⟨fun z => ?_, hag⟩, ?_⟩
  · refine ⟨(hφ z).toOpenPartialHomeomorph (φ z), ⟨σ z, mem_univ _, hσ z⟩, fun s _ => ?_⟩
    exact (hag (hφ z) s).1 (map_eq_of_map_eq hω o.isLocallyConsistent (hφ z) (hφo z) s)
  · rintro ⟨L, R⟩ ⟨-, h⟩
    have key := fun z => (h (hφ z) (σ z)).1 (hφo z)
    simp only [hσ] at key
    exact Prod.ext (funext fun z => (key z).1.symm) (funext fun z => (key z).2.symm)

end Curve

end Published2.Links.OrientedCurve
