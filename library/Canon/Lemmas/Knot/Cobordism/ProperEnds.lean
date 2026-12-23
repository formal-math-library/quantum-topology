/-
Surfaces in a vector space times an interval, between two links, are products near their ends up to
isotopy.
-/
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.Knot.Cobordism.CollarOrientation
import Canon.Lemmas.Manifold.EndCollar
import Canon.Lemmas.Manifold.StraightEnds

/-!
# The ends of an oriented surface between two links

An oriented compact surface lies in `E × ℝ` between the heights `0` and `1`, and its boundary is a
link of `E` at each of the two heights.  The library describes the surfaces of cobordisms as
products near their ends, prolonged by cylinders, with an orientation given by two fields of linear
forms.

* A surface which is a product near its ends has such a description.
* Every surface whose height is not critical on the boundary becomes a product near its ends by an
  isotopy that keeps the heights and fixes the boundary.

## Main definitions

* `Knot.OrientedSurface.IsEnd`: an end of the surface is a link.
* `Knot.OrientedSurface.IsProductEnd`: near an end the surface is a product.
* `Knot.OrientedSurface.IsProlongation`: the description by cylinders and forms.

## Main results

* `Knot.OrientedSurface.exists_isProlongation`
* `Knot.OrientedSurface.exists_isotopy_isProlongation`
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace Knot.OrientedSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Over the heights of `J` the set `C` with the forms `c` is the cylinder over the link `l`, whose
forms depend on the velocity of the link by `e`. -/
private def IsCylinderOn (e : E → ((E × ℝ) →L[ℝ] ℝ) × ((E × ℝ) →L[ℝ] ℝ)) (C : Set (E × ℝ))
    (c : E × ℝ → ((E × ℝ) →L[ℝ] ℝ) × ((E × ℝ) →L[ℝ] ℝ)) (J : Set ℝ) {n : ℕ}
    (l : Link 𝓘(ℝ, E) E n) : Prop :=
  ∀ z : E × ℝ, z.2 ∈ J → (z ∈ C ↔ z.1 ∈ l.carrier) ∧ c z = e (l.velocityAt z.1)

variable {n n₀ n₁ : ℕ} {l : Link 𝓘(ℝ, E) E n} {l₀ : Link 𝓘(ℝ, E) E n₀} {l₁ : Link 𝓘(ℝ, E) E n₁}
  {e : E → ((E × ℝ) →L[ℝ] ℝ) × ((E × ℝ) →L[ℝ] ℝ)} {C : Set (E × ℝ)}
  {c : E × ℝ → ((E × ℝ) →L[ℝ] ℝ) × ((E × ℝ) →L[ℝ] ℝ)}

private theorem IsCylinderOn.exists_chart {J : Set ℝ} (he : ∀ v ≠ 0, 0 < wedge (e v) (0, 1) (v, 0))
    (h : IsCylinderOn e C c J l) (hJ : IsOpen J) {p : E × ℝ} (hp : p ∈ C) (hpJ : p.2 ∈ J) :
    ∃ V φ, IsPositiveChart C c V φ ∧ p ∈ φ '' V := by
  obtain ⟨i, s₀, hs₀⟩ := mem_iUnion.1 (((h p hpJ).1).1 hp)
  have h1 := isPositiveChart_cylinderMap l (fun z => (e (l.velocityAt z.1)).swap) i hJ s₀
    le_rfl (fun τ _ s => by
      rw [l.velocityAt_apply]
      have := he _ (l.deriv_ne_zero i s)
      simp only [wedge, Prod.fst_swap, Prod.snd_swap] at this ⊢
      linarith)
  have h2 := h1.comp_swap (c' := c) fun q hq => by
    have e := h1.wedge_pos hq
    rw [(h (l i q.1, q.2) hq.2).2]
    simp only [wedge, Prod.fst_swap, Prod.snd_swap] at e ⊢
    linarith
  have hU : IsOpen {z : E × ℝ | z.2 ∈ J} := hJ.preimage continuous_snd
  refine ⟨_, _, h2.of_inter_eq hU ?_ (fun q hq => hq.2) fun _ _ => rfl, (p.2, s₀),
    ⟨⟨show s₀ - Real.pi < s₀ by linarith [Real.pi_pos],
      show s₀ < s₀ + Real.pi by linarith [Real.pi_pos]⟩, hpJ⟩, Prod.ext hs₀ rfl⟩
  ext z
  exact and_congr_left fun hz => ((h z hz).1).symm

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Near the end of height `a`, in the direction `s = 1` or `s = -1`, the surface `g` is the product
of the link `l` with an interval, and the pair (upward vector, velocity of the link) is positive. -/
def IsProductEnd (o : Manifold.Orientation (𝓡∂ 2) F) (g : F → E × ℝ) (l : Link 𝓘(ℝ, E) E n)
    (a s : ℝ) : Prop :=
  ∃ ε > 0, ∀ t, s * (t - a) < ε →
    (∀ y, (y, t) ∈ range g ↔ y ∈ l.carrier ∧ 0 ≤ s * (t - a)) ∧
    ∀ x i θ, g x = (l i θ, t) → ∃ u v : TangentSpace (𝓡∂ 2) x, tangentMap g x u = (0, 1) ∧
      tangentMap g x v = (deriv (l i) θ, 0) ∧ IsPositive o x u v

/-- The end of height `a` of the surface `g` is the link `l`, and there an upward vector and the
velocity of the link are a positive pair. -/
def IsEnd (o : Manifold.Orientation (𝓡∂ 2) F) (g : F → E × ℝ) (l : Link 𝓘(ℝ, E) E n) (a : ℝ) :
    Prop :=
  (∀ y, (y, a) ∈ range g ↔ y ∈ l.carrier) ∧
  ∀ x i θ, g x = (l i θ, a) → ∃ u v : TangentSpace (𝓡∂ 2) x, 0 < (tangentMap g x u).2 ∧
    tangentMap g x v = (deriv (l i) θ, 0) ∧ IsPositive o x u v

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of a surface followed by a map of its space. -/
theorem tangentMap_comp {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] {Φ : W → W'} {g : F → W} {x : F}
    (hΦ : DifferentiableAt ℝ Φ (g x)) (hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, W) g x)
    (v : TangentSpace (𝓡∂ 2) x) :
    tangentMap (Φ ∘ g) x v = fderiv ℝ Φ (g x) (tangentMap g x v) := by
  have h := (hΦ.hasFDerivAt.hasMFDerivAt.comp x hg.hasMFDerivAt).mfderiv
  exact DFunLike.congr_fun h v

/-- An immersion of `E × ℝ` that keeps the heights reflects the ends of surfaces. -/
theorem IsEnd.of_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {o : Manifold.Orientation (𝓡∂ 2) F} {g : F → E × ℝ} {Φ : E × ℝ → E' × ℝ}
    {l' : Link 𝓘(ℝ, E') E' n} {a : ℝ} (h : IsEnd o (Φ ∘ g) l' a) (hΦ : Differentiable ℝ Φ)
    (hi : Function.Injective Φ) (hd : ∀ z, Function.Injective (fderiv ℝ Φ z))
    (h2 : ∀ z, (Φ z).2 = z.2) (hl : ∀ i s t, Φ (l i s, t) = (l' i s, t))
    (hg : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E × ℝ) g) : IsEnd o g l a := by
  refine ⟨fun y => ⟨?_, fun hy => ?_⟩, fun x i θ hx => ?_⟩
  · rintro ⟨x, hx⟩
    have h3 : ((Φ (y, a)).1, a) ∈ range (Φ ∘ g) :=
      ⟨x, Prod.ext (by rw [Function.comp_apply, hx]) (by rw [Function.comp_apply, hx, h2])⟩
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((h.1 _).1 h3)
    refine mem_iUnion.2 ⟨i, s, congrArg Prod.fst (hi (?_ : Φ (l i s, a) = Φ (y, a)))⟩
    rw [hl]
    exact Prod.ext hs (h2 (y, a)).symm
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨x, hx⟩ := (h.1 (l' i s)).2 (mem_iUnion.2 ⟨i, s, rfl⟩)
    exact ⟨x, hi (hx.trans (hl i s a).symm)⟩
  · obtain ⟨u, v, hu, hv, huv⟩ := h.2 x i θ (by rw [Function.comp_apply, hx, hl])
    rw [tangentMap_comp (hΦ _) (hg x)] at hu hv
    refine ⟨u, v, ?_, hd (g x) (hv.trans ?_), huv⟩
    · have h3 : (fderiv ℝ Φ (g x) (tangentMap g x u)).2 = (tangentMap g x u).2 := by
        have h4 := (hΦ (g x)).hasFDerivAt.snd
        simp only [h2] at h4
        exact DFunLike.congr_fun (h4.unique hasFDerivAt_snd) _
      rwa [h3] at hu
    · have h3 : HasDerivAt (fun r => (l i r, a)) (deriv (l i) θ, (0 : ℝ)) θ :=
        ((l.contDiff i).differentiable (by simp) θ).hasDerivAt.prodMk (hasDerivAt_const θ a)
      have h4 := (hΦ (l i θ, a)).hasFDerivAt.comp_hasDerivAt θ h3
      have h5 : HasDerivAt (fun r => (l' i r, a)) (deriv (l' i) θ, (0 : ℝ)) θ :=
        ((l'.contDiff i).differentiable (by simp) θ).hasDerivAt.prodMk (hasDerivAt_const θ a)
      rw [hx]
      exact h5.unique (h4.congr_of_eventuallyEq (.of_forall fun r => (hl i r a).symm))

/-- The set `C` with the fields of forms `c` describes the oriented surface `g` between the links
`l₀` and `l₁`: the forms are positive on the parametrizations of `C` and on the positive pairs of
tangent vectors of the surface, the part of `C` between the heights `0` and `1` is the surface, and
near and beyond the two ends `C` is a cylinder over the link, whose forms depend on the velocity of
the link by `e`. -/
structure IsProlongation (e : E → ((E × ℝ) →L[ℝ] ℝ) × ((E × ℝ) →L[ℝ] ℝ))
    (l₀ : Link 𝓘(ℝ, E) E n₀) (l₁ : Link 𝓘(ℝ, E) E n₁) (o : Manifold.Orientation (𝓡∂ 2) F)
    (g : F → E × ℝ) (C : Set (E × ℝ)) (c : E × ℝ → ((E × ℝ) →L[ℝ] ℝ) × ((E × ℝ) →L[ℝ] ℝ)) :
    Prop where
  exists_chart : ∀ p ∈ C, ∃ V φ, IsPositiveChart C c V φ ∧ p ∈ φ '' V
  inter_eq : C ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} = range g
  bottom : ∃ ε > 0, ∀ t < ε, (∀ y, (y, t) ∈ C ↔ y ∈ l₀.carrier) ∧
    ∀ i s, c (l₀ i s, t) = e (deriv (l₀ i) s)
  top : ∃ ε > 0, ∀ t > 1 - ε, (∀ y, (y, t) ∈ C ↔ y ∈ l₁.carrier) ∧
    ∀ i s, c (l₁ i s, t) = e (deriv (l₁ i) s)
  isPositive_iff : ∀ (x : F) (u v : TangentSpace (𝓡∂ 2) x),
    IsPositive o x u v ↔ 0 < wedge (c (g x)) (tangentMap g x u) (tangentMap g x v)

variable {o : Manifold.Orientation (𝓡∂ 2) F} {g : F → E × ℝ}

/-- **Surfaces with product ends are prolonged by cylinders.**  An oriented compact surface,
embedded in `E × ℝ`, which is a product near its two ends, over `l₀` and `l₁`, is described by a set
and two fields of linear forms. -/
theorem exists_isProlongation [FiniteDimensional ℝ E] [CompactSpace F]
    (he : ∀ v ≠ 0, 0 < wedge (e v) (0, 1) (v, 0))
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E × ℝ) ∞ g) (hi : Function.Injective g)
    (hd : ∀ x, Function.Injective (tangentMap g x))
    (hb : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → (g x).2 = 0 ∨ (g x).2 = 1)
    (h₀ : IsProductEnd o g l₀ 0 1) (h₁ : IsProductEnd o g l₁ 1 (-1)) :
    ∃ C c, IsProlongation e l₀ l₁ o g C c := by
  obtain ⟨ε₀, hε₀, h₀⟩ := h₀
  obtain ⟨ε₁, hε₁, h₁⟩ := h₁
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min ε₀ ε₁) (1 / 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεa : ε ≤ ε₀ := hε ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hεb : ε ≤ ε₁ := hε ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hεc : ε ≤ 1 / 2 := hε ▸ min_le_right _ _
  have hσ : ∀ x : F, sgn o x ≠ 0 := fun x => left_ne_zero_of_mul_eq_one (sgn_mul_self o x)
  choose ab hab using fun x : F => exists_forms (hd x) (hσ x)
  -- the surface prolonged by cylinders, and its forms
  let C : Set (E × ℝ) := range g ∪
    ({z | z.2 ≤ 0 ∧ z.1 ∈ l₀.carrier} ∪ {z | 1 ≤ z.2 ∧ z.1 ∈ l₁.carrier})
  classical
  let c : E × ℝ → ((E × ℝ) →L[ℝ] ℝ) × ((E × ℝ) →L[ℝ] ℝ) := fun z =>
    if z.2 < ε then e (l₀.velocityAt z.1)
    else if 1 - ε < z.2 then e (l₁.velocityAt z.1)
    else if hz : z ∈ range g then ab hz.choose else 0
  have hb₀ : IsCylinderOn e C c (Iio ε) l₀ := by
    intro z hz
    have hz' : z.2 < ε := hz
    refine ⟨?_, by simp only [c, if_pos hz']⟩
    have h1 := (h₀ z.2 (by linarith)).1 z.1
    constructor
    · rintro (hx | hx | hx)
      · exact (h1.1 hx).1
      · exact hx.2
      · exact absurd hx.1 (by linarith)
    · intro hx
      rcases le_or_gt 0 z.2 with h2 | h2
      · exact .inl (h1.2 ⟨hx, by linarith⟩)
      · exact .inr (.inl ⟨h2.le, hx⟩)
  have hb₁ : IsCylinderOn e C c (Ioi (1 - ε)) l₁ := by
    intro z hz
    have hz' : 1 - ε < z.2 := hz
    refine ⟨?_, by simp only [c, if_pos hz', if_neg (show ¬ z.2 < ε by linarith)]⟩
    have h1 := (h₁ z.2 (by linarith)).1 z.1
    constructor
    · rintro (hx | hx | hx)
      · exact (h1.1 hx).1
      · exact absurd hx.1 (by linarith)
      · exact hx.2
    · intro hx
      rcases le_or_gt z.2 1 with h2 | h2
      · exact .inl (h1.2 ⟨hx, by linarith⟩)
      · exact .inr (.inr ⟨h2.le, hx⟩)
  have hend : ∀ {n : ℕ} (l : Link 𝓘(ℝ, E) E n) (J : Set ℝ), IsCylinderOn e C c J l →
      (∀ x i θ, (g x).2 ∈ J → g x = (l i θ, (g x).2) →
        ∃ u v : TangentSpace (𝓡∂ 2) x, tangentMap g x u = (0, 1) ∧
          tangentMap g x v = (deriv (l i) θ, 0) ∧ IsPositive o x u v) →
      ∀ x, (g x).2 ∈ J → 0 < sgn o x *
        wedge (c (g x)) (tangentMap g x (base 0)) (tangentMap g x (base 1)) := by
    intro n l J hJ hK x hx
    obtain ⟨i, θ, hθ⟩ := mem_iUnion.1 (((hJ (g x) hx).1).1 (.inl ⟨x, rfl⟩))
    obtain ⟨u, v, hu, hv, huv⟩ := hK x i θ hx (Prod.ext hθ.symm rfl)
    refine sgn_pos_of_isPositive huv ?_
    rw [hu, hv, (hJ (g x) hx).2, ← hθ, Link.velocityAt_apply]
    exact he _ (l.deriv_ne_zero i θ)
  -- the forms have the sign of the orientation
  have hc : ∀ x : F, 0 < sgn o x *
      wedge (c (g x)) (tangentMap g x (base 0)) (tangentMap g x (base 1)) := by
    intro x
    by_cases hx : (g x).2 < ε
    · exact hend l₀ _ hb₀
        (fun x i θ hx => (h₀ (g x).2 (by linarith [show (g x).2 < ε from hx])).2 x i θ) x hx
    by_cases hx' : 1 - ε < (g x).2
    · exact hend l₁ _ hb₁
        (fun x i θ hx => (h₁ (g x).2 (by linarith [show 1 - ε < (g x).2 from hx])).2 x i θ) x hx'
    have h1 : g x ∈ range g := ⟨x, rfl⟩
    simp only [c, if_neg hx, if_neg hx', dif_pos h1]
    rw [hi h1.choose_spec]
    exact hab x
  have hslab : ∀ z ∈ range g, 0 ≤ z.2 ∧ z.2 ≤ 1 := by
    refine fun z hz => ⟨?_, ?_⟩
    · by_contra h2
      have h3 := (((h₀ z.2 (by linarith)).1 z.1).1 hz).2
      linarith
    · by_contra h2
      have h3 := (((h₁ z.2 (by linarith)).1 z.1).1 hz).2
      linarith
  have hsurf : C ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} = range g := by
    ext z
    constructor
    · rintro ⟨hz | hz | hz, hz0, hz1⟩
      · exact hz
      · exact ((h₀ z.2 (by linarith [hz.1])).1 z.1).2 ⟨hz.2, by linarith⟩
      · exact ((h₁ z.2 (by linarith [hz.1])).1 z.1).2 ⟨hz.2, by linarith⟩
    · exact fun hz => ⟨.inl hz, hslab z hz⟩
  have hcar : ∀ {n : ℕ} (l : Link 𝓘(ℝ, E) E n) (J : Set ℝ), IsCylinderOn e C c J l → ∀ t ∈ J,
      (∀ y, (y, t) ∈ C ↔ y ∈ l.carrier) ∧ ∀ i s, c (l i s, t) = e (deriv (l i) s) :=
    fun l J hJ t ht => ⟨fun y => (hJ (y, t) ht).1, fun i s => by
      rw [(hJ (l i s, t) ht).2, Link.velocityAt_apply]⟩
  refine ⟨C, c, fun p hp => ?_, hsurf, ⟨ε, hε0, fun t ht => hcar l₀ _ hb₀ t ht⟩,
    ⟨ε, hε0, fun t ht => hcar l₁ _ hb₁ t ht⟩, fun x => isPositive_iff_of_sgn (hc x)⟩
  by_cases hp0 : p.2 < ε
  · exact hb₀.exists_chart he isOpen_Iio hp hp0
  by_cases hp1 : 1 - ε < p.2
  · exact hb₁.exists_chart he isOpen_Ioi hp hp1
  have hpF : p ∈ range g := by
    rw [← hsurf]
    exact ⟨hp, by linarith, by linarith⟩
  obtain ⟨x, rfl⟩ := hpF
  have hint : (𝓡∂ 2).IsInteriorPoint x :=
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h2 => by
      rcases hb x h2 with h3 | h3 <;> linarith
  have hU : IsOpen {z : E × ℝ | 0 < z.2 ∧ z.2 < 1} :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  obtain ⟨V, φ, hφ, hpφ, hVN⟩ := exists_isPositiveChart hg
    (hg.continuous.isClosedEmbedding hi).isEmbedding hc hint
    (hg.continuous.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (show 0 < (g x).2 ∧ (g x).2 < 1 from ⟨by linarith, by linarith⟩)))
  refine ⟨V, φ, hφ.of_inter_eq hU ?_ (fun q hq => ?_) (fun _ _ => rfl), hpφ⟩
  · ext z
    constructor
    · exact fun hz => ⟨.inl hz.1, hz.2⟩
    · exact fun hz => ⟨hsurf ▸ ⟨hz.1, hz.2.1.le, hz.2.2.le⟩, hz.2⟩
  · obtain ⟨y, hy, hyq⟩ := hVN ⟨q, hq, rfl⟩
    exact hyq ▸ hy

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  [IsManifold (𝓡 1) ∞ N] {κ : EuclideanHalfSpace 1 × N → F}

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡 1) ∞ N] in
/-- The first part of the differential, where the map is, along the collar, a map of the end. -/
private theorem fst_tangentMap_collarVector (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E × ℝ) ∞ g)
    (hκ : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ κ) {A : N → E} {p : EuclideanHalfSpace 1 × N}
    {A' : EuclideanSpace ℝ (Fin 1) →L[ℝ] E} (hA : HasMFDerivAt (𝓡 1) 𝓘(ℝ, E) A p.2 A')
    (h : (fun q => (g (κ q)).1) =ᶠ[𝓝 p] fun q => A q.2) (τ w : EuclideanSpace ℝ (Fin 1)) :
    (tangentMap g (κ p) (collarVector κ p τ w)).1 = A' w := by
  have h1 := (hg.mdifferentiableAt (by simp) (x := κ p)).hasMFDerivAt.comp p
    (hκ.mdifferentiableAt (by simp) (x := p)).hasMFDerivAt
  exact DFunLike.congr_fun (hasMFDerivAt_unique
    ((ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.hasMFDerivAt.comp p h1)
    ((hA.comp p (hasMFDerivAt_snd p)).congr_of_eventuallyEq h)) (τ, w)

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡 1) ∞ N] in
/-- The height of the differential, where the lines of the collar have the speed `σ`. -/
private theorem snd_tangentMap_collarVector (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E × ℝ) ∞ g)
    (hκ : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ κ) {p : EuclideanHalfSpace 1 × N} {a σ : ℝ}
    (h : (fun q => (g (κ q)).2) =ᶠ[𝓝 p] fun q => a + σ * Manifold.halfLineCoord q.1)
    (τ w : EuclideanSpace ℝ (Fin 1)) :
    (tangentMap g (κ p) (collarVector κ p τ w)).2 = σ * τ 0 := by
  have h1 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ)
      (fun q : EuclideanHalfSpace 1 × N => Manifold.halfLineCoord q.1) p
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.hasMFDerivAt.comp p.1
      (ModelWithCorners.hasMFDerivAt (𝓡∂ 1))).comp p (hasMFDerivAt_fst p)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => a + σ * t) (Manifold.halfLineCoord p.1)
      (σ • ContinuousLinearMap.id ℝ ℝ) :=
    (((hasFDerivAt_id _).const_mul σ).const_add a).hasMFDerivAt
  have h3 := HasMFDerivAt.comp (g := fun t : ℝ => a + σ * t) p h2 h1
  have h4 := (hg.mdifferentiableAt (by simp) (x := κ p)).hasMFDerivAt.comp p
    (hκ.mdifferentiableAt (by simp) (x := p)).hasMFDerivAt
  exact DFunLike.congr_fun (hasMFDerivAt_unique
    ((ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.hasMFDerivAt.comp p h4)
    (h3.congr_of_eventuallyEq h)) (τ, w)

private theorem abs_end {a σ s : ℝ} (ha : a = 0 ∧ σ = 1 ∨ a = 1 ∧ σ = -1) (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : |a - s| = a + σ * s := by
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [zero_sub, abs_neg, abs_of_nonneg h0]
    ring
  · rw [abs_of_nonneg (by linarith)]
    ring

private theorem eq_end {a σ η s : ℝ} (ha : a = 0 ∧ σ = 1 ∨ a = 1 ∧ σ = -1) (hη : η = 0 ∨ η = 1)
    (h0 : 0 ≤ s) (h1 : s < 1 / 3) (h : σ * (|η - s| - a) < 1 / 3) : η = a := by
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hη with rfl | rfl
  · rfl
  · rw [abs_of_nonneg (by linarith)] at h
    linarith
  · rw [zero_sub, abs_neg, abs_of_nonneg h0] at h
    linarith
  · rfl

/-- A surface which is straight along the collar of an end is a product there. -/
private theorem IsEnd.isProductEnd {g₀ : F → E × ℝ} {a σ r : ℝ} {η : N → ℝ}
    (hE : IsEnd o g₀ l a) (ha : a = 0 ∧ σ = 1 ∨ a = 1 ∧ σ = -1)
    (hg₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E × ℝ) ∞ g₀) (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E × ℝ) ∞ g)
    (hκ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ κ)
    (hη : Continuous η) (hη01 : ∀ y, η y = 0 ∨ η y = 1) (hr0 : 0 < r) (hr : r ≤ 1 / 3)
    (hh : ∀ s y, Manifold.halfLineCoord s < r →
      (g₀ (κ (s, y))).2 = |η y - Manifold.halfLineCoord s|)
    (hcov : ∀ x, (g₀ x).2 < r ∨ 1 - r < (g₀ x).2 →
      ∃ s y, Manifold.halfLineCoord s < r ∧ κ (s, y) = x)
    (hgg : ∀ x, (g x).2 = (g₀ x).2)
    (hgκ : ∀ s y, Manifold.halfLineCoord s ≤ r / 3 →
      g (κ (s, y)) = ((g₀ (κ (Manifold.halfLineMk 0, y))).1, |η y - Manifold.halfLineCoord s|)) :
    IsProductEnd o g l a σ := by
  -- the points near the end
  have hpt : ∀ x, σ * ((g₀ x).2 - a) < r / 3 → ∃ s y, Manifold.halfLineCoord s < r / 3 ∧
      κ (s, y) = x ∧ η y = a := by
    intro x hx
    obtain ⟨s, y, hs, rfl⟩ := hcov x <| by
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    have h0 := Manifold.halfLineCoord_nonneg s
    rw [hh s y hs] at hx
    have h1 := eq_end ha (hη01 y) h0 (by linarith) (by linarith)
    rw [h1, abs_end ha h0 (by linarith)] at hx
    have hσ : σ * σ = 1 := by rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
    exact ⟨s, y, by linear_combination hx + Manifold.halfLineCoord s * (hσ.symm.le), rfl, h1⟩
  have hσ : σ * σ = 1 := by rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hmk0 := Manifold.halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ))
  have hend : ∀ y, η y = a → (g₀ (κ (Manifold.halfLineMk 0, y))).2 = a := fun y hy => by
    rw [hh _ _ (by rw [hmk0]; exact hr0), hy, hmk0, abs_end ha le_rfl zero_le_one, mul_zero,
      add_zero]
  refine ⟨r / 3, by positivity, fun t ht => ⟨fun y => ⟨?_, ?_⟩, ?_⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨s, y', hs, rfl, hy'⟩ := hpt x (by rw [← hgg, hx]; exact ht)
    have h0 := Manifold.halfLineCoord_nonneg s
    rw [hgκ s y' hs.le, hy', abs_end ha h0 (by linarith), Prod.mk_inj] at hx
    refine ⟨(hE.1 y).1 ⟨_, Prod.ext hx.1 (hend y' hy')⟩, ?_⟩
    rw [← hx.2, add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
    exact h0
  · rintro ⟨hy, hts⟩
    obtain ⟨x, hx⟩ := (hE.1 y).2 hy
    obtain ⟨s, y', hs, rfl, hy'⟩ := hpt x (by rw [hx, sub_self, mul_zero]; positivity)
    have h0 := Manifold.halfLineCoord_nonneg s
    have h1 := congrArg Prod.snd hx
    rw [hh s y' (by linarith), hy', abs_end ha h0 (by linarith)] at h1
    have h2 : Manifold.halfLineCoord s = 0 := by
      linear_combination σ * h1 - Manifold.halfLineCoord s * hσ
    have h3 : s = Manifold.halfLineMk 0 := by rw [← h2, Manifold.halfLineMk_coord]
    refine ⟨κ (Manifold.halfLineMk (σ * (t - a)), y'), ?_⟩
    rw [hgκ _ _ (by rw [Manifold.halfLineCoord_mk_of_nonneg hts]; exact ht.le), ← h3, hx, hy',
      Manifold.halfLineCoord_mk_of_nonneg hts, abs_end ha hts (by linarith), ← mul_assoc, hσ,
      one_mul, add_sub_cancel]
  · intro x i θ hx
    obtain ⟨s, b, hs, rfl, hb⟩ := hpt x (by rw [← hgg, hx]; exact ht)
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : EuclideanHalfSpace 1 × N, p₀ = (Manifold.halfLineMk 0, b) := ⟨_, rfl⟩
    have hx0 : g₀ (κ p₀) = (l i θ, a) := by
      rw [hgκ s b hs.le] at hx
      rw [hp₀]
      exact Prod.ext (Prod.mk_inj.1 hx).1 (hend b hb)
    obtain ⟨u₀, v₀, hu₀, hv₀, hpos⟩ := hE.2 (κ p₀) i θ hx0
    have hD : Function.Surjective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) κ p₀) :=
      ((hκ p₀).mfderivToContinuousLinearEquiv (by simp)).surjective
    obtain ⟨⟨τ', w'⟩, rfl⟩ := hD u₀
    obtain ⟨⟨τ'', w⟩, rfl⟩ := hD v₀
    -- near the line of the point the heights are those of the end
    have hηb : ∀ᶠ y in 𝓝 b, η y = a := by
      filter_upwards [hη.continuousAt.eventually (Metric.ball_mem_nhds (η b) one_pos)] with y hy
      rw [Real.dist_eq, abs_lt] at hy
      rcases hη01 y with h | h <;> rcases hη01 b with h' | h' <;> rw [h, h'] at hy <;> linarith
    have hnear : ∀ {r : ℝ} {s : EuclideanHalfSpace 1}, Manifold.halfLineCoord s < r →
        ∀ᶠ q in 𝓝 (s, b), Manifold.halfLineCoord q.1 < r ∧ η q.2 = a := fun {r s} hs =>
      (((isOpen_lt Manifold.continuous_halfLineCoord continuous_const).eventually_mem
        hs).prod_inl_nhds b).and (hηb.prod_inr_nhds s)
    have hloc₀ : (fun q => (g₀ (κ q)).2) =ᶠ[𝓝 p₀] fun q => a + σ * Manifold.halfLineCoord q.1 := by
      rw [hp₀]
      filter_upwards [hnear (r := r) (by rw [hmk0]; exact hr0)] with q hq
      rw [hh q.1 q.2 hq.1, hq.2, abs_end ha (Manifold.halfLineCoord_nonneg _) (by linarith [hq.1])]
    have e1 := snd_tangentMap_collarVector hg₀ hκ.contMDiff hloc₀ τ' w'
    have e2 := snd_tangentMap_collarVector hg₀ hκ.contMDiff hloc₀ τ'' w
    have hτ'' : τ'' = 0 := by
      have h1 : σ * τ'' 0 = 0 := e2.symm.trans (congrArg Prod.snd hv₀)
      ext i
      rw [Subsingleton.elim i 0]
      show τ'' 0 = 0
      linear_combination σ * h1 - τ'' 0 * hσ
    subst hτ''
    -- the differential of the end
    obtain ⟨A', hA, hA'⟩ : ∃ A' : EuclideanSpace ℝ (Fin 1) →L[ℝ] E, HasMFDerivAt (𝓡 1) 𝓘(ℝ, E)
        (fun y => (g₀ (κ (Manifold.halfLineMk 0, y))).1) b A' ∧
        ∀ w, A' w = (tangentMap g₀ (κ p₀) (collarVector κ p₀ 0 w)).1 := by
      rw [hp₀]
      exact ⟨_, (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.hasMFDerivAt.comp b
        ((hg₀.mdifferentiableAt (by simp)).hasMFDerivAt.comp b
          ((hκ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp b
            ((hasMFDerivAt_const (I := 𝓡 1) (I' := 𝓡∂ 1) (Manifold.halfLineMk 0) b).prodMk
              (hasMFDerivAt_id b)))), fun _ => rfl⟩
    have hAw : A' w = deriv (l i) θ := (hA' w).trans (congrArg Prod.fst hv₀)
    have hw : w ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hAw
      exact l.deriv_ne_zero i θ hAw.symm
    -- the vector of the line, upwards
    obtain ⟨τ, hτ⟩ : ∃ τ : EuclideanSpace ℝ (Fin 1), τ = EuclideanSpace.single 0 σ := ⟨_, rfl⟩
    have hτ0 : τ 0 = σ := by simp [hτ]
    have hu : 0 < σ * τ' 0 := e1 ▸ hu₀
    have hpos₀ := isPositive_collarVector_of_add (τ := τ) hu (by
      ext i
      rw [Subsingleton.elim i 0]
      show τ' 0 = σ * τ' 0 * τ 0
      rw [hτ0]
      linear_combination -τ' 0 * hσ) hpos
    rw [hp₀] at hpos₀
    have hpos₁ := isPositive_collarVector hκ (fun h0 => by
      rw [h0] at hτ0
      rw [← hτ0] at hσ
      simp at hσ) hw hpos₀ s
    -- the differential of the straight surface
    have hloc : (fun q => (g (κ q)).2) =ᶠ[𝓝 (s, b)]
        fun q => a + σ * Manifold.halfLineCoord q.1 := by
      filter_upwards [hnear hs] with q hq
      rw [hgκ q.1 q.2 hq.1.le, hq.2,
        abs_end ha (Manifold.halfLineCoord_nonneg _) (by linarith [hq.1])]
    have hloc' : (fun q => (g (κ q)).1) =ᶠ[𝓝 (s, b)]
        fun q => (g₀ (κ (Manifold.halfLineMk 0, q.2))).1 := by
      filter_upwards [hnear hs] with q hq
      rw [hgκ q.1 q.2 hq.1.le]
    refine ⟨_, _, Prod.ext ?_ ?_, Prod.ext ?_ ?_, hpos₁⟩
    · rw [fst_tangentMap_collarVector hg hκ.contMDiff hA hloc', map_zero]
    · rw [snd_tangentMap_collarVector hg hκ.contMDiff hloc, hτ0, hσ]
    · rw [fst_tangentMap_collarVector hg hκ.contMDiff hA hloc', hAw]
    · rw [snd_tangentMap_collarVector hg hκ.contMDiff hloc]
      exact mul_zero σ

section Isotopy

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {g : F → E × ℝ}

/-- **Surfaces between two links are prolonged by cylinders up to isotopy.**  Let an oriented
compact surface be embedded in `E × ℝ` between the heights `0` and `1`, with the two ends `l₀` and
`l₁` at these heights, and let its height not be critical on the boundary.  Then an isotopy that
keeps the heights and fixes the boundary moves it to a surface described by a set and two fields of
linear forms.  The projection of the surface to `E` stays in that of the given surface. -/
theorem exists_isotopy_isProlongation [FiniteDimensional ℝ E] [CompactSpace F]
    (he : ∀ v ≠ 0, 0 < wedge (e v) (0, 1) (v, 0))
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E × ℝ) ∞ g) (hi : Function.Injective g)
    (hd : ∀ x, Function.Injective (tangentMap g x)) (h01 : ∀ x, (g x).2 ∈ Icc (0 : ℝ) 1)
    (hb : ∀ x, (𝓡∂ 2).IsBoundaryPoint x ↔ (g x).2 = 0 ∨ (g x).2 = 1)
    (hreg : ∀ x, (𝓡∂ 2).IsBoundaryPoint x →
      ¬ Manifold.IsCriticalPoint (𝓡∂ 2) (fun x => (g x).2) x)
    (h₀ : IsEnd o g l₀ 0) (h₁ : IsEnd o g l₁ 1) :
    ∃ H : ℝ → F → E × ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E × ℝ) ∞ (fun q : ℝ × F => H q.1 q.2) ∧
      (∀ r, Function.Injective (H r) ∧ ∀ x, Function.Injective (tangentMap (H r) x)) ∧
      H 0 = g ∧ (∀ r x, (H r x).2 = (g x).2) ∧ (∀ r x, ∃ x', (H r x).1 = (g x').1) ∧
      (∀ r x, (𝓡∂ 2).IsBoundaryPoint x → H r x = g x) ∧
      ∃ C c, IsProlongation e l₀ l₁ o (H 1) C c := by
  have : T2Space F := T2Space.of_injective_continuous hi hg.continuous
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary F) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 F
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary F) := Manifold.BoundaryChart.isManifold_boundary 2 F
  have : CompactSpace ((𝓡∂ 2).boundary F) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := F) (n := ∞) (by simp)).isCompact
  have hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x => (g x).2 := contDiff_snd.contMDiff.comp hg
  obtain ⟨κ, a, ha0, ha, hκ, hκi, hκ0, hκh, hcov⟩ :=
    Manifold.exists_collar_ends (m := 1) hh h01 hb hreg
  have hη : Continuous fun y : (𝓡∂ 2).boundary F => (g y).2 :=
    hh.continuous.comp continuous_subtype_val
  have hη01 : ∀ y : (𝓡∂ 2).boundary F, (g y).2 = 0 ∨ (g y).2 = 1 := fun y => (hb y).1 y.2
  obtain ⟨H, hH, hHi, hH0, hHh, hHf, hHb, hH1⟩ :=
    Manifold.exists_isotopy_straight_ends hg hi hd hκ hκi hη hη01 ha0 ha hκh hcov
  have hH1s : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E × ℝ) ∞ (H 1) := hH.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨H, hH, hHi, hH0, hHh, hHf, fun r x hx => ?_, exists_isProlongation he hH1s (hHi 1).1
    (hHi 1).2 (fun x hx => by rw [hHh]; exact (hb x).1 hx)
    (h₀.isProductEnd (.inl ⟨rfl, rfl⟩) hg hH1s hκ hη hη01 ha0 ha hκh hcov (hHh 1) hH1)
    (h₁.isProductEnd (.inr ⟨rfl, rfl⟩) hg hH1s hκ hη hη01 ha0 ha hκh hcov (hHh 1) hH1)⟩
  have h1 := hHb r ⟨x, hx⟩
  rw [hκ0] at h1
  exact h1

end Isotopy

end Knot.OrientedSurface
