import Canon.AlgebraicTopology.KTheory.Basic

/-!
# Local coordinates of complex vector bundles

Charts of a vector bundle in terms of families of linear maps, and vector bundles from a covering
family of charts with continuous changes.

## Main definitions

* `Supplements.AlgebraClasses.LocalChart`: coordinates of a vector bundle over an open set.
* `Supplements.AlgebraClasses.ChartedFamily.toBundle`: the vector bundle of a family of vector
  spaces with charts.
-/

noncomputable section

open Bundle Topology

namespace Supplements.AlgebraClasses

section Family

variable {Z F F' : Type*} [TopologicalSpace Z] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F'] {T : Z → F →ₗ[ℂ] F'}
  {σ : Z → F} {z₀ : Z}

/-- A family of linear maps that is continuous on every vector is continuous on moving vectors. -/
theorem continuousAt_family_apply (hT : ∀ v, ContinuousAt (fun z => T z v) z₀)
    (hσ : ContinuousAt σ z₀) : ContinuousAt (fun z => T z (σ z)) z₀ := by
  have h : ContinuousAt (fun z => LinearMap.toContinuousLinearMap (T z)) z₀ :=
    continuousAt_clm_apply.2 hT
  exact h.clm_apply hσ

/-- **Left inverses.** A family of linear maps that is continuous on every vector and injective at
the limit has a continuous family of left inverses nearby. -/
theorem exists_leftInverse_family [FiniteDimensional ℂ F']
    (hT : ∀ v, ContinuousAt (fun z => T z v) z₀) (hi : Function.Injective (T z₀)) :
    ∃ R : Z → F' →L[ℂ] F, ContinuousAt R z₀ ∧ ∀ᶠ z in 𝓝 z₀, ∀ v, R z (T z v) = v := by
  obtain ⟨L, hL⟩ := (T z₀).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  have := FiniteDimensional.complete ℂ F
  let S : Z → F →L[ℂ] F := fun z => LinearMap.toContinuousLinearMap (L ∘ₗ T z)
  have hS : ContinuousAt S z₀ := continuousAt_clm_apply.2 fun v =>
    L.continuous_of_finiteDimensional.continuousAt.comp (hT v)
  have h₁ : S z₀ = ((1 : (F →L[ℂ] F)ˣ) : F →L[ℂ] F) := ContinuousLinearMap.ext fun v =>
    LinearMap.congr_fun hL v
  have h₂ : ContinuousAt (fun z => Ring.inverse (S z)) z₀ := by
    refine ContinuousAt.comp (f := S) (g := Ring.inverse) ?_ hS
    rw [h₁]
    exact NormedRing.inverse_continuousAt 1
  refine ⟨fun z => Ring.inverse (S z) ∘L LinearMap.toContinuousLinearMap L,
    h₂.clm_comp continuousAt_const, ?_⟩
  filter_upwards [hS.eventually (by rw [h₁]; exact Units.isOpen.mem_nhds ⟨1, rfl⟩)] with z hz v
  exact congrArg (fun A : F →L[ℂ] F => A v) (Ring.inverse_mul_cancel (S z) hz)

/-- A moving vector is continuous if a family of linear maps, injective at the limit, makes it so.
-/
theorem continuousAt_of_family_apply [FiniteDimensional ℂ F']
    (hT : ∀ v, ContinuousAt (fun z => T z v) z₀) (hi : Function.Injective (T z₀))
    (h : ContinuousAt (fun z => T z (σ z)) z₀) : ContinuousAt σ z₀ := by
  obtain ⟨R, hR, hl⟩ := exists_leftInverse_family hT hi
  refine (hR.clm_apply h).congr ?_
  filter_upwards [hl] with z hz using hz _

/-- Injectivity is an open condition on a continuous family of linear maps. -/
theorem eventually_injective_family [FiniteDimensional ℂ F']
    (hT : ∀ v, ContinuousAt (fun z => T z v) z₀) (hi : Function.Injective (T z₀)) :
    ∀ᶠ z in 𝓝 z₀, Function.Injective (T z) := by
  obtain ⟨R, -, hl⟩ := exists_leftInverse_family hT hi
  filter_upwards [hl] with z hz using Function.LeftInverse.injective hz

end Family

variable {X : Type} [TopologicalSpace X]

/-- A local trivialisation of a complex vector bundle with coordinates. -/
structure LocalChart (ξ : ComplexVectorBundle X) where
  /-- The open set over which the bundle is trivialised. -/
  dom : Set X
  /-- The rank there. -/
  rank : ℕ
  /-- The coordinates of a vector. -/
  coord : ∀ y, ξ.E y →ₗ[ℂ] (Fin rank → ℂ)
  /-- The vector with given coordinates. -/
  vec : ∀ y, (Fin rank → ℂ) →ₗ[ℂ] ξ.E y
  isOpen_dom : IsOpen dom
  vec_coord : ∀ y ∈ dom, ∀ v, vec y (coord y v) = v
  coord_vec : ∀ y ∈ dom, ∀ w, coord y (vec y w) = w
  continuousOn_coord : ContinuousOn (fun p : TotalSpace ℂ ξ.E => coord p.proj p.snd)
    (TotalSpace.proj ⁻¹' dom)
  continuousOn_vec : ContinuousOn
    (fun q : X × (Fin rank → ℂ) => (⟨q.1, vec q.1 q.2⟩ : TotalSpace ℂ ξ.E)) (dom ×ˢ Set.univ)

/-- Every point has local coordinates around it. -/
theorem exists_localChart (ξ : ComplexVectorBundle X) (x : X) :
    ∃ c : LocalChart ξ, x ∈ c.dom := by
  obtain ⟨F, _, _, _, U, φ, ψ, hU, hx, h₁, h₂, hφ, hψ⟩ := ξ.locallyTrivial x
  let b := (Module.finBasis ℂ F).equivFun
  have hb : Continuous b := LinearMap.continuous_of_finiteDimensional b.toLinearMap
  have hb' : Continuous b.symm := LinearMap.continuous_of_finiteDimensional b.symm.toLinearMap
  exact ⟨{
    dom := U
    rank := Module.finrank ℂ F
    coord := fun y => b.toLinearMap ∘ₗ φ y
    vec := fun y => ψ y ∘ₗ b.symm.toLinearMap
    isOpen_dom := hU
    vec_coord := fun y hy v => by simp [h₁ y hy]
    coord_vec := fun y hy w => by simp [h₂ y hy]
    continuousOn_coord := hb.comp_continuousOn (continuous_snd.comp_continuousOn hφ)
    continuousOn_vec := hψ.comp (continuous_fst.prodMk (hb'.comp continuous_snd)).continuousOn
      fun q hq => ⟨hq.1, trivial⟩ }, hx⟩

namespace LocalChart

variable {ξ : ComplexVectorBundle X} (c : LocalChart ξ) {Z : Type*} [TopologicalSpace Z] {b : Z → X}
  {s : ∀ z, ξ.E (b z)} {z₀ : Z}

/-- **Continuity in a chart**: a moving vector is continuous if its base point and its coordinates
are. -/
theorem continuousAt_iff (h : b z₀ ∈ c.dom) :
    ContinuousAt (fun z => (⟨b z, s z⟩ : TotalSpace ℂ ξ.E)) z₀ ↔
      ContinuousAt b z₀ ∧ ContinuousAt (fun z => c.coord (b z) (s z)) z₀ := by
  constructor
  · intro hs
    have hb : ContinuousAt b z₀ := ξ.continuous_proj.continuousAt.comp hs
    refine ⟨hb, ?_⟩
    exact ContinuousAt.comp (f := fun z => (⟨b z, s z⟩ : TotalSpace ℂ ξ.E))
      (g := fun p : TotalSpace ℂ ξ.E => c.coord p.proj p.snd)
      (c.continuousOn_coord.continuousAt ((c.isOpen_dom.preimage ξ.continuous_proj).mem_nhds h)) hs
  · rintro ⟨hb, hs⟩
    have h₁ : ContinuousAt (fun z => (⟨b z, c.vec (b z) (c.coord (b z) (s z))⟩ :
        TotalSpace ℂ ξ.E)) z₀ :=
      ContinuousAt.comp (f := fun z => (b z, c.coord (b z) (s z)))
        (g := fun q : X × (Fin c.rank → ℂ) => (⟨q.1, c.vec q.1 q.2⟩ : TotalSpace ℂ ξ.E))
        (c.continuousOn_vec.continuousAt ((c.isOpen_dom.prod isOpen_univ).mem_nhds ⟨h, trivial⟩))
        (hb.prodMk hs)
    refine h₁.congr ?_
    filter_upwards [hb (c.isOpen_dom.mem_nhds h)] with z hz
    exact congrArg (TotalSpace.mk (b z)) (c.vec_coord _ hz _)

/-- A vector with continuous coordinates is continuous. -/
theorem continuousAt_vec {u : Z → Fin c.rank → ℂ} (h : b z₀ ∈ c.dom) (hb : ContinuousAt b z₀)
    (hu : ContinuousAt u z₀) :
    ContinuousAt (fun z => (⟨b z, c.vec (b z) (u z)⟩ : TotalSpace ℂ ξ.E)) z₀ :=
  ContinuousAt.comp (f := fun z => (b z, u z))
    (g := fun q : X × (Fin c.rank → ℂ) => (⟨q.1, c.vec q.1 q.2⟩ : TotalSpace ℂ ξ.E))
    (c.continuousOn_vec.continuousAt ((c.isOpen_dom.prod isOpen_univ).mem_nhds ⟨h, trivial⟩))
    (hb.prodMk hu)

/-- The vectors of a chart are determined by their coordinates. -/
theorem vec_injective {y : X} (hy : y ∈ c.dom) : Function.Injective (c.vec y) :=
  Function.LeftInverse.injective (c.coord_vec y hy)

/-- The coordinates of a chart determine the vectors. -/
theorem coord_injective {y : X} (hy : y ∈ c.dom) : Function.Injective (c.coord y) :=
  Function.LeftInverse.injective (c.vec_coord y hy)

end LocalChart

/-- Local coordinates on a family of vector spaces, around every point of the base, with continuous
changes of coordinates. -/
structure ChartedFamily (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] where
  /-- The open set on which the coordinates around a point are defined. -/
  dom : X → Set X
  /-- The rank there. -/
  rank : X → ℕ
  /-- The coordinates of a vector. -/
  coord : ∀ i y, E y →ₗ[ℂ] (Fin (rank i) → ℂ)
  /-- The vector with given coordinates. -/
  vec : ∀ i y, (Fin (rank i) → ℂ) →ₗ[ℂ] E y
  isOpen_dom : ∀ i, IsOpen (dom i)
  mem_dom : ∀ i, i ∈ dom i
  vec_coord : ∀ i, ∀ y ∈ dom i, ∀ v, vec i y (coord i y v) = v
  coord_vec : ∀ i, ∀ y ∈ dom i, ∀ w, coord i y (vec i y w) = w
  continuousAt_change : ∀ i j w, ∀ y ∈ dom i ∩ dom j,
    ContinuousAt (fun y => coord j y (vec i y w)) y

namespace ChartedFamily

variable {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] (c : ChartedFamily E)

/-- The vector with given coordinates over a point of the domain of a chart. -/
def point (i : X) (q : c.dom i × (Fin (c.rank i) → ℂ)) : TotalSpace ℂ E :=
  ⟨q.1, c.vec i q.1 q.2⟩

/-- The final topology for the charts. -/
@[instance_reducible]
def totalTopology : TopologicalSpace (TotalSpace ℂ E) :=
  ⨆ i, .coinduced (c.point i) inferInstance

/-- The points of a chart are continuous. -/
theorem continuous_point (i : X) : @Continuous _ _ _ c.totalTopology (c.point i) :=
  continuous_iff_coinduced_le.2
    (le_iSup (fun i => TopologicalSpace.coinduced (c.point i) inferInstance) i)

/-- A set is open in the total space if it is open in all charts. -/
theorem isOpen_iff {V : Set (TotalSpace ℂ E)} :
    @IsOpen _ c.totalTopology V ↔ ∀ i, IsOpen (c.point i ⁻¹' V) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- The projection is continuous. -/
theorem continuous_proj :
    @Continuous _ _ c.totalTopology _ (TotalSpace.proj : TotalSpace ℂ E → X) := by
  simp only [continuous_iSup_dom, continuous_coinduced_dom]
  exact fun _ => continuous_subtype_val.comp continuous_fst

/-- The coordinates are continuous. -/
theorem continuousOn_coord (i : X) :
    @ContinuousOn _ _ c.totalTopology _ (fun p : TotalSpace ℂ E => c.coord i p.proj p.snd)
      (TotalSpace.proj ⁻¹' c.dom i) := by
  let _ := c.totalTopology
  refine (continuousOn_open_iff ((c.isOpen_dom i).preimage c.continuous_proj)).2 fun V hV => ?_
  refine c.isOpen_iff.2 fun j => isOpen_iff_mem_nhds.2 fun q hq => ?_
  have h₁ : ContinuousAt (fun q : c.dom j × (Fin (c.rank j) → ℂ) =>
      c.coord i q.1 (c.vec j q.1 q.2)) q :=
    continuousAt_family_apply (T := fun q : c.dom j × (Fin (c.rank j) → ℂ) =>
      c.coord i q.1 ∘ₗ c.vec j q.1) (fun w => ContinuousAt.comp
        (f := fun q : c.dom j × (Fin (c.rank j) → ℂ) => (q.1 : X))
        (c.continuousAt_change j i w _ ⟨q.1.2, hq.1⟩)
        (continuous_subtype_val.comp continuous_fst).continuousAt) continuousAt_snd
  exact Filter.inter_mem ((continuous_subtype_val.comp continuous_fst).continuousAt
    ((c.isOpen_dom i).mem_nhds hq.1)) (h₁ (hV.mem_nhds hq.2))

/-- The vectors with given coordinates are continuous. -/
theorem continuousOn_vec (i : X) :
    @ContinuousOn _ _ _ c.totalTopology
      (fun q : X × (Fin (c.rank i) → ℂ) => (⟨q.1, c.vec i q.1 q.2⟩ : TotalSpace ℂ E))
      (c.dom i ×ˢ Set.univ) := by
  let _ := c.totalTopology
  refine continuousOn_iff_continuous_domRestrict.2 ((c.continuous_point i).comp
    (g := c.point i) (f := fun q : ↥(c.dom i ×ˢ (Set.univ : Set (Fin (c.rank i) → ℂ))) =>
      ((⟨q.1.1, q.2.1⟩ : c.dom i), q.1.2)) ?_)
  exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)

/-- **The vector bundle of a family of vector spaces with local coordinates.** -/
def toBundle : ComplexVectorBundle X where
  E := E
  totalSpace := c.totalTopology
  continuous_proj := c.continuous_proj
  locallyTrivial x :=
    let _ := c.totalTopology
    ⟨Fin (c.rank x) → ℂ, inferInstance, inferInstance, inferInstance, c.dom x, c.coord x, c.vec x,
      c.isOpen_dom x, c.mem_dom x, c.vec_coord x, c.coord_vec x,
      c.continuous_proj.continuousOn.prodMk (c.continuousOn_coord x), c.continuousOn_vec x⟩

/-- The coordinates around a point as a chart of the bundle. -/
def localChart (i : X) : LocalChart c.toBundle where
  dom := c.dom i
  rank := c.rank i
  coord := c.coord i
  vec := c.vec i
  isOpen_dom := c.isOpen_dom i
  vec_coord := c.vec_coord i
  coord_vec := c.coord_vec i
  continuousOn_coord := c.continuousOn_coord i
  continuousOn_vec := c.continuousOn_vec i

end ChartedFamily

end Supplements.AlgebraClasses
