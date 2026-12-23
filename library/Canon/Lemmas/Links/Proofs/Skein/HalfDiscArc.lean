import Canon.Bridge.Proofs.Export.Skein.ReturningArc.HalfDisc
import Canon.Bridge.Proofs.MullerBasisProof.HalfDisc.Arc
import Canon.Lemmas.SingularHomology.PairExcision
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Models.InvarianceOfDomain.Final

/-!
# Arcs that cut off half-discs from a surface

An arc of a surface with boundary is trivial when it cuts off a half-disc.  The half-disc may
contain other arcs and closed curves of a diagram.  The closed curves in it bound discs, and the
arcs in it cut off smaller half-discs; so if one of finitely many disjoint arcs is trivial, then one
of them cuts off a half-disc that misses the others, and this one moves to the boundary without
meeting the others.

## Main definitions and results

* `IsHalfDisc ψ`: the map `ψ` of the half-plane is a chart at a boundary point.
* `IsHalfDisc.exists_innermost`: an innermost half-disc.
* `IsHalfDisc.boundsDisk`: a closed curve inside a half-disc bounds a disc.
* `IsHalfDisc.exists_homotopy`: the arc moves through the half-disc to the boundary.
-/

open Set Function Topology
open Skein Skein.HalfPlaneBoundary
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Published.Links.MullerDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- A continuous injection of an open part of the half-plane into a surface that carries boundary
points to boundary points is open. -/
theorem isOpen_image_halfPlane {ψ : EuclideanHalfSpace 2 → F} {U : Set (EuclideanHalfSpace 2)}
    (hU : IsOpen U) (hc : ContinuousOn ψ U) (hi : InjOn ψ U)
    (hb : ∀ x ∈ U, x.1 0 = 0 → ψ x ∈ (𝓡∂ 2).boundary F) : IsOpen (ψ '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  set Φ := chartAt (EuclideanHalfSpace 2) (ψ x)
  obtain ⟨V, hV, hVW⟩ := isOpen_induced_iff.1 (hc.isOpen_inter_preimage hU Φ.open_source)
  have hℓ : (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ≠ 0 := fun h0 =>
    one_ne_zero (α := ℝ) (congrArg (fun φ => φ (WithLp.toLp 2 fun _ => (1 : ℝ))) h0)
  have hsym : ∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ y 0 → ((𝓡∂ 2).symm y).1 = y := fun y hy =>
    (𝓡∂ 2).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hy)
  have hS : ∀ y ∈ V ∩ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0},
      (𝓡∂ 2).symm y ∈ U ∩ ψ ⁻¹' Φ.source := by
    rintro y ⟨hyV, hy0⟩
    rw [← hVW, mem_preimage, hsym y hy0]
    exact hyV
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y => (Φ (ψ ((𝓡∂ 2).symm y))).1
  obtain ⟨-, hf⟩ := InvarianceOfDomain.halfSpaceInterior 2 _ _ finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin (EuclideanSpace.proj 0) (EuclideanSpace.proj 0) V f hℓ hℓ hV
    (continuous_subtype_val.comp_continuousOn (Φ.continuousOn.comp (hc.comp
      (𝓡∂ 2).continuous_symm.continuousOn fun y hy => (hS y hy).1) fun y hy => (hS y hy).2))
    (fun y hy z hz e => by
      have h1 := hi (hS y hy).1 (hS z hz).1 (Φ.injOn (hS y hy).2 (hS z hz).2 (Subtype.ext e))
      rw [← hsym y hy.2, ← hsym z hz.2, h1]) fun y _ => (Φ _).2
  obtain ⟨W, hW, hWf⟩ := hf fun y hy => by
    have hy0 : 0 ≤ y 0 := (show y 0 = 0 from hy.2).ge
    have := hS y ⟨hy.1, hy0⟩
    refine (InvarianceOfDomain.isBoundaryPoint_iff_of_mem_source Φ this.2).1 (hb _ this.1 ?_)
    rw [hsym y hy0]
    exact hy.2
  have hxf : (Φ (ψ x)).1 ∈ W := by
    refine (hWf.subset ⟨x.1, ⟨?_, x.2⟩, ?_⟩).1
    · have : x ∈ Subtype.val ⁻¹' V := by
        rw [hVW]
        exact ⟨hx, mem_chart_source _ _⟩
      exact this
    · show (Φ (ψ ((𝓡∂ 2).symm ((𝓡∂ 2) x)))).1 = _
      rw [(𝓡∂ 2).left_inv]
  refine Filter.mem_of_superset ((Φ.isOpen_inter_preimage
    (hW.preimage continuous_subtype_val)).mem_nhds ⟨mem_chart_source _ _, hxf⟩) ?_
  rintro z ⟨hz, hzW⟩
  obtain ⟨y, hy, hyz⟩ := hWf.superset ⟨hzW, (Φ z).2⟩
  exact ⟨_, (hS y hy).1, Φ.injOn (hS y hy).2 hz (Subtype.ext hyz)⟩

/-! ### The region under the standard curve -/

/-- The part of the half-plane under the standard curve `4 x₀ = 1 - x₁²`. -/
def underCurve : Set (EuclideanHalfSpace 2) := {x | 4 * x.1 0 < 1 - x.1 1 ^ 2}

/-- The part of the half-plane under the standard curve, with this curve. -/
def closedUnderCurve : Set (EuclideanHalfSpace 2) := {x | 4 * x.1 0 ≤ 1 - x.1 1 ^ 2}

/-- The coordinates of the half-plane are continuous. -/
theorem continuous_coord (k : Fin 2) : Continuous fun x : EuclideanHalfSpace 2 => x.1 k :=
  (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val

/-- The region under the curve is open. -/
theorem isOpen_underCurve : IsOpen underCurve :=
  isOpen_lt (continuous_const.mul (continuous_coord 0))
    (continuous_const.sub ((continuous_coord 1).pow 2))

/-- The region under the curve and the curve make up the closed region. -/
theorem underCurve_union_cornerCurve : underCurve ∪ cornerCurve = closedUnderCurve :=
  ext fun x => (le_iff_lt_or_eq (a := 4 * x.1 0)).symm

/-- The closed region lies in the standard half-disc. -/
theorem closedUnderCurve_subset : closedUnderCurve ⊆ standardHalfDisc := by
  intro x hx k
  have h0 := x.2
  have hx' : 4 * x.1 0 ≤ 1 - x.1 1 ^ 2 := hx
  fin_cases k <;> rw [abs_le] <;> constructor <;> simp <;> nlinarith

/-- The region under the curve lies in the closed region. -/
theorem underCurve_subset : underCurve ⊆ closedUnderCurve := fun x hx =>
  le_of_lt (a := 4 * x.1 0) hx

/-- The curve lies in the closed region. -/
theorem cornerCurve_subset : cornerCurve ⊆ closedUnderCurve := fun x hx =>
  le_of_eq (a := 4 * x.1 0) hx

/-- The closed region is compact. -/
theorem isCompact_closedUnderCurve : IsCompact closedUnderCurve :=
  TwoPunctures.isCompact_standardHalfDisc.of_isClosed_subset
    (isClosed_le (continuous_const.mul (continuous_coord 0))
      (continuous_const.sub ((continuous_coord 1).pow 2))) closedUnderCurve_subset

/-- The region under the curve is contractible, being convex. -/
theorem contractibleSpace_underCurve : ContractibleSpace underCurve := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {v | 0 ≤ v 0 ∧ 4 * v 0 < 1 - v 1 ^ 2}
  have hK : Convex ℝ K := by
    rintro v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ a b ha hb hab
    refine ⟨?_, ?_⟩
    · show 0 ≤ a * v 0 + b * w 0
      positivity
    · show 4 * (a * v 0 + b * w 0) < 1 - (a * v 1 + b * w 1) ^ 2
      obtain rfl : b = 1 - a := by linarith
      rcases ha.eq_or_lt with rfl | ha'
      · simpa using hw'
      · have h1 : a * (4 * v 0) < a * (1 - v 1 ^ 2) := mul_lt_mul_of_pos_left hv' ha'
        have h2 : (1 - a) * (4 * w 0) ≤ (1 - a) * (1 - w 1 ^ 2) :=
          mul_le_mul_of_nonneg_left hw'.le hb
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (v 1 - w 1))]
  have : ContractibleSpace K := hK.contractibleSpace ⟨0, by simp [K]⟩
  let e : underCurve ≃ₜ K :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.contractibleSpace

/-! ### Half-discs -/

/-- The map `ψ` from the half-plane to a surface is a topological chart at a boundary point: it is
continuous, injective on the standard half-disc, and carries exactly the boundary points to boundary
points.  These are the charts through which `Skein.IsTrivialArc` recognises trivial arcs. -/
structure IsHalfDisc (ψ : EuclideanHalfSpace 2 → F) : Prop where
  /-- The chart is continuous. -/
  continuous : Continuous ψ
  /-- The chart is injective on the standard half-disc. -/
  injOn : InjOn ψ standardHalfDisc
  /-- Exactly the boundary points go to boundary points. -/
  mem_boundary_iff : ∀ x, ψ x ∈ (𝓡∂ 2).boundary F ↔ x.1 0 = 0

/-- A trivial arc is the standard curve of a half-disc. -/
theorem isTrivialArc_iff {α : Set F} : IsTrivialArc (𝓡∂ 2) α ↔
    ∃ ψ : EuclideanHalfSpace 2 → F, IsHalfDisc ψ ∧ ψ '' cornerCurve = α :=
  ⟨fun ⟨ψ, h₁, h₂, h₃, h⟩ => ⟨ψ, ⟨h₁, h₂, h₃⟩, h⟩, fun ⟨ψ, ⟨h₁, h₂, h₃⟩, h⟩ => ⟨ψ, h₁, h₂, h₃, h⟩⟩

namespace IsHalfDisc

variable {ψ : EuclideanHalfSpace 2 → F}

/-- The part of a half-disc under the curve is open. -/
theorem isOpen_image (h : IsHalfDisc ψ) : IsOpen (ψ '' underCurve) :=
  isOpen_image_halfPlane isOpen_underCurve h.continuous.continuousOn
    (h.injOn.mono (underCurve_subset.trans closedUnderCurve_subset))
    fun x _ hx => (h.mem_boundary_iff x).2 hx

/-- The part of a half-disc under the curve is homeomorphic to the region under the curve. -/
def homeomorph (h : IsHalfDisc ψ) : underCurve ≃ₜ ψ '' underCurve :=
  (Equiv.ofBijective (fun x : underCurve => (⟨ψ x, mem_image_of_mem ψ x.2⟩ : ψ '' underCurve))
    ⟨fun x y e => Subtype.ext (h.injOn (closedUnderCurve_subset (underCurve_subset x.2))
      (closedUnderCurve_subset (underCurve_subset y.2)) (congrArg Subtype.val e)), by
        rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩⟩).toHomeomorphOfContinuousOpen
    ((h.continuous.comp continuous_subtype_val).subtype_mk _) fun U hU => by
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
      refine isOpen_induced_iff.2 ⟨_, isOpen_image_halfPlane (ψ := ψ) (isOpen_underCurve.inter hV)
        h.continuous.continuousOn (h.injOn.mono (inter_subset_left.trans
          (underCurve_subset.trans closedUnderCurve_subset)))
        fun x _ hx => (h.mem_boundary_iff x).2 hx, ?_⟩
      ext z
      constructor
      · rintro ⟨x, ⟨hx, hxV⟩, hz⟩
        exact ⟨⟨x, hx⟩, hxV, Subtype.ext hz⟩
      · rintro ⟨x, hxV, rfl⟩
        exact ⟨x, ⟨x.2, hxV⟩, rfl⟩

/-- The part of a half-disc under the curve is contractible. -/
theorem contractibleSpace_image (h : IsHalfDisc ψ) : ContractibleSpace (ψ '' underCurve) :=
  have := contractibleSpace_underCurve
  h.homeomorph.symm.contractibleSpace

/-- A connected set that misses the curve lies under it or misses the closed region. -/
theorem subset_or_disjoint [T2Space F] (h : IsHalfDisc ψ) {K : Set F} (hK : IsPreconnected K)
    (hd : Disjoint K (ψ '' cornerCurve)) :
    K ⊆ ψ '' underCurve ∨ Disjoint K (ψ '' closedUnderCurve) := by
  rw [← underCurve_union_cornerCurve, image_union, disjoint_union_right]
  by_cases hne : (K ∩ ψ '' underCurve).Nonempty
  · refine .inl (hK.subset_of_closure_inter_subset h.isOpen_image hne ?_)
    rintro x ⟨hx, hxK⟩
    have := (isCompact_closedUnderCurve.image h.continuous).isClosed.closure_subset_iff.2
      (image_mono underCurve_subset) hx
    rw [← underCurve_union_cornerCurve, image_union] at this
    exact this.resolve_right (disjoint_left.1 hd hxK)
  · exact .inr ⟨disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne), hd⟩

/-- **An arc inside a half-disc cuts off a half-disc inside it.** -/
theorem exists_inside [T2Space F] [SecondCountableTopology F]
    (h : IsHalfDisc ψ) {g : I → F} (hg : Continuous g) (hgi : Injective g)
    (hgb : ∀ t, g t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1) (hsub : range g ⊆ ψ '' underCurve) :
    ∃ ψ' : EuclideanHalfSpace 2 → F, IsHalfDisc ψ' ∧ ψ' '' cornerCurve = range g ∧
      range ψ' ⊆ ψ '' underCurve := by
  let M : TopologicalSpace.Opens F := ⟨ψ '' underCurve, h.isOpen_image⟩
  have hbM : ∀ z : M, z ∈ (𝓡∂ 2).boundary M ↔ (z : F) ∈ (𝓡∂ 2).boundary F := fun z =>
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val
  let e : underCurve ≃ₜ M := h.homeomorph
  have : ContractibleSpace M := h.contractibleSpace_image
  -- the boundary line of the region
  obtain ⟨b, hb, hbr⟩ := Export.exists_isEmbedding_range_eq_Ioo (a := -1) (b := 1) (by norm_num)
  have hlu : ∀ s, bpt (b s) ∈ underCurve := fun s => by
    have : b s ∈ Ioo (-1 : ℝ) 1 := hbr ▸ mem_range_self s
    simp only [underCurve, mem_ofPred_eq, bpt_val_zero, bpt_val_one]
    nlinarith [this.1, this.2]
  let l : ℝ → underCurve := fun s => ⟨bpt (b s), hlu s⟩
  have hl : IsEmbedding l := by
    refine IsEmbedding.of_comp (g := fun x : underCurve => x.1.1 1) ?_
      ((continuous_coord 1).comp continuous_subtype_val) ?_
    · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
      fin_cases k
      exacts [continuous_const, hb.continuous]
    · have : (fun x : underCurve => x.1.1 1) ∘ l = b := funext fun s => bpt_val_one _
      exact this ▸ hb
  have hβ : IsEmbedding (e ∘ l) := e.isEmbedding.comp hl
  have hend : ∀ t, t = 0 ∨ t = 1 → ∃ s, ((e (l s) : M) : F) = g t := by
    intro t ht
    obtain ⟨x, hx, hxt⟩ := hsub (mem_range_self t)
    have h0 : x.1 0 = 0 := (h.mem_boundary_iff x).1 (hxt ▸ (hgb t).2 ht)
    have hx' : 4 * x.1 0 < 1 - x.1 1 ^ 2 := hx
    obtain ⟨s, hs⟩ : x.1 1 ∈ range b := by
      rw [hbr]
      constructor <;> nlinarith
    refine ⟨s, ?_⟩
    rw [← hxt, eq_bpt h0, ← hs]
    rfl
  obtain ⟨s₀, hs₀⟩ := hend 0 (.inl rfl)
  obtain ⟨s₁, hs₁⟩ := hend 1 (.inr rfl)
  let γ : Path (e (l s₀)) (e (l s₁)) :=
    { toFun := fun t => ⟨g t, hsub (mem_range_self t)⟩
      continuous_toFun := hg.subtype_mk _
      source' := Subtype.ext hs₀.symm
      target' := Subtype.ext hs₁.symm }
  let ρ : Path (e (l s₀)) (e (l s₁)) :=
    { toFun := fun t => e (l (s₀ + t * (s₁ - s₀)))
      continuous_toFun := hβ.continuous.comp (by fun_prop)
      source' := by simp
      target' := by simp }
  obtain ⟨ψ', hψ', hinj, hb', himg⟩ := isTrivialArc_of_homotopic_boundary (γ := γ) (ρ := ρ)
    (fun s t e => hgi (congrArg Subtype.val e)) (fun t => (hbM _).trans (hgb t)) hβ
    (fun s => (hbM _).2 ((h.mem_boundary_iff _).2 (bpt_val_zero _)))
    (by rintro _ ⟨t, rfl⟩; exact mem_range_self _) (SimplyConnectedSpace.paths_homotopic γ ρ)
  refine ⟨fun x => ψ' x, ⟨continuous_subtype_val.comp hψ', Subtype.val_injective.comp_injOn hinj,
    fun x => (hbM _).symm.trans (hb' x)⟩, ?_, ?_⟩
  · rw [← image_image (fun z : M => (z : F)) ψ', himg, ← range_comp]
    rfl
  · rintro _ ⟨x, rfl⟩
    exact (ψ' x).2

/-- **A simple closed curve inside a half-disc bounds a disc.** -/
theorem boundsDisk [T2Space F] [SecondCountableTopology F] (h : IsHalfDisc ψ) {C : Set F}
    (hC : Surface.IsSimpleClosedCurve C) (hsub : C ⊆ ψ '' underCurve) : Surface.BoundsDisk C := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  have := h.contractibleSpace_image
  let γ' : C(Circle, ψ '' underCurve) :=
    ⟨fun z => ⟨γ z, hsub (mem_range_self z)⟩, hγ.continuous.subtype_mk _⟩
  exact Surface.IsContractibleCurve.boundsDisk_halfSpace ⟨⟨γ, hγ.continuous⟩, hγ, rfl,
    ((id_nullhomotopic (ψ '' underCurve)).comp_left γ').comp_right
      ⟨Subtype.val, continuous_subtype_val⟩⟩

/-- **An innermost half-disc.**  If one of finitely many disjoint arcs cuts off a half-disc, then
one of them cuts off a half-disc that misses the others. -/
theorem exists_innermost [T2Space F] [SecondCountableTopology F] {m : ℕ}
    {g : Fin m → I → F} (hg : ∀ j, Continuous (g j)) (hgi : ∀ j, Injective (g j))
    (hgb : ∀ j t, g j t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1)
    (hd : Pairwise (Disjoint on fun j => range (g j))) {j : Fin m} (h : IsHalfDisc ψ)
    (hj : ψ '' cornerCurve = range (g j)) :
    ∃ (i : Fin m) (φ : EuclideanHalfSpace 2 → F), IsHalfDisc φ ∧
      φ '' cornerCurve = range (g i) ∧
      ∀ k, k ≠ i → Disjoint (range (g k)) (φ '' closedUnderCurve) := by
  classical
  induction hn : (Finset.univ.filter fun k => range (g k) ⊆ ψ '' underCurve).card using
    Nat.strong_induction_on generalizing ψ j with
  | _ n ih =>
    by_cases hne : ∃ k, range (g k) ⊆ ψ '' underCurve
    · obtain ⟨k, hk⟩ := hne
      obtain ⟨ψ', h', himg, hr⟩ := h.exists_inside (hg k) (hgi k) (hgb k) hk
      refine ih _ ?_ h' himg rfl
      rw [← hn]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨k, ?_, ?_⟩)
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact hl.trans ((image_subset_range _ _).trans hr)
      · simpa using hk
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hk'
        obtain ⟨x, hx, hxk⟩ := hk' (mem_range_self 0)
        obtain ⟨y, hy, hyk⟩ := himg.superset (mem_range_self 0)
        have hxy := h'.injOn (closedUnderCurve_subset (underCurve_subset hx))
          (closedUnderCurve_subset (cornerCurve_subset hy)) (hxk.trans hyk.symm)
        subst hxy
        exact (ne_of_lt hx) hy
    · refine ⟨j, ψ, h, hj, fun k hk => ?_⟩
      refine (h.subset_or_disjoint (isPreconnected_range (hg k)) ?_).resolve_left
        fun hk' => hne ⟨k, hk'⟩
      rw [hj]
      exact hd hk

/-- **The curve moves through the half-disc to the boundary**, its ends staying fixed. -/
theorem exists_homotopy [T2Space F] (h : IsHalfDisc ψ) {g : ℝ → F} (hg : ContinuousOn g (Icc 0 1))
    (hgψ : MapsTo g (Icc 0 1) (ψ '' cornerCurve)) :
    ∃ G : ℝ × ℝ → F, ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = g t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (1, t) ∈ (𝓡∂ 2).boundary F) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ (𝓡∂ 2).boundary F → G (u, t) = g t) ∧
      MapsTo G (Icc 0 1 ×ˢ Icc 0 1) (ψ '' closedUnderCurve) := by
  have hcc : IsCompact cornerCurve := isCompact_closedUnderCurve.of_isClosed_subset
    (isClosed_eq (continuous_const.mul (continuous_coord 0))
      (continuous_const.sub ((continuous_coord 1).pow 2))) cornerCurve_subset
  have := isCompact_iff_compactSpace.1 hcc
  have hemb : IsClosedEmbedding (cornerCurve.domRestrict ψ) :=
    (h.continuous.comp continuous_subtype_val).isClosedEmbedding fun x y e =>
      Subtype.ext (h.injOn (closedUnderCurve_subset (cornerCurve_subset x.2))
        (closedUnderCurve_subset (cornerCurve_subset y.2)) e)
  choose p hpC hp using fun t : Icc (0 : ℝ) 1 => hgψ t.2
  have hpc : Continuous fun t : Icc (0 : ℝ) 1 => (⟨p t, hpC t⟩ : cornerCurve) := by
    refine hemb.isEmbedding.isInducing.continuous_iff.2 ?_
    exact hg.domRestrict.congr fun t => (hp t).symm
  let q : ℝ → EuclideanHalfSpace 2 := fun t => p (projIcc 0 1 zero_le_one t)
  have hq : Continuous q := (continuous_subtype_val.comp hpc).comp continuous_projIcc
  let squash : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun u x =>
    ⟨!₂[max 0 (1 - u) * x.1 0, x.1 1], mul_nonneg (le_max_left _ _) x.2⟩
  have hs : Continuous fun z : ℝ × ℝ => squash z.1 (q z.2) := by
    have hv : ∀ k : Fin 2, Continuous fun z : ℝ × ℝ => (q z.2).1 k := fun k =>
      (continuous_coord k).comp (hq.comp continuous_snd)
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
    fin_cases k
    exacts [(continuous_const.max (continuous_const.sub continuous_fst)).mul (hv 0), hv 1]
  refine ⟨fun z => ψ (squash z.1 (q z.2)), (h.continuous.comp hs).continuousOn, fun t ht => ?_,
    fun t ht => (h.mem_boundary_iff _).2 (by simp [squash]), fun u hu t ht htb => ?_,
    fun z hz => mem_image_of_mem ψ ?_⟩
  · have hsq : squash 0 (q t) = q t := by
      refine Subtype.ext (PiLp.ext fun k => ?_)
      fin_cases k <;> simp [squash]
    show ψ (squash 0 (q t)) = g t
    rw [hsq]
    simp only [q, projIcc_of_mem _ ht, hp]
  · have hqt : ψ (q t) = g t := by simp only [q, projIcc_of_mem _ ht, hp]
    have h0 : (q t).1 0 = 0 := (h.mem_boundary_iff _).1 (hqt.symm ▸ htb)
    have hsq : squash u (q t) = q t := by
      refine Subtype.ext (PiLp.ext fun k => ?_)
      fin_cases k <;> simp [squash, h0]
    show ψ (squash u (q t)) = g t
    rw [hsq, hqt]
  · have h1 : 4 * (q z.2).1 0 = 1 - (q z.2).1 1 ^ 2 := hpC _
    have h0 := (q z.2).2
    have h2 : max 0 (1 - z.1) ≤ 1 := max_le zero_le_one (by linarith [hz.1.1])
    show 4 * (max 0 (1 - z.1) * (q z.2).1 0) ≤ 1 - (q z.2).1 1 ^ 2
    nlinarith

end IsHalfDisc

end Published.Links.MullerDiagram

end
