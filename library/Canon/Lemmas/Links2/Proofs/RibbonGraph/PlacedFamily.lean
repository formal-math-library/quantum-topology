/-
Smooth families of placed ribbon graphs in the proofs and isotopies of ribbon graphs.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.IsotopyStep
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Placement

/-!
# Families of placed ribbon graphs

To compare a ribbon graph of space with a moved one, the proofs place the pieces of the graph at
every time of the unit interval: the cores and framings of the ribbons and the squares of the
coupons. Such a `Canon.Skein.RibbonLinking.PlacedFamily` moves them with continuous first
derivatives. The smooth families of placements of graphs without free ends are the official
isotopies of ribbon graphs in space.

## Main statements

* `Published2.Links.RibbonGraph.isotopic_iff_exists_placedFamily`: two ribbon graphs are isotopic
  exactly when a smooth family of placements leads from the one to the other.
-/

universe u v

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (TangleEnd ClosedEmbeddedRibbonGraph CouponColour)
open Canon.Skein (RibbonPicture)
open Canon.Skein.RibbonLinking Canon.Skein.RibbonTangle
open RibbonSkein.OtherBridge

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {T : Tangle κ Coupon}

/-- The pieces of a family of placements depend smoothly on the time and on their parameters, and
its circles have period one. -/
structure IsSmoothFamily (F : PlacedFamily T) : Prop where
  core : ∀ e, ContDiffOn ℝ ∞ (uncurry fun σ => (F.at' σ).core e) (univ ×ˢ T.domain e)
  frame : ∀ e, ContDiffOn ℝ ∞ (uncurry fun σ => (F.at' σ).frame e) (univ ×ˢ T.domain e)
  square : ∀ c, ContDiff ℝ ∞ (uncurry fun σ => (F.at' σ).square c)
  periodic_core : ∀ i σ, Periodic ((F.at' σ).core (.inl i)) 1
  periodic_frame : ∀ i σ, Periodic ((F.at' σ).frame (.inl i)) 1

variable {F : PlacedFamily T}

/-- The placements of a smooth family are smooth. -/
theorem IsSmoothFamily.isSmoothPlacement (h : IsSmoothFamily F) (σ : ℝ) :
    IsSmoothPlacement (F.at' σ) where
  core e := (h.core e).comp (contDiff_prodMk_right σ).contDiffOn fun _ ht => ⟨mem_univ _, ht⟩
  frame e := (h.frame e).comp (contDiff_prodMk_right σ).contDiffOn fun _ ht => ⟨mem_univ _, ht⟩
  square c := (h.square c).comp (contDiff_prodMk_right σ)
  periodic_core i := h.periodic_core i σ
  periodic_frame i := h.periodic_frame i σ

/-- The closed ribbon graph of a smooth family at a time. -/
def placedMember (hT : T.numEnds = 0) (h : IsSmoothFamily F) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space :=
  ⟨placedGraph hT (h.isSmoothPlacement σ) (F.embedded σ hσ) (F.attached σ hσ), hT⟩

/-- The ribbon `e` of a family of placements at a time, with its framing. -/
private def band (F : PlacedFamily T) (e : T.Strand) (σ t : ℝ) : TangentBundle (𝓡 3) Space :=
  ⟨(F.at' σ).core e t, (F.at' σ).frame e t⟩

/-- The graphs of a smooth family of placements at the times `0` and `1` are one step of isotopy
apart. -/
theorem isotopyStep_placedMember (hT : T.numEnds = 0) (h : IsSmoothFamily F) :
    (placedMember hT h (left_mem_Icc.2 zero_le_one)).IsotopyStep
      (placedMember hT h (right_mem_Icc.2 zero_le_one)) := by
  let ρ := Real.smoothTransition
  have hρ (s : ℝ) : ρ s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have h0 : ρ 0 = 0 := Real.smoothTransition.zero
  have h1 : ρ 1 = 1 := Real.smoothTransition.one
  have hρ' : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff
  have hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => (ρ p.1, p.2) :=
    (hρ'.comp contDiff_fst).prodMk contDiff_snd
  have hb (e : T.Strand) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞
      (fun p : ℝ × ℝ => band F e (ρ p.1) p.2) (univ ×ˢ T.domain e) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (n := ∞)).comp_contMDiffOn (contMDiffOn_iff_contDiffOn.2
        (ContDiffOn.prodMk ((h.core e).comp hm.contDiffOn fun p hp => ⟨mem_univ _, hp.2⟩)
          ((h.frame e).comp hm.contDiffOn fun p hp => ⟨mem_univ _, hp.2⟩)) :
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∞ _ _)
  refine ⟨fun i p => band F (.inl i) (ρ p.1) p.2, fun i p => band F (.inr i) (ρ p.1) p.2,
    fun c p => (F.at' (ρ p.1)).square c p.2,
    fun i => contMDiffOn_univ.1 ((hb (.inl i)).mono fun _ _ => ⟨mem_univ _, mem_univ _⟩),
    fun i => hb (.inr i), fun c => ((h.square c).comp
      ((hρ'.comp contDiff_fst).prodMk contDiff_snd)).contMDiff,
    fun s => ⟨placedMember hT h (hρ s), .refl _, .refl _, .refl _, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun i t => congrArg (band F (.inl i) · t) h0, fun i t _ => congrArg (band F (.inr i) · t) h0,
    fun c q _ => congrArg (fun σ => (F.at' σ).square c q) h0,
    .refl _, .refl _, .refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i t => (congrArg (band F (.inl i) · t) h1).symm,
    fun i t _ => (congrArg (band F (.inr i) · t) h1).symm,
    fun c q _ => (congrArg (fun σ => (F.at' σ).square c q) h1).symm⟩

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

section Step

variable {S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) Space} (G : StepFamily S)

/-- The placements of the pieces of a step of isotopy. -/
def stepPlacement (σ : ℝ) : Placement S.1 :=
  let Q := ownPlacement (G.member σ).1
  ⟨Q.core, Q.frame, Q.square⟩

/-- The placements have the pictures of the graphs of the step. -/
theorem placementPicture_stepPlacement (σ : ℝ) :
    placementPicture (stepPlacement G σ) = RibbonPicture.ofGraph (G.member σ).1 :=
  placementPicture_ownPlacement (G.member σ).1

/-- The placements of the graphs of a step of isotopy are embedded. -/
theorem stepPlacement_isEmbedded (σ : ℝ) : (stepPlacement G σ).IsEmbedded :=
  let h := ownPlacement_isEmbedded (T := (G.member σ).1)
  ⟨h.smooth_core, h.smooth_square, h.independent, h.periodic, h.injective_squareDeriv,
    h.injOn_square, h.core_eq, h.core_eq_square⟩

/-- The placements of the graphs of a step of isotopy are attached. -/
theorem stepPlacement_isAttached (σ : ℝ) : (stepPlacement G σ).IsAttached := fun i b x hx =>
  let h := ownPlacement_isAttached (T := (G.member σ).1) i b x hx
  ⟨h.colour, h.arrives, h.position, h.directions⟩

/-- The cores of a step of isotopy and their framings are smooth. -/
theorem contDiffOn_stepPlacement (e : S.1.Strand) :
    ContDiffOn ℝ ∞ (uncurry fun σ => (stepPlacement G σ).core e) (univ ×ˢ S.1.domain e) ∧
      ContDiffOn ℝ ∞ (uncurry fun σ => (stepPlacement G σ).frame e) (univ ×ˢ S.1.domain e) := by
  have h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (fun p : ℝ × ℝ => (G.member p.1).1.band e p.2)
      (univ ×ˢ S.1.domain e) := by
    rcases e with i | i
    exacts [(G.smooth_loop i).contMDiffOn, G.smooth_edge i]
  exact ⟨contMDiffOn_iff_contDiffOn.1
      ((Bundle.contMDiff_proj (TangentSpace (𝓡 3) : Space → Type _)).comp_contMDiffOn h),
    contMDiffOn_iff_contDiffOn.1
      ((contMDiff_snd_tangentBundle_modelSpace Space (𝓡 3)).comp_contMDiffOn h)⟩

/-- The family of placements of a step of isotopy. -/
def stepPlacedFamily : PlacedFamily S.1 where
  at' := stepPlacement G
  smooth_core e := ((contDiffOn_stepPlacement G e).1.of_le (by simp)).mono
    (prod_mono subset_rfl (unit_subset_domain S.1 e))
  continuous_frame e := (contDiffOn_stepPlacement G e).2.continuousOn.mono
    (prod_mono subset_rfl (unit_subset_domain S.1 e))
  smooth_square c := ((contMDiff_iff_contDiff.1 (G.smooth_coupon c)).of_le (by simp)).contDiffOn
  embedded σ _ := stepPlacement_isEmbedded G σ
  attached σ _ := stepPlacement_isAttached G σ

/-- The family of placements of a step of isotopy is smooth. -/
theorem isSmoothFamily_stepPlacedFamily : IsSmoothFamily (stepPlacedFamily G) where
  core e := (contDiffOn_stepPlacement G e).1
  frame e := (contDiffOn_stepPlacement G e).2
  square c := contMDiff_iff_contDiff.1 (G.smooth_coupon c)
  periodic_core i σ := periodic_curve (G.member σ).1 i
  periodic_frame i σ := periodic_framing (G.member σ).1 i

end Step

/-- **Smooth families of placements are isotopies of ribbon graphs**: two ribbon graphs in space are
isotopic exactly when a smooth family of placements of a graph without free ends has the picture of
the one at the time `0` and of the other at the time `1`. -/
theorem isotopic_iff_exists_placedFamily
    {X X' : RibbonGraphB.InManifold V (Manifold.Orientation.euclidean 3)} :
    RibbonSkein.EmbeddedRibbonGraph.Isotopic X X' ↔
      ∃ (T : Tangle V (CouponColour V)) (F : PlacedFamily T), T.numEnds = 0 ∧ IsSmoothFamily F ∧
        HasPicture X (placementPicture (F.at' 0)) ∧
        HasPicture X' (placementPicture (F.at' 1)) := by
  constructor
  · intro h
    obtain ⟨S, hS⟩ := exists_graph_isPictureOf X
    obtain ⟨S', hS'⟩ := exists_graph_isPictureOf X'
    obtain ⟨loop, edge, coupon, hl, he, hc, hg, hl0, he0, hc0, h1⟩ :=
      (isotopyStep_iff_isotopic_space hS hS').2 h
    let G : StepFamily S := ⟨loop, edge, coupon, hl, he, hc, hg, hl0, he0, hc0⟩
    refine ⟨S.1, stepPlacedFamily G, S.2, isSmoothFamily_stepPlacedFamily G, ?_, ?_⟩
    · show HasPicture X (placementPicture (stepPlacement G 0))
      rw [placementPicture_stepPlacement, hasPicture_ofGraph_iff]
      exact hS.of_hasPieces G.hasPieces_member_zero
    · show HasPicture X' (placementPicture (stepPlacement G 1))
      rw [placementPicture_stepPlacement, hasPicture_ofGraph_iff]
      exact hS'.of_hasPieces (G.hasPieces_of_time h1).symm
  · rintro ⟨T, F, hT, hF, h0, h1⟩
    rw [← ofGraph_placedGraph hT (hF.isSmoothPlacement _) (F.embedded _ ⟨le_rfl, zero_le_one⟩)
      (F.attached _ ⟨le_rfl, zero_le_one⟩)] at h0
    rw [← ofGraph_placedGraph hT (hF.isSmoothPlacement _) (F.embedded _ ⟨zero_le_one, le_rfl⟩)
      (F.attached _ ⟨zero_le_one, le_rfl⟩)] at h1
    exact (isotopyStep_iff_isotopic_space
      ((hasPicture_ofGraph_iff (G := placedMember hT hF ⟨le_rfl, zero_le_one⟩)).1 h0)
      ((hasPicture_ofGraph_iff (G := placedMember hT hF ⟨zero_le_one, le_rfl⟩)).1 h1)).1
      (isotopyStep_placedMember hT hF)

end Published2.Links.RibbonGraph
