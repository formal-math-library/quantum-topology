/-
Diffeomorphic coloured triples of the proofs and official diffeomorphisms of triples.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.MarkLift
import Canon.Bridge.Proofs.CGP.State.ValueModification.ExtendedValue
import Canon.Bridge.Proofs.Skein.Ribbon.Isotopy
import Canon.Lemmas.CGP.Modification.HalfSpaceSphere
import Canon.Lemmas.Links2.Proofs.CGP.TripleReading
import Canon.Lemmas.Skein.RibbonSkein.Basic
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedIsotopy

/-!
# Diffeomorphisms of triples

Let a coloured triple `X` of the proofs read an official triple, in the sense of
`CGP.IsTripleReading`, for `r ≥ 2`. Then `X` is diffeomorphic to a second coloured triple `Y`
exactly when `Y` reads an official triple that is diffeomorphic to the first one by the official
notion `CGP.IsTripleDiffeomorphism`. The manifolds may differ.

A coloured triple reads more than one official triple, as it keeps the framings of the ribbons up
to homotopy only. All the official triples that it reads have isotopic ribbon graphs.

## Main results

* `Published2.Links.ColouredTriple.isDiffeomorphic_iff`
* `Published2.Links.ColouredTriple.isotopic_of_isTripleReading`
-/

open CategoryTheory Set AlgebraicTopology QuantumGroup UnrolledSl2 CGP
open scoped Manifold ContDiff
open RibbonSkein.OtherBridge (chartOfDrawing)
open Canon (EmbeddedRibbonGraph)

noncomputable section

namespace Published2.Links.ColouredTriple

attribute [local instance] CGP.Bridge.weightRibbon

section Push

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {κ : Type*} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type*}

/-- A diffeomorphism carries the graph of a drawing onto the graph of the drawing followed by the
diffeomorphism. -/
theorem isCarriedBy_mapDiffeomorph (P : RibbonGraphB.InManifold.Drawing C o)
    (R : P.diagram.Realisation) (Λ : P.diagram.graph.Labelling κ Coupon)
    (h : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hh : o.Preserves o' h) :
    EmbeddedRibbonGraph.IsCarriedBy h
      (R.embedded Λ P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty).1
      (R.embedded Λ (P.mapDiffeomorph h hh).isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty).1 := by
  have hband : ∀ ρ t, P.diagram.strand ρ (RibbonGraphB.dirParam (P.diagram.graph.dir ρ) t) ∈
      P.nhd → tangentMap (𝓡 3) (𝓡 3) h (R.band (𝓡 3) P.chart ρ t) =
        R.band (𝓡 3) (P.mapDiffeomorph h hh).chart ρ t := fun ρ t hp =>
    Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun (mfderiv_comp (I'' := 𝓡 3) _
      (h.mdifferentiable (by simp) _) ((chartOfDrawing P).mdifferentiableAt_chart hp)) _).symm)
  refine .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun i t => hband _ t ?_) (fun i t ht => hband _ t ?_)
    fun c p hp => ?_
  · exact P.support_subset_nhd (P.diagram.strand_mem_support_or _
      (Or.inl (RibbonGraphB.Diagram.Realisation.loopIndex P.diagram i).2))
  · exact P.support_subset_nhd (P.diagram.strand_mem_support_or _
      (Or.inr (RibbonGraphB.dirParam_mem_Icc ht)))
  · have hp' : p ∈ RibbonGraphB.unitSquare := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hp
    refine (congrArg h (R.coupon_eq P.isEmbeddingOn P.support_subset_nhd c hp')).trans ?_
    exact (R.coupon_eq (P.mapDiffeomorph h hh).isEmbeddingOn P.support_subset_nhd c hp').symm

/-- A graph onto which a diffeomorphism carries the graph of a drawing is that of the drawing
followed by the diffeomorphism. -/
theorem graph_mapDiffeomorph_eq (P : RibbonGraphB.InManifold.Drawing C o)
    {h : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N} (hh : o.Preserves o' h) {T : RibbonGraphB.InManifold C o'}
    (hT : P.graph.Carries h T) : (P.mapDiffeomorph h hh).graph = T :=
  (P.mapDiffeomorph_graph h hh).trans (RibbonGraphB.InManifold.ext_figure (Prod.ext
    (RibbonGraphB.InManifold.carries_iff.1 hT).1.symm
    (RibbonGraphB.InManifold.carries_iff.1 hT).2.symm))

end Push

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {X Y : Canon.ColouredTriple r}
  {T : RibbonGraphB.InManifold (WeightModuleB r)
    (Manifold.Orientation.ofOther X.manifold.orientation)}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {T₁ : RibbonGraphB.InManifold (WeightModuleB r)
    (Manifold.Orientation.ofOther Y.manifold.orientation)}
  {w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- The identity is immersive. -/
private theorem injective_differential_id {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (y : M) :
    Function.Injective (Canon.differential (𝓡 3) (𝓡 3) id y) := by
  rw [Canon.differential, mfderiv_id]
  exact fun _ _ h => h

/-- If a diffeomorphism carries one coloured triple onto another, and it carries the official triple
which the first reads onto an official triple, then the second reads that one. -/
theorem isTripleReading_of_isCarriedBy (hX : IsTripleReading X T w)
    {h : X.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.manifold.carrier}
    (hc : EmbeddedRibbonGraph.IsCarriedBy h X.graph Y.graph)
    (hω : ∀ (γ : C(Circle, ↥X.graph.imageᶜ)) (γ' : C(Circle, ↥Y.graph.imageᶜ)),
      (∀ z, (γ' z : Y.manifold.carrier) = h (γ z)) →
        Y.omega (Canon.loopHomologyClass γ') = X.omega (Canon.loopHomologyClass γ))
    (ht : IsTripleDiffeomorphism h T w T₁ w₁) : IsTripleReading Y T₁ w₁ := by
  have hi := hX.image_eq
  obtain ⟨P, R, rfl, hP, hω₀⟩ := hX
  refine ⟨P.mapDiffeomorph h ht.1, R, graph_mapDiffeomorph_eq P ht.1 ht.2.1, ?_,
    fun γ γ' hγ => ?_⟩
  · refine EmbeddedRibbonGraph.IsCarriedBy.congr (f := h ∘ id ∘ h.symm) ?_ fun x _ =>
      .of_eq (funext fun y => (h.apply_symm_apply y).symm)
    refine EmbeddedRibbonGraph.IsCarriedBy.trans (f := id ∘ h.symm)
      (contMDiff_id.comp h.symm.contMDiff) h.contMDiff
      (fun y => (h.mfderivToContinuousLinearEquiv (by simp) y).injective)
      (EmbeddedRibbonGraph.IsCarriedBy.trans h.symm.contMDiff contMDiff_id
        injective_differential_id hc.symm hP)
      (isCarriedBy_mapDiffeomorph P R _ h ht.1)
  · let δ : C(Circle, ↥X.graph.imageᶜ) :=
      ⟨fun z => ⟨h.symm (γ z), fun hz => (γ z).2
          (hc.image_eq.subset ⟨_, hz, h.apply_symm_apply _⟩)⟩,
        (h.symm.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
    let δ' : C(Circle, ↥(P.graph.support)ᶜ) :=
      ⟨fun z => ⟨δ z, fun hz => (δ z).2 (hi.superset hz)⟩,
        (continuous_subtype_val.comp δ.continuous).subtype_mk _⟩
    rw [hω δ γ fun z => (h.apply_symm_apply _).symm, hω₀ δ δ' fun _ => rfl]
    exact (ht.evalLoop_eq δ' γ' fun z => (hγ z).trans (h.apply_symm_apply _).symm).symm

omit [NeZero r] in
/-- Being diffeomorphic is transitive. -/
theorem isDiffeomorphic_trans {Z : Canon.ColouredTriple r} (h₁ : X.IsDiffeomorphic Y)
    (h₂ : Y.IsDiffeomorphic Z) : X.IsDiffeomorphic Z := by
  obtain ⟨φ, ho, hc, f, hf, hω⟩ := h₁
  obtain ⟨φ', ho', hc', f', hf', hω'⟩ := h₂
  have hcc' : EmbeddedRibbonGraph.IsCarriedBy (φ' ∘ φ) X.graph Z.graph :=
    EmbeddedRibbonGraph.IsCarriedBy.trans φ.contMDiff φ'.contMDiff
      (fun y => (φ'.mfderivToContinuousLinearEquiv (by simp) y).injective) hc hc'
  refine ⟨φ.trans φ', ho'.comp ho (φ'.mdifferentiable (by simp)) (φ.mdifferentiable (by simp)),
    hcc', f'.comp f, fun p => (hf' _).trans (congrArg φ' (hf p)), fun z => ?_⟩
  rw [Canon.singularHomologyMap_comp, hω', hω]

omit [NeZero r] in
/-- A diffeomorphism which carries the graph of one coloured triple onto that of another and keeps
the values of the class on closed curves is a diffeomorphism of triples. -/
theorem isDiffeomorphic_of_loops {h : X.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.manifold.carrier}
    (ho : Canon.IsOrientationPreserving X.manifold.orientation Y.manifold.orientation h)
    (hc : EmbeddedRibbonGraph.IsCarriedBy h X.graph Y.graph)
    (hω : ∀ (γ : C(Circle, ↥X.graph.imageᶜ)) (γ' : C(Circle, ↥Y.graph.imageᶜ)),
      (∀ z, (γ' z : Y.manifold.carrier) = h (γ z)) →
        Y.omega (Canon.loopHomologyClass γ') = X.omega (Canon.loopHomologyClass γ)) :
    X.IsDiffeomorphic Y := by
  let f : C(↥X.graph.imageᶜ, ↥Y.graph.imageᶜ) :=
    ⟨fun p => ⟨h p, fun hp => by
        rw [← hc.image_eq] at hp
        obtain ⟨x, hx, hxp⟩ := hp
        exact p.2 (h.injective hxp ▸ hx)⟩,
      (h.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hcomp : Y.omega.comp (Canon.singularHomologyMap 1 f) = X.omega := by
    refine Canon.addMonoidHom_ext_closedCurveClass fun γ => ?_
    rw [Canon.closedCurveClass_eq_loopHomologyClass]
    show Y.omega (Canon.singularHomologyMap 1 f (Canon.loopHomologyClass γ)) = _
    rw [Canon.singularHomologyMap_loopHomologyClass]
    exact hω γ (f.comp γ) fun _ => rfl
  exact ⟨h, ho, hc, f, fun _ => rfl, DFunLike.congr_fun hcomp⟩

/-- **Diffeomorphisms agree.** For `r ≥ 2`, a coloured triple which reads an official triple is
diffeomorphic to a second coloured triple exactly when the second reads an official triple that is
diffeomorphic to the first. -/
theorem isDiffeomorphic_iff (hX : IsTripleReading X T w) :
    X.IsDiffeomorphic Y ↔
      ∃ (f : X.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.manifold.carrier)
        (T₁ : RibbonGraphB.InManifold (WeightModuleB r)
          (Manifold.Orientation.ofOther Y.manifold.orientation))
        (w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
        IsTripleDiffeomorphism f T w T₁ w₁ ∧ IsTripleReading Y T₁ w₁ := by
  constructor
  · rintro ⟨h, ho, hc, f, hf, hω⟩
    have hh : (Manifold.Orientation.ofOther X.manifold.orientation).Preserves
        (Manifold.Orientation.ofOther Y.manifold.orientation) h := by
      rw [← Manifold.Orientation.preserves_toOther_iff]
      simpa [Manifold.Orientation.toOther_ofOther] using ho
    obtain ⟨ℓ, -, ht⟩ := exists_isTripleDiffeomorphism_map h hh
      (RibbonGraphB.InManifold.carries_mapDiffeomorph T h hh) (ContinuousMap.id ↥(T.support)ᶜ) w
    rw [singularCohomologyB.map_id, LinearMap.id_apply] at ht
    refine ⟨h, _, _, ht, isTripleReading_of_isCarriedBy hX hc (fun γ γ' hγ => ?_) ht⟩
    rw [← hω, Canon.singularHomologyMap_loopHomologyClass]
    exact congrArg (fun δ => Y.omega (Canon.loopHomologyClass δ))
      (ContinuousMap.ext fun z => Subtype.ext ((hγ z).trans (hf _).symm))
  · rintro ⟨f, T₁, w₁, ht, hY⟩
    have hi := hX.image_eq
    have hf := ht.1
    obtain ⟨P, R, rfl, hP, hω₀⟩ := hX
    have hT₁ : (P.mapDiffeomorph f hf).graph = T₁ := graph_mapDiffeomorph_eq P hf ht.2.1
    set E := R.embedded (weightLabelling P.diagram.colouring) (P.mapDiffeomorph f hf).isEmbeddingOn
      P.support_subset_nhd P.diagram.not_isFree_empty
    have hE : E.1.image = T₁.support := by
      rw [← hT₁]
      exact (R.image_embedded _ _ _ _).trans (P.mapDiffeomorph f hf).support_graph.symm
    obtain ⟨θ, hθ⟩ := exists_omega (X₀ := Y.manifold)
      (e := Diffeomorph.refl (𝓡 3) Y.manifold.carrier ∞) (T := T₁) (K := E.1.image)
      ((image_id _).trans hE) w₁
    let Z : Canon.ColouredTriple r := ⟨Y.manifold, E.1, E.2, θ⟩
    have hZ : IsTripleReading Z T₁ w₁ := ⟨P.mapDiffeomorph f hf, R, hT₁,
      EmbeddedRibbonGraph.isCarriedBy_id _, fun γ γ' h => hθ γ γ' h⟩
    have hXZ : X.IsDiffeomorphic Z := by
      refine isDiffeomorphic_of_loops (h := f) ?_ ?_ fun γ γ' hγ => ?_
      · simpa [Manifold.Orientation.toOther_ofOther] using
          ((Manifold.Orientation.ofOther X.manifold.orientation).preserves_toOther_iff _ f).2 hf
      · exact EmbeddedRibbonGraph.IsCarriedBy.trans (f := id) contMDiff_id f.contMDiff
          (fun y => (f.mfderivToContinuousLinearEquiv (by simp) y).injective) hP
          (isCarriedBy_mapDiffeomorph P R _ f hf)
      · let δ : C(Circle, ↥(P.graph.support)ᶜ) :=
          ⟨fun z => ⟨γ z, fun hz => (γ z).2 (hi.superset hz)⟩,
            (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
        let δ' : C(Circle, ↥(T₁.support)ᶜ) :=
          ⟨fun z => ⟨γ' z, fun hz => (γ' z).2 (hE.superset hz)⟩,
            (continuous_subtype_val.comp γ'.continuous).subtype_mk _⟩
        rw [hω₀ γ δ fun _ => rfl, ← ht.evalLoop_eq δ δ' fun z => hγ z]
        exact hθ γ' δ' fun _ => rfl
    exact isDiffeomorphic_trans hXZ (hZ.isDiffeomorphic (X₀ := Y.manifold) hY)

/-- The graph of a drawing with its official colours is carried by the identity onto that of a
second drawing when this is so for the translated colours. -/
theorem isCarriedBy_colourLabelling {o : Manifold.Orientation (𝓡 3) Y.manifold.carrier}
    (P Q : RibbonGraphB.InManifold.Drawing (WeightModuleB r) o) (R : P.diagram.Realisation)
    (S : Q.diagram.Realisation)
    (h : EmbeddedRibbonGraph.IsCarriedBy id
      (R.embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty).1
      (S.embedded (weightLabelling Q.diagram.colouring) Q.isEmbeddingOn Q.support_subset_nhd
        Q.diagram.not_isFree_empty).1) :
    EmbeddedRibbonGraph.IsCarriedBy id
      (R.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty).1
      (S.embedded Q.diagram.colourLabelling Q.isEmbeddingOn Q.support_subset_nhd
        Q.diagram.not_isFree_empty).1 := by
  obtain ⟨f₂, g₂, h₁, -, -, h₄⟩ := Canon.exists_inverse_mapColours
    (f := (Bridge.toOtherModule r).obj) (g := (Bridge.transfer r).translateCoupon)
    (Bridge.moduleEquiv r).bijective fun s t =>
      ⟨(Bridge.transfer r).translateCoupon_injective,
        (Bridge.transfer r).translateCoupon_surjective⟩
  have key : ∀ (P : RibbonGraphB.InManifold.Drawing (WeightModuleB r) o)
      (R : P.diagram.Realisation), EmbeddedRibbonGraph.IsCarriedBy id
        (R.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
          P.diagram.not_isFree_empty).1
        ((R.embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn P.support_subset_nhd
          P.diagram.not_isFree_empty).substitute f₂ g₂).1 := fun P R => by
    refine EmbeddedRibbonGraph.isCarriedBy_id_of_strandsAlong_eq ?_ ?_
    · rw [ModelBox.strandsAlong_substitute]
      refine Eq.trans ?_ (congrArg (Prod.map f₂ id '' ·)
        (ModelBox.strandsAlong_labelling (Bridge.transfer r) R _ _ _ _).symm)
      rw [image_image]
      refine Eq.symm ((image_congr (g := id) ?_).trans (image_id _))
      exact fun q _ => Prod.ext (h₁ q.1) rfl
    · rw [ModelBox.couponsAlong_substitute]
      refine Eq.trans ?_ (congrArg (Prod.map (Canon.CouponLabel.mapColours f₂ g₂) id '' ·)
        (ModelBox.couponsAlong_labelling (Bridge.transfer r) R _ _ _).symm)
      rw [image_image]
      refine Eq.symm ((image_congr (g := id) ?_).trans (image_id _))
      exact fun q _ => Prod.ext (h₄ q.1) rfl
  exact ((key P R).trans contMDiff_id contMDiff_id injective_differential_id
    h.substitute).trans contMDiff_id contMDiff_id injective_differential_id
      (EmbeddedRibbonGraph.IsCarriedBy.symm
        (φ := Diffeomorph.refl (𝓡 3) Y.manifold.carrier ∞) (key Q S))

/-- **The official ribbon graph is determined up to isotopy.** Two official triples which one
coloured triple reads have isotopic ribbon graphs. -/
theorem isotopic_of_isTripleReading
    {T T' : RibbonGraphB.InManifold (WeightModuleB r)
      (Manifold.Orientation.ofOther Y.manifold.orientation)}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsTripleReading Y T w) (h' : IsTripleReading Y T' w') :
    RibbonSkein.EmbeddedRibbonGraph.Isotopic T T' := by
  obtain ⟨P, R, rfl, hP, -⟩ := h
  obtain ⟨Q, S, rfl, hQ, -⟩ := h'
  have : Nonempty Y.manifold.carrier := ⟨P.chart 0⟩
  have hc := isCarriedBy_colourLabelling P Q R S
    (EmbeddedRibbonGraph.IsCarriedBy.trans contMDiff_id contMDiff_id injective_differential_id
      (EmbeddedRibbonGraph.IsCarriedBy.symm
        (φ := Diffeomorph.refl (𝓡 3) Y.manifold.carrier ∞) hP) hQ)
  exact RibbonSkein.OtherBridge.rel_of_isIsotopic (Relation.EqvGen.is_equivalence _)
    (fun P P' F hn hc h0 h1 hF =>
      (RibbonSkein.EmbeddedRibbonGraph.isDrawnIsotopy_iff.2
        ⟨P, P', F, hn, hc, h0, h1, hF, rfl, rfl⟩).isotopic)
    (RibbonSkein.OtherBridge.exists_isUprightIn _) hc.isIsotopic
    (RibbonSkein.OtherBridge.isPictureOf_embedded P R P.isEmbeddingOn)
    (RibbonSkein.OtherBridge.isPictureOf_embedded Q S Q.isEmbeddingOn)

end Published2.Links.ColouredTriple

end
