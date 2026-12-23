/-
Modifications of coloured triples are the official local modifications.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.ClassOfValues
import Canon.Bridge.Proofs.CGP.State.ValueCompatible
import Canon.Bridge.Proofs.CGP.State.ValueModification.ExtendedValue
import Canon.Bridge.Proofs.CGP.State.ValueModification.InsertedGraph
import Canon.Lemmas.Links3.Proofs.CGP.BoxCube
import Canon.Lemmas.Links3.Proofs.CGP.ModificationColours
import Canon.Lemmas.Links3.Proofs.CGP.ReadingDiffeomorphism
import Canon.Lemmas.Links3.Proofs.CGP.VerticalPicture

/-!
# Modifications of coloured triples

A modification of a coloured triple of the proofs replaces a straight strand of projective colour
in a box by two coupons joined by two strands (`Canon.ColouredTriple.IsModificationIn`).  The
official local modification (`CGP.IsProjectiveModification`) does the same with ribbon graphs drawn
in a coordinate cube of a manifold with the model of half space.  Every coloured triple reads a
ribbon graph with a class of its complement (`CGP.IsTripleReading`), and under this reading the two
notions agree up to diffeomorphism.

## Main results

* `Published3.Links.exists_isModelModification`: a modification of a coloured triple is read by a
  local modification of ribbon graphs with a class.
* `Published3.Links.exists_isModificationIn_iff_isProjectiveModification`: a coloured triple is a
  modification of another one exactly when they read an official modification.
-/

open CategoryTheory MonoidalCategory Set Function AlgebraicTopology QuantumGroup UnrolledSl2
open CGP.ModelBox RibbonSkein.OtherBridge
open scoped Manifold ContDiff
open Canon (ColouredTriple EmbeddedRibbonGraph UnrolledWeightModule CouponColour)
open Canon.ColouredTriple (modificationBox)

noncomputable section

namespace Published3.Links

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- A class of the complement of the graph of a coloured triple is a class of the complement of
a ribbon graph with the same points. -/
theorem exists_class_of_image_eq (X : ColouredTriple r)
    {T : RibbonGraphB.InManifold (WeightModuleB r)
      (Manifold.Orientation.ofOther X.manifold.orientation)} (h : X.graph.image = T.support) :
    ∃ w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      ∀ (γ : C(Circle, ↥X.graph.imageᶜ)) (γ' : C(Circle, ↥(T.support)ᶜ)),
        (∀ z, (γ' z : X.manifold.carrier) = γ z) →
          X.omega (Canon.loopHomologyClass γ) =
            singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
              (FundamentalGroup.circleLoop γ') w := by
  let j : C(↥(T.support)ᶜ, ↥X.graph.imageᶜ) :=
    ⟨fun p => ⟨p, fun hp => p.2 (h.subset hp)⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨w, hw⟩ := singularCohomologyB.exists_evalLoop_eq_hom
    (X.omega.comp (Canon.singularHomologyMap 1 j))
  refine ⟨w, fun γ γ' h => ?_⟩
  rw [hw γ', AddMonoidHom.comp_apply, Canon.singularHomologyMap_loopHomologyClass]
  exact congrArg _ (congrArg _ (ContinuousMap.ext fun z => Subtype.ext (h z).symm))

/-- **A modification of a coloured triple is read by a local modification of ribbon graphs.**  The
triple reads a ribbon graph with a class, a diffeomorphism of the manifold moves this graph to one
that is drawn as a ribbon in the box, and the modified triple reads a local modification of the
latter. -/
theorem exists_isModelModification {X : ColouredTriple r}
    {φ : EuclideanSpace ℝ (Fin 3) → X.manifold.carrier}
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier} (hG : G.numEnds = 0)
    {ω' : Canon.singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : X.IsModificationIn φ G ω') :
    ∃ (T₁ : RibbonGraphB.InManifold (WeightModuleB r)
        (Manifold.Orientation.ofOther X.manifold.orientation))
      (w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (T : RibbonGraphB.InManifold (WeightModuleB r)
        (Manifold.Orientation.ofOther X.manifold.orientation))
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (T' : RibbonGraphB.InManifold (WeightModuleB r)
        (Manifold.Orientation.ofOther X.manifold.orientation))
      (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (H : X.manifold.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.manifold.carrier),
      CGP.IsTripleReading X T₁ w₁ ∧ CGP.IsTripleDiffeomorphism H T w T₁ w₁ ∧
        CGP.IsModelModification T w T' w' ∧ CGP.IsTripleReading ⟨X.manifold, G, hG, ω'⟩ T' w' := by
  obtain ⟨P, W, α, f, g, hbox, hα, hfg, hs, hcs, hck, ⟨hG', hcomp⟩, hag⟩ := h
  obtain ⟨P₀, W₀, k, l, hkl, rfl, hds, hdc⟩ := exists_translated_coupons f g hfg
  rw [hds] at hs
  rw [hdc] at hck
  obtain ⟨f₀, g₀, hfg₀, ha, hb⟩ := exists_bigonMorphisms k l hkl
  set o := Manifold.Orientation.ofOther X.manifold.orientation
  have ho : (Manifold.Orientation.euclidean 3).Preserves o φ := by
    refine ((Manifold.Orientation.euclidean 3).preserves_toOther_iff o φ).1 ?_
    rw [Manifold.Orientation.toOther_euclidean, Manifold.Orientation.toOther_ofOther]
    exact hbox.isOrientationPreserving
  obtain ⟨ψ, hmem, hIcc, hφ⟩ := exists_boxChart_eq (fun x => hbox.isLocalDiffeomorphAt x)
    hbox.injective ho one_pos
  have hcube : CGP.ModelBox.cube ⊆ ψ.nhd := by
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    exact hIcc (show (x, y, z) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 from
      ⟨⟨hx.1, hy.1, hz.1⟩, ⟨hx.2, hy.2, hz.2⟩⟩)
  obtain ⟨S₁, S, hcS₁, hcS, hin₁, hdisj, hin, hout, hcoup⟩ := exists_pulledBack_pair k l hG
    hbox.strandsAlong_eq hbox.disjoint_coupon hs hcs hck
  subst hφ
  obtain ⟨H, hH, T, hid, hpic₁, hpart⟩ := exists_vertical ψ one_pos hmem hcube hin₁ hdisj
  -- the modified ribbon graph
  have : Nonempty X.manifold.carrier := ⟨ψ.chart 0⟩
  obtain ⟨θ, hθ⟩ := exists_isUprightIn o S₁
  obtain ⟨L, hL⟩ := exists_lift_graph_eq hθ hpic₁
  have hP : ((L.drawing hθ).mapDiffeomorph H.symm hH.diffeomorph_symm).graph = T := by
    rw [RibbonGraphB.InManifold.Drawing.mapDiffeomorph_graph, hL,
      RibbonSkein.EmbeddedRibbonGraph.mapDiffeomorph_symm_mapDiffeomorph]
  obtain ⟨T', hpic, hin', hoff⟩ := exists_inserted ψ one_pos hmem f₀ g₀ _ hP hcube hid hpart
    hpic₁ ha hb hin hout hcoup
  -- the two descriptions of the unit cube agree
  have hc : CGP.ModelBox.cube = CGP.cube := by
    ext ⟨x, y, z⟩
    first
      | (simp [CGP.ModelBox.cube, CGP.cube, RibbonGraphB.unitSquare, and_assoc] <;> tauto)
      | (simp [CGP.ModelBox.cube, CGP.cube, RibbonGraphB.unitSquare, Prod.le_def, and_assoc] <;>
          tauto)
      | (simp [CGP.ModelBox.cube, CGP.cube, Prod.le_def, and_assoc] <;> tauto)
  rw [hc] at hcube hid hpart hin' hoff
  -- the part of a figure in a set
  have hfig (A : RibbonGraphB.InManifold (WeightModuleB r) o) (s : Set X.manifold.carrier) :
      RibbonGraphB.ManifoldFigure.part A.figure s =
        ({x | x ∈ A.figure.1 ∧ x.1 ∈ s}, {c | c ∈ A.figure.2 ∧ ∃ p, c.1 p ∈ s}) := by
    refine Prod.ext (Set.ext fun _ => ?_) (Set.ext fun _ => ?_) <;>
      first
        | rfl
        | (simp [RibbonGraphB.ManifoldFigure.part, Set.Nonempty, Set.not_disjoint_iff]; done)
        | (simp [RibbonGraphB.ManifoldFigure.part, Set.Nonempty, Set.not_disjoint_iff]; tauto)
  -- the readings
  obtain ⟨hi₁, Q₁, R₁, hQ₁, hcar₁⟩ := CGP.exists_drawing_of_isPictureOf hcS₁ hpic₁
  obtain ⟨hi, Q, R, hQ, hcar⟩ := CGP.exists_drawing_of_isPictureOf hcS hpic
  obtain ⟨w₁, hw₁⟩ := exists_class_of_image_eq X hi₁
  obtain ⟨w', hw'⟩ := exists_class_of_image_eq ⟨X.manifold, G, hG, ω'⟩ hi
  have hsupp : (T.mapDiffeomorph H hH).support = H '' T.support := T.mapDiffeomorph_support H hH
  have hm : MapsTo H (T.support)ᶜ ((T.mapDiffeomorph H hH).support)ᶜ := fun x hx hx' => by
    rw [hsupp] at hx'
    exact hx ((H.injective.mem_set_image).1 hx')
  have hread : CGP.IsTripleReading ⟨X.manifold, G, hG, ω'⟩ T' w' := ⟨Q, R, hQ, hcar, hw'⟩
  obtain ⟨w, hw⟩ : ∃ w, CGP.IsTripleDiffeomorphism H T w (T.mapDiffeomorph H hH) w₁ :=
    ⟨_, hH, T.carries_mapDiffeomorph H hH, hm, rfl⟩
  refine ⟨_, w₁, T, w, T', w', H, ⟨Q₁, R₁, hQ₁, hcar₁, hw₁⟩, hw,
    ⟨P₀, W₀, α, f₀, g₀, ψ, (CGP.Bridge.projective_toOtherObj_iff _).1 hbox.projective, hα, hfg₀,
      hcube, (hfig T _).symm.trans hpart, (hfig T' _).symm.trans hin',
      (hfig T _).symm.trans (hoff.trans (hfig T' _)), ?_, hread.isCompatible_of hcomp⟩, hread⟩
  -- off the cube the classes agree
  obtain ⟨j, j', hj, hj', hjw⟩ := hag
  have hB : spaceMap (boxChart ψ one_pos hmem) '' modificationBox = ψ.chart '' CGP.cube := by
    rw [← hc]
    exact image_boxMap ψ one_pos hmem
  have hsub : ∀ x, x ∉ T.support ∪ ψ.chart '' CGP.cube →
      x ∉ X.graph.image ∪ spaceMap (boxChart ψ one_pos hmem) '' modificationBox := by
    rintro x hx (h | h)
    · obtain ⟨y, hy, hyx⟩ := hsupp.subset (hi₁.subset h)
      have hxy : y = x := H.injective (hyx.trans (hid x fun h' => hx (Or.inr h')).symm)
      exact hx (Or.inl (hxy ▸ hy))
    · exact hx (Or.inr (hB.subset h))
  let m : C(↥(T.support ∪ ψ.chart '' CGP.cube)ᶜ,
      ↥(X.graph.image ∪ spaceMap (boxChart ψ one_pos hmem) '' modificationBox)ᶜ) :=
    ⟨fun p => ⟨p, hsub p p.2⟩, continuous_subtype_val.subtype_mk _⟩
  let ι : C(↥(T.support ∪ ψ.chart '' CGP.cube)ᶜ, ↥(T.support)ᶜ) :=
    ⟨fun p => ⟨p, fun h => p.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
  let ι' : C(↥(T.support ∪ ψ.chart '' CGP.cube)ᶜ, ↥(T'.support)ᶜ) :=
    ⟨fun p => ⟨p, fun h => (j' (m p)).2 ((hj' (m p)).symm ▸ hi.superset h)⟩,
      continuous_subtype_val.subtype_mk _⟩
  refine ⟨ι, ι', fun _ => rfl, fun _ => rfl,
    singularCohomologyB.eq_of_evalLoop_circleLoop_eq fun γ => ?_⟩
  refine (singularCohomologyB.evalLoop_map ι _ _).trans
    (Eq.trans ?_ (singularCohomologyB.evalLoop_map ι' _ w').symm)
  let γ₁ : C(Circle, ↥((T.mapDiffeomorph H hH).support)ᶜ) :=
    ⟨fun z => ⟨γ z, fun h => hsub _ (γ z).2 (Or.inl (hi₁.superset h))⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  have h₁ := hw.evalLoop_eq (ι.comp γ) γ₁ fun z => (hid _ fun h => (γ z).2 (Or.inr h)).symm
  have h₂ := hw₁ (j.comp (m.comp γ)) γ₁ fun z => (hj (m (γ z))).symm
  have h₃ := hw' (j'.comp (m.comp γ)) (ι'.comp γ) fun z => (hj' (m (γ z))).symm
  have h₄ := hjw (Canon.loopHomologyClass (m.comp γ))
  rw [Canon.singularHomologyMap_loopHomologyClass, Canon.singularHomologyMap_loopHomologyClass]
    at h₄
  exact h₁.symm.trans (h₂.symm.trans (h₄.symm.trans h₃))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M] {o : Manifold.Orientation (𝓡∂ (2 + 1)) M} {X Z : ColouredTriple r}

/-- **Modifications of coloured triples are the official modifications.**  Let `M` be a manifold
with the model of half space which is diffeomorphic to the manifold of a compatible coloured triple
`X`.  Then a coloured triple `Z` is, up to diffeomorphism, a modification of `X` exactly when some
projective modification of ribbon graphs with a class in `M` starts from a triple that `X` reads and
ends at one that `Z` reads, up to diffeomorphism. -/
theorem exists_isModificationIn_iff_isProjectiveModification (hX : X.IsCompatible)
    {e : M ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ X.manifold.carrier}
    (he : o.Preserves (Manifold.Orientation.ofOther X.manifold.orientation) e) :
    (∃ (Y : ColouredTriple r) (φ : EuclideanSpace ℝ (Fin 3) → Y.manifold.carrier)
        (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
          (𝓡 3) Y.manifold.carrier) (hG : G.numEnds = 0)
        (ω' : Canon.singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      X.IsDiffeomorphic Y ∧ Y.IsModificationIn φ G ω' ∧
        ColouredTriple.IsDiffeomorphic ⟨Y.manifold, G, hG, ω'⟩ Z) ↔
    ∃ (U : RibbonGraphB.InManifold (WeightModuleB r) o)
      (u : singularCohomologyB ℤ ↥(U.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (U' : RibbonGraphB.InManifold (WeightModuleB r) o)
      (u' : singularCohomologyB ℤ ↥(U'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      CGP.IsProjectiveModification U u U' u' ∧
      (∃ (f : M ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ X.manifold.carrier)
        (T : RibbonGraphB.InManifold (WeightModuleB r)
          (Manifold.Orientation.ofOther X.manifold.orientation))
        (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
        CGP.IsTripleDiffeomorphism f U u T w ∧ CGP.IsTripleReading X T w) ∧
      ∃ (f : M ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ Z.manifold.carrier)
        (T : RibbonGraphB.InManifold (WeightModuleB r)
          (Manifold.Orientation.ofOther Z.manifold.orientation))
        (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
        CGP.IsTripleDiffeomorphism f U' u' T w ∧ CGP.IsTripleReading Z T w := by
  constructor
  · rintro ⟨Y, φ, G, hG, ω', hXY, hmod, hYZ⟩
    obtain ⟨T₁, w₁, T, w, T', w', H, hY, hH, hmod', hread⟩ := exists_isModelModification hG hmod
    obtain ⟨g, T₀, w₀, hg, hX₀⟩ := exists_isTripleReading_of_isDiffeomorphic hXY hY
    obtain ⟨g', T₀', w₀', hg', hZ₀⟩ := exists_isTripleReading_of_isDiffeomorphic hYZ.symm hread
    have hk := Manifold.Orientation.Preserves.diffeomorph_symm
      (Manifold.Orientation.Preserves.diffeomorph_trans he hg.1)
    obtain ⟨ℓ, -, hℓ⟩ := CGP.exists_isTripleDiffeomorphism_map _ hk
      (RibbonGraphB.InManifold.carries_mapDiffeomorph T _ hk) (ContinuousMap.id ↥(T.support)ᶜ) w
    rw [singularCohomologyB.map_id, LinearMap.id_apply] at hℓ
    obtain ⟨U', u', hU, hU'⟩ := hℓ.symm.exists_isProjectiveModification_of_isModelModification hmod'
    exact ⟨_, _, U', u', hU, ⟨_, T₀, w₀, isTripleDiffeomorphism_trans
      (isTripleDiffeomorphism_trans hℓ.symm hH) hg.symm, hX₀⟩,
      _, T₀', w₀', isTripleDiffeomorphism_trans hU' hg'.symm, hZ₀⟩
  · rintro ⟨U, u, U', u', hmod, ⟨f, T, w, hf, hX₀⟩, f', T', w', hf', hZ₀⟩
    obtain ⟨T₁, w₁, hmod', hf₁⟩ := hf.exists_isModelModification hmod
    obtain ⟨G₀, hG₀, θ₀, G₁, hG₁, θ₁, G, hG, ω', hread₀, -, hdiff, hloc, hread⟩ :=
      CGP.exists_isLocalModification_reading (X₀ := X.manifold) (hX₀.imp fun P ⟨_, hP, _⟩ => hP)
        (hX₀.isCompatible_of hX) hmod'
    obtain ⟨φ, hφ⟩ := ColouredTriple.isLocalModification_iff.1 hloc
    have : Nonempty X.manifold.carrier := ⟨φ 0⟩
    exact ⟨⟨X.manifold, G₁, hG₁, θ₁⟩, φ, G, hG, ω',
      isDiffeomorphic_trans (hX₀.isDiffeomorphic hread₀) hdiff, hφ,
      isDiffeomorphic_of_isTripleDiffeomorphism hread hZ₀
        (isTripleDiffeomorphism_trans hf₁.symm hf')⟩

end Published3.Links

end
