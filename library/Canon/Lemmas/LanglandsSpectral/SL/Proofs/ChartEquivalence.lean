import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.TrivialisingCone
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Model
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.LocallyAffine
import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.LocalRigidification
import Canon.Lemmas.InfinityCat.PathReplacementEquivalence

/-!
# Maps of stacks that are equivalences on the relation of a chart

Let `g : S ⟶ W` be a map of derived stacks and `x` a point of `S`.  The slice under `x` is the
chart of `x`, and its fibre product with itself over `S` is the relation of the chart.  Suppose
that every point of `S` receives étale locally an arrow from `x`, and every point of `W` one from
the image of `x`.  If `g` induces an equivalence of relations over animated algebras, it is an
equivalence.

For a left fibration `g` this is proved in two steps: the chart of `S` maps to the base change of
that of `W` along `g` by a trivial fibration, as this is so locally, and so the fibres of `g` are
contractible locally on `W`.

## Main results

* `LanglandsSpectral.AltSlices.leftFibrations_pullbackMap`,
  `LanglandsSpectral.AltSlices.trivialFibrations_pullbackMap`: maps of relations.
* `LanglandsSpectral.exists_descentCone_edge`: cones over whose bases a point is reached.
* `LanglandsSpectral.isEquivalenceOver_of_chartRelation`: the criterion.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace LanglandsSpectral.AltSlices

open InfinityCat.altSlice

variable {T C D : SSet.{u}}

/-- Postcompositions of slices compose. -/
theorem postcomp_trans {K : SSet.{u}} (F : T ⟶ C) (G : C ⟶ D) {p : K ⟶ T} {p' : K ⟶ C}
    {p'' : K ⟶ D} (h : p ≫ F = p') (h' : p' ≫ G = p'') :
    postcomp F h ≫ postcomp G h' = postcomp (F ≫ G) (by rw [← Category.assoc, h, h']) := by
  ext n s
  exact altSlice.obj_ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The map of the relations of slices induced by a map. -/
abbrev pullbackMap (π : T ⟶ C) {p : (Δ[0] : SSet.{u}) ⟶ T} {p' : (Δ[0] : SSet.{u}) ⟶ C}
    (hp : p ≫ π = p') : pullback (forget p) (forget p) ⟶ pullback (forget p') (forget p') :=
  pullback.map _ _ _ _ (postcomp π hp) (postcomp π hp) π (postcomp_forget π hp).symm
    (postcomp_forget π hp).symm

variable {π : T ⟶ C} {p : (Δ[0] : SSet.{u}) ⟶ T} {p' : (Δ[0] : SSet.{u}) ⟶ C} (hp : p ≫ π = p')

/-- The map of relations is a base change of the map from the slice to the base change of the
slice of its image, followed by a trivial fibration. -/
theorem exists_pullbackMap_factor (hπ : leftFibrations π) :
    ∃ (Z : SSet.{u}) (h : pullback (forget p) (forget p) ⟶ Z)
      (t : Z ⟶ pullback (forget p') (forget p')) (z : Z ⟶ pullback (forget p') π),
      IsPullback (pullback.fst (forget p) (forget p)) h
          (pullback.lift (postcomp π hp) (forget p) (postcomp_forget π hp)) z ∧
        leftFibrations h ∧ trivialFibrations t ∧ h ≫ t = pullbackMap π hp ∧
        ∀ (y : (pullback (forget p') π : SSet.{u}) _⦋0⦌) (v : (altSlice p) _⦋0⦌),
          (forget p).app _ v = (pullback.snd (forget p') π).app _ y →
            ∃ w : Z _⦋0⦌, z.app _ w = y := by
  subst hp
  obtain ⟨x, rfl⟩ : ∃ x, p = SSet.const x :=
    ⟨yonedaEquiv p, yonedaEquiv.injective (yonedaEquiv_const _).symm⟩
  let σ := forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ T)
  let σ' := forget ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ T) ≫ π)
  let P := pullback σ' π
  let pr : P ⟶ T := pullback.snd σ' π
  let h₀ : altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ T) ⟶ P :=
    pullback.lift (postcomp π rfl) σ (postcomp_forget π rfl)
  let pc : altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ T) ⟶ _ :=
    postcomp π (rfl : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ T) ≫ π = _)
  let h : pullback σ σ ⟶ pullback pr σ :=
    pullback.lift (pullback.fst σ σ ≫ h₀) (pullback.snd σ σ)
      (by rw [Category.assoc, pullback.lift_snd, pullback.condition])
  let z : pullback pr σ ⟶ P := pullback.fst pr σ
  let t : pullback pr σ ⟶ pullback σ' σ' :=
    pullback.lift (z ≫ pullback.fst σ' π) (pullback.snd pr σ ≫ pc) (by
      rw [Category.assoc, pullback.condition, Category.assoc, postcomp_forget,
        pullback.condition_assoc])
  have sq : IsPullback (pullback.fst σ σ) h h₀ z := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback pr σ)
    rw [pullback.lift_snd, show h₀ ≫ pr = σ from pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback σ σ
  have st : IsPullback (pullback.snd pr σ) t pc (pullback.snd σ' σ') := by
    refine (IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback σ' σ')).flip
    rw [pullback.lift_fst, postcomp_forget]
    exact (IsPullback.of_hasPullback pr σ).paste_horiz (IsPullback.of_hasPullback σ' π)
  refine ⟨pullback pr σ, h, t, z, sq,
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq
      (leftFibrations_postcomp_apex hπ _),
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) st
      (trivialFibrations_postcomp_vertex hπ x rfl), ?_, fun y v hv => ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
        pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd]
  · refine ⟨yonedaEquiv (pullback.lift (SSet.const y) (SSet.const v)
      (by rw [SSet.const_comp, SSet.const_comp, hv])), ?_⟩
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, yonedaEquiv_const]

/-- Along a left fibration the map of relations is a left fibration. -/
theorem leftFibrations_pullbackMap (hπ : leftFibrations π) :
    leftFibrations (pullbackMap π hp) := by
  obtain ⟨_, h, t, _, -, hh, ht, e, -⟩ := exists_pullbackMap_factor hp hπ
  rw [← e]
  exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hh
    (leftFibrations.of_rlp_monomorphisms ht)

/-- Along a trivial fibration the map of relations is a trivial fibration. -/
theorem trivialFibrations_pullbackMap (hπ : trivialFibrations π) :
    trivialFibrations (pullbackMap π hp) := by
  have hπ' : leftFibrations π := leftFibrations.of_rlp_monomorphisms hπ
  obtain ⟨_, h, t, _, sq, -, ht, e, -⟩ := exists_pullbackMap_factor hp hπ'
  rw [← e]
  refine MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u}).rlp _ _
    (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) sq ?_) ht
  subst hp
  obtain ⟨x, rfl⟩ : ∃ x, p = SSet.const x :=
    ⟨yonedaEquiv p, yonedaEquiv.injective (yonedaEquiv_const _).symm⟩
  refine SSet.trivialFibrations_of_comp (leftFibrations_postcomp_apex hπ' _)
    (MorphismProperty.pullback_fst (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) _ _ hπ) ?_
  rw [pullback.lift_fst]
  exact trivialFibrations_postcomp_vertex hπ' x rfl

end LanglandsSpectral.AltSlices

namespace LanglandsSpectral

open DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A point with an edge along a covering to one that receives an edge from `x` is the apex of a
descent cone over whose base every point receives an edge from `x`. -/
theorem exists_descentCone_edge (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : leftFibrations W.hom)
    {x w y : W.left _⦋0⦌} (e : SSet.Edge w y) (he : W.hom.app _ e.edge ∈ etaleCoverings k)
    (o : SSet.Edge x y) :
    ∃ (c : DescentCone k) (b : c.cone ⟶ W) (t : c.cone.left _⦋0⦌),
      SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ _) ∧ b.left.app _ t = w ∧
        ∀ s, Nonempty (SSet.Edge x ((c.inclusion.left ≫ b.left).app _ s)) := by
  have := animatedAlgebras.quasicategory k
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  obtain ⟨b', f', X, u, r, hf', hX, hu, ⟨σ⟩⟩ := exists_conerve_augmentation hT (e.map W.hom) he
  let t : (nerve (AsSmall.{u + 1} AugmentedSimplexCategory) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (AsSmall.up.obj WithInitial.star)
  have ht : SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ _) := by
    rw [show t = ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star) from
      nerveEquiv.injective rfl]
    exact leftAnodyne_const_asSmall WithInitial.starInitial
  have := ht W.hom hW
  have sq : CommSq (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ W.left) (SSet.const t) W.hom X :=
    ⟨by rw [SSet.const_comp, SSet.const_comp, ← (InfinityCat.augmentationEdge.map X).src_eq, ← hu,
      u.src_eq]⟩
  have hlt : sq.lift.app _ t = w := by
    have h := congrArg SSet.yonedaEquiv sq.fac_left
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    exact h
  refine ⟨.inr ⟨_, b', ⟨f', hf'.1, hf'.2⟩, X, hX⟩, Over.homMk sq.lift sq.fac_right, t, ht, hlt,
    fun s => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, s = ComposableArrows.mk₀ j := ⟨_, ComposableArrows.ext₀ rfl⟩
  let aug := InfinityCat.augmentationEdge.map sq.lift
  obtain ⟨d, -⟩ := hW.exists_edge_over_compStruct e
    (SSet.Edge.mk aug.edge (aug.src_eq.trans hlt) aug.tgt_eq) σ rfl
    ((ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op ⦋1⦌)) _).trans hu.symm)
  obtain ⟨g, -⟩ := InfinityCat.exists_compStruct o d
  let m : (AsSmall.up.obj (WithInitial.of ⦋0⦌) : AsSmall.{u + 1} AugmentedSimplexCategory) ⟶
      AsSmall.up.obj (WithInitial.of (AsSmall.down.obj j)) :=
    AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ (AsSmall.down.obj j) 0))
  obtain ⟨g', -⟩ := InfinityCat.exists_compStruct g ((nerve.edgeMk m).map sq.lift)
  exact ⟨g'.ofEq rfl (congrArg (sq.lift.app (op ⦋0⦌)) (nerveEquiv.injective rfl :
    nerveEquiv.symm _ = (cosimplicialInclusion.{u}).app (op ⦋0⦌) (ComposableArrows.mk₀ j)))⟩

omit [Algebra ℚ k] in
/-- A derived stack is local along the cones of descent. -/
theorem restricts_of_isDerivedStack {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hW : IsDerivedStack W) (c : DescentCone k) : Restricts c.inclusion W :=
  (isLocalAlong_iff_restricts c.inclusion hW.1).1 ((isDerivedStack_iff hW.1).1 hW c)

/-- The slice under a point of a derived stack is a derived stack. -/
theorem isDerivedStack_altSlice (hT : InfinityCat.IsEquivalence (toAnimated k))
    {D : Over (animatedAlgebras k : SSet.{u + 1})} (hD : IsDerivedStack D)
    (p : (Δ[0] : SSet.{u + 1}) ⟶ D.left) :
    IsDerivedStack (Over.mk (altSlice.forget p ≫ D.hom)) := by
  obtain ⟨z, rfl⟩ : ∃ z, p = SSet.const z :=
    ⟨yonedaEquiv p, yonedaEquiv.injective (yonedaEquiv_const _).symm⟩
  have hz : (SSet.const z : Δ[0] ⟶ D.left) ≫ D.hom = SSet.const (D.hom.app _ z) :=
    SSet.const_comp _ _
  let r : Over.mk (altSlice.forget (SSet.const z : Δ[0] ⟶ D.left) ≫ D.hom) ⟶
      (Prestack.Spec (D.hom.app _ z)).obj :=
    Over.homMk (altSlice.postcomp D.hom hz) (altSlice.postcomp_forget D.hom hz)
  exact isDerivedStack_of_rlp r (altSlice.trivialFibrations_postcomp_vertex hD.1 z hz)
    (Prestack.isDerivedStack_spec hT _)

variable {S W : Over (animatedAlgebras k : SSet.{u + 1})}

/-- A left fibration of derived stacks that is an equivalence on the relation of a chart reached
locally on both sides is a trivial fibration. -/
theorem rlp_monomorphisms_of_chartRelation (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hS : IsDerivedStack S) (hW : IsDerivedStack W) (g : S ⟶ W) (hg : leftFibrations g.left)
    (x : S.left _⦋0⦌) {x' : (Δ[0] : SSet.{u + 1}) ⟶ W.left} (hx : SSet.const x ≫ g.left = x')
    (hcovS : ∀ s, ∃ (y : S.left _⦋0⦌) (e : SSet.Edge s y),
      S.hom.app _ e.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge x y))
    (hcovW : ∀ w, ∃ (y : W.left _⦋0⦌) (e : SSet.Edge w y),
      W.hom.app _ e.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge (g.left.app _ x) y))
    (hrel : IsEquivalenceOver
      (pullback.fst (altSlice.forget (SSet.const x : Δ[0] ⟶ S.left))
          (altSlice.forget (SSet.const x : Δ[0] ⟶ S.left)) ≫ altSlice.forget _ ≫ S.hom)
      (pullback.fst (altSlice.forget x') (altSlice.forget x') ≫ altSlice.forget x' ≫ W.hom)
      (AltSlices.pullbackMap g.left hx)) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp g.left := by
  subst hx
  have := animatedAlgebras.quasicategory k
  have := hS.1.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  have := hW.1.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  let σ := altSlice.forget (SSet.const x : Δ[0] ⟶ S.left)
  let σ' := altSlice.forget ((SSet.const x : Δ[0] ⟶ S.left) ≫ g.left)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσ' : leftFibrations σ' := altSlice.leftFibrations_forget _
  -- a point that receives an edge from a vertex lifts to its slice
  have hlift : ∀ {Y : SSet.{u + 1}} [Quasicategory Y] {a b : Y _⦋0⦌}, SSet.Edge a b →
      ∃ v : (altSlice (SSet.const a : Δ[0] ⟶ Y)) _⦋0⦌,
        (altSlice.forget (SSet.const a : Δ[0] ⟶ Y)).app _ v = b := fun {Y} _ {a b} o => by
    obtain ⟨l₀, -, hl₀⟩ := exists_slice_vertex a
    obtain ⟨v, -, hv, -⟩ := leftFibrations.exists_edge_lift
      (altSlice.leftFibrations_forget (SSet.const a : Δ[0] ⟶ Y)) l₀ (o.ofEq hl₀.symm rfl)
    exact ⟨v, hv⟩
  obtain ⟨Z, h, t, z, sq, hh, ht, e, hz⟩ :=
    AltSlices.exists_pullbackMap_factor (rfl : SSet.const x ≫ g.left = _) hg
  have hh' : trivialFibrations h := by
    refine SSet.trivialFibrations_of_comp hh ht ?_
    rw [e]
    refine pathFibreProduct.rlp_monomorphisms_of_isEquivalenceOver
      (AltSlices.leftFibrations_pullbackMap _ hg) ?_ hrel
    exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ hσ')
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hσ' hW.1)
  -- the chart maps to the base change of that of the image by a trivial fibration
  let P : Over (animatedAlgebras k) := Over.mk (pullback.snd σ' g.left ≫ g.left ≫ W.hom)
  let L : Over (animatedAlgebras k) := Over.mk (σ ≫ S.hom)
  have hSg : g.left ≫ W.hom = S.hom := Over.w g
  have hP : IsDerivedStack P :=
    isDerivedStack_pullback (Over.homMk σ' rfl : Over.mk (σ' ≫ W.hom) ⟶ W) hσ'
      (isDerivedStack_altSlice hT hW _) hW g.left hg (by rw [hSg]; exact hS)
  have hL : IsDerivedStack L := isDerivedStack_altSlice hT hS _
  let f : L ⟶ P := Over.homMk (pullback.lift (altSlice.postcomp g.left rfl) σ
    (altSlice.postcomp_forget g.left rfl)) (by
      change pullback.lift _ σ _ ≫ pullback.snd σ' g.left ≫ g.left ≫ W.hom = σ ≫ S.hom
      rw [pullback.lift_snd_assoc, hSg])
  have hf : leftFibrations f.left := altSlice.leftFibrations_postcomp_apex hg _
  have hfrlp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp f.left := by
    refine leftFibrations.rlp_monomorphisms_of_locally hL.1 hP.1 f hf fun q => ?_
    obtain ⟨y, d, hd, ⟨o⟩⟩ := hcovS ((pullback.snd σ' g.left).app _ q)
    obtain ⟨c, b, t', ht', hbt, hs⟩ := exists_descentCone_edge hT hS.1 d hd o
    have hpr : leftFibrations (pullback.snd σ' g.left) :=
      MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hσ'
    have := ht' _ hpr
    have sl : CommSq (SSet.const q : (Δ[0] : SSet.{u + 1}) ⟶ P.left) (SSet.const t')
        (pullback.snd σ' g.left) b.left :=
      ⟨(SSet.const_comp _ _).trans
        ((congrArg SSet.const hbt).symm.trans (SSet.const_comp _ _).symm)⟩
    refine ⟨c.diagram, c.cone, c.inclusion, inferInstance, Over.homMk sl.lift (by
      change sl.lift ≫ pullback.snd σ' g.left ≫ g.left ≫ W.hom = _
      rw [sl.fac_right_assoc, hSg, Over.w b]), t', restricts_of_isDerivedStack hL c,
        restricts_of_isDerivedStack hP c, ht', ?_,
      fun s => ?_⟩
    · have h := congrArg SSet.yonedaEquiv ((SSet.const_comp _ _).symm.trans sl.fac_left)
      exact (SSet.yonedaEquiv_const _).symm.trans (h.trans (SSet.yonedaEquiv_const _))
    · let m := (c.inclusion.left ≫ sl.lift).app _ s
      obtain ⟨v, hv⟩ := hlift (hs s).some
      have hm : (pullback.snd σ' g.left).app _ m = (c.inclusion.left ≫ b.left).app _ s :=
        ConcreteCategory.congr_hom (NatTrans.congr_app
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) sl.fac_right)) (op ⦋0⦌)) s
      obtain ⟨w, hw⟩ := hz m v (hv.trans hm.symm)
      let c₀ := sq.lift (pullback.fst f.left (SSet.const m : Δ[0] ⟶ P.left))
        (pullback.snd _ _ ≫ SSet.const w)
        (pullback.condition.trans ((congrArg (_ ≫ ·)
          ((SSet.const_comp w z).trans (congrArg SSet.const hw)).symm).trans
            (Category.assoc _ _ _).symm))
      have hc₀ : IsPullback c₀ (pullback.snd f.left (SSet.const m : Δ[0] ⟶ P.left)) h
          (SSet.const w) := by
        refine IsPullback.of_right (h₁₂ := pullback.fst σ σ) (h₂₂ := z) ?_ (sq.lift_snd _ _ _) sq
        rw [show c₀ ≫ pullback.fst σ σ = _ from sq.lift_fst _ _ _,
          (SSet.const_comp w z).trans (congrArg SSet.const hw)]
        exact IsPullback.of_hasPullback _ _
      exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
        hc₀ hh'
  -- so the base change of the map to the chart of the image is trivial
  have hfst : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (pullback.fst σ' g.left) := by
    have hl : leftFibrations (pullback.fst σ' g.left) :=
      MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ hg
    refine hl.rlp_monomorphisms_of_fibres fun y n u hu => ?_
    obtain ⟨l, -, hl'⟩ := exists_lift_of_rlp_mono hfrlp (⊥ : (∂Δ[n] : SSet.{u + 1}).Subcomplex).ι
      (SSet.Subcomplex.isInitialBot.to _) u (SSet.Subcomplex.isInitialBot.hom_ext _ _)
    have hcomp : trivialFibrations (altSlice.postcomp g.left
        (rfl : (SSet.const x : Δ[0] ⟶ S.left) ≫ g.left = _)) :=
      altSlice.trivialFibrations_postcomp_vertex hg x rfl
    have hfp : f.left ≫ pullback.fst σ' g.left = altSlice.postcomp g.left rfl :=
      pullback.lift_fst _ _ _
    obtain ⟨w, hw, hwy⟩ := exists_lift_of_rlp_mono hcomp
      (∂Δ[n] : (Δ[n] : SSet.{u + 1}).Subcomplex).ι l (SSet.const y)
      (by rw [← hfp, ← Category.assoc, hl', hu, SSet.comp_const])
    exact ⟨w ≫ f.left, by rw [← Category.assoc, hw, hl'],
      by rw [Category.assoc, hfp, hwy]⟩
  refine leftFibrations.rlp_monomorphisms_of_locally hS.1 hW.1 g hg fun w => ?_
  obtain ⟨y, d, hd, ⟨o⟩⟩ := hcovW w
  obtain ⟨c, b, t', ht', hbt, hs⟩ := exists_descentCone_edge hT hW.1 d hd o
  refine ⟨c.diagram, c.cone, c.inclusion, inferInstance, b, t', restricts_of_isDerivedStack hS c,
    restricts_of_isDerivedStack hW c,
    ht', hbt, fun s => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, σ'.app _ v = (c.inclusion.left ≫ b.left).app _ s := by
    dsimp only [σ']
    rw [SSet.const_comp]
    exact hlift (hs s).some
  let c₀ : pullback g.left (SSet.const ((c.inclusion.left ≫ b.left).app _ s) : Δ[0] ⟶ W.left) ⟶
      pullback σ' g.left :=
    pullback.lift (pullback.snd _ _ ≫ SSet.const v) (pullback.fst _ _)
      (by rw [Category.assoc, SSet.const_comp, hv]; exact pullback.condition.symm)
  have hc₀ : IsPullback c₀ (pullback.snd _ _) (pullback.fst σ' g.left) (SSet.const v) := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback σ' g.left).flip
    rw [pullback.lift_snd, SSet.const_comp, hv]
    exact IsPullback.of_hasPullback _ _
  exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
    hc₀ hfst

/-- **Equivalences on the relation of a chart.**  A map of derived stacks is an equivalence when
it is one on the relation of a chart that is reached étale locally on both sides. -/
theorem isEquivalenceOver_of_chartRelation (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hS : IsDerivedStack S) (hW : IsDerivedStack W) (g : S ⟶ W)
    (x : S.left _⦋0⦌) {x' : (Δ[0] : SSet.{u + 1}) ⟶ W.left} (hx : SSet.const x ≫ g.left = x')
    (hcovS : ∀ s, ∃ (y : S.left _⦋0⦌) (e : SSet.Edge s y),
      S.hom.app _ e.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge x y))
    (hcovW : ∀ w, ∃ (y : W.left _⦋0⦌) (e : SSet.Edge w y),
      W.hom.app _ e.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge (g.left.app _ x) y))
    (hrel : IsEquivalenceOver
      (pullback.fst (altSlice.forget (SSet.const x : Δ[0] ⟶ S.left))
          (altSlice.forget (SSet.const x : Δ[0] ⟶ S.left)) ≫ altSlice.forget _ ≫ S.hom)
      (pullback.fst (altSlice.forget x') (altSlice.forget x') ≫ altSlice.forget x' ≫ W.hom)
      (AltSlices.pullbackMap g.left hx)) :
    IsEquivalenceOver S.hom W.hom g.left := by
  have := animatedAlgebras.quasicategory k
  refine pathFibreProduct.isEquivalenceOver_of_rlp_monomorphisms_fst_id g hS.1 hW.1 ?_
  let S' := pathFibreProduct (𝟙 W) g
  let φ : S' ⟶ W := pathFibreProduct.fst (𝟙 W) g
  let r : S' ⟶ S := pathFibreProduct.snd (𝟙 W) g
  let c : S ⟶ S' := pathFibreProduct.lift g (𝟙 S) (by rw [Category.comp_id, Category.id_comp])
  obtain ⟨hcφ, hcr, -⟩ :=
    pathFibreProduct.lift_projections (f := 𝟙 W) (g := g) g (𝟙 S) (by simp)
  have hcφ' : c.left ≫ φ.left = g.left := hcφ
  have hcr' : c.left ≫ r.left = 𝟙 S.left := hcr
  have hr : trivialFibrations r.left := pathFibreProduct.trivialFibrations_snd_id g hW.1
  have hr' : leftFibrations r.left := leftFibrations.of_rlp_monomorphisms hr
  have hφ : leftFibrations φ.left := pathFibreProduct.leftFibrations_fst_id g hS.1 hW.1
  have hS' : IsDerivedStack S' := isDerivedStack_of_rlp r hr hS
  have hrc : ∀ s, r.left.app _ (c.left.app _ s) = s := fun s =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hcr' (op ⦋0⦌)) s
  have h₁ : (SSet.const x : Δ[0] ⟶ S.left) ≫ c.left = SSet.const (c.left.app _ x) :=
    SSet.const_comp _ _
  have h₂ : (SSet.const (c.left.app _ x) : Δ[0] ⟶ S'.left) ≫ φ.left = x' := by
    rw [← h₁, Category.assoc, hcφ', hx]
  have h₃ : (SSet.const (c.left.app _ x) : Δ[0] ⟶ S'.left) ≫ r.left = SSet.const x := by
    rw [SSet.const_comp, hrc]
  refine rlp_monomorphisms_of_chartRelation hT hS' hW φ hφ (c.left.app _ x) h₂ (fun s => ?_)
    (fun w => ?_) ?_
  · obtain ⟨y, e, he, ⟨o⟩⟩ := hcovS (r.left.app _ s)
    obtain ⟨y', e', hy', he'⟩ := hr'.exists_edge_lift s e
    refine ⟨y', e', ?_, SSet.KanHomotopy.nonempty_edge_of_rlp r.left hr
      (o.ofEq (hrc x).symm hy'.symm)⟩
    rw [← Over.w r, NatTrans.comp_app_apply, he']
    exact he
  · obtain ⟨y, e, he, ho⟩ := hcovW w
    exact ⟨y, e, he, ho.map fun o => o.ofEq
      (ConcreteCategory.congr_hom (NatTrans.congr_app hcφ' (op ⦋0⦌)) x).symm rfl⟩
  -- the relation of the model is that of the chart
  let R := AltSlices.pullbackMap r.left h₃
  let E := AltSlices.pullbackMap c.left h₁
  have hid : ∀ (F : S.left ⟶ S.left) (h : (SSet.const x : Δ[0] ⟶ S.left) ≫ F = SSet.const x),
      F = 𝟙 _ → altSlice.postcomp F h = 𝟙 _ := by
    rintro F h rfl
    ext n s
    exact altSlice.obj_ext (Category.comp_id _) (Category.comp_id _)
  have hER : E ≫ R = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_ <;>
      simp only [E, R, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp, AltSlices.postcomp_trans,
        hid _ _ hcr', Category.comp_id]
  have hEφ : E ≫ AltSlices.pullbackMap φ.left h₂ = AltSlices.pullbackMap g.left hx := by
    refine pullback.hom_ext ?_ ?_ <;>
      simp only [E, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        pullback.lift_snd, pullback.lift_snd_assoc, AltSlices.postcomp_trans, hcφ']
  obtain ⟨-, G, hG, hG₁, hG₂⟩ := hrel
  have := hS'.1.innerFibration
  have : Quasicategory S'.left := quasicategory_of_innerFibration S'.hom
  let q := pullback.fst (altSlice.forget (SSet.const (c.left.app _ x) : Δ[0] ⟶ S'.left))
    (altSlice.forget (SSet.const (c.left.app _ x) : Δ[0] ⟶ S'.left)) ≫ altSlice.forget _ ≫ S'.hom
  have hq : leftFibrations q :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _
        (altSlice.leftFibrations_forget _))
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (altSlice.leftFibrations_forget _)
        hS'.1)
  have hRq : R ≫ pullback.fst (altSlice.forget (SSet.const x : Δ[0] ⟶ S.left))
      (altSlice.forget (SSet.const x : Δ[0] ⟶ S.left)) ≫ altSlice.forget _ ≫ S.hom = q := by
    rw [pullback.lift_fst_assoc, Category.assoc, reassoc_of% (altSlice.postcomp_forget r.left h₃),
      Over.w r]
  have hEq : E ≫ q = pullback.fst (altSlice.forget (SSet.const x : Δ[0] ⟶ S.left))
      (altSlice.forget (SSet.const x : Δ[0] ⟶ S.left)) ≫ altSlice.forget _ ≫ S.hom := by
    rw [← hRq, reassoc_of% hER]
  obtain ⟨H, hH, hH₀, hH₁, -⟩ := LeftStraighten.exists_contraction_of_section
    (AltSlices.trivialFibrations_pullbackMap h₃ hr) hER
  have := hq.innerFibration
  have hqc := leftFibrations.isCoCartesianFibration hq
  have hRE : AreNaturallyEquivalentOver q (𝟙 _) (R ≫ E) :=
    areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk q) (Q := Over.mk q) hq H hH₀ hH₁
      (by
        change H ≫ q = _ ≫ q
        rw [← hRq, reassoc_of% hH]
        rfl)
  have hΦq : AltSlices.pullbackMap φ.left h₂ ≫
      pullback.fst (altSlice.forget x') (altSlice.forget x') ≫ altSlice.forget x' ≫ W.hom = q := by
    rw [pullback.lift_fst_assoc, Category.assoc, reassoc_of% (altSlice.postcomp_forget φ.left h₂),
      Over.w φ]
  refine ⟨hΦq, G ≫ E, by rw [Category.assoc, hEq, hG], ?_, by rw [Category.assoc, hEφ]; exact hG₂⟩
  have a := CatTransfer.areNaturallyEquivalentOver_comp_left R
    (CatTransfer.areNaturallyEquivalentOver_comp_right (r := q) E hEq hG₁)
  have b := CatTransfer.areNaturallyEquivalentOver_comp_right (r := q)
    (AltSlices.pullbackMap φ.left h₂ ≫ G ≫ E)
    (by rw [Category.assoc, Category.assoc, hEq, hG, hΦq]) hRE
  rw [Category.id_comp] at a b
  simp only [Category.assoc, reassoc_of% hEφ] at a b
  exact CatTransfer.areNaturallyEquivalentOver_trans hqc hRE
    (CatTransfer.areNaturallyEquivalentOver_trans hqc a
      (CatTransfer.areNaturallyEquivalentOver_symm hqc b))

end LanglandsSpectral

end
