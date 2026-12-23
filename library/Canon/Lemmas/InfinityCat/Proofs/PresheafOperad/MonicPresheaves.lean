import Canon.Lemmas.InfinityCat.CatInftyTimes.MemberComposition
import Canon.Lemmas.InfinityCat.CatInftyTimes.Proofs.RaiseFullyFaithful
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.Proofs.MonicMembers
import Canon.Lemmas.InfinityCat.Proofs.MonicTransformation
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.UniversalFamilies
import Canon.Lemmas.InfinityCat.Proofs.SplitMembers
import Canon.Lemmas.InfinityCat.Proofs.UliftMonic
import Canon.Lemmas.InfinityCat.UliftSymmetricMonoidal
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.LiftedEquivalence
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PresheafMembers

/-!
# Presheaves are monic on the families in which idempotents split

The functor that takes a family of small infinity-categories to the family of their presheaves is an
equivalence onto path components on mapping spaces.  An equivalence between the presheaves on two
infinity-categories comes from a functor if all idempotents split in the second one.  So the functor
is monic on the families of infinity-categories in which all idempotents split.

See more: Lurie, *Higher topos theory*, 5.1.4 and 5.5.6.

## Main results

* `InfinityCat.exists_edge_of_isIsofibration`: isomorphisms between the values of a functor.
* `InfinityCat.PresheafFunctor.isMonic`
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat

/-- Let a functor lie over a category, its source by an isofibration.  Then isomorphisms between its
values come from arrows if those over identities do. -/
theorem exists_edge_of_isIsofibration {D : Type u} [Category.{v} D] {U P : SSet.{max u v}}
    [Quasicategory P] {π : U ⟶ nerve D} (hπ : IsIsofibration π) {H : U ⟶ P} {r : P ⟶ nerve D}
    (hr : H ≫ r = π) {x y : U _⦋0⦌}
    (h : ∀ x' (e : Edge (H.app _ x') (H.app _ y)), IsInvertibleEdge e →
      r.app _ e.edge = (nerve D).σ 0 (r.app _ (H.app _ y)) →
        ∃ f : Edge x' y, edgeClass (f.map H) = edgeClass e)
    (e : Edge (H.app _ x) (H.app _ y)) (he : IsInvertibleEdge e) :
    ∃ f : Edge x y, edgeClass (f.map H) = edgeClass e := by
  obtain ⟨_, _, -, hl⟩ := hπ
  subst hr
  have hq : InnerFibration r := innerFibration_of_quasicategory_nerve r
  obtain ⟨x', c, hc, hce⟩ := hl x _ (e.map r) (he.map r).nonempty_invStruct
  have hci := isInvertibleEdge_of_invStruct hc.some
  have hcc : IsCoCartesianEdge r (c.map H).edge :=
    isCoCartesianEdge_of_isInvertibleEdge hq _ ((isInvertibleEdge_iff_edge _).1 (hci.map H))
  obtain ⟨σ, h₂, h₁, hσ⟩ := hcc.exists_two_simplex e.edge (e.src_eq.trans (c.map H).src_eq.symm)
    ((nerve D).σ 1 (r.app _ e.edge)) ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans hce.symm)
    (δ_comp_σ_self_apply (1 : Fin 2) _)
  let e' : Edge (H.app _ x') (H.app _ y) := Edge.mk (P.δ 0 σ)
    ((δ_comp_δ_apply (S := P) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ).symm.trans
      ((congrArg (P.δ 0) h₂).trans (c.map H).tgt_eq))
    ((δ_comp_δ_self_apply (S := P) (i := (0 : Fin 2)) σ).trans
      ((congrArg (P.δ 0) h₁).trans e.tgt_eq))
  have hcomp : edgeClass (c.map H) ≫ edgeClass e' = edgeClass e :=
    (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨Edge.CompStruct.mk σ h₂ rfl h₁⟩
  have h₃ : IsIso (edgeClass (c.map H)) := (isInvertibleEdge_iff_isIso_class _).1 (hci.map H)
  have h₄ : IsIso (edgeClass e) := (isInvertibleEdge_iff_isIso_class _).1 he
  have h₅ : IsIso (edgeClass e') := IsIso.of_isIso_fac_left hcomp
  obtain ⟨f, hf⟩ := h x' e' ((isInvertibleEdge_iff_isIso_class _).2 h₅) (by
    refine (δ_naturality_apply r 0 σ).trans ((congrArg _ hσ).trans ?_)
    refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
      (congrArg _ ?_)
    exact (δ_naturality_apply r 0 e.edge).symm.trans (congrArg _ e.tgt_eq))
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (edgeClass c ≫ edgeClass f)
  refine ⟨g, Eq.trans ?_ ((congrArg (edgeClass (c.map H) ≫ ·) hf).trans hcomp)⟩
  exact (congrArg (mapHomotopyCategory ((truncation 2).map H)).map hg).trans
    ((mapHomotopyCategory ((truncation 2).map H)).map_comp _ _)

/-- Let families of functors `jX` and `jY` be given such that every family of equivalences of their
targets restricts to their sources.  Then so does every invertible edge over the identity. -/
theorem CatInftyTimes.exists_edge_of_lifts {m : ℕ} {X Y PX PY : Fin m → CatObj.{u}}
    {jX : ∀ i, (X i).carrier ⟶ (PX i).carrier} {jY : ∀ i, (Y i).carrier ⟶ (PY i).carrier}
    {x y a b : CatInftyTimes.{u} _⦋0⦌} {eX : Edge x a} {eY : Edge y b} {e : Edge a b}
    (hX : eX.edge = (CoherentNerve.nerveEdge (CatFamily.homOfMembers jX)).edge)
    (hY : eY.edge = (CoherentNerve.nerveEdge (CatFamily.homOfMembers jY)).edge)
    (he : IsInvertibleEdge e) (hp : proj.app _ e.edge = NFin.σ 0 (NFin.pt m))
    (h : ∀ g : ∀ i, (PX i).carrier ⟶ (PY i).carrier, (∀ i, IsEquivalence (g i)) →
      ∃ f : ∀ i, (X i).carrier ⟶ (Y i).carrier,
        ∀ i, AreNaturallyEquivalent (f i ≫ jY i) (jX i ≫ g i)) :
    ∃ f : Edge x y, edgeClass eX ≫ edgeClass e = edgeClass f ≫ edgeClass eY := by
  have : Quasicategory CatInftyTimes.{u} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{u}))
  have hq : InnerFibration proj.{u} := innerFibration_of_quasicategory_nerve _
  have hpX : proj.app _ eX.edge = NFin.σ 0 (NFin.pt m) :=
    (congrArg _ hX).trans ((CoherentNerve.toNerveApp_ofNerve_mk₁
      CatFamily.isConstantOnEdges_indexFunctor (CatFamily.homOfMembers jX)).trans
        (nerve.σ₀_mk₀_eq (C := FinPtd.{u + 1}) (FinPtd.of m)).symm)
  have hδ (i : Fin 3) : NFin.δ i (NFin.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
      (NFin.pt.{u + 1} m)) = NFin.σ 0 (NFin.pt m) :=
    (Functor.map_comp_apply NFin.{u + 1} (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
      (SimplexCategory.δ i).op _).symm.trans (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ =>
        NFin.map f.op (NFin.pt m)) (SimplexCategory.isTerminalZero.hom_ext _ _))
  obtain ⟨t, h₂, h₀, ht⟩ := exists_two_simplex_of_innerFibration hq eX.edge e.edge
    (eX.tgt_eq.trans e.src_eq.symm) _ ((hδ 2).trans hpX.symm) ((hδ 0).trans hp.symm)
  obtain ⟨e', he', hi⟩ := exists_invertible_fibre_edge (q := proj) he hp
  obtain ⟨Z, k, g, hg, hjg, hk⟩ := exists_homOfMembers_of_triangle jX (t := t)
    (mem_fibre_of_app_eq _ ht) (h₂.trans hX) (he'.trans h₀.symm) hi
  have hb : CatInftyTimes.{u}.δ 0 (CatInftyTimes.{u}.δ 1 t) = b :=
    (δ_comp_δ_self_apply (i := (0 : Fin 2)) t).symm.trans ((congrArg _ h₀).trans e.tgt_eq)
  obtain rfl : Z = PY := by
    have hZ : CoherentNerve.vertexOf (show CatFamily.{u} from ⟨m, Z⟩) =
        CoherentNerve.vertexOf (show CatFamily.{u} from ⟨m, PY⟩) :=
      (CoherentNerve.nerveEdge (CatFamily.homOfMembers k)).tgt_eq.symm.trans
        ((congrArg _ hk.symm).trans (hb.trans (eY.tgt_eq.symm.trans ((congrArg _ hY).trans
          (CoherentNerve.nerveEdge (CatFamily.homOfMembers jY)).tgt_eq))))
    exact eq_of_heq (Sigma.mk.inj (congrArg (fun v : CatInftyTimes.{u} _⦋0⦌ =>
      (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : CatFamily.{u})) hZ)).2
  obtain ⟨r, hr⟩ := h g hg
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2
    (edgeClass_homOfMembers_comp (f := r) (g := jY) (h := k) fun i => (hr i).trans (hjg i))
  let n := CoherentNerve.nerveEdge (CatFamily.homOfMembers r)
  let f : Edge x y := Edge.mk n.edge
    (n.src_eq.trans ((CoherentNerve.nerveEdge (CatFamily.homOfMembers jX)).src_eq.symm.trans
      ((congrArg _ hX.symm).trans eX.src_eq)))
    (n.tgt_eq.trans ((CoherentNerve.nerveEdge (CatFamily.homOfMembers jY)).src_eq.symm.trans
      ((congrArg _ hY.symm).trans eY.src_eq)))
  let c : Edge x b := Edge.mk (CatInftyTimes.{u}.δ 1 t)
    ((δ_comp_δ_apply (S := CatInftyTimes.{u}) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl
      t).symm.trans ((congrArg _ h₂).trans eX.src_eq)) hb
  exact ⟨f, ((TwoCells.nonempty_compStruct_iff eX e c).1 ⟨Edge.CompStruct.mk t h₂ h₀ rfl⟩).trans
    ((TwoCells.nonempty_compStruct_iff f eY c).1 ⟨Edge.CompStruct.mk s.simplex s.d₂
      (s.d₀.trans hY.symm) (s.d₁.trans hk.symm)⟩).symm⟩

namespace PresheafFunctor

variable {V : SSet.{w + 1}} {q : V ⟶ NFin.{w + 1}}
  {φ : SSet.uliftFunctor.{w + 2}.obj V ⟶ PrLTensor.{w, w + 1}} (F : PresheafFunctor q φ)

/-- A family of small infinity-categories, as a vertex in the larger universe. -/
abbrev familyVertex (X : CatFamily.{w}) : (SSet.uliftFunctor.{w + 2}.obj CatInftyTimes.{w}) _⦋0⦌ :=
  ULift.up (CoherentNerve.vertexOf X)

/-- The families of presheaves on the members of families. -/
abbrev families : SSet.uliftFunctor.{w + 2}.obj CatInftyTimes.{w} ⟶ PrLTensor.{w, w + 1} :=
  SSet.uliftFunctor.{w + 2}.map F.functor ≫ φ

/-- The map to presheaves ends at them. -/
theorem ι₁_yoneda_eq : ι₁ ≫ F.yoneda = F.families ≫ PrLTensor.inclusion :=
  F.ι₁_yoneda.trans (Category.assoc _ _ _).symm

/-- The map from a family to its presheaves. -/
abbrev toFamilies (x : (SSet.uliftFunctor.{w + 2}.obj CatInftyTimes.{w}) _⦋0⦌) :
    Edge (CatInftyTimes.raise.app _ x) (PrLTensor.inclusion.app _ (F.families.app _ x)) :=
  MapEdge.component F.yoneda F.ι₀_yoneda F.ι₁_yoneda_eq x

/-- It consists of free cocompletions. -/
theorem exists_toFamilies (X : CatFamily.{w}) :
    ∃ (Y : Fin X.card → CatObj.{w + 1})
      (j : ∀ i, SSet.uliftFunctor.{w + 1}.obj (X.member i) ⟶ (Y i).carrier),
      (F.toFamilies (familyVertex X)).edge =
        (CoherentNerve.nerveEdge (CatFamily.homOfMembers
          (X := (CatFamily.uliftObj.{w + 1} X).2) j)).edge ∧
      ∀ i, Supplements.IsFreeCocompletion.{w} (j i) ∧ HasSmallColimits.{w} (Y i).carrier := by
  obtain ⟨Y, j, hj, hfree⟩ := F.isFreeCocompletion X
  have hY : (⟨X.card, Y⟩ : CatFamily.{w + 1}) = PresentableFamily.toCatFamily (EnrichedFunctor.obj
      (F.families.app (op ⦋0⦌) (familyVertex X)) ⟨⟨0⟩⟩ :
        PresentableFamily.subcategory.{w, w + 1}.Obj) :=
    congrArg (fun v : CatInftyTimes.{w + 1} _⦋0⦌ =>
      (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : CatFamily.{w + 1}))
      ((congrArg (CatInftyTimes.{w + 1}.δ 0) hj.symm).trans (F.toFamilies (familyVertex X)).tgt_eq)
  have hc (Z : CatFamily.{w + 1}) (hZ : Z = PresentableFamily.toCatFamily (EnrichedFunctor.obj
      (F.families.app (op ⦋0⦌) (familyVertex X)) ⟨⟨0⟩⟩ :
        PresentableFamily.subcategory.{w, w + 1}.Obj)) (i : Fin Z.card) :
      HasSmallColimits.{w} (Z.member i) := by
    subst hZ
    exact (PresentableObj.isPresentable _).1
  exact ⟨Y, j, hj, fun i => ⟨hfree i, hc _ hY i⟩⟩

/-- The index sets of the families of presheaves. -/
theorem families_comp_proj : F.families ≫ PrLTensor.inclusion ≫ CatInftyTimes.proj =
    SSet.uliftFunctor.{w + 2}.map CatInftyTimes.proj ≫ NFin.ofULift := by
  rw [← Category.assoc, ← F.ι₁_yoneda_eq, Category.assoc, F.yoneda_proj, ι₁_fst_assoc]

/-- The index set of the family of presheaves on the members of a family. -/
theorem proj_families (X : CatFamily.{w}) : (PrLTensor.inclusion ≫ CatInftyTimes.proj).app (op ⦋0⦌)
    (F.families.app _ (familyVertex X)) = NFin.pt X.card :=
  (congrArg (fun t => t.app (op ⦋0⦌) (familyVertex X)) F.families_comp_proj).trans
    (show NFin.ofULift.app _ ⟨CatInftyTimes.proj.app _ (CoherentNerve.vertexOf X)⟩ = _ from rfl)

/-- An equivalence over the identity between families of presheaves comes from a family of functors,
if all idempotents split in the members of the second family. -/
theorem exists_edge_of_splitsIdempotents {X Y : CatFamily.{w}}
    (hY : ∀ i, SplitsIdempotents (Y.2 i))
    (e : Edge (F.families.app _ (familyVertex X)) (F.families.app _ (familyVertex Y)))
    (he : IsInvertibleEdge e) (hp : (PrLTensor.inclusion ≫ CatInftyTimes.proj).app _ e.edge =
      NFin.σ 0 ((PrLTensor.inclusion ≫ CatInftyTimes.proj).app _
        (F.families.app _ (familyVertex Y)))) :
    ∃ f : Edge (CatInftyTimes.raise.app _ (familyVertex X))
      (CatInftyTimes.raise.app _ (familyVertex Y)),
      edgeClass (F.toFamilies (familyVertex X)) ≫ edgeClass (e.map PrLTensor.inclusion) =
        edgeClass f ≫ edgeClass (F.toFamilies (familyVertex Y)) := by
  have hbase := F.proj_families
  have hp' : CatInftyTimes.proj.app _ (e.map PrLTensor.inclusion).edge =
      NFin.σ 0 (NFin.pt Y.card) := hp.trans (congrArg _ (hbase Y))
  obtain ⟨n, X⟩ := X
  obtain ⟨m, Y⟩ := Y
  obtain rfl : n = m := by
    have h : NFin.pt.{w + 2} n = NFin.pt m := (hbase ⟨n, X⟩).symm.trans
      ((e.map (PrLTensor.inclusion ≫ CatInftyTimes.proj)).src_eq.symm.trans
        ((congrArg (NFin.δ 1) hp').trans (δ_comp_σ_succ_apply (0 : Fin 1) _)))
    exact congrArg ULift.down ((nerveEquiv (C := FinPtd.{w + 2})).symm.injective h)
  obtain ⟨PX, jX, hjX, hX⟩ := F.exists_toFamilies ⟨n, X⟩
  obtain ⟨PY, jY, hjY, hY'⟩ := F.exists_toFamilies ⟨n, Y⟩
  refine CatInftyTimes.exists_edge_of_lifts (X := (CatFamily.uliftObj.{w + 1} ⟨n, X⟩).2)
    (Y := (CatFamily.uliftObj.{w + 1} ⟨n, Y⟩).2) (jX := jX) (jY := jY) hjX hjY
      (he.map PrLTensor.inclusion) hp' fun g hg => ?_
  choose h hh using fun i => (hX i).1.exists_lift (hY i) (hX i).2 (hY' i).1 (hY' i).2 (hg i)
  exact ⟨h, hh⟩

/-- The map from a family to its presheaves is universal. -/
theorem isUniversalArrow_toFamilies (X : CatFamily.{w}) : IsUniversalArrow PrLTensor.inclusion
    (d := F.families.app _ (familyVertex X)) (F.toFamilies (familyVertex X)) := by
  obtain ⟨Y, j, hj, h⟩ := F.exists_toFamilies X
  exact PrLTensor.isUniversalArrow_of_isFreeCocompletion
    (X := (CatFamily.uliftObj.{w + 1} X).2) (Y := Y) (j := j) (fun i => (h i).1) _ hj

/-- The map from a family to its presheaves is monic. -/
theorem isMonicArrow_toFamilies (X : CatFamily.{w}) :
    IsMonicArrow (F.toFamilies (familyVertex X)) := by
  obtain ⟨Y, j, hj, h⟩ := F.exists_toFamilies X
  refine CatInftyTimes.isMonicArrow_homOfMembers (X := (CatFamily.uliftObj.{w + 1} X).2) (Y := Y)
    (j := j) (fun i => ?_) _ hj
  have (d : SimplexCategoryᵒᵖ) : Small.{w} ((SSet.uliftFunctor.{w + 1}.obj (X.member i)).obj d) :=
    small_ulift _
  exact (h i).1.isFullyFaithful (h i).2

/-- **Presheaves are monic** on the families of infinity-categories in which all idempotents
split. -/
theorem isMonic (hφ : IsEquivalence φ) :
    IsMonic (CatInftyTimes.splitFamilies.ι ≫ F.functor) := by
  have : Quasicategory CatInftyTimes.{w} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{w}))
  have : Quasicategory CatInftyTimes.{w + 1} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{w + 1}))
  have : Quasicategory (CatInftyTimes.splitFamilies.{w} : SSet.{w + 1}) :=
    quasicategory_fullSubcomplex _
  have hU (A : SSet.{w + 1}) [Quasicategory A] : Quasicategory (SSet.uliftFunctor.{w + 2}.obj A) :=
    (SSet.Ulift.quasicategory_iff _).2 inferInstance
  have := hU CatInftyTimes.{w}
  have := hU (CatInftyTimes.splitFamilies.{w} : SSet.{w + 1})
  have := hφ.1
  have := hφ.2.1
  have h₁ := F.isUniversalArrow_toFamilies
  have h₂ := F.isMonicArrow_toFamilies
  refine IsMonic.of_ulift.{w + 1, w + 2} ?_
  rw [Functor.map_comp]
  refine isMonic_of_comp (isFullyFaithful_ulift_iff.2 (isFullyFaithful_fullSubcomplex_ι _))
    (φ := φ) hφ.isFullyFaithful_mapSpace (fun ⟨⟨x, _⟩⟩ ⟨⟨y, _⟩⟩ => ?_)
    fun {x y} e he => ?_
  · obtain ⟨X, rfl⟩ := CoherentNerve.exists_eq_vertexOf x
    obtain ⟨Y, rfl⟩ := CoherentNerve.exists_eq_vertexOf y
    exact isComponentEquivalence_mapSpaceMap_of_transformation CatInftyTimes.isFullyFaithful_raise
      F.yoneda F.ι₀_yoneda F.ι₁_yoneda_eq (h₁ X) (h₂ Y)
  · obtain ⟨⟨y, hy⟩⟩ := y
    obtain ⟨Y, rfl⟩ := CoherentNerve.exists_eq_vertexOf y
    have hπ : IsIsofibration (SSet.uliftFunctor.{w + 2}.map CatInftyTimes.proj.{w} ≫
        NFin.uliftIso.{w + 2}.hom) := isIsofibration_of_isCoCartesianFibration
      (isCoCartesianFibration_ulift_comp_iff.2
        FurtherNotions.CartesianTuples.isSymmetricMonoidal_proj.isCoCartesianFibration)
    refine exists_edge_of_isIsofibration hπ (H := F.families) F.families_comp_proj
      (fun ⟨x'⟩ e he hp => ?_) e he
    obtain ⟨X, rfl⟩ := CoherentNerve.exists_eq_vertexOf x'
    obtain ⟨f, hf⟩ := F.exists_edge_of_splitsIdempotents
      ((CatInftyTimes.vertexOf_mem_splitFamilies_iff Y).1 hy) e he hp
    exact exists_edge_of_transformation CatInftyTimes.isFullyFaithful_raise F.yoneda F.ι₀_yoneda
      F.ι₁_yoneda_eq (h₁ X) hf

end PresheafFunctor

end InfinityCat

end
