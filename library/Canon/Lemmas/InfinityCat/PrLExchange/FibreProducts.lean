/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.FiberedCategory.CartesianComponents
import Canon.Lemmas.InfinityCat.CartesianHomotopyIndex
import Canon.Lemmas.InfinityCat.CartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CartesianSquareReplace
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.Descent.TransportUniversal
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianLifts
import Canon.Lemmas.InfinityCat.FamilySheaves.MemberTransfer
import Canon.Lemmas.InfinityCat.PrLDuality.CocontinuousTerminalArrows
import Canon.Lemmas.InfinityCat.ProductHoEquivalence
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Families of infinity-categories whose members are products

Let the members of a family over a category be the products of those of other families.  Then this
holds for the homotopy categories, so that cartesian arrows are families of cartesian arrows.

## Main results

* `InfinityCat.isFibreProduct_of_isEquivalence`, `InfinityCat.exists_isFibreProduct`
* `InfinityCat.isInvertibleAlong_indexFunctor`: arrows of the base that give equivalences.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat

section Products

variable {P : Type u} [Category.{u} P] {X : SSet.{u}} {p : X ⟶ nerve P} [InnerFibration p]
  {K : Type} {Y : K → SSet.{u}} {ρ : ∀ k, Y k ⟶ nerve P} [∀ k, InnerFibration (ρ k)]

/-- **The homotopy categories of a family of products** have products as fibres. -/
theorem isFibreProduct_of_isEquivalence (hp : IsCoCartesianFibration p) (t : ∀ k, X ⟶ Y k)
    (ht : ∀ k, t k ≫ ρ k = p)
    (hc : ∀ k e, IsCoCartesianEdge p e → IsCoCartesianEdge (ρ k) ((t k).app _ e))
    (h : ∀ a : P, IsEquivalence (Pi.lift fun k => fibreMap (t k) (ht k) (nerveEquiv.symm a))) :
    Functor.IsFibreProduct (indexFunctor p) (fun k => indexFunctor (ρ k))
      (fun k => mapHomotopyCategory ((truncation 2).map (t k))) := by
  have := quasicategory_of_innerFibration p
  have hQ k := quasicategory_of_innerFibration (ρ k)
  have hF k (a : P) := quasicategory_fibre (ρ k) (nerveEquiv.symm a)
  refine .of_models (A := fun a => ((truncation 2).obj (fibreQCat p a).obj).HomotopyCategory)
    (B := fun k a => ((truncation 2).obj (fibreQCat (ρ k) a).obj).HomotopyCategory)
    (fun {R S f a b} φ hφ k => ?_) (fun {R S f a b} φ hφ k => ?_)
    (fun a => isFibreModel_fibreHo (p := p) a) (fun k a => isFibreModel_fibreHo (p := ρ k) a)
    (G := fun a k => mapHomotopyCategory
      ((truncation 2).map (fibreMap (t k) (ht k) (nerveEquiv.symm a))))
    (fun a k => ?_) fun a => isEquivalence_pi'_of_isEquivalence_pi_lift (h a)
  · have := ht k
    subst this
    have : (mapHomotopyCategory ((truncation 2).map (t k)) ⋙ indexFunctor (ρ k)).IsHomLift f φ := by
      rwa [mapHomotopyCategory_comp_indexFunctor]
    exact isHomLift_map_of_comp _ _ f φ
  · exact isStronglyCocartesian_map hp (t k) (ht k) (hc k) f φ hφ
  · have e : fibreMap (t k) (ht k) (nerveEquiv.symm a) ≫ (fibre (ρ k) (nerveEquiv.symm a)).ι =
        (fibre p (nerveEquiv.symm a)).ι ≫ t k := Subcomplex.lift_ι _ _
    exact (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
      ((congrArg (fun z => Cat.Hom.toFunctor (hoFunctor.map z)) e).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))

end Products

variable {X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S} (hq : IsCoCartesianFibration q)
  {Q : Type u} [Category.{u} Q]
include hq

/-- **Families of products from transformations of the base.**  Let a diagram in the base of a
family have transformations to other ones, whose functors make the members products.  Then so are
the fibres of the homotopy category. -/
theorem exists_isFibreProduct {g : nerve Q ⟶ S} {K : Type} {c : K → (nerve Q ⊗ Δ[1] ⟶ S)}
    (hc : ∀ k, ι₀ ≫ c k = g)
    (h : ∀ a : (nerve Q) _⦋0⦌, ∃ R : ∀ k, (fibre q (g.app _ a) : SSet.{u}) ⟶
      fibre q ((ι₁ ≫ c k).app _ a), (∀ k, ∃ e : Edge (g.app _ a) ((ι₁ ≫ c k).app _ a),
        e.edge = SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ c k) ∧
          IsAssociatedFunctor q e (R k)) ∧ IsEquivalence (Pi.lift R)) :
    ∃ T, Functor.IsFibreProduct (indexFunctor (pullback.snd q g))
      (fun k => indexFunctor (pullback.snd q (ι₁ ≫ c k))) T := by
  have sq := IsPullback.of_hasPullback q g
  have sq' k := IsPullback.of_hasPullback q (ι₁ ≫ c k)
  let p := pullback.snd q g
  have hp : IsCoCartesianFibration p := hq.of_isPullback sq
  have := hp.1
  have hρ k : InnerFibration (pullback.snd q (ι₁ ≫ c k)) := (hq.of_isPullback (sq' k)).1
  choose s hs hs₀ hsc using fun k => hq.exists_coCartesian_homotopy (pullback.fst q g)
    (p ▷ Δ[1] ≫ c k) (by rw [ι₀_comp_assoc, hc, pullback.condition])
  have hs₁ k : (ι₁ ≫ s k) ≫ q = p ≫ ι₁ ≫ c k := by
    rw [Category.assoc, hs, ι₁_comp_assoc]
  let t k : pullback q g ⟶ pullback q (ι₁ ≫ c k) := pullback.lift (ι₁ ≫ s k) p (hs₁ k)
  have ht k : t k ≫ pullback.snd q (ι₁ ≫ c k) = p := pullback.lift_snd _ _ _
  have ht' k : t k ≫ pullback.fst q (ι₁ ≫ c k) = ι₁ ≫ s k := pullback.lift_fst _ _ _
  refine ⟨_, isFibreProduct_of_isEquivalence hp t ht (fun k e he => ?_) fun a => ?_⟩
  · refine .of_isPullback (sq' k) ?_
    rw [← NatTrans.comp_app_apply, ht']
    refine isCoCartesianEdge_app_end hq.1 (s k) e ?_ (hsc k)
    rw [hs₀]
    exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq e).2 he
  let v : (nerve Q) _⦋0⦌ := nerveEquiv.symm a
  obtain ⟨R, hR, hRe⟩ := h v
  let α := fibreIsoOfIsPullback sq v
  let β k := fibreIsoOfIsPullback (sq' k) v
  let F k := α.inv ≫ fibreMap (t k) (ht k) v ≫ (β k).hom
  let j := α.inv ≫ (fibre p v).ι
  have hj : j ≫ p = SSet.const v := by
    rw [Category.assoc, fibre_ι_comp, comp_const]
  have hF k : AreNaturallyEquivalent (R k) (F k) := by
    obtain ⟨e, he, heR⟩ := hR k
    refine IsAssociatedFunctor.areNaturallyEquivalent hq rfl heR
      ⟨j ▷ Δ[1] ≫ s k, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
    · rw [Category.assoc, hs, ← MonoidalCategory.comp_whiskerRight_assoc, hj, he,
        Equiv.symm_apply_apply, ← Category.assoc]
      refine congrArg (· ≫ c k) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
    · have : lift (SSet.const x) (𝟙 Δ[1]) ≫ j ▷ Δ[1] ≫ s k =
          lift (SSet.const (j.app _ x)) (𝟙 Δ[1]) ≫ s k := by
        rw [← Category.assoc]
        refine congrArg (· ≫ s k) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
      rw [this]
      exact hsc k _
    · rw [ι₀_comp_assoc, hs₀]
      exact (Category.assoc _ _ _).trans (fibreIsoOfIsPullback_inv_ι sq v)
    · have e₁ : fibreMap (t k) (ht k) v ≫ (fibre (pullback.snd q (ι₁ ≫ c k)) v).ι =
          (fibre p v).ι ≫ t k := Subcomplex.lift_ι _ _
      rw [ι₁_comp_assoc, ← ht']
      simp only [F, j, β, Category.assoc, fibreIsoOfIsPullback_hom_ι]
      rw [reassoc_of% e₁]
  have e : Pi.lift (fun k => fibreMap (t k) (ht k) v) =
      α.hom ≫ Pi.lift F ≫ (Pi.mapIso β).symm.hom := by
    refine Pi.hom_ext _ _ fun k => ?_
    have e₁ : (Pi.mapIso β).symm.hom ≫ Pi.π _ k = Pi.π _ k ≫ (β k).inv := limMap_π _ _
    rw [Pi.lift_π, Category.assoc, Category.assoc, e₁, Pi.lift_π_assoc]
    simp only [F, Category.assoc, Iso.hom_inv_id_assoc]
    exact ((congrArg (fibreMap (t k) (ht k) v ≫ ·) (β k).hom_inv_id).trans
      (Category.comp_id _)).symm
  rw [e]
  exact (hRe.of_areNaturallyEquivalent (.pi_lift hF)).iso_comp_iso α _

/-- Over an invertible edge of the base every object has an invertible edge into it. -/
theorem exists_isInvertibleEdge_to {b : S _⦋1⦌} (hb : S.IsInvertibleEdge b) (y : X _⦋0⦌)
    (hy : q.app _ y = S.δ 0 b) :
    ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ q.app _ e = b ∧ X.IsInvertibleEdge e := by
  have := hq.1
  let f : Edge (S.δ 1 b) (S.δ 0 b) := Edge.mk b rfl rfl
  obtain ⟨T, hT⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq f
  have hs := quasicategory_fibre q (S.δ 1 b)
  have ht := quasicategory_fibre q (S.δ 0 b)
  obtain ⟨G, ⟨adj⟩, -⟩ := exists_adjoints_of_isEquivalence (C := ⟨_, hs⟩) (D := ⟨_, ht⟩)
    (Φ := ObjectProperty.homMk T) (hT.isEquivalence_of_isInvertibleEdge (f := f) hq hb)
  obtain ⟨adj'⟩ := (Adjunction.nonempty_iff_bicategory _ _).2 ⟨adj⟩
  obtain ⟨e, he, heq, hec⟩ := exists_isCartesianEdge_of_hasTerminalArrows hq f hT
    (hasTerminalArrows_of_isStronglyFinal adj'.exists_isStronglyFinal_overObjects) y hy
  exact ⟨e, he, heq, InfinityCat.IsCartesianEdge.isInvertibleEdge_of_base hq.1
    (Edge.mk e rfl rfl) hec (heq.symm ▸ hb)⟩

/-- A family acts by equivalences along the arrows that it takes to invertible edges. -/
theorem isInvertibleAlong_indexFunctor {g : nerve Q ⟶ S} {a b : Q} {f : a ⟶ b}
    (hf : S.IsInvertibleEdge (g.app _ (nerve.edgeMk f).edge)) :
    (indexFunctor (pullback.snd q g)).IsInvertibleAlong f := by
  have sq := IsPullback.of_hasPullback q g
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  have : InnerFibration (pullback.snd q g) := (hq.of_isPullback sq).1
  have : Quasicategory (pullback q g) := quasicategory_of_innerFibration (pullback.snd q g)
  have key {x y} (e : Edge (X := pullback q g) x y)
      (he : (pullback.snd q g).app _ e.edge = (nerve.edgeMk f).edge)
      (hi : X.IsInvertibleEdge ((pullback.fst q g).app _ e.edge)) :
      (indexFunctor (pullback.snd q g)).IsStronglyCocartesian f
          (HomotopyCategory.homMk e.toTruncated) ∧
        (indexFunctor (pullback.snd q g)).IsStronglyCartesian f
          (HomotopyCategory.homMk e.toTruncated) :=
    ⟨IsCoCartesianEdge.isStronglyCocartesian_homMk (.of_isPullback sq
      (isCoCartesianEdge_of_isInvertibleEdge hq.1 (e.map (pullback.fst q g)) hi)) f he,
      InfinityCat.IsCartesianEdge.isStronglyCartesian_homMk
        (InfinityCat.IsCartesianEdge.of_isPullback sq
        (isCartesianEdge_of_isInvertibleEdge hq.1 (e.map (pullback.fst q g))
          ((isInvertibleEdge_iff_edge _).2 hi))) f he⟩
  have hw (x : (pullback q g) _⦋0⦌) : q.app _ ((pullback.fst q g).app _ x) =
      g.app _ ((pullback.snd q g).app _ x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) x
  constructor
  · intro x hx
    obtain ⟨x, rfl⟩ : ∃ z : (pullback q g) _⦋0⦌, HomotopyCategory.mk z = x :=
      HomotopyCategory.mk_surjective x
    have hx' : (nerve Q).δ 1 (nerve.edgeMk f).edge = (pullback.snd q g).app _ x :=
      (nerve.edgeMk f).src_eq.trans
        ((congrArg nerveEquiv.symm hx).symm.trans (nerveEquiv.symm_apply_apply _))
    obtain ⟨e, he, heq, hec⟩ := hq.2 ((pullback.fst q g).app _ x)
      (g.app _ (nerve.edgeMk f).edge) (by rw [← δ_naturality_apply, hx', hw])
    obtain ⟨e', h₁, h₂⟩ := exists_app_of_isPullback sq e _ heq
    have hs : (pullback q g).δ 1 e' = x := app_ext_of_isPullback sq
      (by rw [δ_naturality_apply, h₁, he]) (by rw [δ_naturality_apply, h₂, hx'])
    have hi := IsCoCartesianEdge.isInvertibleEdge_of_base hq.1 (Edge.mk e rfl rfl) hec
      (heq.symm ▸ hf)
    exact ⟨_, _, key (Edge.mk e' hs rfl) h₂ (h₁.symm ▸ hi)⟩
  · intro y hy
    obtain ⟨y, rfl⟩ : ∃ z : (pullback q g) _⦋0⦌, HomotopyCategory.mk z = y :=
      HomotopyCategory.mk_surjective y
    have hy' : (nerve Q).δ 0 (nerve.edgeMk f).edge = (pullback.snd q g).app _ y :=
      (nerve.edgeMk f).tgt_eq.trans
        ((congrArg nerveEquiv.symm hy).symm.trans (nerveEquiv.symm_apply_apply _))
    obtain ⟨e, he, heq, hi⟩ := exists_isInvertibleEdge_to hq hf ((pullback.fst q g).app _ y)
      (by rw [← δ_naturality_apply, hy', hw])
    obtain ⟨e', h₁, h₂⟩ := exists_app_of_isPullback sq e _ heq
    have hs : (pullback q g).δ 0 e' = y := app_ext_of_isPullback sq
      (by rw [δ_naturality_apply, h₁, he]) (by rw [δ_naturality_apply, h₂, hy'])
    exact ⟨_, _, key (Edge.mk e' rfl hs) h₂ (h₁.symm ▸ hi)⟩

end InfinityCat

end
