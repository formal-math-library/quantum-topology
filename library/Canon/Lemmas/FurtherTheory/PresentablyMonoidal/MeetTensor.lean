import Canon.InfinityCat.CocontinuousFunctors
import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.InfinityCat.MeetFamiliesCut
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOf
import Canon.Lemmas.SSet.CoconeSpaceMap
import Canon.Lemmas.SSet.MapsToColimitNerve
import Canon.Lemmas.SSet.NerveColimitExists

/-!
# Colimits and the tensor product of a meet-semilattice

The finite families of elements of a meet-semilattice with a greatest element form a symmetric
monoidal infinity-category whose tensor product is the meet.  This file says which colimits the
tensor product preserves, in each variable and jointly.

## Main results

* `val_app_of_isTensorProduct`: the tensor product takes the meet.
* `preservesSmallColimits_left`, `preservesSmallColimits_right`: it preserves small colimits in
  each variable if the meet with every element commutes with least upper bounds.
* `isLUB_image_inf_of_linearOrder`: this is so in a linear order.
* `not_preservesSmallColimits_of_isTensorProduct`: it does not preserve colimits jointly if two
  elements with join `⊤` have meet `⊥` different from `⊤`.
-/

universe w u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory

namespace FurtherTheory.PresentablyMonoidal

variable {L : Type u} [SemilatticeInf L] [OrderTop L]

/-- The element carried by an object determines the object. -/
theorem val_injective :
    Function.Injective (MeetFam.val : (underlying (MeetFam.proj L) : SSet.{u}) _⦋0⦌ → L) :=
  fun _ _ h => ((MeetFam.underlyingIso (L := L)).app (op ⦋0⦌)).toEquiv.injective
    (nerveEquiv.injective h)

/-- Every tensor product takes the meet. -/
theorem val_app_of_isTensorProduct
    {T : (underlying (MeetFam.proj L) : SSet.{u}) ⊗ (underlying (MeetFam.proj L) : SSet.{u}) ⟶
      (underlying (MeetFam.proj L) : SSet.{u})}
    (hT : (of (MeetFam.proj L)).IsTensorProduct T)
    (x y : (underlying (MeetFam.proj L) : SSet.{u}) _⦋0⦌) :
    MeetFam.val (T.app _ (x, y)) = MeetFam.val x ⊓ MeetFam.val y := by
  obtain ⟨F, G, hF, hG, h⟩ := hT
  have e : F = lift (G 0) (G 1) ≫ T := MeetFam.eq_of_areNaturallyEquivalent h
  let z := (MeetFam.fibreIso 2).hom.app (op ⦋0⦌)
    (nerveEquiv.symm (⟨![MeetFam.val x, MeetFam.val y]⟩ : JoinFam.Fibre L 2))
  have hz : MeetFam.family z = ![MeetFam.val x, MeetFam.val y] := by
    have h0 : (MeetFam.fibreIso 2).inv.app (op ⦋0⦌) z = nerveEquiv.symm _ :=
      ((MeetFam.fibreIso (L := L) 2).app (op ⦋0⦌)).toEquiv.symm_apply_apply _
    unfold MeetFam.family
    rw [h0, Equiv.apply_symm_apply]
  have hGz : ∀ i, MeetFam.val ((G i).app _ z) = ![MeetFam.val x, MeetFam.val y] i := fun i => by
    rw [MeetFam.eq_pushMap_of_isAssociatedFunctor (FinPtd.rho 2 i) (hG i), MeetFam.val_eq_family,
      MeetFam.family_pushMap_app, hz]
    exact MeetFam.push_rho i _ 0
  have h0 : (G 0).app _ z = x := val_injective (hGz 0)
  have h1 : (G 1).app _ z = y := val_injective (hGz 1)
  have hxy : T.app _ (x, y) = F.app _ z := by
    rw [e, ← h0, ← h1]
    rfl
  rw [hxy, MeetFam.eq_pushMap_of_isAssociatedFunctor (FinPtd.fold 2) hF, MeetFam.val_eq_family,
    MeetFam.family_pushMap_app, hz, MeetFam.push_fold]
  simp [Fin.univ_succ]

/-- A map taking the meet with `a` carries a colimit cocone to one when that meet commutes with
the least upper bound of the values of the diagram. -/
theorem mapsToColimit_of_val_eq
    (G : (underlying (MeetFam.proj L) : SSet.{u}) ⟶ (underlying (MeetFam.proj L) : SSet.{u}))
    (a : L) (hG : ∀ c, MeetFam.val (G.app _ c) = a ⊓ MeetFam.val c) {K : SSet.{u}}
    {p : K ⟶ (underlying (MeetFam.proj L) : SSet.{u})} {c : (coconeSpace p) _⦋0⦌}
    (hc : SSet.IsColimitCocone c)
    (ha : ∀ (f : K _⦋0⦌ → L) (x : L), IsLUB (Set.range f) x →
      IsLUB (Set.range fun k => a ⊓ f k) (a ⊓ x)) : MapsToColimit G c := by
  let e := MeetFam.underlyingIso (L := L)
  have heq : G = e.hom ≫ (e.inv ≫ G ≫ e.hom) ≫ e.inv := by simp
  rw [heq]
  refine (mapsToColimit_of_isIso e.hom hc).comp fun c' hc' => MapsToColimit.comp ?_
    fun c'' hc'' => mapsToColimit_of_isIso e.inv hc''
  have hv : ∀ v : (nerve L) _⦋0⦌,
      nerveEquiv ((e.inv ≫ G ≫ e.hom).app _ v) = a ⊓ nerveEquiv v := fun v =>
    (hG (e.inv.app _ v)).trans (congrArg (a ⊓ nerveEquiv ·)
      ((e.app (op ⦋0⦌)).toEquiv.apply_symm_apply v))
  have h := ha _ _ ((isColimitCocone_nerve_iff_isLUB _ c').1 hc')
  rw [mapsToColimit_nerve_iff_isLUB, hv]
  have hr : (fun k : K _⦋0⦌ => nerveEquiv (((p ≫ e.hom) ≫ (e.inv ≫ G ≫ e.hom)).app _ k)) =
      fun k => a ⊓ nerveEquiv ((p ≫ e.hom).app (op ⦋0⦌) k) :=
    funext fun k => hv _
  rw [hr]
  exact h

section Tensor

variable {T : (underlying (MeetFam.proj L) : SSet.{u}) ⊗ (underlying (MeetFam.proj L) : SSet.{u}) ⟶
    (underlying (MeetFam.proj L) : SSet.{u})}

/-- With its second variable fixed, a tensor product takes the meet with the fixed element. -/
theorem val_lift_const_right (hT : (of (MeetFam.proj L)).IsTensorProduct T)
    (y c : (underlying (MeetFam.proj L) : SSet.{u}) _⦋0⦌) :
    MeetFam.val ((lift (𝟙 _) (SSet.const y) ≫ T).app _ c) = MeetFam.val y ⊓ MeetFam.val c :=
  Eq.trans (congrArg (fun v => MeetFam.val (T.app _ (c, v))) (SSet.const_app_vertex y c))
    ((val_app_of_isTensorProduct hT c y).trans (inf_comm _ _))

/-- With its first variable fixed, a tensor product takes the meet with the fixed element. -/
theorem val_lift_const_left (hT : (of (MeetFam.proj L)).IsTensorProduct T)
    (x c : (underlying (MeetFam.proj L) : SSet.{u}) _⦋0⦌) :
    MeetFam.val ((lift (SSet.const x) (𝟙 _) ≫ T).app _ c) = MeetFam.val x ⊓ MeetFam.val c :=
  Eq.trans (congrArg (fun v => MeetFam.val (T.app _ (v, c))) (SSet.const_app_vertex x c))
    (val_app_of_isTensorProduct hT x c)

/-- When meets commute with least upper bounds, a tensor product with its second variable fixed
preserves small colimits. -/
theorem preservesSmallColimits_right (hT : (of (MeetFam.proj L)).IsTensorProduct T)
    (hL : ∀ (a : L) (S : Set L) (x : L), IsLUB S x → IsLUB ((a ⊓ ·) '' S) (a ⊓ x))
    (y : (underlying (MeetFam.proj L) : SSet.{u}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{w} (lift (𝟙 _) (SSet.const y) ≫ T) := fun _ _ _ _ hc =>
  mapsToColimit_of_val_eq _ _ (val_lift_const_right hT y) hc fun f x hx => by
    have h := hL (MeetFam.val y) _ _ hx
    rwa [← Set.range_comp] at h

/-- When meets commute with least upper bounds, a tensor product with its first variable fixed
preserves small colimits. -/
theorem preservesSmallColimits_left (hT : (of (MeetFam.proj L)).IsTensorProduct T)
    (hL : ∀ (a : L) (S : Set L) (x : L), IsLUB S x → IsLUB ((a ⊓ ·) '' S) (a ⊓ x))
    (x : (underlying (MeetFam.proj L) : SSet.{u}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{w} (lift (SSet.const x) (𝟙 _) ≫ T) := fun _ _ _ _ hc =>
  mapsToColimit_of_val_eq _ _ (val_lift_const_left hT x) hc fun f x' hx => by
    have h := hL (MeetFam.val x) _ _ hx
    rwa [← Set.range_comp] at h

/-- If two elements have a greatest element as join and another element as meet, no tensor product
preserves small colimits as a functor on pairs: it does not preserve the coproduct of the pairs
`(a, b)` and `(b, a)`. -/
theorem not_preservesSmallColimits_of_isTensorProduct
    (hT : (of (MeetFam.proj L)).IsTensorProduct T) {a b : L} (hab : IsLUB {a, b} ⊤)
    (hne : a ⊓ b ≠ ⊤) : ¬ SSet.PreservesSmallColimits.{w} T := fun h => by
  let e := MeetFam.underlyingIso (L := L)
  let E : (underlying (MeetFam.proj L) : SSet.{u}) ⊗ (underlying (MeetFam.proj L) : SSet.{u}) ≅
      nerve (OrderPair L) := (e ⊗ᵢ e) ≪≫ nerveProdOrderIso L
  let S : Set (OrderPair L) := {⟨a, b⟩, ⟨b, a⟩}
  have hS : IsLUB S ⟨⊤, ⊤⟩ := by
    refine ⟨fun _ _ => ⟨le_top, le_top⟩, fun z hz => ?_⟩
    have h1 : (⟨a, b⟩ : OrderPair L) ≤ z := hz (Or.inl rfl)
    have h2 : (⟨b, a⟩ : OrderPair L) ≤ z := hz (Or.inr rfl)
    refine ⟨hab.2 ?_, hab.2 ?_⟩
    · rintro _ (rfl | rfl)
      exacts [h1.1, h2.1]
    · rintro _ (rfl | rfl)
      exacts [h2.2, h1.2]
  have hval : ∀ v : (nerve (OrderPair L)) _⦋0⦌,
      nerveEquiv ((E.inv ≫ T ≫ e.hom).app _ v) = (nerveEquiv v).fst ⊓ (nerveEquiv v).snd :=
    fun v => by
      obtain ⟨⟨x, y⟩, rfl⟩ := (E.app (op ⦋0⦌)).toEquiv.surjective v
      have h1 : E.inv.app (op ⦋0⦌) (E.hom.app (op ⦋0⦌) (x, y)) = (x, y) :=
        (E.app (op ⦋0⦌)).toEquiv.symm_apply_apply (x, y)
      have h2 : nerveEquiv (E.hom.app (op ⦋0⦌) (x, y)) = (⟨MeetFam.val x, MeetFam.val y⟩ : OrderPair L) :=
        (congrArg nerveEquiv (nerveProdOrderIso_hom_app L _)).trans (Equiv.apply_symm_apply _ _)
      refine Eq.trans ?_ (congrArg (fun z : OrderPair L => z.fst ⊓ z.snd) h2).symm
      exact (congrArg (fun z => MeetFam.val (T.app (op ⦋0⦌) z)) h1).trans
        (val_app_of_isTensorProduct hT x y)
  have hF : SSet.PreservesSmallColimits.{w} (E.inv ≫ T ≫ e.hom) := fun K hK p c hc =>
    (mapsToColimit_of_isIso E.inv hc).comp fun c' hc' =>
      (h K hK _ c' hc').comp fun _ hc'' => mapsToColimit_of_isIso e.hom hc''
  let p := NerveColimit.setDiagram S
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p (⟨⊤, ⊤⟩ : OrderPair L)
    fun _ => ⟨le_top, le_top⟩
  have hcol : SSet.IsColimitCocone c := (isColimitCocone_nerve_iff_isLUB p c).2 (by
    rw [hc, NerveColimit.range_setDiagram]
    exact hS)
  have : Finite S := Set.toFinite _
  have h' := (mapsToColimit_nerve_iff_isLUB _ _ c).1
    (hF _ (fun _ => (inferInstance : Small.{w} S)) p c hcol)
  rw [hval, hc] at h'
  refine hne (le_antisymm le_top ((le_inf le_rfl le_rfl).trans (h'.2 ?_)))
  rintro _ ⟨k, rfl⟩
  have hk : nerveEquiv (p.app _ k) ∈ S := (NerveColimit.range_setDiagram S).subset ⟨k, rfl⟩
  refine (hval (p.app _ k)).trans_le ?_
  obtain hk | hk := hk
  · rw [hk]
  · rw [hk]
    exact (inf_comm _ _).le

end Tensor

/-- In a linear order the meet with an element commutes with least upper bounds. -/
theorem isLUB_image_inf_of_linearOrder {L : Type u} [LinearOrder L] (a : L) (S : Set L) (x : L)
    (h : IsLUB S x) : IsLUB ((a ⊓ ·) '' S) (a ⊓ x) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact inf_le_inf_left a (h.1 hs)
  · by_contra hab
    obtain ⟨ha, hx⟩ := lt_min_iff.1 (not_le.1 hab)
    obtain ⟨s, hs, hbs, -⟩ := h.exists_between hx
    exact absurd (hb ⟨s, hs, rfl⟩) (not_le.2 (lt_min ha hbs))

end FurtherTheory.PresentablyMonoidal
