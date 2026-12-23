import Canon.Lemmas.FoundationalLemmas.GoodTypes.InvolColimits
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.InfinityCat.MonoidalTensorExists
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Equivalent values do not make a tensor product

A tensor product is determined up to natural equivalence and not by its values up to
equivalence.  Sending a type with an involution without fixed point to its set of orbits times
two points gives, object by object, an isomorphic type, but it sends the involution to the
identity.  The disjoint union followed by this functor has the values of the tensor product of
these types and is not a tensor product.

## Main results

* `FoundationalLemmas.MonoidalTensor.exists_invertibleEdges_not_isMonoidalProduct`.
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open FoundationalLemmas.GoodTypes

namespace FoundationalLemmas.MonoidalTensor

/-- Two points are related if the second is the image of the first under the involution. -/
def FlipRel (X : FreeInvol) (x y : X.carrier) : Prop := y = X.flip x

/-- The orbits times two points, the involution exchanging the two. -/
def splitOrbits : FreeInvol ⥤ FreeInvol where
  obj X :=
    { carrier := Quot (FlipRel X) × Bool
      flip := fun z => (z.1, !z.2)
      flip_flip := fun z => Prod.ext rfl (Bool.not_not _)
      flip_ne := fun z h => by simpa using congrArg Prod.snd h }
  map f := ⟨Prod.map (Quot.map f.1 fun x _ h => (congrArg f.1 h).trans (f.2 x)) id, fun _ => rfl⟩
  map_id X := Subtype.ext (funext fun ⟨q, b⟩ => by induction q using Quot.ind with | mk x => rfl)
  map_comp f g := Subtype.ext (funext fun ⟨q, b⟩ => by
    induction q using Quot.ind with | mk x => rfl)

/-- Each object is isomorphic to its orbits times two points. -/
theorem nonempty_splitOrbits_iso (X : FreeInvol) : Nonempty (X ≅ splitOrbits.obj X) := by
  have hrep : ∀ x, (Quot.mk (FlipRel X) x).out = x ∨ (Quot.mk (FlipRel X) x).out = X.flip x := by
    have key : ∀ a b, Relation.EqvGen (FlipRel X) a b → a = b ∨ a = X.flip b := fun a b h => by
      induction h with
      | rel a b h => exact Or.inr (((X.flip_flip a).symm).trans (congrArg X.flip h.symm))
      | refl a => exact Or.inl rfl
      | symm a b _ ih => exact ih.imp Eq.symm fun h => by rw [h, X.flip_flip]
      | trans a b c _ _ ih ih' =>
        rcases ih with rfl | rfl <;> rcases ih' with rfl | rfl <;> simp [X.flip_flip]
    exact fun x => key _ _ (Quot.eqvGen_exact (Quot.out_eq _))
  let g : splitOrbits.obj X ⟶ X :=
    ⟨fun z => if z.2 then X.flip z.1.out else z.1.out, fun ⟨q, b⟩ => by
      cases b <;> simp [splitOrbits, X.flip_flip]⟩
  have hg : Function.Bijective g.1 := by
    refine ⟨fun ⟨q, b⟩ ⟨q', b'⟩ h => ?_, fun x => ?_⟩
    · have hq : ∀ q b, Quot.mk (FlipRel X) (g.1 (q, b)) = q := fun q b => by
        cases b
        · exact Quot.out_eq q
        · exact (Quot.sound (r := FlipRel X) rfl).symm.trans (Quot.out_eq q)
      have hqq : q = q' := (hq q b).symm.trans ((congrArg _ h).trans (hq q' b'))
      subst hqq
      cases b <;> cases b'
      · rfl
      · exact absurd h.symm (X.flip_ne _)
      · exact absurd h (X.flip_ne _)
      · rfl
    · rcases hrep x with h | h
      · exact ⟨(Quot.mk _ x, false), h⟩
      · exact ⟨(Quot.mk _ x, true), (congrArg X.flip h).trans (X.flip_flip x)⟩
  have := FreeInvol.isIso_of_bijective g hg
  exact ⟨(asIso g).symm⟩

/-- The disjoint union followed by the orbits times two points is not isomorphic to the disjoint
union: it sends the pair of the involutions to the identity. -/
theorem not_nonempty_sum_iso_comp_splitOrbits :
    ¬ Nonempty (FreeInvol.sum ≅ FreeInvol.sum ⋙ splitOrbits) := by
  rintro ⟨θ⟩
  let X : FreeInvol := InvolShape.incl.obj (.of 1)
  let σ : X ⟶ X := ⟨X.flip, fun _ => rfl⟩
  let P : FreeInvol × FreeInvol := (X, X)
  let s : P ⟶ P := (σ, σ)
  have hflip : ∀ x, (FreeInvol.sum.map s).1 x = (FreeInvol.sum.obj P).flip x := fun x => by
    cases x <;> rfl
  have hs : (FreeInvol.sum ⋙ splitOrbits).map s = 𝟙 _ := by
    refine Subtype.ext (funext fun ⟨q, b⟩ => ?_)
    induction q using Quot.ind with
    | mk x => exact Prod.ext (Quot.sound (r := FlipRel (FreeInvol.sum.obj P)) (hflip x)).symm rfl
  have h := θ.hom.naturality s
  rw [hs, Category.comp_id] at h
  have h' : FreeInvol.sum.map s = 𝟙 _ :=
    (cancel_mono (θ.hom.app P)).1 (h.trans (Category.id_comp _).symm)
  exact (FreeInvol.sum.obj P).flip_ne (Sum.inl ((0 : Fin 1), false))
    ((hflip _).symm.trans (congrFun (congrArg Subtype.val h') _))

/-- In the monoidal infinity-category of the types with an involution without fixed point with
disjoint union, some functor has values equivalent to those of a tensor product, object by
object, and is not a tensor product. -/
theorem exists_invertibleEdges_not_isMonoidalProduct {V : SSet.{1}} {p : V ⟶ NDelta.{1} 1}
    (h : IsDeltaOfSymmetric InvolFam.proj p) :
    ∃ T T', IsMonoidalProduct p T ∧
      (∀ x, ∃ e : Edge (T.app (op ⦋0⦌) x) (T'.app (op ⦋0⦌) x), IsInvertibleEdge e) ∧
      ¬ IsMonoidalProduct p T' := by
  obtain ⟨t, sq⟩ := h
  have hp := isDeltaMonoidal_of_isPullback_cut sq InvolFam.isSymmetricMonoidal_proj
  have := hp.isCoCartesianFibration.1
  obtain ⟨T, hT⟩ := hp.exists_isMonoidalProduct
  obtain ⟨u, Γ, Φ, ⟨a⟩, ⟨b⟩, ⟨c⟩, hΦ⟩ := exists_functor_of_isMonoidalProduct
    (π := InvolFam.index) InvolFam.isCoCartesianFibration_proj InvolFam.underlyingIso
    (InvolFam.fibreIso _) (fun i _ => InvolFam.exists_iso_eval_of_isAssociatedFunctor _ i)
    (fun {_} => InvolFam.exists_iso_sigma_of_isAssociatedFunctor _) sq NDelta.cutsTwo_cut hT
  let P := (u ⊗ᵢ u) ≪≫ (nerveProdIso FreeInvol FreeInvol).symm
  refine ⟨P.hom ≫ nerveMap Φ ≫ u.inv, P.hom ≫ nerveMap (Φ ⋙ splitOrbits) ≫ u.inv,
    isMonoidalProduct_of_areNaturallyEquivalent hT hΦ.symm, fun x => ?_, fun hT' => ?_⟩
  · suffices ∀ z : (nerve (FreeInvol × FreeInvol)) _⦋0⦌,
        ∃ e : Edge (u.inv.app (op ⦋0⦌) ((nerveMap Φ).app (op ⦋0⦌) z))
          (u.inv.app (op ⦋0⦌) ((nerveMap (Φ ⋙ splitOrbits)).app (op ⦋0⦌) z)),
          IsInvertibleEdge e from this (P.hom.app (op ⦋0⦌) x)
    intro z
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective z
    erw [nerveMap_app_mk₀, nerveMap_app_mk₀]
    obtain ⟨i⟩ := nonempty_splitOrbits_iso (Φ.obj y)
    exact ⟨(nerve.edgeMk i.hom).map u.inv, (isInvertibleEdge_edgeMk_of_isIso i.hom).map u.inv⟩
  · have h := ((hΦ.trans (areNaturallyEquivalent_of_isMonoidalProduct hT hT')).comp_left
      P.inv).comp_right u.hom
    simp only [P, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h
    obtain ⟨e⟩ := nonempty_iso_of_areNaturallyEquivalent_nerveMap h
    obtain ⟨d⟩ := FreeInvol.nonempty_comp_sigma_iso
      (fun he => FreeInvol.not_nonempty_fst_iso_snd ⟨a.symm ≪≫ eqToIso (by rw [he]) ≪≫ b⟩)
      NDelta.cutsTwo_cut.{1}.eq_or_eq Γ a b
    exact not_nonempty_sum_iso_comp_splitOrbits
      ⟨(c ≪≫ d).symm ≪≫ e ≪≫ Functor.isoWhiskerRight (c ≪≫ d) splitOrbits⟩

end FoundationalLemmas.MonoidalTensor
