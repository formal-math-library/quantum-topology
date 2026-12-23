import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.Links.Proofs.TensorCat.GrothendieckRing
import Canon.TensorCat.CategorificationEquivalence

/-!
# Categorifications of a based ring

A categorification of a based ring `R` is a multifusion category with an isomorphism of based rings
from `R` to its Grothendieck ring. `TensorCat.Categorification k R` consists of a linear monoidal
category that is multifusion, with such an isomorphism. `Canon.Categorification k R.basis` records
in addition kernels, cokernels and duals, and uses another model of the Grothendieck ring.

## Main results

* `Published.Links.Categorification.isMultifusion_iff`: the multifusion categories agree;
* `Published.Links.Categorification.basedRingEquiv`: so do the isomorphisms of based rings;
* `Published.Links.Categorification.equiv`: a term of `Canon.Categorification k R.basis` is a term
  of `TensorCat.Categorification k R` with a choice of an abelian structure and of duals;
* `Published.Links.Categorification.isBasedRing`: `Canon.Categorification k b` is defined for every
  basis `b` of a ring, but has terms only when `b` is the basis of a based ring.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w x v u

noncomputable section

namespace Published.Links.Categorification

section Multifusion

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- For given abelian, bilinear and rigid structures, `Canon.IsMultifusionCategory` and
`TensorCat.IsMultifusion` say the same. -/
theorem isMultifusion_iff : Canon.IsMultifusionCategory k C ↔ TensorCat.IsMultifusion k C where
  mp h :=
    have hb (X : C) : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
        (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
      obtain ⟨n, S, hS, b, hb, he⟩ := h.isSemisimpleObject X
      exact ⟨n, S, b, hS, hb, he⟩
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := h.finiteDimensional_hom
      hasFiniteLength := fun X => by
        have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
        exact TensorCat.hasFiniteLength_of_exists_bicone_simple (hb X)
      rigid := ⟨inferInstance⟩
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance
      isSemisimpleObject := hb
      enoughProjectives := ⟨fun X =>
        have := CategoryTheory.Semisimple.projective_of_isSemisimple
          (fun Y => TensorCat.IsSemisimpleObject.of_bicone (hb Y)) X
        ⟨{ p := X, f := 𝟙 X }⟩⟩
      finite_simples := by
        have := h.finite_simpleClass
        refine ⟨Nat.card (Canon.SimpleClass C),
          fun i => ((Finite.equivFin (Canon.SimpleClass C)).symm i).rep,
          fun i => inferInstance, fun X hX => ⟨Finite.equivFin _ (Canon.SimpleClass.mk X), ?_⟩⟩
        obtain ⟨e⟩ := Canon.SimpleClass.rep_mk X
        exact ⟨e.symm ≪≫ eqToIso (by simp only [Equiv.symm_apply_apply])⟩ }
  mpr h :=
    { isSemisimpleObject := fun X => by
        obtain ⟨n, S, b, hS, hb, he⟩ := h.isSemisimpleObject X
        exact ⟨n, S, hS, b, hb, he⟩
      finiteDimensional_hom := h.finite_hom
      finite_simpleClass := by
        obtain ⟨n, S, hS, hex⟩ := h.finite_simples
        refine Finite.of_surjective
          (fun i => @Canon.SimpleClass.mk C _ _ (S i) (hS i)) fun s => ?_
        obtain ⟨X, hX, rfl⟩ := Canon.SimpleClass.mk_surjective s
        obtain ⟨i, ⟨e⟩⟩ := hex X hX
        have := hS i
        exact ⟨i, Canon.SimpleClass.mk_eq_mk_iff.2 ⟨e.symm⟩⟩ }

end Multifusion

section Iso

variable (k : Type w) (C : Type u) [Category.{v} C] [Abelian C]
  [∀ X : C, IsArtinianObject X] [∀ X : C, IsNoetherianObject X]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesFiniteLimits (tensorLeft X)] [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- The isomorphism between the two Grothendieck rings of `C` carries the distinguished basis onto
the set of classes of simple objects. -/
theorem image_range_basis :
    (GrothendieckRing.equiv k C).symm '' Set.range (Canon.GrothendieckRing.basis k C) =
      TensorCat.GrothendieckRing.simpleClasses C :=
  ((GrothendieckRing.equiv k C).toEquiv.eq_image_iff_symm_image_eq _ _).1
    (GrothendieckRing.image_simpleClasses k C).symm

variable {ι A : Type*} [Ring A] {b : Module.Basis ι ℤ A}

/-- An isomorphism of based rings in the sense of `Canon.BasedRingEquiv`, followed by the
isomorphism `GrothendieckRing.equiv` of the two Grothendieck rings, is one in the sense of
`IsBasedRingIso`. -/
theorem isBasedRingIso (f : Canon.BasedRingEquiv b (Canon.GrothendieckRing.basis k C)) :
    IsBasedRingIso (Set.range b) (TensorCat.GrothendieckRing.simpleClasses C)
      (f.toRingEquiv.trans (GrothendieckRing.equiv k C).symm) := by
  rw [IsBasedRingIso, ← image_range_basis k C, RingEquiv.coe_trans, Set.image_comp]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨f.indexEquiv i, (f.map_basis i).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨f.indexEquiv.symm s, rfl⟩, by rw [f.map_basis, Equiv.apply_symm_apply]⟩

variable (b) in
/-- The isomorphisms of based rings from a ring with basis `b` to the Grothendieck ring of `C`, in
the sense of `Canon.BasedRingEquiv` and in that of `IsBasedRingIso`, correspond to each other under
`GrothendieckRing.equiv`. -/
def basedRingEquiv : Canon.BasedRingEquiv b (Canon.GrothendieckRing.basis k C) ≃
    {e : A ≃+* TensorCat.GrothendieckRing C //
      IsBasedRingIso (Set.range b) (TensorCat.GrothendieckRing.simpleClasses C) e} :=
  .ofBijective
    (fun f => ⟨f.toRingEquiv.trans (GrothendieckRing.equiv k C).symm, isBasedRingIso k C f⟩) <| by
    constructor
    · rintro ⟨f, i, hf⟩ ⟨g, j, hg⟩ h
      obtain rfl : f = g := RingEquiv.ext fun a => (GrothendieckRing.equiv k C).symm.injective
        (DFunLike.congr_fun (congrArg Subtype.val h) a)
      obtain rfl : i = j := Equiv.ext fun a =>
        (Canon.GrothendieckRing.basis k C).injective ((hf a).symm.trans (hg a))
      rfl
    · rintro ⟨e, he⟩
      have h (i : ι) : ∃ s, GrothendieckRing.equiv k C (e (b i)) =
          Canon.GrothendieckRing.basis k C s := by
        have hi : e (b i) ∈ TensorCat.GrothendieckRing.simpleClasses C :=
          he ▸ Set.mem_image_of_mem e (Set.mem_range_self i)
        rw [← image_range_basis k C] at hi
        obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hi
        exact ⟨s, by rw [← hs, RingEquiv.apply_symm_apply]⟩
      choose s hs using h
      have hs' : Function.Bijective s := by
        constructor
        · intro i j hij
          exact b.injective (e.injective ((GrothendieckRing.equiv k C).injective
            (by rw [hs, hs, hij])))
        · intro t
          have ht : (GrothendieckRing.equiv k C).symm (Canon.GrothendieckRing.basis k C t) ∈
              e '' Set.range b :=
            he ▸ image_range_basis k C ▸ Set.mem_image_of_mem _ (Set.mem_range_self t)
          obtain ⟨_, ⟨i, rfl⟩, hi⟩ := ht
          exact ⟨i, (Canon.GrothendieckRing.basis k C).injective
            (by rw [← hs, hi, RingEquiv.apply_symm_apply])⟩
      exact ⟨⟨e.trans (GrothendieckRing.equiv k C), .ofBijective s hs', hs⟩,
        Subtype.ext (RingEquiv.ext fun a => (GrothendieckRing.equiv k C).symm_apply_apply (e a))⟩

end Iso

section Categorification

variable {k : Type w} [Field k] [IsAlgClosed k] {R : BundledBasedRing.{x}}

/-- The choices that `Canon.Categorification` records and `TensorCat.Categorification` does not: an
abelian structure with the given addition of morphisms, and duals for the objects. -/
abbrev Choices (𝒞 : TensorCat.Categorification.{w, x, v, u} k R) : Type (max u v) :=
  {a : Abelian 𝒞.carrier // a.toPreadditive = 𝒞.preadditive} × RigidCategory 𝒞.carrier

/-- The categorification in the sense of `TensorCat.Categorification` given by one in the sense of
`Canon.Categorification`: the linear monoidal category is the same, and the isomorphism with its
Grothendieck ring is the same up to `GrothendieckRing.equiv`. -/
def toTensorCat (𝒞 : Canon.Categorification.{w, v, u} k R.basis) :
    TensorCat.Categorification.{w, x, v, u} k R where
  carrier := 𝒞.category.carrier
  isMultifusion := (isMultifusion_iff k _).1 𝒞.category.isMultifusionCategory
  iso := 𝒞.ringEquiv.toRingEquiv.trans (GrothendieckRing.equiv k 𝒞.category.carrier).symm
  map_basis := isBasedRingIso k _ 𝒞.ringEquiv

/-- `toTensorCat` keeps the matching of the basis with the simple objects: the isomorphism sends
`R.basis i` to the class of the simple object that belongs to `i`. -/
theorem toTensorCat_iso_basis (𝒞 : Canon.Categorification.{w, v, u} k R.basis) (i : R.Index) :
    (toTensorCat 𝒞).iso (R.basis i) =
      TensorCat.GrothendieckRing.mk (𝒞.ringEquiv.indexEquiv i).rep :=
  (congrArg (GrothendieckRing.equiv k 𝒞.category.carrier).symm (𝒞.ringEquiv.map_basis i)).trans
    (GrothendieckRing.equiv_symm_basis k _)

/-- The choices recorded by a categorification in the sense of `Canon.Categorification`. -/
def choices (𝒞 : Canon.Categorification.{w, v, u} k R.basis) : Choices (toTensorCat 𝒞) :=
  ⟨⟨𝒞.category.abelian, rfl⟩, 𝒞.category.rigid⟩

section Inverse

variable {C : Type u} [Category.{v} C] [P : Preadditive C] [Linear k C] [MonoidalCategory C]
  (h : TensorCat.IsMultifusion k C) (e : {e : R.carrier ≃+* TensorCat.GrothendieckRing C //
    IsBasedRingIso (Set.range R.basis) (TensorCat.GrothendieckRing.simpleClasses C) e})
  (a : {a : Abelian C // a.toPreadditive = P}) (r : RigidCategory C)

/-- The categorification in the sense of `Canon.Categorification` given by a linear monoidal
category `C` that is multifusion, an isomorphism `e` of based rings to its Grothendieck ring, an
abelian structure on `C` and duals for its objects. -/
def ofTensorCat : Canon.Categorification.{w, v, u} k R.basis := by
  obtain ⟨a, rfl⟩ := a
  have := h.monoidalPreadditiveB
  have := h.monoidalLinear
  have := (isMultifusion_iff k C).2 h
  exact { category := { carrier := C }, ringEquiv := (basedRingEquiv k C R.basis).symm e }

theorem toTensorCat_ofTensorCat :
    (⟨toTensorCat (ofTensorCat h e a r), choices (ofTensorCat h e a r)⟩ :
      Σ 𝒞 : TensorCat.Categorification.{w, x, v, u} k R, Choices 𝒞) =
        ⟨⟨C, h, e.1, e.2⟩, a, r⟩ := by
  obtain ⟨a, rfl⟩ := a
  have := h.monoidalPreadditiveB
  have := h.monoidalLinear
  have := (isMultifusion_iff k C).2 h
  conv_rhs => rw [← (basedRingEquiv k C R.basis).apply_symm_apply e]
  rfl

end Inverse

variable (k R) in
/-- **Categorifications of a based ring.** A categorification of the based ring `R` in the sense of
`Canon.Categorification` is the same as one in the sense of `TensorCat.Categorification`, given by
`toTensorCat`, together with a choice of an abelian structure and of duals for the objects. -/
def equiv : Canon.Categorification.{w, v, u} k R.basis ≃
    Σ 𝒞 : TensorCat.Categorification.{w, x, v, u} k R, Choices 𝒞 where
  toFun 𝒞 := ⟨toTensorCat 𝒞, choices 𝒞⟩
  invFun x := ofTensorCat x.1.isMultifusion ⟨x.1.iso, x.1.map_basis⟩ x.2.1 x.2.2
  left_inv 𝒞 := congrArg (Canon.Categorification.mk 𝒞.category)
    ((basedRingEquiv k 𝒞.category.carrier R.basis).symm_apply_apply 𝒞.ringEquiv)
  right_inv x := toTensorCat_ofTensorCat x.1.isMultifusion ⟨x.1.iso, x.1.map_basis⟩ x.2.1 x.2.2

/-- Every categorification in the sense of `TensorCat.Categorification` is given by one in the sense
of `Canon.Categorification`. -/
theorem toTensorCat_surjective : Function.Surjective
    (toTensorCat : Canon.Categorification.{w, v, u} k R.basis →
      TensorCat.Categorification.{w, x, v, u} k R) := by
  intro 𝒞
  obtain ⟨a, ha⟩ := 𝒞.isMultifusion.abelian
  obtain ⟨r⟩ := 𝒞.isMultifusion.rigid
  exact ⟨(equiv k R).symm ⟨𝒞, ⟨a, ha⟩, r⟩, congrArg Sigma.fst ((equiv k R).apply_symm_apply _)⟩

/-- `Canon.Categorification k b` makes sense for every basis `b` of a ring. If it has a term, then
the ring with this basis is a based ring, so that nothing is lost by taking a based ring as the
object to be categorified. -/
theorem isBasedRing {ι A : Type*} [Ring A] {b : Module.Basis ι ℤ A}
    (𝒞 : Canon.Categorification.{w, v, u} k b) : IsBasedRing b := by
  have := (isMultifusion_iff k _).1 𝒞.category.isMultifusionCategory
  refine IsBasedRing.of_map_ringEquiv
    (𝒞.ringEquiv.toRingEquiv.trans (GrothendieckRing.equiv k 𝒞.category.carrier).symm) b
    (TensorCat.GrothendieckRing.isBasedRing_of_range_eq k _ ?_)
  rw [← isBasedRingIso k _ 𝒞.ringEquiv, ← Set.range_comp]
  exact congrArg Set.range (funext fun i => Module.Basis.map_apply _ _ i)

end Categorification

end Published.Links.Categorification
