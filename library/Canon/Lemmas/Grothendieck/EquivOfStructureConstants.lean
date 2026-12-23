import Canon.Lemmas.Grothendieck.BasedRing

/-!
# Grothendieck rings with the same structure constants are isomorphic

Let `D` and `D'` be semisimple multitensor categories whose simple objects are labelled by the
same type `Λ`: families `S : Λ → D` and `S' : Λ → D'` of simple objects, pairwise non-isomorphic
and exhausting the simple objects up to isomorphism. If for all labels `a`, `b` the classes of
`S a ⊗ S b` and of `S' a ⊗ S' b` are the same integral combination of the classes of the
labelled simple objects, then the Grothendieck rings of `D` and `D'` are isomorphic by a ring
isomorphism that maps the class of `S a` to the class of `S' a` and the set of classes of simple
objects onto the set of classes of simple objects.

* `TensorCat.GrothendieckRing.exists_basis_of_labelling`: the classes of the labelled simple
  objects form a basis of the Grothendieck ring.
* `TensorCat.GrothendieckRing.simpleClasses_eq_range_of_labelling`: they are the classes of
  simple objects.
* `TensorCat.GrothendieckRing.exists_ringEquiv_of_forall_exists_finsupp`: the isomorphism, from
  a common expansion of the products.
* `TensorCat.GrothendieckRing.exists_ringEquiv_of_forall_iso_iff`: the same for labels with
  repetitions, when the same pairs of labels give isomorphic objects in both categories.
-/

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory MonoidalCategory Module

universe w v u v' u' x

section Labelling

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C] {Λ : Type x} (S : Λ → C)

omit [Preadditive C] [Linear k C] [IsMultitensor k C] [IsSemisimple C] in
/-- If every simple object is isomorphic to a member of a family of simple objects, then the
classes of simple objects in the Grothendieck ring are the classes of the members of the
family. -/
theorem simpleClasses_eq_range_of_labelling [Limits.HasZeroMorphisms C]
    (hS : ∀ a, Simple (S a))
    (hsurj : ∀ Z : C, Simple Z → ∃ a, Nonempty (Z ≅ S a)) :
    simpleClasses C = Set.range fun a => (mk (S a) : GrothendieckRing C) := by
  ext y
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    obtain ⟨a, ⟨e⟩⟩ := hsurj Z hZ
    exact ⟨a, (mk_eq_of_iso e).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨S a, hS a, rfl⟩

include k in
/-- In a semisimple multitensor category, the classes of a family of simple objects that are
pairwise non-isomorphic and exhaust the simple objects up to isomorphism form a basis of the
Grothendieck ring over `ℤ`. -/
theorem exists_basis_of_labelling (hS : ∀ a, Simple (S a))
    (hinj : ∀ a b, Nonempty (S a ≅ S b) → a = b)
    (hsurj : ∀ Z : C, Simple Z → ∃ a, Nonempty (Z ≅ S a)) :
    ∃ b : Basis Λ ℤ (GrothendieckRing C), ∀ a, b a = mk (S a) := by
  obtain ⟨b₀, hb₀⟩ := exists_basis_simpleClass k (C := C)
  let f : Λ → SimpleClass C := fun a => @SimpleClass.mk C _ _ (S a) (hS a)
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have := hS a
      have := hS b
      exact hinj a b ((SimpleClass.mk_eq_mk_iff (S a) (S b)).mp hab)
    · intro c
      obtain ⟨a, ⟨e⟩⟩ := hsurj c.out inferInstance
      refine ⟨a, ?_⟩
      have := hS a
      rw [← SimpleClass.mk_out c]
      exact (SimpleClass.mk_eq_mk_iff _ _).mpr ⟨e.symm⟩
  refine ⟨b₀.reindex (Equiv.ofBijective f hf).symm, fun a => ?_⟩
  rw [Basis.reindex_apply, Equiv.symm_symm, Equiv.ofBijective_apply, hb₀]
  have := hS a
  exact mk_eq_of_iso (SimpleClass.nonempty_out_mk_iso (S a)).some

end Labelling

section Equiv

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsMultitensor k D] [IsSemisimple D] {D' : Type u'} [Category.{v'} D']
  [Preadditive D'] [Linear k D'] [MonoidalCategory D'] [IsMultitensor k D'] [IsSemisimple D']
  {Λ : Type x} (S : Λ → D) (S' : Λ → D')

include k in
/-- **Equal structure constants give isomorphic Grothendieck rings.** Let `D` and `D'` be
semisimple multitensor categories, and `S : Λ → D`, `S' : Λ → D'` families of simple objects,
each pairwise non-isomorphic and exhausting the simple objects up to isomorphism. If for all
labels `a`, `b` there is one finitely supported integral function `x` on `Λ` such that the class
of `S a ⊗ S b` is the combination of the classes of the `S c` with the coefficients `x c`, and
the class of `S' a ⊗ S' b` is the combination of the classes of the `S' c` with the same
coefficients, then there is a ring isomorphism between the Grothendieck rings that maps the
class of `S a` to the class of `S' a` for every `a`, and the set of classes of simple objects
onto the set of classes of simple objects. -/
theorem exists_ringEquiv_of_forall_exists_finsupp (hS : ∀ a, Simple (S a))
    (hS' : ∀ a, Simple (S' a)) (hinj : ∀ a b, Nonempty (S a ≅ S b) → a = b)
    (hinj' : ∀ a b, Nonempty (S' a ≅ S' b) → a = b)
    (hsurj : ∀ Z : D, Simple Z → ∃ a, Nonempty (Z ≅ S a))
    (hsurj' : ∀ Z : D', Simple Z → ∃ a, Nonempty (Z ≅ S' a))
    (hmul : ∀ a b, ∃ x : Λ →₀ ℤ,
      (mk (S a ⊗ S b) : GrothendieckRing D) = x.sum (fun c m => m • mk (S c)) ∧
      (mk (S' a ⊗ S' b) : GrothendieckRing D') = x.sum fun c m => m • mk (S' c)) :
    ∃ i : GrothendieckRing D ≃+* GrothendieckRing D',
      (∀ a, i (mk (S a)) = mk (S' a)) ∧ i '' simpleClasses D = simpleClasses D' := by
  obtain ⟨b, hb⟩ := exists_basis_of_labelling k S hS hinj hsurj
  obtain ⟨b', hb'⟩ := exists_basis_of_labelling k S' hS' hinj' hsurj'
  let e : GrothendieckRing D ≃ₗ[ℤ] GrothendieckRing D' := b.equiv b' (Equiv.refl Λ)
  have he : ∀ a, e (mk (S a)) = mk (S' a) := fun a => by
    rw [← hb, ← hb', Basis.equiv_apply, Equiv.refl_apply]
  have hbil : (LinearMap.mul ℤ (GrothendieckRing D)).compr₂ e.toLinearMap =
      (LinearMap.mul ℤ (GrothendieckRing D')).compl₁₂ e.toLinearMap e.toLinearMap := by
    refine b.ext fun a => b.ext fun c => ?_
    obtain ⟨x, hx, hx'⟩ := hmul a c
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LinearMap.mul_apply', LinearEquiv.coe_coe, hb, hb, he, he, ← mk_tensor, ← mk_tensor, hx,
      hx', Finsupp.sum, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [map_zsmul, he]
  have hmulE : ∀ y z, e (y * z) = e y * e z := fun y z => by
    have h := LinearMap.congr_fun (LinearMap.congr_fun hbil y) z
    rwa [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LinearMap.mul_apply'] at h
  refine ⟨{ e.toAddEquiv with map_mul' := hmulE }, he, ?_⟩
  rw [simpleClasses_eq_range_of_labelling S hS hsurj,
    simpleClasses_eq_range_of_labelling S' hS' hsurj', ← Set.range_comp]
  exact congrArg Set.range (funext he)

include k in
/-- **Equal structure constants give isomorphic Grothendieck rings**, for labels with
repetitions. Let `D` and `D'` be semisimple multitensor categories, and `T : L → D`,
`T' : L → D'` families of simple objects that exhaust the simple objects up to isomorphism and in
which the same pairs of labels give isomorphic objects: `T a ≅ T b` exactly when `T' a ≅ T' b`.
If for all labels `a`, `b` there is one finitely supported integral function `x` on `L` such that
the class of `T a ⊗ T b` is the combination of the classes of the `T c` with the coefficients
`x c`, and the class of `T' a ⊗ T' b` is the combination of the classes of the `T' c` with the
same coefficients, then there is a ring isomorphism between the Grothendieck rings that maps the
class of `T a` to the class of `T' a` for every `a`, and the set of classes of simple objects
onto the set of classes of simple objects. -/
theorem exists_ringEquiv_of_forall_iso_iff {L : Type x} (T : L → D) (T' : L → D')
    (hT : ∀ a, Simple (T a)) (hT' : ∀ a, Simple (T' a))
    (hiso : ∀ a b, Nonempty (T a ≅ T b) ↔ Nonempty (T' a ≅ T' b))
    (hsurj : ∀ Z : D, Simple Z → ∃ a, Nonempty (Z ≅ T a))
    (hsurj' : ∀ Z : D', Simple Z → ∃ a, Nonempty (Z ≅ T' a))
    (hmul : ∀ a b, ∃ x : L →₀ ℤ,
      (mk (T a ⊗ T b) : GrothendieckRing D) = x.sum (fun c m => m • mk (T c)) ∧
      (mk (T' a ⊗ T' b) : GrothendieckRing D') = x.sum fun c m => m • mk (T' c)) :
    ∃ i : GrothendieckRing D ≃+* GrothendieckRing D',
      (∀ a, i (mk (T a)) = mk (T' a)) ∧ i '' simpleClasses D = simpleClasses D' := by
  classical
  let r : Setoid L :=
    { r := fun a b => Nonempty (T a ≅ T b)
      iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩ }
  have hout : ∀ a : L, Nonempty (T (Quotient.out (Quotient.mk r a)) ≅ T a) := fun a =>
    Quotient.mk_out (s := r) a
  have hout' : ∀ a : L, Nonempty (T' (Quotient.out (Quotient.mk r a)) ≅ T' a) := fun a =>
    (hiso _ _).mp (hout a)
  have hmk : ∀ a : L, (mk (T (Quotient.out (Quotient.mk r a))) : GrothendieckRing D) = mk (T a) :=
    fun a => mk_eq_of_iso (hout a).some
  have hmk' : ∀ a : L,
      (mk (T' (Quotient.out (Quotient.mk r a))) : GrothendieckRing D') = mk (T' a) :=
    fun a => mk_eq_of_iso (hout' a).some
  have hinj : ∀ a b : Quotient r, Nonempty (T a.out ≅ T b.out) → a = b := fun a b h => by
    rw [← Quotient.out_eq a, ← Quotient.out_eq b]
    exact Quotient.sound h
  obtain ⟨i, hi, himg⟩ := exists_ringEquiv_of_forall_exists_finsupp k
    (fun a : Quotient r => T a.out) (fun a : Quotient r => T' a.out) (fun a => hT _)
    (fun a => hT' _) hinj (fun a b h => hinj a b ((hiso _ _).mpr h))
    (fun Z hZ => by
      obtain ⟨a, ⟨e⟩⟩ := hsurj Z hZ
      exact ⟨Quotient.mk r a, ⟨e ≪≫ (hout a).some.symm⟩⟩)
    (fun Z hZ => by
      obtain ⟨a, ⟨e⟩⟩ := hsurj' Z hZ
      exact ⟨Quotient.mk r a, ⟨e ≪≫ (hout' a).some.symm⟩⟩)
    (fun a b => by
      obtain ⟨x, hx, hx'⟩ := hmul a.out b.out
      refine ⟨x.mapDomain (Quotient.mk r), ?_, ?_⟩
      · rw [hx, Finsupp.sum_mapDomain_index
          (h := fun (c : Quotient r) (m : ℤ) => m • (mk (T c.out) : GrothendieckRing D))
          (fun c => zero_smul ℤ _) (fun c m₁ m₂ => add_smul m₁ m₂ _)]
        exact Finset.sum_congr rfl fun c _ => by
          change x c • mk (T c) = x c • mk (T (Quotient.out (Quotient.mk r c)))
          rw [hmk]
      · rw [hx', Finsupp.sum_mapDomain_index
          (h := fun (c : Quotient r) (m : ℤ) => m • (mk (T' c.out) : GrothendieckRing D'))
          (fun c => zero_smul ℤ _) (fun c m₁ m₂ => add_smul m₁ m₂ _)]
        exact Finset.sum_congr rfl fun c _ => by
          change x c • mk (T' c) = x c • mk (T' (Quotient.out (Quotient.mk r c)))
          rw [hmk'])
  refine ⟨i, fun a => ?_, himg⟩
  rw [← hmk a, ← hmk' a]
  exact hi (Quotient.mk r a)

end Equiv

end GrothendieckRing

end TensorCat
