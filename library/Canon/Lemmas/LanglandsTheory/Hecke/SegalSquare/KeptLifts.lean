import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.SquareFunctor

/-!
# Lifts through a map along which objects correspond

Let a category be cofibred in groupoids over operations and algebras and let the transport along a
map of operations be fully faithful over an algebra.  Then a morphism over a composite with that
map lifts uniquely through every morphism over it.

## Main results

* `LanglandsTheory.Hecke.existsUnique_factor_isHomLift`: factorisations of lifts.
* `LanglandsTheory.Hecke.existsUnique_lift_of_fullyFaithful`: lifts through such a morphism.
-/

universe u v

open CategoryTheory LanglandsSpectral DerivedGeometry
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B]
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)

include hlift in
/-- Maps out of the image of an object lift at it. -/
theorem exists_lift_of_obj_eq {a : C} {d d' : B × CommAlgCat.{u} k} (h : p.obj a = d)
    (f : d ⟶ d') : ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ := by
  subst h
  exact hlift a f

include hfac in
/-- A lift of a composite factors uniquely through a lift of its first map. -/
theorem existsUnique_factor_isHomLift {a b c : C} {d d' d'' : B × CommAlgCat.{u} k}
    {f : d ⟶ d'} {g : d' ⟶ d''} (φ : a ⟶ b) (v : a ⟶ c) (hφ : p.IsHomLift f φ)
    (hv : p.IsHomLift (f ≫ g) v) : ∃! χ : b ⟶ c, p.IsHomLift g χ ∧ φ ≫ χ = v := by
  obtain rfl := IsHomLift.domain_eq p f φ
  obtain rfl := IsHomLift.codomain_eq p f φ
  obtain rfl := IsHomLift.codomain_eq p (f ≫ g) v
  obtain rfl : f = p.map φ := IsHomLift.eq_of_isHomLift p f φ
  obtain ⟨χ, ⟨hχ, h⟩, hu⟩ := hfac φ v g (IsHomLift.eq_of_isHomLift p _ v)
  exact ⟨χ, ⟨hχ ▸ IsHomLift.map p χ, h⟩, fun χ' h' =>
    have := h'.1
    hu χ' ⟨(IsHomLift.eq_of_isHomLift p g χ').symm, h'.2⟩⟩

include hfac in
/-- Morphisms over an identity are invertible. -/
theorem isIso_of_isHomLift_id {a b : C} {d : B × CommAlgCat.{u} k} (w : a ⟶ b)
    (hw : p.IsHomLift (𝟙 d) w) : IsIso w := by
  have key : ∀ {a b : C} (w : a ⟶ b), p.IsHomLift (𝟙 d) w →
      ∃ χ : b ⟶ a, p.IsHomLift (𝟙 d) χ ∧ w ≫ χ = 𝟙 a := fun {a b} w hw =>
    (existsUnique_factor_isHomLift hfac w (𝟙 a) hw (by
      rw [Category.id_comp]; exact IsHomLift.id (IsHomLift.domain_eq p (𝟙 d) w))).exists
  obtain ⟨χ, hχ, h⟩ := key w hw
  obtain ⟨w', -, h'⟩ := key χ hχ
  refine ⟨χ, h, ?_⟩
  have : w' = w := by rw [← Category.id_comp w', ← h, Category.assoc, h', Category.comp_id]
  exact this ▸ h'

variable {ρ σ τ : B} {R : CommAlgCat.{u} k}

/-- The objects over an operation and an algebra. -/
abbrev FibreObjects (σ : B) (R : CommAlgCat.{u} k) :=
  (operationFibre p hlift hfac σ).p.Fiber R

include hlift hfac in
/-- A morphism in the fibre lies over the identity. -/
theorem isHomLift_fibre {a b : FibreObjects hlift hfac σ R} (φ : a ⟶ b) :
    p.IsHomLift (𝟙 (σ, R)) φ.1.1 := by
  have h := φ.2
  refine IsHomLift.of_fac' p _ _ (Prod.ext a.1.2 a.2) (Prod.ext b.1.2 b.2) (Prod.ext ?_ ?_)
  · rw [fiber_map_fst p φ.1]
    simp
  · exact (IsHomLift.fac' (operationFibre p hlift hfac σ).p (𝟙 R) φ.1).trans (by simp)

/-- A morphism over the identity is one in the fibre. -/
def fibreObjectsHom {a b : FibreObjects hlift hfac σ R} (m : a.1.1 ⟶ b.1.1)
    (hm : p.IsHomLift (𝟙 (σ, R)) m) : a ⟶ b :=
  ⟨⟨m, IsHomLift.of_fac' _ _ _ a.1.2 b.1.2
      ((congrArg Prod.fst (IsHomLift.fac' p (𝟙 (σ, R)) m)).trans (by simp))⟩,
    IsHomLift.of_fac' _ _ _ a.2 b.2
      ((congrArg Prod.snd (IsHomLift.fac' p (𝟙 (σ, R)) m)).trans (by simp))⟩

/-- Maps of operations over an algebra compose as operations do. -/
theorem mkHom_comp_mkHom (o : ρ ⟶ σ) (q : σ ⟶ τ) :
    (Prod.mkHom o (𝟙 R) : (ρ, R) ⟶ (σ, R)) ≫ (Prod.mkHom q (𝟙 R) : (σ, R) ⟶ (τ, R)) =
      Prod.mkHom (o ≫ q) (𝟙 R) :=
  Prod.ext rfl (Category.id_comp _)

include hlift hfac in
/-- **A morphism over a composite lifts uniquely through a morphism over its second map** when
transport along that map is fully faithful over the algebra. -/
theorem existsUnique_lift_of_fullyFaithful (o : ρ ⟶ σ) (q : σ ⟶ τ)
    [(Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (operationTransport p hlift hfac q) R)).Full]
    [(Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (operationTransport p hlift hfac q) R)).Faithful]
    {A B' E : C} (qc : B' ⟶ E) (v : A ⟶ E)
    (hqc : p.IsHomLift (Prod.mkHom q (𝟙 R) : (σ, R) ⟶ (τ, R)) qc)
    (hv : p.IsHomLift (Prod.mkHom (o ≫ q) (𝟙 R) : (ρ, R) ⟶ (τ, R)) v) :
    ∃! vc : A ⟶ B', p.IsHomLift (Prod.mkHom o (𝟙 R) : (ρ, R) ⟶ (σ, R)) vc ∧ vc ≫ qc = v := by
  let G := Functor.Fiber.inducedFunctor
    (fiberInclusion_comp_eq (operationTransport p hlift hfac q) R)
  let fo : (ρ, R) ⟶ (σ, R) := Prod.mkHom o (𝟙 R)
  let fq : (σ, R) ⟶ (τ, R) := Prod.mkHom q (𝟙 R)
  have hA : p.obj A = (ρ, R) :=
    IsHomLift.domain_eq p (Prod.mkHom (o ≫ q) (𝟙 R) : (ρ, R) ⟶ (τ, R)) v
  have hB : p.obj B' = (σ, R) := IsHomLift.domain_eq p fq qc
  obtain ⟨A₁, φ, hφ⟩ := exists_lift_of_obj_eq hlift hA fo
  have hA₁ : p.obj A₁ = (σ, R) := IsHomLift.codomain_eq p fo φ
  let a : FibreObjects hlift hfac σ R :=
    ⟨⟨A₁, congrArg Prod.fst hA₁⟩, congrArg Prod.snd hA₁⟩
  let b : FibreObjects hlift hfac σ R :=
    ⟨⟨B', congrArg Prod.fst hB⟩, congrArg Prod.snd hB⟩
  have hta := isHomLift_transportHom hlift q a.1 (R := R) (congrArg Prod.snd hA₁)
  have htb := isHomLift_transportHom hlift q b.1 (R := R) (congrArg Prod.snd hB)
  obtain ⟨v₁, ⟨hv₁, hv₁'⟩, uv₁⟩ := existsUnique_factor_isHomLift hfac (g := fq) φ v hφ
    (by rw [show fo ≫ fq = _ from mkHom_comp_mkHom o q]; exact hv)
  obtain ⟨wa, ⟨hwa, hwa'⟩, uwa⟩ := existsUnique_factor_isHomLift hfac (g := 𝟙 _)
    (transportHom p hlift q a.1) v₁ hta (by rw [Category.comp_id]; exact hv₁)
  obtain ⟨wb, ⟨hwb, hwb'⟩, -⟩ := existsUnique_factor_isHomLift hfac (g := 𝟙 _)
    (transportHom p hlift q b.1) qc htb (by rw [Category.comp_id]; exact hqc)
  have := isIso_of_isHomLift_id hfac wb hwb
  have hinv : p.IsHomLift (𝟙 (τ, R)) (inv wb) := IsHomLift.lift_id_inv_isIso p (τ, R) wb
  have hw : p.IsHomLift (𝟙 (τ, R)) (wa ≫ inv wb) := inferInstance
  let m : G.obj a ⟶ G.obj b :=
    fibreObjectsHom hlift hfac (a := G.obj a) (b := G.obj b) (wa ≫ inv wb) hw
  let n : a ⟶ b := G.preimage m
  have hn : (G.map n).1.1 = wa ≫ inv wb := congrArg (fun z => z.1.1) (G.map_preimage m)
  have hsq : ∀ n : a ⟶ b, transportHom p hlift q a.1 ≫ (G.map n).1.1 ≫ wb = n.1.1 ≫ qc := by
    intro n
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ wb) (transportHom_map hlift hfac q n.1).symm).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (n.1.1 ≫ ·) hwb')
  refine ⟨φ ≫ n.1.1, ⟨?_, ?_⟩, ?_⟩
  · have := isHomLift_fibre hlift hfac n
    rw [← Category.comp_id (Prod.mkHom o (𝟙 R) : (ρ, R) ⟶ (σ, R))]
    exact inferInstance
  · rw [Category.assoc, ← hsq n, hn, Category.assoc, IsIso.inv_hom_id, Category.comp_id, hwa',
      hv₁']
  · rintro vc ⟨hvc, hvc'⟩
    obtain ⟨n₁, ⟨hn₁, hn₁'⟩, -⟩ := existsUnique_factor_isHomLift hfac (g := 𝟙 _) φ vc hφ
      (by rw [Category.comp_id]; exact hvc)
    let n' : a ⟶ b := fibreObjectsHom hlift hfac (a := a) (b := b) n₁ hn₁
    have h₁ : n₁ ≫ qc = v₁ := uv₁ _ ⟨by rw [← Category.id_comp fq]; exact inferInstance, by
      rw [← Category.assoc, hn₁', hvc']⟩
    have h₂ : (G.map n').1.1 ≫ wb = wa := by
      refine uwa _ ⟨?_, (hsq n').trans h₁⟩
      have := isHomLift_fibre hlift hfac (G.map n')
      exact inferInstance
    have h₃ : (G.map n').1.1 = (G.map n).1.1 := by
      rw [hn, ← h₂, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have h₄ : n' = n :=
      G.map_injective (Functor.Fiber.hom_ext (Functor.Fiber.hom_ext h₃))
    rw [← hn₁', ← h₄]
    rfl

end LanglandsTheory.Hecke

end
