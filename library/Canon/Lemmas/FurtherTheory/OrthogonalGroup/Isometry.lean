/-
Isometries of the group of simple objects and braided autoequivalences.
-/
import Canon.Lemmas.FurtherTheory.OrthogonalGroup.FixedSimples
import Canon.Lemmas.TensorCat.PointedBraided.Classification
import Canon.Lemmas.TensorCat.PointedBraided.Correspondence
import Canon.TensorCat.Picard.AutoequivalenceGroup

/-!
# Braided autoequivalences of a pointed braided fusion category

Let `C` be a pointed braided fusion category over an algebraically closed field with group of
simple objects `x : G → C`, and let `q g` be the scalar by which `x g` braids with itself.

* `FurtherTheory.exists_braided_of_isometry`: an automorphism of `G` that preserves `q` is the
  action on the simple objects of a braided autoequivalence.
* `FurtherTheory.exists_injective_hom_mulAut`: the group of braided autoequivalences of `C` is the
  group of the automorphisms of `G` that preserve `q`.
-/

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat groupCohomology

universe w v u t

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] {G : Type t} [CommGroup G]
  {x : G → C} {q : G → kˣ}

/-- An automorphism of the group of simple objects that preserves the self-braiding scalars is the
action on the simple objects of a braided autoequivalence. -/
theorem exists_braided_of_isometry (hx : IsGroupOfSimples x)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g)) (σ : MulAut G)
    (hσ : ∀ g, q (σ g) = q g) :
    ∃ (F : C ⥤ C) (_ : F.Braided), IsBraidedEquivalence k F ∧
      ∀ g, Nonempty (F.obj (x g) ≅ x (σ g)) := by
  have := hx.finite
  obtain ⟨ζ, F, _, hF, hF'⟩ := hx.exists_isBraidedEquivalence_to_vecG (k := k)
  obtain ⟨ζ', F₃, _, hF₃, hF₃'⟩ := hx.exists_isBraidedEquivalence_vecG (k := k)
  obtain ⟨F₂, _, hF₂, hF₂'⟩ := VecG.exists_isBraidedEquivalence_comap σ ζ'
  have hζ' (g : G) : ζ'.1.2 g g = q g := by
    obtain ⟨e, he, hs⟩ := hF₃.exists_mulEquiv_braiding_self
      (VecG.isGroupOfSimples_single k _) hx (VecG.braiding_single_self ζ') hq
    rw [← hs, hx.eq_of_iso ((he g).some.symm ≪≫ (hF₃' g).some)]
  obtain ⟨ψ, hω, hc⟩ := mulAbelianCocycles₃.exists_cochain_of_diag_eq (ζ := ζ)
    (ζ' := mulAbelianCocycles₃.comap σ.toMonoidHom ζ') fun g =>
      (hF.diag_eq_of_fix hx hq hF' g).trans ((hσ g).symm.trans (hζ' (σ g)).symm)
  obtain ⟨F₁, _, hF₁, hF₁'⟩ := VecG.exists_isBraidedEquivalence_of_cohomologous ψ hω hc
  have := hF.2
  have := hF₁.2
  have := hF₂.2
  have := hF₃.2
  exact ⟨F ⋙ F₁ ⋙ F₂ ⋙ F₃, inferInstance, ⟨hF.1.comp (hF₁.1.comp (hF₂.1.comp hF₃.1)),
    inferInstance⟩, fun g => ⟨F₃.mapIso (F₂.mapIso (F₁.mapIso (hF' g).some ≪≫ (hF₁' g).some) ≪≫
      (hF₂' g).some) ≪≫ (hF₃' (σ g)).some⟩⟩

/-- The braided structure of a braided autoequivalence. -/
@[instance_reducible]
noncomputable def braidedOfAut {k : Type w} [Semiring k] [Linear k C]
    (F : BraidedAutGroupoid k C) : F.of.obj.toFunctor.Braided :=
  haveI := F.of.property.1.1
  haveI := F.of.property.1.2
  { Functor.Monoidal.ofLaxMonoidal F.of.obj.toFunctor with braided := F.of.property.2.2.2 }

omit [IsAlgClosed k] [IsFusion k C] in
/-- A braided autoequivalence is a braided equivalence. -/
theorem isBraidedEquivalence_braidedOfAut (F : BraidedAutGroupoid k C) :
    letI := braidedOfAut F
    IsBraidedEquivalence k F.of.obj.toFunctor := by
  let := braidedOfAut F
  obtain ⟨-, ⟨_, _⟩, _, -⟩ := F.of.property
  exact ⟨IsTensorFunctor.of_isEquivalence _, inferInstance⟩

omit [IsAlgClosed k] [IsFusion k C] in
/-- A braided equivalence from a category to itself is a braided autoequivalence. -/
theorem exists_aut_of_isBraidedEquivalence (F : C ⥤ C) [F.Braided]
    (hF : IsBraidedEquivalence k F) : ∃ A : BraidedAutGroupoid k C, A.of.obj.toFunctor = F :=
  ⟨⟨⟨LaxMonoidalFunctor.of F, ⟨inferInstanceAs (IsIso (Functor.LaxMonoidal.ε F)),
    fun X Y => inferInstanceAs (IsIso (Functor.LaxMonoidal.μ F X Y))⟩,
    ⟨hF.1.additive, hF.1.linear⟩, hF.2, Functor.LaxBraided.braided (F := F)⟩⟩, rfl⟩

/-- The group of braided autoequivalences of a pointed braided fusion category is the group of the
automorphisms of its group of simple objects that preserve the self-braiding scalars. -/
theorem exists_injective_hom_mulAut (hx : IsGroupOfSimples x)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g)) :
    ∃ φ : BraidedAutGroup k C →* MulAut G, Function.Injective φ ∧
      (∀ σ, σ ∈ φ.range ↔ ∀ g, q (σ g) = q g) ∧ ∀ (F : BraidedAutGroupoid k C) (g : G),
        Nonempty (F.of.obj.toFunctor.obj (x g) ≅ x (φ (toSkeleton F) g)) := by
  have hperm (F : BraidedAutGroupoid k C) : ∃ σ : MulAut G,
      (∀ g, Nonempty (F.of.obj.toFunctor.obj (x g) ≅ x (σ g))) ∧ ∀ g, q (σ g) = q g :=
    letI := braidedOfAut F
    (isBraidedEquivalence_braidedOfAut F).exists_mulEquiv_braiding_self hx hx hq hq
  choose σ hσ hσq using hperm
  have hiso {F F' : BraidedAutGroupoid k C} (e : F ≅ F') (g : G) :
      Nonempty (F'.of.obj.toFunctor.obj (x g) ≅ x (σ F g)) :=
    ⟨(asIso (BraidedEquivalenceGroupoid.natTrans e.inv)).app (x g) ≪≫ (hσ F g).some⟩
  have hext {F F' : BraidedAutGroupoid k C} (e : F ≅ F') : σ F = σ F' :=
    MulEquiv.ext fun g => hx.eq_of_iso ((hiso e g).some.symm ≪≫ (hσ F' g).some)
  let f : BraidedAutGroup k C → MulAut G := Quotient.lift σ fun _ _ ⟨e⟩ => hext e
  let φ : BraidedAutGroup k C →* MulAut G := MonoidHom.mk' f (by
    rintro ⟨F⟩ ⟨F'⟩
    refine (congrArg f (Skeleton.toSkeleton_tensorObj F F').symm).trans (MulEquiv.ext fun g => ?_)
    exact hx.eq_of_iso ((hσ (F ⊗ F') g).some.symm ≪≫
      F.of.obj.toFunctor.mapIso (hσ F' g).some ≪≫ (hσ F _).some))
  refine ⟨φ, (injective_iff_map_eq_one φ).2 ?_, fun τ => ⟨?_, fun hτ => ?_⟩, hσ⟩
  · rintro ⟨F⟩ hF
    let := braidedOfAut F
    have hB := isBraidedEquivalence_braidedOfAut F
    have := hB.1.additive
    have := hB.1.linear
    obtain ⟨e, he⟩ := exists_monoidal_natIso_id k hx F.of.obj.toFunctor fun g =>
      ⟨(hσ F g).some ≪≫ eqToIso (congrArg (fun τ : MulAut G => x (τ g)) hF)⟩
    exact (congr_toSkeleton_of_iso (BraidedEquivalenceGroupoid.isoMk (G := 𝟙_ _) e he)).trans
      Skeleton.one_eq.symm
  · rintro ⟨⟨F⟩, rfl⟩
    exact hσq F
  · obtain ⟨F, _, hF, hF'⟩ := exists_braided_of_isometry hx hq τ hτ
    obtain ⟨A, rfl⟩ := exists_aut_of_isBraidedEquivalence F hF
    exact ⟨toSkeleton A, MulEquiv.ext fun g =>
      hx.eq_of_iso ((hσ A g).some.symm ≪≫ (hF' g).some)⟩

/-- The group of braided autoequivalences of a pointed braided fusion category has as many elements
as there are automorphisms of its group of simple objects that preserve the self-braiding
scalars. -/
theorem natCard_braidedAutGroup (hx : IsGroupOfSimples x)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g)) :
    Nat.card (BraidedAutGroup k C) = Nat.card {σ : MulAut G // ∀ g, q (σ g) = q g} := by
  obtain ⟨φ, hφ, hr, -⟩ := exists_injective_hom_mulAut hx hq
  exact Nat.card_congr ((MonoidHom.ofInjective hφ).toEquiv.trans (Equiv.subtypeEquivRight hr))

end FurtherTheory
