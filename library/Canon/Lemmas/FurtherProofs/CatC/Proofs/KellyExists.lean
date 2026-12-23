/-
Existence of Kelly products of finite families.
-/
import Canon.Lemmas.FurtherProofs.CatC.Proofs.KellyPairs
import Canon.Lemmas.FieldTheoryResults.TVRT.FiniteKelly.Exists
import Canon.Lemmas.TensorCat.FiniteModules.EilenbergWatts
import Canon.Lemmas.TensorCat.FiniteModules.VectBalanced

/-!
# Existence of Kelly products

Finite families of small finitely cocomplete linear categories have Kelly products of any of their
variables.  They are built from the category of finite-dimensional vector spaces by adding one
variable at a time.  Adding Kelly products of disjoint groups of variables instead shows that these
have a Kelly product, which is one of all the variables in these groups.

## Main results

* `FurtherProofs.CatC.exists_isKelly_pi`: Kelly products of Kelly products.
* `FurtherProofs.CatC.exists_isKelly`: existence.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat.FiniteModules FieldTheoryResults.TVRT

namespace FurtherProofs.CatC

variable {ι : Type} {A : ι → Type} [∀ i, SmallCategory (A i)] [∀ i, Preadditive (A i)]
  [∀ i, Linear ℂ (A i)] {S : Set ι}

/-- A Kelly product followed by an equivalence is a Kelly product. -/
theorem IsKelly.comp_equivalence {K K' : Type*} [Category.{0} K] [Preadditive K] [Linear ℂ K]
    [Category.{0} K'] [Preadditive K'] [Linear ℂ K'] {q : (∀ i, A i) ⥤ K} (hq : IsKelly S q)
    (e : K ≌ K') (he : IsRex e.functor) (he' : IsRex e.inverse) : IsKelly S (q ⋙ e.functor) where
  isMultiRex := hq.isMultiRex.comp he
  existsUnique {E _ _ _ G G'} hG hG' :=
    (Function.bijective_iff_existsUnique _).1 <| Function.Bijective.comp
      (hq.bijective_whiskerLeft (he.comp hG) (he.comp hG'))
      (e.symm.congrLeft.fullyFaithfulFunctor.map_bijective G G')
  exists_extension hT := by
    obtain ⟨G, hG, ⟨i⟩⟩ := hq.exists_extension hT
    exact ⟨e.inverse ⋙ G, he'.comp hG,
      ⟨Functor.isoWhiskerLeft q (Functor.isoWhiskerRight e.unitIso.symm G) ≪≫ i⟩⟩

/-- A constant functor at the one-dimensional vector space is a Kelly product of no variables. -/
theorem isKelly_const [∀ i, HasInitial (A i)] :
    IsKelly (∅ : Set ι) ((Functor.const (∀ i, A i)).obj (𝟙_ (FGModuleCat.{0} ℂ))) := by
  have := hasInitial_pi (A := A)
  let o := ⊥_ (∀ i, A i)
  refine ⟨⟨fun i hi => hi.elim, fun f _ => inferInstanceAs (IsIso (𝟙 _))⟩,
    fun {E _ _ _ G G'} hG hG' η => ?_, fun {E _ _ _ _ T} hT => ?_⟩
  · obtain ⟨_, _, _⟩ := hG
    obtain ⟨_, _, _⟩ := hG'
    obtain ⟨θ, hθ⟩ := exists_natTrans_app_unit (k := ℂ) (G := G) (G' := G')
      ⟨inferInstance, inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance, inferInstance⟩
      (η.app o)
    refine ⟨θ, ?_, fun θ' hθ' => natTrans_ext_of_app_ring ?_⟩
    · ext x
      have h : η.app x = η.app o := by simpa using η.naturality (initial.to x)
      exact hθ.trans h.symm
    · exact (NatTrans.congr_app hθ' o).trans hθ.symm
  · obtain ⟨e⟩ := nonempty_iso_const (fun f => hT.isIso_map f fun i hi => hi.elim)
      initialIsInitial
    obtain ⟨G, e', h₁, h₂, h₃, -⟩ := exists_functor_of_action ℂ (T.obj o)
      (Algebra.ofId ℂ (End (T.obj o))ᵐᵒᵖ)
    exact ⟨G, ⟨h₁, h₂, h₃⟩, ⟨Functor.constComp _ _ G ≪≫ (Functor.const _).mapIso e' ≪≫ e.symm⟩⟩

/-- An essentially small category is equivalent to a small one by right exact functors. -/
theorem exists_equivalence_small (D : Type 1) [Category.{0} D] [Preadditive D] [Linear ℂ D]
    [HasFiniteColimits D] [EssentiallySmall.{0} D] :
    ∃ (K : Type) (_ : SmallCategory K) (_ : Preadditive K) (_ : Linear ℂ K)
      (_ : HasFiniteColimits K) (e : D ≌ K), IsRex e.functor ∧ IsRex e.inverse := by
  obtain ⟨K, _, _, _, _, e, _, _⟩ := TensorCat.exists_smallModel (k := ℂ) D
  have := TensorCat.linear_inverse (k := ℂ) e
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, e.symm,
    ⟨inferInstanceAs e.inverse.Additive, this, inferInstanceAs (PreservesFiniteColimits e.inverse)⟩,
    ⟨inferInstanceAs e.functor.Additive, inferInstanceAs (e.functor.Linear ℂ),
      inferInstanceAs (PreservesFiniteColimits e.functor)⟩⟩

variable {κ : Type} [Finite κ] {K : κ → Type} [∀ l, SmallCategory (K l)] [∀ l, Preadditive (K l)]
  [∀ l, Linear ℂ (K l)] [∀ l, HasFiniteColimits (K l)] {S : κ → Set ι} {q : ∀ l, (∀ i, A i) ⥤ K l}

/-- A Kelly product of Kelly products of disjoint groups of variables. -/
theorem exists_isKelly_pi [∀ i, HasFiniteColimits (A i)]
    (hS : Pairwise fun l l' => Disjoint (S l) (S l')) (hq : ∀ l, IsKelly (S l) (q l)) (R : Set κ) :
    ∃ (K' : Type) (_ : SmallCategory K') (_ : Preadditive K') (_ : Linear ℂ K')
      (_ : HasFiniteColimits K') (p : (∀ l, K l) ⥤ K'),
      IsKelly R p ∧ IsKelly (⋃ l ∈ R, S l) (Functor.pi' q ⋙ p) := by
  induction R, R.toFinite using Set.Finite.induction_on with
  | empty =>
    obtain ⟨K', _, _, _, _, e, he, he'⟩ := exists_equivalence_small (FGModuleCat.{0} ℂ)
    refine ⟨K', inferInstance, inferInstance, inferInstance, inferInstance, _,
      isKelly_const.comp_equivalence e he he', ?_⟩
    rw [Set.biUnion_empty]
    exact isKelly_const.comp_equivalence e he he'
  | @insert l R hl _ ih =>
    obtain ⟨K₁, _, _, _, _, p, hp, hp'⟩ := ih
    have := hasFiniteColimits_generated ℂ (K l) K₁
    have := essentiallySmall_generated ℂ (K l) K₁
    obtain ⟨K', _, _, _, _, e, he, he'⟩ :=
      exists_equivalence_small (Generated ℂ (K l) K₁)
    refine ⟨K', inferInstance, inferInstance, inferInstance, inferInstance, _,
      ((isKelly_eval l).prod' (Set.disjoint_singleton_left.2 hl) hp).comp_equivalence e he he', ?_⟩
    rw [Set.biUnion_insert]
    exact ((hq l).prod' (Set.disjoint_iUnion₂_right.2 fun l' h =>
      hS (ne_of_mem_of_not_mem h hl).symm) hp').comp_equivalence e he he'

/-- Finite families of small finitely cocomplete linear categories have Kelly products. -/
theorem exists_isKelly {ι : Type} [Finite ι] (A : ι → Type) [∀ i, SmallCategory (A i)]
    [∀ i, Preadditive (A i)] [∀ i, Linear ℂ (A i)] [∀ i, HasFiniteColimits (A i)] (S : Set ι) :
    ∃ (K : Type) (_ : SmallCategory K) (_ : Preadditive K) (_ : Linear ℂ K)
      (_ : HasFiniteColimits K) (q : (∀ i, A i) ⥤ K), IsKelly S q := by
  obtain ⟨K, _, _, _, _, q, hq, -⟩ :=
    exists_isKelly_pi (fun _ _ h => Set.disjoint_singleton.2 h) (isKelly_eval (A := A)) S
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, q, hq⟩

end FurtherProofs.CatC
