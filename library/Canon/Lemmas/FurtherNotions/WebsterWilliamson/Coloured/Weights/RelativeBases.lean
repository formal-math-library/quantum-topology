import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.OpenBases

/-!
# Relative bases of the maps from inverse images

Let `L` be a functor, and let some maps to `N` be given from images under `L` and one map `ν` from
another object `N₀`. They are a basis relative to `ν` for the maps from `L X`, if every map from
`L X` to `N` is uniquely the sum of a map that comes from `N₀` and of composites of the given maps
with images of maps from `X`.

On an open substack, powers of a Chern class may be a basis of the maps from inverse images. Then
they are a basis relative to the sections with support outside the open substack.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsRelativeBasis`: relative bases.

## Main results

* `FurtherNotions.WebsterWilliamson.isRelativeBasis_iff`,
  `FurtherNotions.WebsterWilliamson.IsRelativeBasis.precomp`: change of the maps and of the object.
* `FurtherNotions.WebsterWilliamson.IsRelativeBasis.adjunctMap`: relative bases for direct images.
* `FurtherNotions.WebsterWilliamson.isRelativeBasis_chernPow`: powers of Chern classes.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian Pretriangulated
open WebsterWilliamson QuotientStack StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section General

variable {C D : Type*} [Category* C] [Category* D] [Preadditive D]

/-- Every map from `L X` to `N` is uniquely the sum of a map that comes from `N₀` and of composites
of the maps `ξ i` with images of maps from `X`. -/
def IsRelativeBasis (L : C ⥤ D) {ι : Type*} [Fintype ι] {M : ι → C} {N N₀ : D}
    (ξ : ∀ i, L.obj (M i) ⟶ N) (ν : N₀ ⟶ N) (X : C) : Prop :=
  Function.Bijective fun x : (L.obj X ⟶ N₀) × (∀ i, X ⟶ M i) ↦
    x.1 ≫ ν + ∑ i, L.map (x.2 i) ≫ ξ i

variable {L : C ⥤ D} {ι : Type*} [Fintype ι] {M M' : ι → C} {N N' N₀ N₀' : D}
  {ξ : ∀ i, L.obj (M i) ⟶ N} {ν : N₀ ⟶ N} {ξ' : ∀ i, L.obj (M' i) ⟶ N'} {ν' : N₀' ⟶ N'} {X X' : C}

/-- Maps of the targets that are bijective on the maps from an object and from its image take
relative bases to relative bases. -/
theorem isRelativeBasis_iff {m : ∀ i, M i ⟶ M' i} {n : N ⟶ N'} {n' : N₀ ⟶ N₀'}
    (h : ∀ i, L.map (m i) ≫ ξ' i = ξ i ≫ n) (h' : n' ≫ ν' = ν ≫ n)
    (hm : ∀ i, Function.Bijective fun f : X ⟶ M i ↦ f ≫ m i)
    (hn' : Function.Bijective fun f : L.obj X ⟶ N₀ ↦ f ≫ n')
    (hn : Function.Bijective fun f : L.obj X ⟶ N ↦ f ≫ n) :
    IsRelativeBasis L ξ ν X ↔ IsRelativeBasis L ξ' ν' X := by
  refine (Function.Bijective.of_comp_iff' hn _).symm.trans (Iff.trans (iff_of_eq (congrArg
    Function.Bijective (funext fun ⟨f, y⟩ ↦ ?_))) (Function.Bijective.of_comp_iff _
      (hn'.prodMap (Function.Bijective.piMap hm))))
  change (f ≫ ν + ∑ i, L.map (y i) ≫ ξ i) ≫ n =
    (f ≫ n') ≫ ν' + ∑ i, L.map (y i ≫ m i) ≫ ξ' i
  simp only [Preadditive.add_comp, Preadditive.sum_comp, Category.assoc, L.map_comp, h, h']

/-- A map that is bijective on the maps to the targets takes a relative basis for the maps from its
target to one for the maps from its source. -/
theorem IsRelativeBasis.precomp (h : IsRelativeBasis L ξ ν X') {s : X ⟶ X'}
    (hM : ∀ i, Function.Bijective fun f : X' ⟶ M i ↦ s ≫ f)
    (hN₀ : Function.Bijective fun f : L.obj X' ⟶ N₀ ↦ L.map s ≫ f)
    (hN : Function.Bijective fun f : L.obj X' ⟶ N ↦ L.map s ≫ f) : IsRelativeBasis L ξ ν X := by
  refine (Function.Bijective.of_comp_iff _ (hN₀.prodMap (Function.Bijective.piMap hM))).1
    ((congrArg Function.Bijective (funext fun ⟨f, y⟩ ↦ ?_)).mpr (hN.comp h))
  change (L.map s ≫ f) ≫ ν + ∑ i, L.map (s ≫ y i) ≫ ξ i =
    L.map s ≫ (f ≫ ν + ∑ i, L.map (y i) ≫ ξ i)
  simp only [Preadditive.comp_add, Preadditive.comp_sum, Category.assoc, L.map_comp]

end General

section Adjunct

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Preadditive A] [Preadditive C]
  {F : A ⥤ B} {G : B ⥤ A} {F' : A ⥤ C} [F'.Additive] {G' : C ⥤ A} {f : B ⥤ C} {ι : Type*}
  [Fintype ι] {M : ι → B} {N N₀ : C} {ξ : ∀ i, f.obj (M i) ⟶ N} {ν : N₀ ⟶ N} {X : A}

/-- A relative basis of the maps from inverse images gives a relative basis of the maps to the direct
image. -/
theorem IsRelativeBasis.adjunctMap (h : IsRelativeBasis f ξ ν (F.obj X)) (adj : F ⊣ G)
    (adj' : F' ⊣ G') (c : F ⋙ f ≅ F') : IsRelativeBasis (𝟭 A)
      (fun i ↦ WebsterWilliamson.adjunctMap adj adj' c (ξ i)) (G'.map ν) X := by
  let e (K : C) : (X ⟶ G'.obj K) ≃ (f.obj (F.obj X) ⟶ K) :=
    (adj'.homEquiv X K).symm.trans (c.app X).symm.homFromEquiv
  have key (g : X ⟶ G'.obj N₀) (y : ∀ i, X ⟶ G.obj (M i)) :
      e N (g ≫ G'.map ν + ∑ i, y i ≫ WebsterWilliamson.adjunctMap adj adj' c (ξ i)) =
        e N₀ g ≫ ν + ∑ i, f.map ((adj.homEquiv _ _).symm (y i)) ≫ ξ i := by
    change c.hom.app X ≫ (adj'.homAddEquiv X N).symm _ = _
    rw [_root_.map_add, _root_.map_sum, Preadditive.comp_add, Preadditive.comp_sum]
    refine congrArg₂ (· + ·) ((congrArg (c.hom.app X ≫ ·)
      (adj'.homEquiv_naturality_right_symm g ν)).trans (Category.assoc _ _ _).symm)
        (Finset.sum_congr rfl fun i _ ↦ (congrArg (c.hom.app X ≫ ·)
          (homEquiv_symm_comp_adjunctMap adj adj' c (ξ i) (y i))).trans ?_)
    exact Iso.hom_inv_id_app_assoc c X _
  exact (Function.Bijective.of_comp_iff' (e N).bijective _).1 ((congrArg Function.Bijective
    (funext fun x : (X ⟶ G'.obj N₀) × (∀ i, X ⟶ G.obj (M i)) ↦ key x.1 x.2)).mpr (h.comp ((e N₀).bijective.prodMap
      (Function.Bijective.piMap fun i ↦ (adj.homEquiv X (M i)).symm.bijective))))

end Adjunct

section Triangle

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [HasShift C ℤ] [HasZeroObject D]
  [HasShift D ℤ] [Preadditive D] [Preadditive E] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {M L N : D} {i : M ⟶ L} {q : L ⟶ N} {δ : N ⟶ M⟦(1 : ℤ)⟧}
  (hT : Triangle.mk i q δ ∈ distTriang D) {U : C ⥤ D} [U.CommShift ℤ] {J : D ⥤ E} [J.Additive]
  [IsIso (J.map q)]
  (hJ : ∀ {K : D} (g : K ⟶ N), J.map g = 0 → g = 0) {κ : Type} [Fintype κ] {Q : κ → C}
  {ζ : ∀ a, U.obj (Q a) ⟶ L} {X : C} (hX : ∀ n : ℤ, Function.Bijective
    fun y : ∀ a, X⟦n⟧ ⟶ Q a ↦ J.map (∑ a, U.map (y a) ≫ ζ a))

include hT hJ hX

/-- Maps that are a basis after a localisation are a basis relative to the maps from the kernel of
the localisation. -/
theorem isRelativeBasis_of_bijective (n : ℤ) : IsRelativeBasis U ζ i (X⟦n⟧) := by
  have h₁ : i ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have h₂ : q ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
  have h₃ : J.map i = 0 := by
    rw [← cancel_mono (J.map q), ← J.map_comp, h₁, J.map_zero, zero_comp]
  have hq (n : ℤ) (g : U.obj (X⟦n⟧) ⟶ N) :
      ∃ y : ∀ a, X⟦n⟧ ⟶ Q a, (∑ a, U.map (y a) ≫ ζ a) ≫ q = g := by
    obtain ⟨y, hy⟩ := (hX n).2 (J.map g ≫ inv (J.map q))
    refine ⟨y, sub_eq_zero.1 (hJ _ ?_)⟩
    rw [J.map_sub, J.map_comp, sub_eq_zero]
    exact (congrArg (· ≫ J.map q) hy).trans (by simp)
  constructor
  · rintro ⟨f, y⟩ ⟨f', y'⟩ hf
    have h₄ : y = y' := (hX n).1 (by
      have h := congrArg J.map hf
      simpa only [J.map_add, J.map_comp, h₃, comp_zero, zero_add] using h)
    subst h₄
    have h₅ : f ≫ i = f' ≫ i := add_right_cancel hf
    obtain ⟨g, hg⟩ : ∃ g : (U.obj (X⟦n⟧))⟦(1 : ℤ)⟧ ⟶ N, (f - f')⟦(1 : ℤ)⟧' = g ≫ δ :=
      Triangle.coyoneda_exact₁ _ hT _ (by
        change (f - f')⟦(1 : ℤ)⟧' ≫ i⟦(1 : ℤ)⟧' = 0
        rw [← Functor.map_comp, Preadditive.sub_comp, h₅, sub_self, Functor.map_zero])
    let e : U.obj (X⟦n + 1⟧) ≅ (U.obj (X⟦n⟧))⟦(1 : ℤ)⟧ :=
      U.mapIso ((shiftFunctorAdd C n 1).app X) ≪≫ (U.commShiftIso 1).app _
    obtain ⟨y, hy⟩ := hq (n + 1) (e.hom ≫ g)
    have h₆ : g ≫ δ = 0 := by
      rw [← cancel_epi e.hom, comp_zero, ← Category.assoc, ← hy, Category.assoc, h₂, comp_zero]
    exact congrArg (·, _) (sub_eq_zero.1 ((shiftFunctor D (1 : ℤ)).map_injective
      ((hg.trans h₆).trans (Functor.map_zero _ _ _).symm)))
  · intro g
    obtain ⟨y, hy⟩ := hq n (g ≫ q)
    obtain ⟨f, hf⟩ : ∃ f : U.obj (X⟦n⟧) ⟶ M, g - ∑ a, U.map (y a) ≫ ζ a = f ≫ i :=
      Triangle.coyoneda_exact₂ _ hT _ ((Preadditive.sub_comp ..).trans (sub_eq_zero.2 hy.symm))
    exact ⟨(f, y), (congrArg (· + _) hf.symm).trans (sub_add_cancel _ _)⟩

end Triangle

open Charts

section Powers

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {φ : Map S T} (hφ : φ.IsSmooth) (V : OpenPart S) (χ : Character S)
  {b : ℤ} (hπ : (φ.comp V.inclusion).IsSmooth) {n : ℕ} {t : Fin n → ℤ}
  (ht : ∀ i, t i + (i : ℕ) = b)

/-- Let powers of a Chern class be a basis of the extensions of the image of a sheaf, on an open
substack. Then they are a basis relative to the sections with support outside this substack. -/
theorem isRelativeBasis_chernPow {X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
    (h : ∀ m : ℕ, IsExtBasis (inverseImage hπ ℤ_[ℓ])
      (fun i : Fin n ↦ c.inverseImagePow (χ.pullback V.inclusion) hπ b i) X m) (m : ℤ) :
    IsRelativeBasis (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus
      (fun i ↦ (twistIso (constantIso F hφ ℓ) (t i)).hom ≫ chernPow c χ i (ht i))
        ((fromSupport F ℤ_[ℓ] V).app (constantTwist F ℓ S b))
        (((Plus.singleFunctor _ 0).obj X)⟦m⟧) := by
  obtain ⟨δ, hδ⟩ := (isLocalisation_directImage (extensionByZeroAdjunction F ℤ_[ℓ] V)
    (Charts.restrictionAdjunction F ℤ_[ℓ] V)).1 (constantTwist F ℓ S b)
  have := isIso_map_unit (U := V) (constantTwist F ℓ S b)
  refine isRelativeBasis_of_bijective hδ
    (J := (inverseImage V.isSmooth_inclusion ℤ_[ℓ]).mapDerivedPlus)
    (fun g ↦ eq_zero_of_map_openRestriction) (fun m ↦ ?_) m
  let σ : {i : Fin n // (i : ℕ) < n} ≃ Fin n := Equiv.subtypeUnivEquiv fun i ↦ i.2
  refine (congrArg Function.Bijective (funext fun y ↦ congrArg _ (σ.sum_comp _).symm)).mpr
    ((bijective_map_inclusion c @hφ V χ @hπ le_rfl ht h m).comp
      (Equiv.piCongrLeft' (fun i ↦ ((Plus.singleFunctor _ 0).obj X)⟦m⟧ ⟶ constantTwist F ℓ T (t i))
        σ.symm).bijective)

end Powers

end FurtherNotions.WebsterWilliamson
