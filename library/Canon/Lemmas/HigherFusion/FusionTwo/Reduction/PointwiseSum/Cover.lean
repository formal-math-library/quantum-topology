/-
Covers of an object by the summands of a decomposition.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.Lemmas.Bicategory.DirectSum.Whiskering
import Canon.Lemmas.Bicategory.OmegaStarNaturality

/-!
# Covers by summands

A family of 1-morphisms into `c` is a cover when precomposition with it identifies the categories
of 1-morphisms out of `c` with the products of those out of the sources. The inclusions of a
decomposition of `c` into orthogonal summands form a cover.

* `HigherFusion.Reduction.IsCover`: covers.
* `HigherFusion.Reduction.Decomposition`: decompositions of an object.
* `HigherFusion.Reduction.Decomposition.isCover`: decompositions cover.
-/

universe w v u

open CategoryTheory Bicategory Limits

noncomputable section

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w, v} D] {J : Type*} {a : J → D} {c : D}

/-- A family of 1-morphisms along which 1-morphisms and 2-morphisms descend uniquely. -/
structure IsCover (l : ∀ j, a j ⟶ c) : Prop where
  hom_ext {d : D} {f g : c ⟶ d} {x y : f ⟶ g} (h : ∀ j, l j ◁ x = l j ◁ y) : x = y
  exists_whiskerLeft {d : D} {f g : c ⟶ d} (φ : ∀ j, l j ≫ f ⟶ l j ≫ g) :
    ∃ x : f ⟶ g, ∀ j, l j ◁ x = φ j
  exists_comp {d : D} (h : ∀ j, a j ⟶ d) : ∃ v : c ⟶ d, ∀ j, Nonempty (l j ≫ v ≅ h j)

namespace IsCover

variable {l : ∀ j, a j ⟶ c} (hl : IsCover l) {a' : J → D} {c' : D} {l' : ∀ j, a' j ⟶ c'}

include hl

/-- An invertible 2-morphism descends. -/
theorem exists_whiskerLeftIso {d : D} {f g : c ⟶ d} (φ : ∀ j, l j ≫ f ≅ l j ≫ g) :
    ∃ e : f ≅ g, ∀ j, l j ◁ e.hom = (φ j).hom := by
  obtain ⟨x, hx⟩ := hl.exists_whiskerLeft fun j => (φ j).hom
  obtain ⟨y, hy⟩ := hl.exists_whiskerLeft fun j => (φ j).inv
  exact ⟨⟨x, y, hl.hom_ext fun j => by simp [hx, hy], hl.hom_ext fun j => by simp [hx, hy]⟩, hx⟩

/-- A family of 1-morphisms descends with squares over it. -/
theorem exists_square (u : ∀ j, a j ⟶ a' j) (l' : ∀ j, a' j ⟶ c') :
    ∃ (v : c ⟶ c') (_ : ∀ j, l j ≫ v ≅ u j ≫ l' j), True := by
  obtain ⟨v, hv⟩ := hl.exists_comp fun j => u j ≫ l' j
  exact ⟨v, fun j => (hv j).some, trivial⟩

variable {u u₂ : ∀ j, a j ⟶ a' j} {v v₂ : c ⟶ c'} {σ : ∀ j, l j ≫ v ≅ u j ≫ l' j}
  {σ₂ : ∀ j, l j ≫ v₂ ≅ u₂ j ≫ l' j}

/-- Descended 2-morphisms are unique. -/
theorem squareComm_unique {s : ∀ j, u j ⟶ u₂ j} {t t' : v ⟶ v₂}
    (h : ∀ j, SquareComm (σ j) (σ₂ j) (s j) t) (h' : ∀ j, SquareComm (σ j) (σ₂ j) (s j) t') :
    t = t' :=
  hl.hom_ext fun j => (cancel_mono (σ₂ j).hom).1 ((h j).trans (h' j).symm)

/-- A family of 2-morphisms descends along squares. -/
theorem exists_squareComm (σ : ∀ j, l j ≫ v ≅ u j ≫ l' j)
    (σ₂ : ∀ j, l j ≫ v₂ ≅ u₂ j ≫ l' j) (s : ∀ j, u j ⟶ u₂ j) :
    ∃ t : v ⟶ v₂, ∀ j, SquareComm (σ j) (σ₂ j) (s j) t := by
  obtain ⟨t, ht⟩ := hl.exists_whiskerLeft fun j => (σ j).hom ≫ s j ▷ l' j ≫ (σ₂ j).inv
  exact ⟨t, fun j => by simp [SquareComm, ht j]⟩

/-- A family of invertible 2-morphisms descends along squares. -/
theorem exists_iso (σ : ∀ j, l j ≫ v ≅ u j ≫ l' j) (σ₂ : ∀ j, l j ≫ v₂ ≅ u₂ j ≫ l' j)
    (s : ∀ j, u j ≅ u₂ j) : ∃ e : v ≅ v₂, ∀ j, SquareComm (σ j) (σ₂ j) (s j).hom e.hom := by
  obtain ⟨e, he⟩ := hl.exists_whiskerLeftIso fun j =>
    σ j ≪≫ whiskerRightIso (s j) (l' j) ≪≫ (σ₂ j).symm
  exact ⟨e, fun j => by simp [SquareComm, he j]⟩

/-- **A square of covers over equivalences is an equivalence.** -/
theorem isEquivalence (hl' : IsCover l') (hu : ∀ j, IsEquivalence (u j))
    (σ : ∀ j, l j ≫ v ≅ u j ≫ l' j) : IsEquivalence v := by
  choose w η ε using hu
  obtain ⟨v', τ, -⟩ := hl'.exists_square w l
  obtain ⟨e, -⟩ := hl.exists_whiskerLeftIso (f := v ≫ v') (g := 𝟙 c) fun j =>
    (α_ _ _ _).symm ≪≫ whiskerRightIso (σ j) v' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (u j) (τ j) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (η j).some.symm (l j) ≪≫ λ_ _ ≪≫ (ρ_ _).symm
  obtain ⟨e', -⟩ := hl'.exists_whiskerLeftIso (f := v' ≫ v) (g := 𝟙 c') fun j =>
    (α_ _ _ _).symm ≪≫ whiskerRightIso (τ j) v ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (w j) (σ j) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (ε j).some (l' j) ≪≫ λ_ _ ≪≫ (ρ_ _).symm
  exact ⟨v', ⟨e.symm⟩, ⟨e'⟩⟩

end IsCover

variable [∀ a b : D, Preadditive (a ⟶ b)]

/-- A decomposition of an object into orthogonal summands. -/
structure Decomposition [Fintype J] (a : J → D) (c : D) where
  /-- The inclusions. -/
  ι (j : J) : a j ⟶ c
  /-- The projections. -/
  π (j : J) : c ⟶ a j
  /-- An inclusion followed by its projection is the identity. -/
  ιπ (j : J) : ι j ≫ π j ≅ 𝟙 (a j)
  isZero_ιπ {i j : J} (h : i ≠ j) : IsZero (ι i ≫ π j)
  /-- The inclusion of the identity. -/
  s (j : J) : 𝟙 c ⟶ π j ≫ ι j
  /-- The projection to the identity. -/
  r (j : J) : π j ≫ ι j ⟶ 𝟙 c
  total : ∑ j, s j ≫ r j = 𝟙 (𝟙 c)

namespace Decomposition

variable [Fintype J] (E : Decomposition a c) [IsLocallyAdditive D]

/-- Whiskering on the left as an additive map. -/
abbrev leftHom {x y z : D} (p : x ⟶ y) (f g : y ⟶ z) : (f ⟶ g) →+ (p ≫ f ⟶ p ≫ g) :=
  AddMonoidHom.mk' (p ◁ ·) (IsLocallyAdditive.whiskerLeft_add p)

/-- Whiskering on the right as an additive map. -/
abbrev rightHom {x y z : D} {f g : x ⟶ y} (q : y ⟶ z) : (f ⟶ g) →+ (f ≫ q ⟶ g ≫ q) :=
  AddMonoidHom.mk' (· ▷ q) fun s t => IsLocallyAdditive.add_whiskerRight s t q

/-- Composites through two different summands are zero. -/
theorem isZero_comp {i j : J} (h : i ≠ j) {d : D} (f : a j ⟶ d) :
    IsZero (E.ι i ≫ E.π j ≫ f) :=
  (isZero_comp_left_of_add IsLocallyAdditive.add_whiskerRight (E.isZero_ιπ h) f).of_iso
    (α_ _ _ _).symm

/-- The part of the identity at a summand restricts to the identity of that summand. -/
theorem whiskerLeft_s_r [DecidableEq J] (i : J) : E.ι i ◁ (E.s i ≫ E.r i) = 𝟙 _ := by
  have h := congrArg (leftHom (E.ι i) (𝟙 c) (𝟙 c)) E.total
  rw [map_sum, Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hj
    have : E.ι i ◁ E.s j = 0 := (E.isZero_comp (Ne.symm hj) _).eq_of_tgt _ _
    simp [this]
  · simp

/-- Whiskering with the inclusions is faithful. -/
theorem hom_ext {d : D} {f g : c ⟶ d} {x y : f ⟶ g} (h : ∀ j, E.ι j ◁ x = E.ι j ◁ y) :
    x = y := by
  have key : ∀ z : f ⟶ g, z = ∑ j, ((λ_ f).inv ≫ E.s j ▷ f ≫ (α_ _ _ _).hom ≫
      E.π j ◁ (E.ι j ◁ z) ≫ (α_ _ _ _).inv ≫ E.r j ▷ g ≫ (λ_ g).hom) := by
    intro z
    symm
    calc _ = ∑ j, (λ_ f).inv ≫ (𝟙 c) ◁ z ≫ (E.s j ≫ E.r j) ▷ g ≫ (λ_ g).hom :=
          Finset.sum_congr rfl fun j _ => by
            calc _ = (λ_ f).inv ≫ (E.s j ▷ f ≫ (E.π j ≫ E.ι j) ◁ z) ≫ E.r j ▷ g ≫ (λ_ g).hom := by
                  bicategory
              _ = _ := by
                  rw [← whisker_exchange]; simp only [comp_whiskerRight, Category.assoc]
      _ = (λ_ f).inv ≫ (𝟙 c) ◁ z ≫ rightHom g (∑ j, E.s j ≫ E.r j) ≫ (λ_ g).hom := by
          simp [map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
      _ = _ := by rw [E.total]; simp
  rw [key x, key y]
  simp only [h]

/-- A family of 2-morphisms descends. -/
theorem exists_whiskerLeft {d : D} {f g : c ⟶ d} (φ : ∀ j, E.ι j ≫ f ⟶ E.ι j ≫ g) :
    ∃ x : f ⟶ g, ∀ j, E.ι j ◁ x = φ j := by
  classical
  let z (j : J) : E.ι j ⟶ E.ι j :=
    (ρ_ _).inv ≫ E.ι j ◁ E.s j ≫ (α_ _ _ _).inv ≫ (E.ιπ j).hom ▷ E.ι j ≫ (λ_ _).hom
  let z' (j : J) : E.ι j ⟶ E.ι j :=
    (λ_ _).inv ≫ (E.ιπ j).inv ▷ E.ι j ≫ (α_ _ _ _).hom ≫ E.ι j ◁ E.r j ≫ (ρ_ _).hom
  have hz : ∀ j, z j ≫ z' j = 𝟙 _ := fun j => by
    calc _ = (ρ_ _).inv ≫ E.ι j ◁ E.s j ≫ (α_ _ _ _).inv ≫ ((E.ιπ j).hom ≫ (E.ιπ j).inv) ▷ E.ι j ≫
          (α_ _ _ _).hom ≫ E.ι j ◁ E.r j ≫ (ρ_ _).hom := by simp [z, z']
      _ = (ρ_ _).inv ≫ E.ι j ◁ (E.s j ≫ E.r j) ≫ (ρ_ _).hom := by simp
      _ = _ := by rw [E.whiskerLeft_s_r]; simp
  let T (j : J) : f ⟶ g := (λ_ f).inv ≫ E.s j ▷ f ≫ (α_ _ _ _).hom ≫
    E.π j ◁ (z' j ▷ f ≫ φ j ≫ z j ▷ g) ≫ (α_ _ _ _).inv ≫ E.r j ▷ g ≫ (λ_ g).hom
  refine ⟨∑ j, T j, fun i => ?_⟩
  change leftHom (E.ι i) f g (∑ j, T j) = φ i
  rw [map_sum, Finset.sum_eq_single i]
  · calc _ = 𝟙 _ ⊗≫ E.ι i ◁ E.s i ▷ f ⊗≫
          ((E.ι i ≫ E.π i) ◁ (z' i ▷ f ≫ φ i ≫ z i ▷ g) ≫
            ((E.ιπ i).hom ≫ (E.ιπ i).inv) ▷ (E.ι i ≫ g)) ⊗≫ E.ι i ◁ E.r i ▷ g ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; simp only [AddMonoidHom.mk'_apply, T]; bicategory
      _ = 𝟙 _ ⊗≫ E.ι i ◁ E.s i ▷ f ⊗≫
          (((E.ιπ i).hom ≫ (E.ιπ i).inv) ▷ (E.ι i ≫ f)) ⊗≫
          (E.ι i ≫ E.π i) ◁ (z' i ▷ f ≫ φ i ≫ z i ▷ g) ⊗≫ E.ι i ◁ E.r i ▷ g ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ E.ι i ◁ E.s i ▷ f ⊗≫ (E.ιπ i).hom ▷ (E.ι i ≫ f) ⊗≫
          ((E.ιπ i).inv ▷ (E.ι i ≫ f) ≫ (E.ι i ≫ E.π i) ◁ (z' i ▷ f ≫ φ i ≫ z i ▷ g)) ⊗≫
          E.ι i ◁ E.r i ▷ g ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (z i ≫ z' i) ▷ f ⊗≫ φ i ⊗≫ (z i ≫ z' i) ▷ g ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; simp only [z, z']; bicategory
      _ = _ := by rw [hz]; bicategory
  · intro j _ hj
    have : E.ι i ◁ (α_ (E.π j) (E.ι j) f).hom = 0 :=
      (E.isZero_comp (Ne.symm hj) _).eq_of_tgt _ _
    simp [T, this]
  · simp

/-- A family of 1-morphisms descends. -/
theorem exists_comp {d : D} (h : ∀ j, a j ⟶ d) :
    ∃ v : c ⟶ d, ∀ j, Nonempty (E.ι j ≫ v ≅ h j) := by
  classical
  have := IsLocallyAdditive.homBiproducts (B := D) c d
  let F : J → (c ⟶ d) := fun j => E.π j ≫ h j
  refine ⟨⨁ F, fun i => ⟨?_ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (E.ιπ i) _ ≪≫ λ_ _⟩⟩
  refine ⟨E.ι i ◁ biproduct.π F i, E.ι i ◁ biproduct.ι F i, ?_, ?_⟩
  · have ht : ∑ j, biproduct.π F j ≫ biproduct.ι F j = 𝟙 (⨁ F) := IsBilimit.total
      (biproduct.isBilimit F)
    have h := congrArg (leftHom (E.ι i) (⨁ F) (⨁ F)) ht
    rw [map_sum, Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hj
      have : E.ι i ◁ biproduct.π F j = 0 := (E.isZero_comp (Ne.symm hj) _).eq_of_tgt _ _
      simp [this]
    · simp
  · rw [← whiskerLeft_comp, biproduct.ι_π_self, whiskerLeft_id]

/-- **The inclusions of a decomposition form a cover.** -/
theorem isCover : IsCover E.ι :=
  ⟨E.hom_ext, E.exists_whiskerLeft, E.exists_comp⟩

end Decomposition

end HigherFusion.Reduction
