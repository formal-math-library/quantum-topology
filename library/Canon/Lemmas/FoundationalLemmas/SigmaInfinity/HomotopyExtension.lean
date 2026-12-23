import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction

/-!
# Transformations with a prescribed component

A vertex `p` of a quasicategory `X` extends to transformations when, for every endofunctor `G`,
every class from `p` to `G p` is the component of a transformation from the identity to `G`.
This property is invariant under isomorphisms of vertices and under equivalences of
quasicategories.  For the right adjoint of an adjunction it gives transformations out of the left
adjoint with prescribed component at the vertex.

## Main results

* `FoundationalLemmas.SigmaInfinity.ExtendsTransformations.of_iso` and
  `FoundationalLemmas.SigmaInfinity.ExtendsTransformations.of_isEquivalence`.
* `FoundationalLemmas.SigmaInfinity.ExtendsTransformations.exists_transformation_leftAdjoint`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

namespace FoundationalLemmas.SigmaInfinity

variable {X Y : SSet.QCat.{u}}

/-- Every class from `p` to its image under an endofunctor is the component of a transformation
from the identity. -/
def ExtendsTransformations (X : SSet.QCat.{u}) (p : X.obj _⦋0⦌) : Prop :=
  ∀ (G : X ⟶ X)
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj X.obj) p ⟶
      Truncated.HomotopyCategory.mk (G.hom.app _ p)),
    ∃ θ θ₀ θ₁, HoCat.component (f := 𝟙 X) (g := G) θ θ₀ θ₁ p = m

/-- Transformations compose, componentwise. -/
theorem exists_component_comp {f g j : X ⟶ Y} (a b : X.obj ⊗ Δ[1] ⟶ Y.obj)
    (a₀ : ι₀ ≫ a = f.hom) (a₁ : ι₁ ≫ a = g.hom) (b₀ : ι₀ ≫ b = g.hom) (b₁ : ι₁ ≫ b = j.hom) :
    ∃ c c₀ c₁, ∀ k, HoCat.component (f := f) (g := j) c c₀ c₁ k =
      HoCat.component a a₀ a₁ k ≫ HoCat.component b b₀ b₁ k := by
  obtain ⟨c, c₀, c₁, hc⟩ := TwoCells.exists_twoCell_eq
    (TwoCells.twoCell a a₀ a₁ ≫ TwoCells.twoCell b b₀ b₁)
  obtain ⟨σ, h₂, h₀, h₁⟩ := (TwoCells.twoCell_comp_twoCell_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 hc.symm
  exact ⟨c, c₀, c₁, fun k => (HoCat.component_trans h₂ h₀ h₁ k).symm⟩

/-- Conjugating by mutually inverse classes. -/
theorem comp_conjugate {C : Type*} [Category C] (F : C ⥤ C) {A A' X' : C} {a : A ⟶ A'} {a' : A' ⟶ A}
    {b : F.obj A' ⟶ X'} {b' : X' ⟶ F.obj A'} (ha : a ≫ a' = 𝟙 A) (hb : b ≫ b' = 𝟙 (F.obj A'))
    (m : A ⟶ F.obj A) :
    (a ≫ a' ≫ m ≫ F.map a ≫ b) ≫ b' ≫ F.map a' = m := by
  simp [reassoc_of% ha, reassoc_of% hb, ← F.map_comp, ha]

/-- A map in a commutative square with invertible sides is invertible if the opposite one is. -/
theorem isIso_of_square {C : Type*} [Category C] {A A' B B' : C} (u : A ≅ A') (v : B ≅ B')
    (f : A ⟶ B) (g : A' ⟶ B') [IsIso f] (h : u.hom ≫ g = f ≫ v.hom) : IsIso g :=
  IsIso.of_isIso_fac_left h

/-- The component of a transformation is invertible at a vertex isomorphic to one where it
is. -/
theorem isIso_component_of_iso {f g : X ⟶ Y} {h : X.obj ⊗ Δ[1] ⟶ Y.obj} {h₀ : ι₀ ≫ h = f.hom}
    {h₁ : ι₁ ≫ h = g.hom} {a b : X.obj _⦋0⦌}
    (i : Truncated.HomotopyCategory.mk (V := (truncation 2).obj X.obj) a ≅
      Truncated.HomotopyCategory.mk b)
    (ha : IsIso (HoCat.component h h₀ h₁ a)) : IsIso (HoCat.component h h₀ h₁ b) := by
  have := X.property
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
  have key : (HoCat.functor f).map i.hom ≫ HoCat.component h h₀ h₁ b =
      HoCat.component h h₀ h₁ a ≫ (HoCat.functor g).map i.hom := by
    rw [← he]
    exact HoCat.component_natural h h₀ h₁ e
  exact @isIso_of_square _ _ _ _ _ _ ((HoCat.functor f).mapIso i) ((HoCat.functor g).mapIso i)
    (HoCat.component h h₀ h₁ a) _ ha key

namespace ExtendsTransformations

/-- The property passes along isomorphisms of vertices. -/
theorem of_iso {p q : X.obj _⦋0⦌} (hp : ExtendsTransformations X p)
    (i : Truncated.HomotopyCategory.mk (V := (truncation 2).obj X.obj) p ≅
      Truncated.HomotopyCategory.mk q) : ExtendsTransformations X q := fun G m => by
  have := X.property
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := hp G (i.hom ≫ m ≫ (HoCat.functor G).map i.inv)
  refine ⟨θ, θ₀, θ₁, ?_⟩
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
  have key : i.hom ≫ HoCat.component (f := 𝟙 X) (g := G) θ θ₀ θ₁ q =
      HoCat.component (f := 𝟙 X) (g := G) θ θ₀ θ₁ p ≫ (HoCat.functor G).map i.hom := by
    rw [← he]
    exact HoCat.component_natural θ θ₀ θ₁ e
  rw [hθ] at key
  refine (cancel_epi i.hom).1 (key.trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (i.hom ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (m ≫ ·) (((HoCat.functor G).map_comp _ _).symm.trans
      ((congrArg (HoCat.functor G).map i.inv_hom_id).trans ((HoCat.functor G).map_id _)))).trans
        (Category.comp_id m))))

/-- The property passes along equivalences of quasicategories. -/
theorem of_isEquivalence {Φ : X ⟶ Y} {Ψ : Y ⟶ X} (hΦ : InfinityCat.IsEquivalence Φ.hom)
    (h : AreNaturallyEquivalent (𝟙 Y.obj) (Ψ.hom ≫ Φ.hom)) {q : Y.obj _⦋0⦌}
    (hp : ExtendsTransformations X (Ψ.hom.app _ q)) : ExtendsTransformations Y q := fun G m => by
  have := Y.property
  have : (HoCat.functor Φ).Full := by
    have : (HoCat.functor Φ).IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map hΦ
    infer_instance
  obtain ⟨a, a₀, a₁, ha⟩ := h
  obtain ⟨a', a'₀, a'₁, haa', -⟩ :=
    TwoCells.exists_twoCell_comp_eq_id (f := 𝟙 Y) (g := Ψ ≫ Φ) a a₀ a₁ ha
  let α := fun k => HoCat.component (f := 𝟙 Y) (g := Ψ ≫ Φ) a a₀ a₁ k
  let α' := fun k => HoCat.component (f := Ψ ≫ Φ) (g := 𝟙 Y) a' a'₀ a'₁ k
  have hα : ∀ k, α k ≫ α' k = 𝟙 _ := fun k => by
    have : IsIso (α k) := (TwoCells.isInvertibleTransformation_iff_isIso a a₀ a₁).1 ha k
    obtain ⟨σ, h₂, h₀, h₁⟩ := (TwoCells.twoCell_comp_twoCell_iff (f := Ψ ≫ Φ) (g := 𝟙 Y)
      (k := Ψ ≫ Φ) a' a _ a'₀ a'₁ a₀ a₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1
        (haa'.trans (TwoCells.twoCell_fst (Ψ ≫ Φ) _ _).symm)
    have e : α' k ≫ α k = 𝟙 _ :=
      (HoCat.component_trans (f := Ψ ≫ Φ) (g := 𝟙 Y) (j := Ψ ≫ Φ) h₂ h₀ h₁ k).trans
        (HoCat.component_fst (Ψ ≫ Φ) k)
    rw [IsIso.eq_inv_of_inv_hom_id e, IsIso.hom_inv_id]
  let w := G.hom.app _ ((Ψ ≫ Φ).hom.app _ q)
  obtain ⟨T, T₀, T₁, hT⟩ := hp (Φ ≫ G ≫ Ψ)
    ((HoCat.functor Φ).preimage (α' q ≫ m ≫ (HoCat.functor G).map (α q) ≫ α w))
  have hΦT : (HoCat.functor Φ).map (HoCat.component (f := 𝟙 X) (g := Φ ≫ G ≫ Ψ) T T₀ T₁
      (Ψ.hom.app _ q)) = α' q ≫ m ≫ (HoCat.functor G).map (α q) ≫ α w := by
    rw [hT]
    exact (HoCat.functor Φ).map_preimage _
  let G' := Ψ ≫ Φ ≫ G
  let b := (Ψ.hom ▷ Δ[1]) ≫ T ≫ Φ.hom
  have b₀ : ι₀ ≫ b = (Ψ ≫ Φ).hom := by
    rw [ι₀_comp_assoc, reassoc_of% T₀]
    rfl
  have b₁ : ι₁ ≫ b = (G' ≫ Ψ ≫ Φ).hom := by
    rw [ι₁_comp_assoc, reassoc_of% T₁]
    rfl
  let c := (G'.hom ▷ Δ[1]) ≫ a'
  have c₀ : ι₀ ≫ c = (G' ≫ Ψ ≫ Φ).hom := by rw [ι₀_comp_assoc, a'₀]; rfl
  have c₁ : ι₁ ≫ c = G'.hom := by rw [ι₁_comp_assoc, a'₁]; exact Category.comp_id _
  have d₀ : ι₀ ≫ a' ≫ G.hom = G'.hom := by rw [← Category.assoc, a'₀]; rfl
  have d₁ : ι₁ ≫ a' ≫ G.hom = G.hom := by rw [← Category.assoc, a'₁]; exact Category.id_comp _
  obtain ⟨u, u₀, u₁, hu⟩ := exists_component_comp (f := 𝟙 Y) a b a₀ a₁ b₀ b₁
  obtain ⟨v, v₀, v₁, hv⟩ := exists_component_comp c (a' ≫ G.hom) c₀ c₁ d₀ d₁
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := exists_component_comp u v u₀ u₁ v₀ v₁
  refine ⟨θ, θ₀, θ₁, ?_⟩
  have hb : HoCat.component b b₀ b₁ q =
      α' q ≫ m ≫ (HoCat.functor G).map (α q) ≫ α w := by
    refine Eq.trans ?_ hΦT
    exact congrArg (fun d => Truncated.HomotopyCategory.homMk d) (Truncated.Edge.ext
      ((HoCat.component_whiskerRight (T ≫ Φ.hom) Ψ.hom q).trans
        (HoCat.component_comp_map T Φ.hom _)))
  have hc : HoCat.component c c₀ c₁ q = α' w :=
    congrArg (fun d => Truncated.HomotopyCategory.homMk d)
      (Truncated.Edge.ext (HoCat.component_whiskerRight a' G'.hom q))
  have hd : HoCat.component (a' ≫ G.hom) d₀ d₁ q = (HoCat.functor G).map (α' q) :=
    congrArg (fun d => Truncated.HomotopyCategory.homMk d)
      (Truncated.Edge.ext (HoCat.component_comp_map a' G.hom q))
  refine (hθ q).trans ((congrArg₂ (· ≫ ·) ((hu q).trans (congrArg (_ ≫ ·) hb))
    ((hv q).trans (congrArg₂ (· ≫ ·) hc hd))).trans ?_)
  exact comp_conjugate (HoCat.functor G) (hα q) (hα w) m

/-- At a vertex extending to transformations, every class out of the value of a left adjoint is
the component of a transformation out of it. -/
theorem exists_transformation_leftAdjoint {p : X.obj _⦋0⦌} (hp : ExtendsTransformations X p)
    {L : X ⟶ Y} {R : Y ⟶ X} (adj : InfinityCat.Adjunction L R) (F : X ⟶ Y)
    (i : Truncated.HomotopyCategory.mk (V := (truncation 2).obj Y.obj) (L.hom.app _ p) ⟶
      Truncated.HomotopyCategory.mk (F.hom.app _ p)) :
    ∃ τ τ₀ τ₁, HoCat.component (f := L) (g := F) τ τ₀ τ₁ p = i := by
  let adjH := adj.homotopyCategoryAdjunction
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := hp (F ≫ R) (adjH.homEquiv (Truncated.HomotopyCategory.mk p)
    (Truncated.HomotopyCategory.mk (F.hom.app _ p)) i)
  have a₀ : ι₀ ≫ θ ≫ L.hom = L.hom := by rw [← Category.assoc, θ₀]; exact Category.id_comp _
  have a₁ : ι₁ ≫ θ ≫ L.hom = ((F ≫ R) ≫ L).hom := by rw [← Category.assoc, θ₁]; rfl
  have b₀ : ι₀ ≫ (F.hom ▷ Δ[1]) ≫ adj.counit = ((F ≫ R) ≫ L).hom := by
    rw [ι₀_comp_assoc, adj.ι₀_counit]
    rfl
  have b₁ : ι₁ ≫ (F.hom ▷ Δ[1]) ≫ adj.counit = F.hom := by
    rw [ι₁_comp_assoc, adj.ι₁_counit]
    exact Category.comp_id _
  obtain ⟨τ, τ₀, τ₁, hτ⟩ := exists_component_comp _ _ a₀ a₁ b₀ b₁
  refine ⟨τ, τ₀, τ₁, (hτ p).trans ?_⟩
  refine Eq.trans ?_ ((adjH.homEquiv (Truncated.HomotopyCategory.mk p)
    (Truncated.HomotopyCategory.mk (F.hom.app _ p))).symm_apply_apply i)
  refine Eq.trans ?_ ((congrArg (adjH.homEquiv _ _).symm hθ.symm).trans rfl).symm
  refine Eq.trans ?_ (adjH.homEquiv_counit (Truncated.HomotopyCategory.mk p)
    (Truncated.HomotopyCategory.mk (F.hom.app _ p))
    (HoCat.component (f := 𝟙 X) (g := F ≫ R) θ θ₀ θ₁ p)).symm
  exact congrArg₂ (· ≫ ·)
    (congrArg (fun d => Truncated.HomotopyCategory.homMk d)
      (Truncated.Edge.ext (HoCat.component_comp_map θ L.hom p)))
    (congrArg (fun d => Truncated.HomotopyCategory.homMk d)
      (Truncated.Edge.ext (HoCat.component_whiskerRight adj.counit F.hom p)))

end ExtendsTransformations

end FoundationalLemmas.SigmaInfinity
