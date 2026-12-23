/-
Exact graded functors of the categories of blocks and of their products.
-/
import Canon.FoamCategories.Webster.DerivedCategory

/-!
# Exact graded functors, block by block

An exact triangle of `𝒱^λ` is a family of exact triangles of its blocks, and a functor that is on
each block of its target an exact graded functor of one block of its source is exact and graded.

## Main definitions

* `FloerLinks.Webster.IsBlockTriangle`: the exact triangles of one block.
* `FloerLinks.Webster.IsBlockExactGraded`: the exact graded functors between two blocks.

## Main results

* `FloerLinks.Webster.isExactTriangle_iff`: exactness is tested block by block.
* `FloerLinks.Webster.isExactGraded_of_blocks`: the functor glued from blocks.
* `FloerLinks.Webster.isExactGraded_id`, `FloerLinks.Webster.isExactGraded_comp`,
  `FloerLinks.Webster.isExactGraded_of_iso`: closure properties.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l l' l'' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ls'' : Fin l'' → I → ℕ}
  {ν ν' ν'' : Multiset I}

/-- In one block the three morphisms form an exact triangle. -/
def IsBlockTriangle {X Y Z : ScaledDerivedCategory C Q D ls ν} (u : X ⟶ Y) (v : Y ⟶ Z)
    (w : Z ⟶ (shift C Q D ls ν 0 1).obj X) : Prop :=
  ∃ (K L : Cplx C Q D ls ν) (f : K ⟶ L) (eX : X ≅ (scaledQuasiIso C Q D ls ν).Q.obj K)
    (eY : Y ≅ (scaledQuasiIso C Q D ls ν).Q.obj L)
    (eZ : Z ≅ (scaledQuasiIso C Q D ls ν).Q.obj (cone C Q D f)),
    u ≫ eY.hom = eX.hom ≫ (scaledQuasiIso C Q D ls ν).Q.map f ∧
      v ≫ eZ.hom = eY.hom ≫ (scaledQuasiIso C Q D ls ν).Q.map (coneInr C Q D f) ∧
      w ≫ (shift C Q D ls ν 0 1).map eX.hom =
        eZ.hom ≫ (scaledQuasiIso C Q D ls ν).Q.map (coneToShift C Q D f)

/-- A triangle of `𝒱^λ` is exact exactly when it is in each block. -/
theorem isExactTriangle_iff {X Y Z : Cat C Q D ls} (u : X ⟶ Y) (v : Y ⟶ Z)
    (w : Z ⟶ (shiftAll C Q D ls 0 1).obj X) :
    IsExactTriangle C Q D u v w ↔ ∀ ν, IsBlockTriangle C Q D (u ν) (v ν) (w ν) := by
  constructor
  · rintro ⟨K, L, f, eX, eY, eZ, h⟩ ν
    exact ⟨K ν, L ν, f ν, Pi.isoApp eX ν, Pi.isoApp eY ν, Pi.isoApp eZ ν, h ν⟩
  · intro h
    choose K L f eX eY eZ h using h
    exact ⟨K, L, f, Pi.isoMk eX, Pi.isoMk eY, Pi.isoMk eZ, h⟩

/-- A triangle isomorphic to an exact one is exact. -/
theorem isBlockTriangle_of_iso {X Y Z X' Y' Z' : ScaledDerivedCategory C Q D ls ν}
    {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ (shift C Q D ls ν 0 1).obj X}
    {u' : X' ⟶ Y'} {v' : Y' ⟶ Z'} {w' : Z' ⟶ (shift C Q D ls ν 0 1).obj X'}
    (a : X' ≅ X) (b : Y' ≅ Y) (c : Z' ≅ Z) (hu : u' ≫ b.hom = a.hom ≫ u)
    (hv : v' ≫ c.hom = b.hom ≫ v) (hw : w' ≫ (shift C Q D ls ν 0 1).map a.hom = c.hom ≫ w)
    (h : IsBlockTriangle C Q D u v w) : IsBlockTriangle C Q D u' v' w' := by
  obtain ⟨K, L, f, eX, eY, eZ, h1, h2, h3⟩ := h
  refine ⟨K, L, f, a ≪≫ eX, b ≪≫ eY, c ≪≫ eZ, ?_, ?_, ?_⟩
  · simp only [Iso.trans_hom, Category.assoc]
    rw [← h1, ← Category.assoc, hu, Category.assoc]
  · simp only [Iso.trans_hom, Category.assoc]
    rw [← h2, ← Category.assoc, hv, Category.assoc]
  · simp only [Iso.trans_hom, Category.assoc, Functor.map_comp]
    rw [← h3, ← Category.assoc, hw, Category.assoc]
    rfl

/-- A functor between two blocks is exact and graded: it commutes with the shift of complexes by
an isomorphism for which it keeps exact triangles, and with every shift of the grading. -/
def IsBlockExactGraded
    (Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν') : Prop :=
  (∃ e : shift C Q D ls ν 0 1 ⋙ Φ ≅ Φ ⋙ shift C Q D ls' ν' 0 1,
    ∀ (X Y Z : ScaledDerivedCategory C Q D ls ν) (u : X ⟶ Y) (v : Y ⟶ Z)
      (w : Z ⟶ (shift C Q D ls ν 0 1).obj X),
      IsBlockTriangle C Q D u v w →
        IsBlockTriangle C Q D (Φ.map u) (Φ.map v) (Φ.map w ≫ e.hom.app X)) ∧
  ∀ a : ℤ, Nonempty (shift C Q D ls ν a 0 ⋙ Φ ≅ Φ ⋙ shift C Q D ls' ν' a 0)

variable {C Q D}

/-- A composite of exact graded functors of blocks is exact and graded. -/
theorem IsBlockExactGraded.comp
    {Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    {Ψ : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls'' ν''}
    (h : IsBlockExactGraded C Q D Φ) (h' : IsBlockExactGraded C Q D Ψ) :
    IsBlockExactGraded C Q D (Φ ⋙ Ψ) := by
  obtain ⟨⟨e, he⟩, hg⟩ := h
  obtain ⟨⟨e', he'⟩, hg'⟩ := h'
  refine ⟨⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e Ψ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ e' ≪≫ (Functor.associator _ _ _).symm,
    fun X Y Z u v w hT => ?_⟩, fun a => ?_⟩
  · have := he' _ _ _ _ _ _ (he _ _ _ u v w hT)
    simpa using this
  · obtain ⟨g⟩ := hg a
    obtain ⟨g'⟩ := hg' a
    exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight g Ψ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ g' ≪≫ (Functor.associator _ _ _).symm⟩

/-- A functor isomorphic to an exact graded one is exact and graded. -/
theorem IsBlockExactGraded.of_iso
    {Φ Φ' : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (h : IsBlockExactGraded C Q D Φ) (i : Φ' ≅ Φ) : IsBlockExactGraded C Q D Φ' := by
  obtain ⟨⟨e, he⟩, hg⟩ := h
  refine ⟨⟨Functor.isoWhiskerLeft _ i ≪≫ e ≪≫ Functor.isoWhiskerRight i.symm _,
    fun X Y Z u v w hT => ?_⟩, fun a => ?_⟩
  · refine isBlockTriangle_of_iso C Q D (i.app X) (i.app Y) (i.app Z) (i.hom.naturality u)
      (i.hom.naturality v) ?_ (he _ _ _ u v w hT)
    simp [← Functor.map_comp]
  · obtain ⟨g⟩ := hg a
    exact ⟨Functor.isoWhiskerLeft _ i ≪≫ g ≪≫ Functor.isoWhiskerRight i.symm _⟩

variable (C Q D)

/-- The isomorphism that moves a shift past a functor given block by block. -/
def glueShiftIso (src : Multiset I → Multiset I)
    (K : ∀ μ, ScaledDerivedCategory C Q D ls (src μ) ⥤ ScaledDerivedCategory C Q D ls' μ)
    (Φ : Cat C Q D ls ⥤ Cat C Q D ls')
    (θ : ∀ μ, Φ ⋙ Pi.eval _ μ ≅ Pi.eval _ (src μ) ⋙ K μ) (a t : ℤ)
    (e : ∀ μ, shift C Q D ls (src μ) a t ⋙ K μ ≅ K μ ⋙ shift C Q D ls' μ a t) :
    shiftAll C Q D ls a t ⋙ Φ ≅ Φ ⋙ shiftAll C Q D ls' a t :=
  NatIso.pi' fun μ => Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (θ μ) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Iso.refl (shiftAll C Q D ls a t ⋙ Pi.eval _ (src μ))) _ ≪≫
    Functor.isoWhiskerLeft (Pi.eval _ (src μ)) (e μ) ≪≫
    Functor.isoWhiskerRight (θ μ).symm (shift C Q D ls' μ a t)

/-- An abstract cancellation for the comparison of glued shifts. -/
private theorem comp_cancel {A : Type*} [Category A] {P P' R R' T T' : A} {p : P ⟶ P'}
    {q : P' ⟶ R} {r : R ⟶ R'} {s : R' ⟶ T} {s' : T ⟶ R'} {f : P ⟶ T'} {g : T' ⟶ R}
    (h : p ≫ q = f ≫ g) (hs : s ≫ s' = 𝟙 R') : (p ≫ q ≫ r ≫ s) ≫ s' = f ≫ g ≫ r := by
  simp only [Category.assoc, hs, Category.comp_id]
  rw [reassoc_of% h]

/-- The glued isomorphism read in a block, after a morphism to the shift. -/
theorem glueShiftIso_comp (src : Multiset I → Multiset I)
    (K : ∀ μ, ScaledDerivedCategory C Q D ls (src μ) ⥤ ScaledDerivedCategory C Q D ls' μ)
    (Φ : Cat C Q D ls ⥤ Cat C Q D ls')
    (θ : ∀ μ, Φ ⋙ Pi.eval _ μ ≅ Pi.eval _ (src μ) ⋙ K μ) (a t : ℤ)
    (e : ∀ μ, shift C Q D ls (src μ) a t ⋙ K μ ≅ K μ ⋙ shift C Q D ls' μ a t)
    {X Z : Cat C Q D ls} (w : Z ⟶ (shiftAll C Q D ls a t).obj X) (μ : Multiset I) :
    (Φ.map w ≫ (glueShiftIso C Q D src K Φ θ a t e).hom.app X) μ ≫
        (shift C Q D ls' μ a t).map ((θ μ).app X).hom =
      ((θ μ).app Z).hom ≫ (K μ).map (w (src μ)) ≫ (e μ).hom.app (X (src μ)) := by
  have h1 := (θ μ).hom.naturality w
  have h2 := congrArg (shift C Q D ls' μ a t).map ((θ μ).inv_hom_id_app X)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h2
  refine Eq.trans ?_ (comp_cancel (r := (e μ).hom.app (X (src μ))) h1 h2)
  rw [Pi.comp_apply]
  simp [glueShiftIso]
  rfl

/-- A functor of `𝒱^λ` which is on each block of its target an exact graded functor of some block
of its source is exact and graded. -/
theorem isExactGraded_of_blocks (src : Multiset I → Multiset I)
    (K : ∀ μ, ScaledDerivedCategory C Q D ls (src μ) ⥤ ScaledDerivedCategory C Q D ls' μ)
    (hK : ∀ μ, IsBlockExactGraded C Q D (K μ)) (Φ : Cat C Q D ls ⥤ Cat C Q D ls')
    (hΦ : ∀ μ, Nonempty (Φ ⋙ Pi.eval _ μ ≅ Pi.eval _ (src μ) ⋙ K μ)) :
    IsExactGraded C Q D Φ := by
  choose e he using fun μ => (hK μ).1
  let θ := fun μ => (hΦ μ).some
  refine ⟨⟨glueShiftIso C Q D src K Φ θ 0 1 e, fun X Y Z u v w hT => ?_⟩,
    fun a => ⟨glueShiftIso C Q D src K Φ θ a 0 fun μ => ((hK μ).2 a).some⟩⟩
  rw [isExactTriangle_iff] at hT ⊢
  intro μ
  refine isBlockTriangle_of_iso C Q D ((θ μ).app X) ((θ μ).app Y) ((θ μ).app Z)
    ((θ μ).hom.naturality u) ((θ μ).hom.naturality v) ?_ (he μ _ _ _ _ _ _ (hT (src μ)))
  exact glueShiftIso_comp C Q D src K Φ θ 0 1 e w μ

/-- The identity is exact and graded. -/
theorem isExactGraded_id : IsExactGraded C Q D (𝟭 (Cat C Q D ls)) :=
  ⟨⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm, fun X Y Z u v w h => by simpa using h⟩,
    fun _ => ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm⟩⟩

variable {C Q D}

/-- A composite of exact graded functors is exact and graded. -/
theorem isExactGraded_comp {Φ : Cat C Q D ls ⥤ Cat C Q D ls'}
    {Ψ : Cat C Q D ls' ⥤ Cat C Q D ls''} (h : IsExactGraded C Q D Φ)
    (h' : IsExactGraded C Q D Ψ) : IsExactGraded C Q D (Φ ⋙ Ψ) := by
  obtain ⟨⟨e, he⟩, hg⟩ := h
  obtain ⟨⟨e', he'⟩, hg'⟩ := h'
  refine ⟨⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e Ψ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ e' ≪≫ (Functor.associator _ _ _).symm,
    fun X Y Z u v w hT => ?_⟩, fun a => ?_⟩
  · have := he' _ _ _ _ _ _ (he _ _ _ u v w hT)
    simpa using this
  · obtain ⟨g⟩ := hg a
    obtain ⟨g'⟩ := hg' a
    exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight g Ψ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ g' ≪≫ (Functor.associator _ _ _).symm⟩

/-- A functor isomorphic to an exact graded one is exact and graded. -/
theorem isExactGraded_of_iso {Φ Φ' : Cat C Q D ls ⥤ Cat C Q D ls'}
    (h : IsExactGraded C Q D Φ) (i : Φ' ≅ Φ) : IsExactGraded C Q D Φ' := by
  obtain ⟨⟨e, he⟩, hg⟩ := h
  refine ⟨⟨Functor.isoWhiskerLeft _ i ≪≫ e ≪≫ Functor.isoWhiskerRight i.symm _,
    fun X Y Z u v w hT => ?_⟩, fun a => ?_⟩
  · have hT' := he _ _ _ u v w hT
    rw [isExactTriangle_iff] at hT' ⊢
    intro μ
    refine isBlockTriangle_of_iso C Q D (Pi.isoApp (i.app X) μ) (Pi.isoApp (i.app Y) μ)
      (Pi.isoApp (i.app Z) μ) (congrFun (i.hom.naturality u) μ)
      (congrFun (i.hom.naturality v) μ) ?_ (hT' μ)
    show (Φ'.map w ≫ (Functor.isoWhiskerLeft _ i ≪≫ e ≪≫
        Functor.isoWhiskerRight i.symm _).hom.app X) μ ≫
        ((shiftAll C Q D ls' 0 1).map (i.hom.app X)) μ = (i.hom.app Z ≫ Φ.map w ≫ e.hom.app X) μ
    rw [← Pi.comp_apply]
    refine congrFun ?_ μ
    simp [← Functor.map_comp]
  · obtain ⟨g⟩ := hg a
    exact ⟨Functor.isoWhiskerLeft _ i ≪≫ g ≪≫ Functor.isoWhiskerRight i.symm _⟩

end FloerLinks.Webster
