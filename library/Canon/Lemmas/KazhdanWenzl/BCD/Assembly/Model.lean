/-
A braided category with a tower along a walk rule on diagrams is a labelled categorification of
its own Grothendieck ring, with the eigenvalues of the parameters.
-/
import Canon.KazhdanWenzl.BraidedCategorification
import Canon.Lemmas.KazhdanWenzl.BCD.BoxWalk
import Canon.Lemmas.KazhdanWenzl.BCD.Eigenvalues
import Canon.Lemmas.KazhdanWenzl.BCD.TowerLabelling
import Canon.Lemmas.Young.Covers

/-!
# From a tower with a corner rule to a labelled categorification

* `TubaWenzl.BraidedCategorification.self`: a semisimple braided tensor category categorifies its
  own Grothendieck ring.
* `TubaWenzl.Tower.CornerRule.exists_model_obj`, `exists_model`: if the tower of the powers of
  a generating object
  has a corner rule along a walk rule on the diagrams of `S`, with the steps `q` and `-q⁻¹` to
  the diagrams of two boxes, the category is labelled by `S` and the braiding of the generating
  object has the eigenvalues `q`, `-q⁻¹` and `r⁻¹`.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsSemisimple C] [IsTensor k C]

variable (k C) in
/-- A semisimple braided tensor category as a categorification of its Grothendieck ring. -/
noncomputable def BraidedCategorification.self :
    BraidedCategorification.{w, u, v, u} k (GrothendieckRing.simpleClasses C) where
  C := C
  iso := ⟨RingEquiv.refl _, Set.image_id _⟩

/-- The diagram of one box is next to the two diagrams of two boxes. -/
theorem adjacent_oneBox_twoRow : Adjacent oneBox twoRow :=
  Or.inl ⟨YoungDiagram.cells_subset_iff.1 (by decide), by decide⟩

/-- The diagram of one box is next to the two diagrams of two boxes. -/
theorem adjacent_oneBox_twoCol : Adjacent oneBox twoCol :=
  Or.inl ⟨YoungDiagram.cells_subset_iff.1 (by decide), by decide⟩

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  {P : Param k} {X : C} {T : Tower P fun n => End (lpow X n)} {Γ : WalkRule P}
  {p : ExactPairing X X} {S : Set YoungDiagram} {f : Γ.V → YoungDiagram}

/-- A category with a corner rule along a walk rule on the diagrams of `S` in the tower of its
generating object is labelled by `S`, the generating object at one box, with the eigenvalues of
the parameters at the diagrams of two boxes and at the empty diagram; the labels are the objects
of the vertices. -/
theorem Tower.CornerRule.exists_model_obj (K : T.CornerRule Γ) (hT : T.IsPowerTower p 1)
    (hret : ∀ Z : C, Simple Z → ∃ m, Nonempty (Retract Z (lpow X m)))
    (hpar : ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ φ : lpow X m ⟶ lpow X m', φ = 0)
    (hΓ : Γ.IsBoxRule S f) (h₁ : oneBox ∈ S) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (hrow : ∀ b c, f b = oneBox → f c = twoRow → Γ.val b c = (P.q : k))
    (hcol : ∀ b c, f b = oneBox → f c = twoCol → Γ.val b c = -(P.q : k)⁻¹) :
    ∃ Y : YoungDiagram → (BraidedCategorification.self k C).C, IsBoxRuleLabelling S Y ∧
      (∀ a, Nonempty (Y (f a) ≅ K.obj (WalkRule.atLevel_deg a))) ∧ Nonempty (Y oneBox ≅ X) ∧
      HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) (P.q : k) (-(P.q : k)⁻¹) (P.r : k)⁻¹ := by
  obtain ⟨Y, hY, hobj, ⟨e⟩, htwo, hunit₁, hunit₂⟩ :=
    K.exists_labelling hT one_ne_zero hret hpar f hΓ.injective hΓ.range hΓ.root hΓ.nbr h₁
  obtain ⟨b, hb⟩ := hΓ.range.symm ▸ h₁
  have hb' : b ∈ Γ.nbr Γ.root := by
    rw [hΓ.nbr, hΓ.root, hb]
    exact Or.inl ⟨bot_le, by rw [YoungDiagram.card_bot]; rfl⟩
  have key : ∀ {μ}, μ ∈ S → Adjacent oneBox μ → μ.card = 2 →
      ∀ {a}, (∀ b c, f b = oneBox → f c = μ → Γ.val b c = a) →
      Nontrivial (Y μ ⟶ X ⊗ X) ∧ rSymbol k X X (Y μ) = a • LinearMap.id := by
    intro μ hμ hadj hcard a ha
    obtain ⟨c, rfl⟩ := hΓ.range.symm ▸ hμ
    have hc : c ∈ Γ.nbr b := by rwa [hΓ.nbr, hb]
    have hne : c ≠ Γ.root := fun he => by
      rw [he, hΓ.root, YoungDiagram.card_bot] at hcard
      exact absurd hcard (by decide)
    have hdeg : Γ.deg c = 2 := by
      rcases Γ.deg_nbr hc with h | h
      · rw [h, WalkRule.deg_eq_one hb']
      · rw [WalkRule.deg_eq_one hb'] at h
        exact absurd (Γ.eq_root_of_deg (a := c) (by omega)) hne
    have h := htwo b c hb' hc hdeg
    rwa [one_mul, ha b c hb rfl] at h
  refine ⟨Y, hY, hobj, ⟨e⟩, HasEigenvalues.of_iso ⟨key h₂ adjacent_oneBox_twoRow (by decide) hrow,
    key h₁₁ adjacent_oneBox_twoCol (by decide) hcol, hunit₁, ?_⟩ e.symm (Iso.refl _) (Iso.refl _)⟩
  rwa [Tower.unitEigenvalue, one_mul] at hunit₂


/-- The same without the objects of the vertices. -/
theorem Tower.CornerRule.exists_model (K : T.CornerRule Γ) (hT : T.IsPowerTower p 1)
    (hret : ∀ Z : C, Simple Z → ∃ m, Nonempty (Retract Z (lpow X m)))
    (hpar : ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ φ : lpow X m ⟶ lpow X m', φ = 0)
    (hΓ : Γ.IsBoxRule S f) (h₁ : oneBox ∈ S) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (hrow : ∀ b c, f b = oneBox → f c = twoRow → Γ.val b c = (P.q : k))
    (hcol : ∀ b c, f b = oneBox → f c = twoCol → Γ.val b c = -(P.q : k)⁻¹) :
    ∃ Y : YoungDiagram → (BraidedCategorification.self k C).C, IsBoxRuleLabelling S Y ∧
      Nonempty (Y oneBox ≅ X) ∧
      HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) (P.q : k) (-(P.q : k)⁻¹) (P.r : k)⁻¹ := by
  obtain ⟨Y, hY, -, hX, heig⟩ := K.exists_model_obj hT hret hpar hΓ h₁ h₂ h₁₁ hrow hcol
  exact ⟨Y, hY, hX, heig⟩

end TubaWenzl
