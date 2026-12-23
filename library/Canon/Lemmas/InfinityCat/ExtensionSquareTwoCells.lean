import Canon.InfinityCat.ExtensionSquare
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Extensions of squares and the homotopy 2-category

Let the functors of a square be identified with those of another one along maps at the corners.  An
invertible transformation of the second square comes from one of the first when composition with the
map `jD` at the last corner is bijective on transformations between the composites of the first
square.

## Main results

* `InfinityCat.isExtensionOfSquare_of_twoCell_eq`: extensions of squares in the homotopy 2-category.
* `InfinityCat.isExtensionOfSquare_fst`: an identity of a square with equal sides.
* `InfinityCat.exists_isExtensionOfSquare`: existence of the transformation.
* `InfinityCat.exists_isExtensionOfSquare_of_surjective`: transformations of a square extend.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

open TwoCells Bicategory

variable {A B C D A' B' C' D' : SSet.QCat.{u}} {jA : A ⟶ A'} {jB : B ⟶ B'} {jC : C ⟶ C'}
  {jD : D ⟶ D'} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C} {d : C ⟶ D} {a' : A' ⟶ B'} {b' : B' ⟶ D'}
  {c' : A' ⟶ C'} {d' : C' ⟶ D'}

/-- A transformation extends that of a square when its 2-cell completes those of the
identifications. -/
theorem isExtensionOfSquare_of_twoCell_eq
    {θa : A.obj ⊗ Δ[1] ⟶ B'.obj} (a₀ : ι₀ ≫ θa = (jA ≫ a').hom) (a₁ : ι₁ ≫ θa = (a ≫ jB).hom)
    (aθ : IsInvertibleTransformation θa) {θb : B.obj ⊗ Δ[1] ⟶ D'.obj}
    (b₀ : ι₀ ≫ θb = (jB ≫ b').hom) (b₁ : ι₁ ≫ θb = (b ≫ jD).hom)
    (bθ : IsInvertibleTransformation θb) {θc : A.obj ⊗ Δ[1] ⟶ C'.obj}
    (c₀ : ι₀ ≫ θc = (jA ≫ c').hom) (c₁ : ι₁ ≫ θc = (c ≫ jC).hom)
    (cθ : IsInvertibleTransformation θc) {θd : C.obj ⊗ Δ[1] ⟶ D'.obj}
    (d₀ : ι₀ ≫ θd = (jC ≫ d').hom) (d₁ : ι₁ ≫ θd = (d ≫ jD).hom)
    (dθ : IsInvertibleTransformation θd) {β : A.obj ⊗ Δ[1] ⟶ D.obj}
    (β₀ : ι₀ ≫ β = (a ≫ b).hom) (β₁ : ι₁ ≫ β = (c ≫ d).hom) {α : A'.obj ⊗ Δ[1] ⟶ D'.obj}
    (α₀ : ι₀ ≫ α = (a' ≫ b').hom) (α₁ : ι₁ ≫ α = (c' ≫ d').hom)
    {p₀ p₁ q₀ q₁ r₀ r₁ s₀ s₁ t₀ t₁ v₀ v₁}
    (h : (twoCell (f := jA ≫ a' ≫ b') (g := a ≫ jB ≫ b') (θa ≫ b'.hom) p₀ p₁ ≫
        twoCell (g := (a ≫ b) ≫ jD) ((a.hom ▷ Δ[1]) ≫ θb) q₀ q₁) ≫
          twoCell (g := (c ≫ d) ≫ jD) (β ≫ jD.hom) r₀ r₁ =
      (twoCell (f := jA ≫ a' ≫ b') (g := jA ≫ c' ≫ d') ((jA.hom ▷ Δ[1]) ≫ α) v₀ v₁ ≫
        twoCell (g := c ≫ jC ≫ d') (θc ≫ d'.hom) s₀ s₁) ≫
          twoCell (g := (c ≫ d) ≫ jD) ((c.hom ▷ Δ[1]) ≫ θd) t₀ t₁) :
    IsExtensionOfSquare jA.hom jB.hom jC.hom jD.hom a.hom b.hom c.hom d.hom a'.hom b'.hom c'.hom
      d'.hom θa θb θc θd β α := by
  obtain ⟨x, x₀, x₁, hx⟩ := exists_twoCell_eq
    (twoCell (f := jA ≫ a' ≫ b') (g := a ≫ jB ≫ b') _ p₀ p₁ ≫ twoCell (g := (a ≫ b) ≫ jD) _ q₀ q₁)
  obtain ⟨y, y₀, y₁, hy⟩ := exists_twoCell_eq
    (twoCell (f := jA ≫ a' ≫ b') (g := jA ≫ c' ≫ d') _ v₀ v₁ ≫ twoCell (g := c ≫ jC ≫ d') _ s₀ s₁)
  rw [← hx, ← hy] at h
  obtain ⟨z, z₀, z₁, hz⟩ := exists_twoCell_eq
    (twoCell y y₀ y₁ ≫ twoCell (g := (c ≫ d) ≫ jD) _ t₀ t₁)
  obtain ⟨σ, σ₂, σ₀, σ₁⟩ := (twoCell_comp_twoCell_iff _ _ _ p₀ p₁ q₀ q₁ x₀ x₁).1 hx.symm
  obtain ⟨σ', σ'₂, σ'₀, σ'₁⟩ := (twoCell_comp_twoCell_iff _ _ _ x₀ x₁ r₀ r₁ z₀ z₁).1
    (h.trans hz.symm)
  obtain ⟨τ, τ₂, τ₀, τ₁⟩ := (twoCell_comp_twoCell_iff _ _ _ v₀ v₁ s₀ s₁ y₀ y₁).1 hy.symm
  obtain ⟨τ', τ'₂, τ'₀, τ'₁⟩ := (twoCell_comp_twoCell_iff _ _ _ y₀ y₁ t₀ t₁ z₀ z₁).1 hz.symm
  exact ⟨⟨a₀, a₁, aθ⟩, ⟨b₀, b₁, bθ⟩, ⟨c₀, c₁, cθ⟩, ⟨d₀, d₁, dθ⟩, ⟨β₀, β₁⟩, ⟨α₀, α₁⟩, σ, σ', τ, τ',
    σ₂, σ₀, σ'₂.trans σ₁.symm, σ'₀, τ₂, τ₀, τ'₂.trans τ₁.symm, τ'₀, σ'₁.trans τ'₁.symm⟩

/-- If both sides of a square are the same composite, with the same identifications, then an
identity transformation of it extends the constant one. -/
theorem isExtensionOfSquare_fst
    {θa : A.obj ⊗ Δ[1] ⟶ B'.obj} (a₀ : ι₀ ≫ θa = (jA ≫ a').hom) (a₁ : ι₁ ≫ θa = (a ≫ jB).hom)
    (aθ : IsInvertibleTransformation θa) {θb : B.obj ⊗ Δ[1] ⟶ D'.obj}
    (b₀ : ι₀ ≫ θb = (jB ≫ b').hom) (b₁ : ι₁ ≫ θb = (b ≫ jD).hom)
    (bθ : IsInvertibleTransformation θb) {α : A'.obj ⊗ Δ[1] ⟶ D'.obj}
    {α₀ : ι₀ ≫ α = (a' ≫ b').hom} {α₁ : ι₁ ≫ α = (a' ≫ b').hom}
    (hα : twoCell α α₀ α₁ = 𝟙 (a' ≫ b')) :
    IsExtensionOfSquare jA.hom jB.hom jB.hom jD.hom a.hom b.hom a.hom b.hom a'.hom b'.hom a'.hom
      b'.hom θa θb θa θb (fst _ _ ≫ (a ≫ b).hom) α := by
  have p₀ : ι₀ ≫ θa ≫ b'.hom = (jA ≫ a' ≫ b').hom := by
    rw [← Category.assoc, a₀]; exact Category.assoc _ _ _
  have p₁ : ι₁ ≫ θa ≫ b'.hom = (a ≫ jB ≫ b').hom := by
    rw [← Category.assoc, a₁]; exact Category.assoc _ _ _
  have q₀ : ι₀ ≫ (a.hom ▷ Δ[1]) ≫ θb = (a ≫ jB ≫ b').hom := by rw [ι₀_comp_assoc, b₀]; rfl
  have q₁ : ι₁ ≫ (a.hom ▷ Δ[1]) ≫ θb = ((a ≫ b) ≫ jD).hom := by
    rw [ι₁_comp_assoc, b₁]; exact (Category.assoc _ _ _).symm
  have v₀ : ι₀ ≫ (jA.hom ▷ Δ[1]) ≫ α = (jA ≫ a' ≫ b').hom := by rw [ι₀_comp_assoc, α₀]; rfl
  have v₁ : ι₁ ≫ (jA.hom ▷ Δ[1]) ≫ α = (jA ≫ a' ≫ b').hom := by rw [ι₁_comp_assoc, α₁]; rfl
  refine isExtensionOfSquare_of_twoCell_eq a₀ a₁ aθ b₀ b₁ bθ a₀ a₁ aθ b₀ b₁ bθ (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ _) α₀ α₁ (p₀ := p₀) (p₁ := p₁) (q₀ := q₀) (q₁ := q₁)
    (r₀ := (ι₀_fst_assoc _ ((a ≫ b) ≫ jD).hom)) (r₁ := (ι₁_fst_assoc _ ((a ≫ b) ≫ jD).hom))
    (s₀ := p₀) (s₁ := p₁) (t₀ := q₀) (t₁ := q₁) (v₀ := v₀) (v₁ := v₁) ?_
  have hL : twoCell (f := jA ≫ a' ≫ b') (g := jA ≫ a' ≫ b') ((jA.hom ▷ Δ[1]) ≫ α) v₀ v₁ = 𝟙 _ :=
    (whiskerLeft_twoCell α α₀ α₁ jA v₀ v₁).symm.trans
      ((congrArg (jA ◁ ·) hα).trans (Bicategory.whiskerLeft_id _ _))
  exact ((congrArg (_ ≫ ·) (twoCell_fst ((a ≫ b) ≫ jD) _ _)).trans (Category.comp_id _)).trans
    (congrArg (· ≫ _) ((congrArg (· ≫ _) hL).trans (Category.id_comp _))).symm

/-- **An invertible transformation of a square comes from one of the square mapped to it**, when
whiskering with the map at the last corner is bijective on transformations between functors of a
class that contains the two composites. -/
theorem exists_isExtensionOfSquare (S : Set (A ⟶ D))
    (hS : ∀ x ∈ S, ∀ y ∈ S, Function.Bijective fun m : x ⟶ y => m ▷ jD) (hab : a ≫ b ∈ S)
    (hcd : c ≫ d ∈ S)
    {θa : A.obj ⊗ Δ[1] ⟶ B'.obj} (a₀ : ι₀ ≫ θa = (jA ≫ a').hom) (a₁ : ι₁ ≫ θa = (a ≫ jB).hom)
    (aθ : IsInvertibleTransformation θa) {θb : B.obj ⊗ Δ[1] ⟶ D'.obj}
    (b₀ : ι₀ ≫ θb = (jB ≫ b').hom) (b₁ : ι₁ ≫ θb = (b ≫ jD).hom)
    (bθ : IsInvertibleTransformation θb) {θc : A.obj ⊗ Δ[1] ⟶ C'.obj}
    (c₀ : ι₀ ≫ θc = (jA ≫ c').hom) (c₁ : ι₁ ≫ θc = (c ≫ jC).hom)
    (cθ : IsInvertibleTransformation θc) {θd : C.obj ⊗ Δ[1] ⟶ D'.obj}
    (d₀ : ι₀ ≫ θd = (jC ≫ d').hom) (d₁ : ι₁ ≫ θd = (d ≫ jD).hom)
    (dθ : IsInvertibleTransformation θd) {α : A'.obj ⊗ Δ[1] ⟶ D'.obj}
    (α₀ : ι₀ ≫ α = (a' ≫ b').hom) (α₁ : ι₁ ≫ α = (c' ≫ d').hom)
    (hα : IsInvertibleTransformation α) :
    ∃ β, IsInvertibleTransformation β ∧ IsExtensionOfSquare jA.hom jB.hom jC.hom jD.hom a.hom b.hom
      c.hom d.hom a'.hom b'.hom c'.hom d'.hom θa θb θc θd β α := by
  have := B'.property
  have := C'.property
  have := D'.property
  have p₀ : ι₀ ≫ θa ≫ b'.hom = (jA ≫ a' ≫ b').hom := by
    rw [← Category.assoc, a₀]; exact Category.assoc _ _ _
  have p₁ : ι₁ ≫ θa ≫ b'.hom = (a ≫ jB ≫ b').hom := by
    rw [← Category.assoc, a₁]; exact Category.assoc _ _ _
  have q₀ : ι₀ ≫ (a.hom ▷ Δ[1]) ≫ θb = (a ≫ jB ≫ b').hom := by rw [ι₀_comp_assoc, b₀]; rfl
  have q₁ : ι₁ ≫ (a.hom ▷ Δ[1]) ≫ θb = ((a ≫ b) ≫ jD).hom := by
    rw [ι₁_comp_assoc, b₁]; exact (Category.assoc _ _ _).symm
  have s₀ : ι₀ ≫ θc ≫ d'.hom = (jA ≫ c' ≫ d').hom := by
    rw [← Category.assoc, c₀]; exact Category.assoc _ _ _
  have s₁ : ι₁ ≫ θc ≫ d'.hom = (c ≫ jC ≫ d').hom := by
    rw [← Category.assoc, c₁]; exact Category.assoc _ _ _
  have t₀ : ι₀ ≫ (c.hom ▷ Δ[1]) ≫ θd = (c ≫ jC ≫ d').hom := by rw [ι₀_comp_assoc, d₀]; rfl
  have t₁ : ι₁ ≫ (c.hom ▷ Δ[1]) ≫ θd = ((c ≫ d) ≫ jD).hom := by
    rw [ι₁_comp_assoc, d₁]; exact (Category.assoc _ _ _).symm
  have v₀ : ι₀ ≫ (jA.hom ▷ Δ[1]) ≫ α = (jA ≫ a' ≫ b').hom := by rw [ι₀_comp_assoc, α₀]; rfl
  have v₁ : ι₁ ≫ (jA.hom ▷ Δ[1]) ≫ α = (jA ≫ c' ≫ d').hom := by rw [ι₁_comp_assoc, α₁]; rfl
  let P := twoCell _ p₀ p₁
  let Q := twoCell _ q₀ q₁
  let U := twoCell _ s₀ s₁
  let W := twoCell _ t₀ t₁
  let L := twoCell _ v₀ v₁
  have hP : IsIso P := isIso_twoCell _ p₀ p₁ (aθ.image b'.hom)
  have hQ : IsIso Q := isIso_twoCell _ q₀ q₁ (bθ.restrict a.hom)
  have hU : IsIso U := isIso_twoCell _ s₀ s₁ (cθ.image d'.hom)
  have hW : IsIso W := isIso_twoCell _ t₀ t₁ (dθ.restrict c.hom)
  have hL : IsIso L := isIso_twoCell _ v₀ v₁ (hα.restrict jA.hom)
  obtain ⟨V, hV, hV'⟩ := (IsIso.comp_isIso' hP hQ).out
  obtain ⟨μ, hμ⟩ := (hS _ hab _ hcd).2 (V ≫ (L ≫ U) ≫ W)
  have hμ' : IsIso μ := by
    obtain ⟨ν', h₁, h₂⟩ := (IsIso.comp_isIso' ⟨_, hV', hV⟩
      (IsIso.comp_isIso' (IsIso.comp_isIso' hL hU) hW) : IsIso (V ≫ (L ≫ U) ≫ W)).out
    obtain ⟨ν, hν⟩ := (hS _ hcd _ hab).2 ν'
    refine ⟨ν, (hS _ hab _ hab).1 ?_, (hS _ hcd _ hcd).1 ?_⟩
    · exact (Bicategory.comp_whiskerRight _ _ _).trans ((congrArg₂ (· ≫ ·) hμ hν).trans
        (h₁.trans (Bicategory.id_whiskerRight _ _).symm))
    · exact (Bicategory.comp_whiskerRight _ _ _).trans ((congrArg₂ (· ≫ ·) hν hμ).trans
        (h₂.trans (Bicategory.id_whiskerRight _ _).symm))
  obtain ⟨β, β₀, β₁, rfl⟩ := exists_twoCell_eq μ
  have r₀ : ι₀ ≫ β ≫ jD.hom = ((a ≫ b) ≫ jD).hom := by rw [← Category.assoc, β₀]; rfl
  have r₁ : ι₁ ≫ β ≫ jD.hom = ((c ≫ d) ≫ jD).hom := by rw [← Category.assoc, β₁]; rfl
  have hR : twoCell _ r₀ r₁ = V ≫ (L ≫ U) ≫ W :=
    (twoCell_whiskerRight β β₀ β₁ jD r₀ r₁).symm.trans hμ
  refine ⟨β, @isInvertibleTransformation_of_isIso_twoCell _ _ _ _ β β₀ β₁ hμ',
    isExtensionOfSquare_of_twoCell_eq a₀ a₁ aθ b₀ b₁ bθ c₀ c₁ cθ d₀ d₁ dθ β₀ β₁ α₀ α₁ (p₀ := p₀)
      (p₁ := p₁) (q₀ := q₀) (q₁ := q₁) (r₀ := r₀) (r₁ := r₁) (s₀ := s₀) (s₁ := s₁) (t₀ := t₀)
      (t₁ := t₁) (v₀ := v₀) (v₁ := v₁) ?_⟩
  exact (congrArg (_ ≫ ·) hR).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hV).trans (Category.id_comp _)))

/-- **Every transformation of a square is that of an extension**, when every transformation of the
big square restricted along the map `jA` at the first corner comes from one of the big square. -/
theorem exists_isExtensionOfSquare_of_surjective
    (hA : Function.Surjective fun m : a' ≫ b' ⟶ c' ≫ d' => jA ◁ m)
    {θa : A.obj ⊗ Δ[1] ⟶ B'.obj} (a₀ : ι₀ ≫ θa = (jA ≫ a').hom) (a₁ : ι₁ ≫ θa = (a ≫ jB).hom)
    (aθ : IsInvertibleTransformation θa) {θb : B.obj ⊗ Δ[1] ⟶ D'.obj}
    (b₀ : ι₀ ≫ θb = (jB ≫ b').hom) (b₁ : ι₁ ≫ θb = (b ≫ jD).hom)
    (bθ : IsInvertibleTransformation θb) {θc : A.obj ⊗ Δ[1] ⟶ C'.obj}
    (c₀ : ι₀ ≫ θc = (jA ≫ c').hom) (c₁ : ι₁ ≫ θc = (c ≫ jC).hom)
    (cθ : IsInvertibleTransformation θc) {θd : C.obj ⊗ Δ[1] ⟶ D'.obj}
    (d₀ : ι₀ ≫ θd = (jC ≫ d').hom) (d₁ : ι₁ ≫ θd = (d ≫ jD).hom)
    (dθ : IsInvertibleTransformation θd) {β : A.obj ⊗ Δ[1] ⟶ D.obj}
    (β₀ : ι₀ ≫ β = (a ≫ b).hom) (β₁ : ι₁ ≫ β = (c ≫ d).hom) :
    ∃ α, IsExtensionOfSquare jA.hom jB.hom jC.hom jD.hom a.hom b.hom c.hom d.hom a'.hom b'.hom
      c'.hom d'.hom θa θb θc θd β α := by
  have := B'.property
  have := C'.property
  have := D'.property
  have p₀ : ι₀ ≫ θa ≫ b'.hom = (jA ≫ a' ≫ b').hom := by
    rw [← Category.assoc, a₀]; exact Category.assoc _ _ _
  have p₁ : ι₁ ≫ θa ≫ b'.hom = (a ≫ jB ≫ b').hom := by
    rw [← Category.assoc, a₁]; exact Category.assoc _ _ _
  have q₀ : ι₀ ≫ (a.hom ▷ Δ[1]) ≫ θb = (a ≫ jB ≫ b').hom := by rw [ι₀_comp_assoc, b₀]; rfl
  have q₁ : ι₁ ≫ (a.hom ▷ Δ[1]) ≫ θb = ((a ≫ b) ≫ jD).hom := by
    rw [ι₁_comp_assoc, b₁]; exact (Category.assoc _ _ _).symm
  have r₀ : ι₀ ≫ β ≫ jD.hom = ((a ≫ b) ≫ jD).hom := by rw [← Category.assoc, β₀]; rfl
  have r₁ : ι₁ ≫ β ≫ jD.hom = ((c ≫ d) ≫ jD).hom := by rw [← Category.assoc, β₁]; rfl
  have s₀ : ι₀ ≫ θc ≫ d'.hom = (jA ≫ c' ≫ d').hom := by
    rw [← Category.assoc, c₀]; exact Category.assoc _ _ _
  have s₁ : ι₁ ≫ θc ≫ d'.hom = (c ≫ jC ≫ d').hom := by
    rw [← Category.assoc, c₁]; exact Category.assoc _ _ _
  have t₀ : ι₀ ≫ (c.hom ▷ Δ[1]) ≫ θd = (c ≫ jC ≫ d').hom := by rw [ι₀_comp_assoc, d₀]; rfl
  have t₁ : ι₁ ≫ (c.hom ▷ Δ[1]) ≫ θd = ((c ≫ d) ≫ jD).hom := by
    rw [ι₁_comp_assoc, d₁]; exact (Category.assoc _ _ _).symm
  let T := (twoCell (f := jA ≫ a' ≫ b') (g := a ≫ jB ≫ b') _ p₀ p₁ ≫
    twoCell (g := (a ≫ b) ≫ jD) _ q₀ q₁) ≫ twoCell (g := (c ≫ d) ≫ jD) _ r₀ r₁
  let U := twoCell (f := jA ≫ c' ≫ d') (g := c ≫ jC ≫ d') _ s₀ s₁
  let W := twoCell (f := c ≫ jC ≫ d') (g := (c ≫ d) ≫ jD) _ t₀ t₁
  have hU : IsIso U := isIso_twoCell _ s₀ s₁ (cθ.image d'.hom)
  have hW : IsIso W := isIso_twoCell _ t₀ t₁ (dθ.restrict c.hom)
  obtain ⟨V, -, hV⟩ := (IsIso.comp_isIso' hU hW).out
  obtain ⟨μ, hμ⟩ := hA (T ≫ V)
  obtain ⟨α, α₀, α₁, rfl⟩ := exists_twoCell_eq μ
  have v₀ : ι₀ ≫ (jA.hom ▷ Δ[1]) ≫ α = (jA ≫ a' ≫ b').hom := by rw [ι₀_comp_assoc, α₀]; rfl
  have v₁ : ι₁ ≫ (jA.hom ▷ Δ[1]) ≫ α = (jA ≫ c' ≫ d').hom := by rw [ι₁_comp_assoc, α₁]; rfl
  refine ⟨α, isExtensionOfSquare_of_twoCell_eq a₀ a₁ aθ b₀ b₁ bθ c₀ c₁ cθ d₀ d₁ dθ β₀ β₁ α₀ α₁
    (p₀ := p₀) (p₁ := p₁) (q₀ := q₀) (q₁ := q₁) (r₀ := r₀) (r₁ := r₁) (s₀ := s₀) (s₁ := s₁)
    (t₀ := t₀) (t₁ := t₁) (v₀ := v₀) (v₁ := v₁) ?_⟩
  have hL : twoCell _ v₀ v₁ = T ≫ V := (whiskerLeft_twoCell α α₀ α₁ jA v₀ v₁).symm.trans hμ
  refine Eq.trans ?_ (((congrArg (· ≫ _) hL).trans ((Category.assoc T V (U ≫ W)).trans
    (congrArg (T ≫ ·) hV))).symm.trans (Category.assoc _ _ _).symm)
  exact (Category.comp_id T).symm

end InfinityCat
