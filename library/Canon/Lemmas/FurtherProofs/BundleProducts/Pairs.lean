import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts
import Canon.Lemmas.FurtherProofs.BundleProducts.AffineSpaces

/-!
# Pairs in products of stacks

An object of a product of two stacks and objects of the factors over it have a fibre product.  So
representable maps to the factors give one to the product, and the pairs of charts of the factors
are charts.

## Main results

* `AlgebraicGeometry.exists_fibreProduct`.
* `AlgebraicGeometry.IsPair.isSchematicAt`, `AlgebraicGeometry.IsSmoothCover.pair`: pairs of charts.
* `AlgebraicGeometry.IsProductStack.isCoveredByAffineSpaces`.
-/

universe u v w

open CategoryTheory Limits Functor

namespace AlgebraicGeometry

variable {B : Scheme.{u}} {Y Y₁ Y₂ : Type w} [Category.{v} Y] [Category.{v} Y₁] [Category.{v} Y₂]
  {p : Y ⥤ Over B} {p₁ : Y₁ ⥤ Over B} {p₂ : Y₂ ⥤ Over B} {F₁ : Y ⥤ Y₁} {F₂ : Y ⥤ Y₂}
  (h₁ : F₁ ⋙ p₁ = p) (h₂ : F₂ ⋙ p₂ = p)

/-- Pairs of objects in the other order. -/
theorem IsPair.symm {h₁ : F₁ ⋙ p₁ = p} {h₂ : F₂ ⋙ p₂ = p} {a₁ : Y₁} {a₂ : Y₂} {x : Y}
    {q₁ : F₁.obj x ⟶ a₁} {q₂ : F₂.obj x ⟶ a₂} (h : IsPair h₁ h₂ q₁ q₂) : IsPair h₂ h₁ q₂ q₁ where
  nonempty_isLimit := h.nonempty_isLimit.map BinaryFan.isLimitFlip
  existsUnique_hom m₂ m₁ := by simpa only [and_comm] using h.existsUnique_hom m₁ m₂

/-- Products of stacks in the other order. -/
theorem IsProductStack.symm {h₁ : F₁ ⋙ p₁ = p} {h₂ : F₂ ⋙ p₂ = p} (h : IsProductStack h₁ h₂) :
    IsProductStack h₂ h₁ := fun a₂ a₁ ↦ by
  obtain ⟨x, q₁, q₂, hx⟩ := h a₁ a₂
  exact ⟨x, q₂, q₁, hx.symm⟩

/-- Maps to a pair are given by their two parts. -/
theorem IsPair.hom_ext {h₁ : F₁ ⋙ p₁ = p} {h₂ : F₂ ⋙ p₂ = p} {a₁ : Y₁} {a₂ : Y₂} {x : Y}
    {q₁ : F₁.obj x ⟶ a₁} {q₂ : F₂.obj x ⟶ a₂}
    (h : IsPair h₁ h₂ q₁ q₂) {b : Y} {m m' : b ⟶ x} (e₁ : F₁.map m ≫ q₁ = F₁.map m' ≫ q₁)
    (e₂ : F₂.map m ≫ q₂ = F₂.map m' ≫ q₂) : m = m' :=
  (h.existsUnique_hom _ _).unique ⟨e₁, e₂⟩ ⟨rfl, rfl⟩

/-- The map of bases of a map to the image of an object. -/
def baseTo {t : Y} {c : Y₁} (ψ : c ⟶ F₁.obj t) : p₁.obj c ⟶ p.obj t :=
  p₁.map ψ ≫ eqToHom (Functor.congr_obj h₁ t)

/-- The map of bases of a factorisation. -/
theorem baseAlong_baseTo {t z : Y} {c : Y₁} (ψ : c ⟶ F₁.obj t) {m : F₁.obj z ⟶ c} {g : z ⟶ t}
    (h : m ≫ ψ = F₁.map g) : baseAlong h₁ m ≫ baseTo h₁ ψ = p.map g := by
  subst h₁
  simp only [baseAlong, baseTo, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (p₁.map_comp m ψ).symm.trans (congrArg p₁.map h)

/-- Properties of maps that are invariant under isomorphisms. -/
theorem baseTo_mem {P : MorphismProperty Scheme.{u}} [P.RespectsIso] {t : Y} {c : Y₁}
    {ψ : c ⟶ F₁.obj t} (hψ : P (p₁.map ψ).left) : P (baseTo h₁ ψ).left := by
  subst h₁
  simpa [baseTo] using hψ

/-- Maps to an object over the image of `t` are maps of bases over that of `t`. -/
theorem existsUnique_over [p₁.IsFiberedInGroupoids] {t z : Y} {c : Y₁} (ψ : c ⟶ F₁.obj t)
    (g : z ⟶ t) (f : p.obj z ⟶ p₁.obj c) (hf : f ≫ baseTo h₁ ψ = p.map g) :
    ∃! m : F₁.obj z ⟶ c, baseAlong h₁ m = f ∧ m ≫ ψ = F₁.map g := by
  subst h₁
  simp only [baseAlong, baseTo, eqToHom_refl, Category.id_comp, Category.comp_id] at hf ⊢
  exact IsFiberedInGroupoids.existsUnique_lift ψ (F₁.map g) f hf

/-- **Fibre products over an object**, of an object of each factor. -/
theorem exists_fibreProduct [p.IsFiberedInGroupoids] [p₁.IsFiberedInGroupoids]
    [p₂.IsFiberedInGroupoids] {t : Y} {c₁ : Y₁} {c₂ : Y₂} (ψ₁ : c₁ ⟶ F₁.obj t)
    (ψ₂ : c₂ ⟶ F₂.obj t) :
    ∃ (c : Y) (ψ : c ⟶ t) (n₁ : F₁.obj c ⟶ c₁) (n₂ : F₂.obj c ⟶ c₂),
      n₁ ≫ ψ₁ = F₁.map ψ ∧ n₂ ≫ ψ₂ = F₂.map ψ ∧
      IsPullback (baseAlong h₁ n₁) (baseAlong h₂ n₂) (baseTo h₁ ψ₁) (baseTo h₂ ψ₂) ∧
      ∀ {z : Y} (g : z ⟶ t) (m₁ : F₁.obj z ⟶ c₁) (m₂ : F₂.obj z ⟶ c₂), m₁ ≫ ψ₁ = F₁.map g →
        m₂ ≫ ψ₂ = F₂.map g → ∃! χ : z ⟶ c, χ ≫ ψ = g ∧ F₁.map χ ≫ n₁ = m₁ ∧
          F₂.map χ ≫ n₂ = m₂ := by
  obtain ⟨W, w₁, w₂, H⟩ : ∃ (W : Over B) (w₁ : W ⟶ p₁.obj c₁) (w₂ : W ⟶ p₂.obj c₂),
    IsPullback w₁ w₂ (baseTo h₁ ψ₁) (baseTo h₂ ψ₂) := ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  obtain ⟨c, ψ, rfl, hψ⟩ := IsFiberedInGroupoids.exists_restrict p t (w₁ ≫ baseTo h₁ ψ₁)
  rw [eqToHom_refl, Category.id_comp] at hψ
  obtain ⟨n₁, ⟨rfl, hn₁⟩, -⟩ := existsUnique_over h₁ ψ₁ ψ w₁ hψ.symm
  obtain ⟨n₂, ⟨rfl, hn₂⟩, -⟩ := existsUnique_over h₂ ψ₂ ψ w₂ (H.w.symm.trans hψ.symm)
  refine ⟨c, ψ, n₁, n₂, hn₁, hn₂, H, fun {z} g m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  have hb₁ := baseAlong_baseTo h₁ ψ₁ hm₁
  have hb₂ := baseAlong_baseTo h₂ ψ₂ hm₂
  let l := H.lift (baseAlong h₁ m₁) (baseAlong h₂ m₂) (hb₁.trans hb₂.symm)
  obtain ⟨χ, ⟨hχ, hχψ⟩, hu⟩ := IsFiberedInGroupoids.existsUnique_lift ψ g l
    (by rw [hψ, H.lift_fst_assoc, hb₁])
  refine ⟨χ, ⟨hχψ, ?_, ?_⟩, fun χ' ⟨h, h', h''⟩ ↦ hu χ' ⟨?_, h⟩⟩
  · refine (existsUnique_over h₁ ψ₁ g _ hb₁).unique ⟨?_, ?_⟩ ⟨rfl, hm₁⟩
    · rw [baseAlong_map_comp, hχ, H.lift_fst]
    · rw [Category.assoc, hn₁, ← F₁.map_comp, hχψ]
  · refine (existsUnique_over h₂ ψ₂ g _ hb₂).unique ⟨?_, ?_⟩ ⟨rfl, hm₂⟩
    · rw [baseAlong_map_comp, hχ, H.lift_snd]
    · rw [Category.assoc, hn₂, ← F₂.map_comp, hχψ]
  · refine H.hom_ext ?_ ?_
    · rw [← baseAlong_map_comp, h', H.lift_fst]
    · rw [← baseAlong_map_comp, h'', H.lift_snd]

/-- **A pair of representable objects is representable.** -/
theorem IsPair.isSchematicAt {h₁ : F₁ ⋙ p₁ = p} {h₂ : F₂ ⋙ p₂ = p} [p.IsFiberedInGroupoids]
    [p₁.IsFiberedInGroupoids] [p₂.IsFiberedInGroupoids]
    {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] {a₁ : Y₁} {a₂ : Y₂} {x : Y} {q₁ : F₁.obj x ⟶ a₁}
    {q₂ : F₂.obj x ⟶ a₂} (h : IsPair h₁ h₂ q₁ q₂) (ha₁ : p₁.IsSchematicAt P a₁)
    (ha₂ : p₂.IsSchematicAt P a₂) : p.IsSchematicAt P x := fun t ↦ by
  obtain ⟨c₁, φ₁, ψ₁, ⟨L₁⟩, hP₁⟩ := ha₁ (F₁.obj t)
  obtain ⟨c₂, φ₂, ψ₂, ⟨L₂⟩, hP₂⟩ := ha₂ (F₂.obj t)
  obtain ⟨c, ψ, n₁, n₂, hn₁, hn₂, H, hc⟩ := exists_fibreProduct h₁ h₂ ψ₁ ψ₂
  obtain ⟨φ, ⟨hφ₁, hφ₂⟩, -⟩ := h.existsUnique_hom (n₁ ≫ φ₁) (n₂ ≫ φ₂)
  have key {z : Y} (f : z ⟶ x) (g : z ⟶ t) : ∃! χ : z ⟶ c, χ ≫ φ = f ∧ χ ≫ ψ = g := by
    obtain ⟨m₁, e₁, e₁'⟩ := BinaryFan.IsLimit.lift' L₁ (F₁.map f ≫ q₁) (F₁.map g)
    obtain ⟨m₂, e₂, e₂'⟩ := BinaryFan.IsLimit.lift' L₂ (F₂.map f ≫ q₂) (F₂.map g)
    obtain ⟨χ, ⟨hχ, h', h''⟩, hu⟩ := hc g m₁ m₂ e₁' e₂'
    refine ⟨χ, ⟨h.hom_ext ?_ ?_, hχ⟩, fun χ' ⟨k, k'⟩ ↦ hu χ' ⟨k', ?_, ?_⟩⟩
    · rw [F₁.map_comp, Category.assoc, hφ₁, ← Category.assoc, h']
      exact e₁
    · rw [F₂.map_comp, Category.assoc, hφ₂, ← Category.assoc, h'']
      exact e₂
    · refine BinaryFan.IsLimit.hom_ext L₁ (Eq.trans ?_ e₁.symm) (Eq.trans ?_ e₁'.symm)
      · refine (Category.assoc _ _ _).trans ?_
        change F₁.map χ' ≫ n₁ ≫ φ₁ = _
        rw [← hφ₁, ← Category.assoc, ← F₁.map_comp, k]
      · refine (Category.assoc _ _ _).trans ?_
        change F₁.map χ' ≫ n₁ ≫ ψ₁ = _
        rw [hn₁, ← F₁.map_comp, k']
    · refine BinaryFan.IsLimit.hom_ext L₂ (Eq.trans ?_ e₂.symm) (Eq.trans ?_ e₂'.symm)
      · refine (Category.assoc _ _ _).trans ?_
        change F₂.map χ' ≫ n₂ ≫ φ₂ = _
        rw [← hφ₂, ← Category.assoc, ← F₂.map_comp, k]
      · refine (Category.assoc _ _ _).trans ?_
        change F₂.map χ' ≫ n₂ ≫ ψ₂ = _
        rw [hn₂, ← F₂.map_comp, k']
  refine ⟨c, φ, ψ, ⟨BinaryFan.IsLimit.mk _ (fun f g ↦ (key f g).choose)
    (fun f g ↦ (key f g).choose_spec.1.1) (fun f g ↦ (key f g).choose_spec.1.2)
    fun f g m hm hm' ↦ (key f g).choose_spec.2 m ⟨hm, hm'⟩⟩, ?_⟩
  rw [← baseAlong_baseTo h₁ ψ₁ hn₁, Over.comp_left]
  exact P.comp_mem _ _ (P.of_isPullback (H.map (Over.forget B)).flip (baseTo_mem h₂ hP₂))
    (baseTo_mem h₁ hP₁)

section Points

variable {k : Type u} [Field k] {Y Y₁ Y₂ : Type w} [Category.{u} Y] [Category.{u} Y₁]
  [Category.{u} Y₂] {p : Y ⥤ Over (Spec (CommRingCat.of k))}
  {p₁ : Y₁ ⥤ Over (Spec (CommRingCat.of k))} {p₂ : Y₂ ⥤ Over (Spec (CommRingCat.of k))}
  {F₁ : Y ⥤ Y₁} {F₂ : Y ⥤ Y₂} {h₁ : F₁ ⋙ p₁ = p} {h₂ : F₂ ⋙ p₂ = p}

/-- Charts of a factor near a point of an object of the product. -/
theorem IsSmoothCover.exists_hom_along {I : Type u} {x : I → Y₁} (hx : IsSmoothCover p₁ x)
    (h₁ : F₁ ⋙ p₁ = p) (t : Y) (s : (p.obj t).left) :
    ∃ (i : I) (c : Y₁) (_ : c ⟶ x i) (g : c ⟶ F₁.obj t), s ∈ Set.range (baseTo h₁ g).left := by
  subst h₁
  simpa [baseTo] using hx.exists_hom (F₁.obj t) s

/-- **Pairs of charts are charts.** -/
theorem IsSmoothCover.pair [p.IsFiberedInGroupoids] [p₁.IsFiberedInGroupoids]
    [p₂.IsFiberedInGroupoids] {I₁ I₂ : Type u} {x₁ : I₁ → Y₁} {x₂ : I₂ → Y₂}
    (hx₁ : IsSmoothCover p₁ x₁) (hx₂ : IsSmoothCover p₂ x₂) {x : I₁ × I₂ → Y}
    {q₁ : ∀ i, F₁.obj (x i) ⟶ x₁ i.1} {q₂ : ∀ i, F₂.obj (x i) ⟶ x₂ i.2}
    (h : ∀ i, IsPair h₁ h₂ (q₁ i) (q₂ i)) : IsSmoothCover p x where
  isSchematicAt i := (h i).isSchematicAt (hx₁.isSchematicAt i.1) (hx₂.isSchematicAt i.2)
  smooth i := by
    obtain ⟨L⟩ := (h i).nonempty_isLimit
    have H := IsPullback.of_isLimit (IsLimit.pullbackConeEquivBinaryFanInverse L)
    rw [← Over.w (baseAlong h₁ (q₁ i))]
    exact MorphismProperty.comp_mem @Smooth _ _
      (MorphismProperty.of_isPullback (P := @Smooth) H.flip (hx₂.smooth i.2)) (hx₁.smooth i.1)
  exists_hom t s := by
    obtain ⟨i₁, c₁, f₁, g₁, y₁, hy₁⟩ := hx₁.exists_hom_along h₁ t s
    obtain ⟨i₂, c₂, f₂, g₂, y₂, hy₂⟩ := hx₂.exists_hom_along h₂ t s
    obtain ⟨c, ψ, n₁, n₂, hn₁, hn₂, H, -⟩ := exists_fibreProduct h₁ h₂ g₁ g₂
    obtain ⟨m, -, -⟩ := (h (i₁, i₂)).existsUnique_hom (n₁ ≫ f₁) (n₂ ≫ f₂)
    obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback (H.map (Over.forget _)) y₁ y₂
      (hy₁.trans hy₂.symm)
    refine ⟨(i₁, i₂), c, m, ψ, y, ?_⟩
    rw [← hy₁, ← baseAlong_baseTo h₁ g₁ hn₁, Over.comp_left]
    exact (Scheme.Hom.comp_apply _ _ _).trans (congrArg _ hy)

/-- **A product of stacks that are covered by affine spaces is covered by affine spaces.** -/
theorem IsProductStack.isCoveredByAffineSpaces (h : IsProductStack h₁ h₂) [p.IsFiberedInGroupoids]
    [p₁.IsFiberedInGroupoids] [p₂.IsFiberedInGroupoids] {o₁ : Y₁} {o₂ : Y₂} {o : Y}
    (ho₁ : IsCoveredByAffineSpaces p₁ o₁) (ho₂ : IsCoveredByAffineSpaces p₂ o₂)
    (ho : IsIso (p.obj o).hom) (g₁ : F₁.obj o ⟶ o₁) (g₂ : F₂.obj o ⟶ o₂) :
    IsCoveredByAffineSpaces p o := by
  obtain ⟨-, I₁, x₁, hx₁, h₁'⟩ := ho₁
  obtain ⟨-, I₂, x₂, hx₂, h₂'⟩ := ho₂
  choose n₁ z₁ e₁ c₁ a₁ using h₁'
  choose n₂ z₂ e₂ c₂ a₂ using h₂'
  choose x q₁ q₂ hx using fun i : I₁ × I₂ ↦ h (x₁ i.1) (x₂ i.2)
  refine ⟨ho, I₁ × I₂, x, hx₁.pair hx₂ hx, fun i ↦ ?_⟩
  obtain ⟨z, r₁, r₂, hz⟩ := h (z₁ i.1) (z₂ i.2)
  obtain ⟨e⟩ := nonempty_iso_affineSpace_of_isLimit hz.nonempty_isLimit.some (e₁ i.1) (e₂ i.2)
  obtain ⟨m, -, -⟩ := hz.existsUnique_hom (q₁ i ≫ c₁ i.1) (q₂ i ≫ c₂ i.2)
  obtain ⟨m', -, -⟩ := hz.existsUnique_hom (g₁ ≫ (a₁ i.1).some) (g₂ ≫ (a₂ i.2).some)
  exact ⟨_, z, e, m, ⟨m'⟩⟩

end Points

end AlgebraicGeometry
