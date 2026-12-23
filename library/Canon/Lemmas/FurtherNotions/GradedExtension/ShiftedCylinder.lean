/-
Cylinders between data charted by one extension for two degree functions.
-/
import Canon.Lemmas.FurtherNotions.KanRealization.HomotopyAlongEdge
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Cylinder
import Canon.TensorCat.BimoduleEquivalent

/-!
# Cylinders between data with shifted degrees

* `FurtherNotions.GradedExtension.exists_cylinder_of_degrees`: if an extension has charts over two data
  on `J` for degrees that differ by the elements `s a` of the group, then the data are the ends of
  data on the cylinder with the component of degree `s a` on the line over `a`.
* `FurtherNotions.GradedExtension.exists_homotopy_of_degrees`: then the realised maps of the two data
  are homotopic by a homotopy that moves the point of `a` along an edge carrying that component.
-/

noncomputable section

universe w t

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet TensorCat
  TensorCat.BimodClass TensorCat.GradedExtension

open scoped CategoryTheory.Prod

namespace FurtherNotions.GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E : GradedExtension C G} {J : Type} [Category.{w + 2} J] {d₀ d₁ : ∀ {a b : J}, (a ⟶ b) → G}
  {D₀ D₁ : (brauerPicardClass k C).NerveData J}

/-- Data charted by one extension for degrees that differ by the elements `s a` are the ends of data
on the cylinder that carry the component of degree `s a` on the line over `a`. -/
theorem exists_cylinder_of_degrees
    (hd : ∀ {a b c : J} (f : a ⟶ b) (g : b ⟶ c), d₀ (f ≫ g) = d₀ f * d₀ g) (s : J → G)
    (hs : ∀ {a b : J} (f : a ⟶ b), d₀ f * s b = s a * d₁ f) (K₀ : E.Chart d₀ D₀)
    (K₁ : E.Chart d₁ D₁) :
    ∃ D : (brauerPicardClass k C).NerveData (J × Fin 2), D.comap (Prod.sectL J 0) = D₀ ∧
      D.comap (Prod.sectL J 1) = D₁ ∧
        ∀ a, (D.obj (𝟙 a ×ₘ homOfLE (Fin.zero_le (1 : Fin 2)))).1.IsEquivalent
          (E.component (s a)) := by
  classical
  let P : ∀ {a b : J} (_ : a ⟶ b) (_ _ : Fin 2),
      Σ M : (brauerPicardClass k C).Obj, M.1 ⟶ E.toBimod := fun {a b} f =>
    let x : Σ M : (brauerPicardClass k C).Obj, M.1 ⟶ E.toBimod :=
      ⟨⟨E.component (d₀ f * s b), E.isInvertible_component _⟩, E.componentIncl _⟩
    ![![⟨D₀.obj f, K₀.map f⟩, x], ![x, ⟨D₁.obj f, K₁.map f⟩]]
  let t : Fin 2 → J → G := ![fun _ => 1, s]
  have hP : ∀ {a b : J} (f : a ⟶ b) (i j : Fin 2), i ≤ j → (intoTotal (P f i j).2).Full ∧
      (intoTotal (P f i j).2).Faithful ∧ ∀ x, E.grading.component ((t i a)⁻¹ * d₀ f * t j b) x ↔
        (intoTotal (P f i j).2).essImage x := by
    intro a b f i j h
    fin_cases i <;> fin_cases j
    · refine ⟨K₀.full f, K₀.faithful f, fun x => ?_⟩
      change E.grading.component ((1 : G)⁻¹ * d₀ f * 1) x ↔ _
      rw [inv_one, one_mul, mul_one]
      exact K₀.essImage f x
    · refine ⟨inferInstanceAs (E.grading.component _).ι.Full,
        inferInstanceAs (E.grading.component _).ι.Faithful, fun x => ?_⟩
      change E.grading.component ((1 : G)⁻¹ * d₀ f * s b) x ↔ _
      rw [inv_one, one_mul]
      exact E.componentIncl_essImage _ x
    · exact absurd h (by decide)
    · refine ⟨K₁.full f, K₁.faithful f, fun x => ?_⟩
      change E.grading.component ((s a)⁻¹ * d₀ f * s b) x ↔ _
      rw [mul_assoc, hs, inv_mul_cancel_left]
      exact K₁.essImage f x
  have hex : ∀ (i j l : Fin 2), i ≤ j → j ≤ l → ∀ {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}
      (p : f ≫ g = h), ∃ (c : FinBimodCat.Composite (P f i j).1.1 (P g j l).1.1 (P h i l).1.1)
        (κ : Comparison c (P f i j).2 (P g j l).2 (P h i l).2),
        (i = 0 → l = 0 → HEq c (D₀.comp p) ∧ HEq κ (K₀.cmp p)) ∧
          (i = 1 → l = 1 → HEq c (D₁.comp p) ∧ HEq κ (K₁.cmp p)) := by
    intro i j l hij hjl a b c f g h p
    by_cases h₀ : l = 0
    · obtain rfl := h₀
      obtain rfl := le_antisymm hjl (Fin.zero_le j)
      obtain rfl := le_antisymm hij (Fin.zero_le i)
      exact ⟨D₀.comp p, K₀.cmp p, fun _ _ => ⟨HEq.rfl, HEq.rfl⟩, fun h => absurd h (by decide)⟩
    by_cases h₁ : i = 1
    · obtain rfl := h₁
      obtain rfl := le_antisymm (Fin.le_last j) hij
      obtain rfl := le_antisymm (Fin.le_last l) hjl
      exact ⟨D₁.comp p, K₁.cmp p, fun h => absurd h (by decide), fun _ _ => ⟨HEq.rfl, HEq.rfl⟩⟩
    obtain ⟨_, _, ha⟩ := hP f i j hij
    obtain ⟨_, _, hb⟩ := hP g j l hjl
    obtain ⟨_, _, hc⟩ := hP h i l (hij.trans hjl)
    obtain ⟨c, ⟨κ⟩⟩ := exists_composite_comparison_of_essImage
      (show (t i a)⁻¹ * d₀ f * t j b * ((t j b)⁻¹ * d₀ g * t l c) = (t i a)⁻¹ * d₀ h * t l c by
        rw [← p, hd]; group) (P f i j).2 (P g j l).2 (P h i l).2 ha hb hc
    exact ⟨c, κ, fun _ h => absurd h h₀, fun h => absurd h h₁⟩
  choose c κ h₀ h₁ using hex
  let d : ∀ {a b : J × Fin 2}, (a ⟶ b) → G := fun {a b} f =>
    (t a.2 a.1)⁻¹ * d₀ f.1 * t b.2 b.1
  let L : E.Comparisons (J := J × Fin 2) d :=
    { obj := fun {a b} f => (P f.1 a.2 b.2).1
      map := fun {a b} f => (P f.1 a.2 b.2).2
      full := fun {a b} f => (hP f.1 a.2 b.2 (leOfHom f.2)).1
      faithful := fun {a b} f => (hP f.1 a.2 b.2 (leOfHom f.2)).2.1
      essImage := fun {a b} f => (hP f.1 a.2 b.2 (leOfHom f.2)).2.2
      comp := fun {a b d f g _} p =>
        c a.2 b.2 d.2 (leOfHom f.2) (leOfHom g.2) (congrArg Prod.fst p)
      cmp := fun {a b d f g _} p =>
        κ a.2 b.2 d.2 (leOfHom f.2) (leOfHom g.2) (congrArg Prod.fst p) }
  refine ⟨L.data, ?_, ?_, fun a => ?_⟩
  · refine BimodClass.NerveData.ext' (D := L.data.comap (Prod.sectL J 0)) (D' := D₀)
      (fun _ => rfl) (fun p => (h₀ 0 0 0 _ _ p rfl rfl).1)
      fun {_ _ _ _ _ _ _ _ _ m} p q p' q' => ?_
    have : (intoTotal (P m 0 0).2).Full := K₀.full m
    have : (intoTotal (P m 0 0).2).Faithful := K₀.faithful m
    have h := fun {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h) =>
      h₀ 0 0 0 le_rfl le_rfl p rfl rfl
    exact (Comparison.assocIso_congr (eq_of_heq (h p).1) (eq_of_heq (h p').1) (eq_of_heq (h q).1)
      (eq_of_heq (h q').1) (h p).2 (h p').2 (h q).2 (h q').2).trans
      (heq_of_eq (K₀.assoc_eq p q p' q'))
  · refine BimodClass.NerveData.ext' (D := L.data.comap (Prod.sectL J 1)) (D' := D₁)
      (fun _ => rfl) (fun p => (h₁ 1 1 1 _ _ p rfl rfl).1)
      fun {_ _ _ _ _ _ _ _ _ m} p q p' q' => ?_
    have : (intoTotal (P m 1 1).2).Full := K₁.full m
    have : (intoTotal (P m 1 1).2).Faithful := K₁.faithful m
    have h := fun {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h) =>
      h₁ 1 1 1 le_rfl le_rfl p rfl rfl
    exact (Comparison.assocIso_congr (eq_of_heq (h p).1) (eq_of_heq (h p').1) (eq_of_heq (h q).1)
      (eq_of_heq (h q').1) (h p).2 (h p').2 (h q).2 (h q').2).trans
      (heq_of_eq (K₁.assoc_eq p q p' q'))
  · have h : d₀ (𝟙 a) * s a = s a := by
      have h := hd (𝟙 a) (𝟙 a)
      rw [Category.id_comp] at h
      rw [left_eq_mul.1 h, one_mul]
    change (E.component (d₀ (𝟙 a) * s a)).IsEquivalent (E.component (s a))
    rw [h]
    exact ⟨𝟙 (E.component (s a)), inferInstanceAs (𝟭 (E.component (s a)).carrier).IsEquivalence⟩

/-- Maps of nerves charted by one extension for degrees that differ by the elements `s a` have
homotopic realisations, by a homotopy that moves the point of `a` along an edge that carries the
component of degree `s a`. -/
theorem exists_homotopy_of_degrees {φ₀ φ₁ : nerve J ⟶ brauerPicardSSet C}
    (hd : ∀ {a b c : J} (f : a ⟶ b) (g : b ⟶ c), d₀ (f ≫ g) = d₀ f * d₀ g) (s : J → G)
    (hs : ∀ {a b : J} (f : a ⟶ b), d₀ f * s b = s a * d₁ f)
    (K₀ : E.Chart d₀ (NerveData.ofMap φ₀)) (K₁ : E.Chart d₁ (NerveData.ofMap φ₁)) (a : J) :
    ∃ (e : (brauerPicardSSet C) _⦋1⦌)
      (H : (SSet.toTop.map φ₀).hom.Homotopy (SSet.toTop.map φ₁).hom),
      ((show (brauerPicardClass k C).Simplex (Fin 2) from e).edge 0 1
        (Fin.zero_le 1)).1.IsEquivalent (E.component (s a)) ∧
      ∀ t, H (t, realizationPoint (ComposableArrows.mk₀ a)) =
        simplexMap e (stdSimplexHomeomorphUnitInterval.symm t) := by
  obtain ⟨D, h₀, h₁, hD⟩ := exists_cylinder_of_degrees hd s hs K₀ K₁
  let K : nerve J ⊗ Δ[1] ⟶ brauerPicardSSet C := nerve.ofCylinder J ≫ D.toMap
  have e₀ : ι₀ ≫ K = φ₀ := by
    rw [← NerveData.toMap_ofMap φ₀, ← h₀]
    rfl
  have e₁ : ι₁ ≫ K = φ₁ := by
    rw [← NerveData.toMap_ofMap φ₁, ← h₁]
    rfl
  obtain ⟨H, hH⟩ := exists_homotopy_toTop e₀ e₁ (ComposableArrows.mk₀ a)
  exact ⟨_, H, hD a, hH⟩

end FurtherNotions.GradedExtension

end
