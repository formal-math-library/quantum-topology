import Canon.Lemmas.FurtherProofs.BundleProducts.Pairs
import Canon.Lemmas.FurtherProofs.BundleProducts.Points

/-!
# The seesaw theorem for products of stacks

A line bundle on a product of two stacks that are covered by affine spaces through a point is
trivial if it is trivial over the two points: over a product of affine spaces it has one generator
with a given value at the pair of the points, and these generators agree at all points.

## Main results

* `AlgebraicGeometry.IsProductStack.nonempty_iso_const`
-/

universe u v w

open CategoryTheory Limits StatementNotions
open AlgebraicGeometry.Scheme.Modules hiding pullback

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {Y Y₁ Y₂ : Type w} [Category.{v} Y] [Category.{v} Y₁]
  [Category.{v} Y₂] {p : Y ⥤ Over (Spec (CommRingCat.of k))}
  {p₁ : Y₁ ⥤ Over (Spec (CommRingCat.of k))} {p₂ : Y₂ ⥤ Over (Spec (CommRingCat.of k))}
  {F₁ : Y ⥤ Y₁} {F₂ : Y ⥤ Y₂} {h₁ : F₁ ⋙ p₁ = p} {h₂ : F₂ ⋙ p₂ = p} {M : StackModule p}

/-- A pair with a point lies over the base of the other object. -/
theorem IsPair.nonempty_iso {a₁ : Y₁} {a₂ : Y₂} {x : Y} {q₁ : F₁.obj x ⟶ a₁} {q₂ : F₂.obj x ⟶ a₂}
    (h : IsPair h₁ h₂ q₁ q₂) (ha : IsIso (p₁.obj a₁).hom) : Nonempty (p.obj x ≅ p₂.obj a₂) := by
  obtain ⟨L⟩ := h.nonempty_isLimit
  have ht : IsTerminal (p₁.obj a₁) :=
    Over.mkIdTerminal.ofIso (Over.isoMk (asIso (p₁.obj a₁).hom).symm (by simp))
  have : IsIso (baseAlong h₂ q₂) := (BinaryFan.isLimit_iff_isIso_snd ht _).1 ⟨L⟩
  exact ⟨asIso (baseAlong h₂ q₂)⟩

/-- A pair of points is a point. -/
theorem IsPair.isIso_hom {a₁ : Y₁} {a₂ : Y₂} {x : Y} {q₁ : F₁.obj x ⟶ a₁} {q₂ : F₂.obj x ⟶ a₂}
    (h : IsPair h₁ h₂ q₁ q₂) (ha₁ : IsIso (p₁.obj a₁).hom) (ha₂ : IsIso (p₂.obj a₂).hom) :
    IsIso (p.obj x).hom := by
  obtain ⟨i⟩ := h.nonempty_iso ha₁
  rw [← Over.w i.hom]
  have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
  infer_instance

variable {o₁ : Y₁} {e : ∀ y, (F₁.obj y ⟶ o₁) → Γ(M.obj y, ⊤)}

/-- A section over a pair of affine spaces that agrees at one point with generators over `o₁` agrees
with them over `o₁`. -/
theorem IsProductStack.restrictSection_eq_of_point (h : IsProductStack h₁ h₂) (hM : M.IsLineBundle)
    (ho₁ : IsIso (p₁.obj o₁).hom) (he : ∀ y f, IsGenerator (M.obj y) (e y f))
    (he' : ∀ {y' y : Y} (m : y' ⟶ y) (f : F₁.obj y ⟶ o₁),
      restrictSection M m (e y f) = e y' (F₁.map m ≫ f))
    {o : Y} (ho : IsIso (p.obj o).hom) {q : F₁.obj o ⟶ o₁} {z₁ : Y₁} {a : o₁ ⟶ z₁} {z₂ : Y₂} {n : ℕ}
    (hz₂ : Nonempty (p₂.obj z₂ ≅ (Spec (.of (MvPolynomial (Fin n) k))).asOver (Spec (.of k))))
    {w : Y} {r₁ : F₁.obj w ⟶ z₁} {r₂ : F₂.obj w ⟶ z₂} (hw : IsPair h₁ h₂ r₁ r₂)
    {s : Γ(M.obj w, ⊤)} (hs : IsGenerator (M.obj w) s) {g : o ⟶ w} (hg : F₁.map g ≫ r₁ = q ≫ a)
    (hgs : restrictSection M g s = e o q) {y : Y} {f : F₁.obj y ⟶ o₁} {m : y ⟶ w}
    (hm : F₁.map m ≫ r₁ = f ≫ a) : restrictSection M m s = e y f := by
  obtain ⟨V, t₁, t₂, hV⟩ := h o₁ z₂
  obtain ⟨i⟩ := hV.nonempty_iso ho₁
  obtain ⟨j⟩ := hz₂
  obtain ⟨c, ⟨hc₁, hc₂⟩, -⟩ := hw.existsUnique_hom (t₁ ≫ a) t₂
  obtain ⟨g', ⟨hg₁, hg₂⟩, -⟩ := hV.existsUnique_hom q (F₂.map g ≫ r₂)
  obtain ⟨m', ⟨hm₁, hm₂⟩, -⟩ := hV.existsUnique_hom f (F₂.map m ≫ r₂)
  have hgc : g' ≫ c = g := hw.hom_ext
    (by rw [F₁.map_comp, Category.assoc, hc₁, ← Category.assoc, hg₁, hg])
    (by rw [F₂.map_comp, Category.assoc, hc₂, hg₂])
  have hmc : m' ≫ c = m := hw.hom_ext
    (by rw [F₁.map_comp, Category.assoc, hc₁, ← Category.assoc, hm₁, hm])
    (by rw [F₂.map_comp, Category.assoc, hc₂, hm₂])
  have hV : restrictSection M c s = e V t₁ :=
    (StackModule.existsUnique_isGenerator hM g' ho ⟨i ≪≫ j⟩ (he o q)).unique
      ⟨isGenerator_restrictSection hM c hs, by rw [← restrictSection_comp g' hM, hgc, hgs]⟩
      ⟨he V t₁, by rw [he', hg₁]⟩
  rw [← hmc, restrictSection_comp m' hM, hV, he', hm₁]

/-- Sections over pairs with the same first object over affine space that agree over one of its
points agree at all points. -/
theorem IsProductStack.restrictSection_eq (h : IsProductStack h₁ h₂) (hM : M.IsLineBundle)
    (ho₁ : IsIso (p₁.obj o₁).hom) {z₁ : Y₁} {a : o₁ ⟶ z₁} {n : ℕ}
    (hz₁ : Nonempty (p₁.obj z₁ ≅ (Spec (.of (MvPolynomial (Fin n) k))).asOver (Spec (.of k))))
    {z₂ z₂' : Y₂} {w w' : Y} {r₁ : F₁.obj w ⟶ z₁} {r₂ : F₂.obj w ⟶ z₂} (hw : IsPair h₁ h₂ r₁ r₂)
    {r₁' : F₁.obj w' ⟶ z₁} {r₂' : F₂.obj w' ⟶ z₂'} (hw' : IsPair h₁ h₂ r₁' r₂')
    {s : Γ(M.obj w, ⊤)} (hs : IsGenerator (M.obj w) s) {s' : Γ(M.obj w', ⊤)}
    (hs' : IsGenerator (M.obj w') s')
    (he : ∀ {y : Y} {f : F₁.obj y ⟶ o₁} {m : y ⟶ w}, F₁.map m ≫ r₁ = f ≫ a →
      restrictSection M m s = e y f)
    (he' : ∀ {y : Y} {f : F₁.obj y ⟶ o₁} {m : y ⟶ w'}, F₁.map m ≫ r₁' = f ≫ a →
      restrictSection M m s' = e y f)
    {y : Y} (hy : IsIso (p.obj y).hom) {m : y ⟶ w} {m' : y ⟶ w'}
    (hm : F₁.map m ≫ r₁ = F₁.map m' ≫ r₁') : restrictSection M m s = restrictSection M m' s' := by
  have hy₂ : IsIso (p₂.obj (F₂.obj y)).hom := by
    subst h₂
    exact hy
  obtain ⟨Z, t₁, t₂, hZ⟩ := h z₁ (F₂.obj y)
  obtain ⟨Z', u₁, u₂, hZ'⟩ := h o₁ (F₂.obj y)
  obtain ⟨i⟩ := hZ.symm.nonempty_iso hy₂
  obtain ⟨j⟩ := hz₁
  obtain ⟨b, ⟨hb₁, hb₂⟩, -⟩ := hw.existsUnique_hom t₁ (t₂ ≫ F₂.map m ≫ r₂)
  obtain ⟨b', ⟨hb₁', hb₂'⟩, -⟩ := hw'.existsUnique_hom t₁ (t₂ ≫ F₂.map m' ≫ r₂')
  obtain ⟨c, ⟨hc₁, hc₂⟩, -⟩ := hZ.existsUnique_hom (u₁ ≫ a) u₂
  obtain ⟨d, ⟨hd₁, hd₂⟩, -⟩ := hZ.existsUnique_hom (F₁.map m ≫ r₁) (𝟙 _)
  have hdb : d ≫ b = m := hw.hom_ext
    (by rw [F₁.map_comp, Category.assoc, hb₁, hd₁])
    (by rw [F₂.map_comp, Category.assoc, hb₂, ← Category.assoc, hd₂, Category.id_comp])
  have hdb' : d ≫ b' = m' := hw'.hom_ext
    (by rw [F₁.map_comp, Category.assoc, hb₁', hd₁, hm])
    (by rw [F₂.map_comp, Category.assoc, hb₂', ← Category.assoc, hd₂, Category.id_comp])
  have hZ : restrictSection M b s = restrictSection M b' s' := by
    have hc : restrictSection M c (restrictSection M b s) = e Z' u₁ := by
      rw [← restrictSection_comp c hM]
      exact he (by rw [F₁.map_comp, Category.assoc, hb₁, hc₁])
    refine (StackModule.existsUnique_isGenerator hM c (hZ'.isIso_hom ho₁ hy₂) ⟨i ≪≫ j⟩
      (isGenerator_restrictSection hM c (isGenerator_restrictSection hM b hs))).unique
      ⟨isGenerator_restrictSection hM b hs, rfl⟩ ⟨isGenerator_restrictSection hM b' hs', ?_⟩
    rw [hc, ← restrictSection_comp c hM]
    exact he' (by rw [F₁.map_comp, Category.assoc, hb₁', hc₁])
  rw [← hdb, ← hdb', restrictSection_comp d hM, restrictSection_comp d hM, hZ]

omit e in
/-- Compatible generators over a point can be given at one object. -/
theorem StackModule.IsTrivialOver.exists_eq (h : M.IsTrivialOver F₁ o₁)
    {o : Y} (ho : IsIso (p.obj o).hom) (q : F₁.obj o ⟶ o₁) {ε : Γ(M.obj o, ⊤)}
    (hε : IsGenerator (M.obj o) ε) :
    ∃ e : ∀ y, (F₁.obj y ⟶ o₁) → Γ(M.obj y, ⊤), (∀ y f, IsGenerator (M.obj y) (e y f)) ∧
      (∀ {y' y : Y} (m : y' ⟶ y) (f : F₁.obj y ⟶ o₁),
        restrictSection M m (e y f) = e y' (F₁.map m ≫ f)) ∧ e o q = ε := by
  obtain ⟨e, he, he'⟩ := h
  obtain ⟨a, ha, has⟩ := (he o q).exists_isUnit_smul hε
  obtain ⟨c, hc, rfl⟩ := exists_isUnit_appTop_eq ho ha
  refine ⟨fun y f ↦ (p.obj y).hom.appTop c • e y f,
    fun y f ↦ (he y f).smul (hc.map (p.obj y).hom.appTop.hom), fun {y' y} m f ↦ ?_, has⟩
  rw [restrictSection_smul, he', appTop_hom_apply]

section Points

variable {k : Type u} [Field k] {Y Y₁ Y₂ : Type w} [Category.{u} Y] [Category.{u} Y₁]
  [Category.{u} Y₂] {p : Y ⥤ Over (Spec (CommRingCat.of k))}
  {p₁ : Y₁ ⥤ Over (Spec (CommRingCat.of k))} {p₂ : Y₂ ⥤ Over (Spec (CommRingCat.of k))}
  {F₁ : Y ⥤ Y₁} {F₂ : Y ⥤ Y₂} {h₁ : F₁ ⋙ p₁ = p} {h₂ : F₂ ⋙ p₂ = p}

/-- **The seesaw theorem**: a line bundle on a product of stacks covered by affine spaces is trivial
if it is trivial over a point of each factor. -/
theorem IsProductStack.nonempty_iso_const [IsAlgClosed k] (h : IsProductStack h₁ h₂)
    [p.IsStackInGroupoids (Scheme.etaleTopology.over _)] [p₁.IsFiberedInGroupoids]
    [p₂.IsFiberedInGroupoids] {o₁ : Y₁} {o₂ : Y₂} (ho₁ : IsCoveredByAffineSpaces p₁ o₁)
    (ho₂ : IsCoveredByAffineSpaces p₂ o₂) {M : StackModule p} (hM : M.IsLineBundle)
    (hM₁ : M.IsTrivialOver F₁ o₁) (hM₂ : M.IsTrivialOver F₂ o₂) :
    Nonempty (M ≅ StackModule.const p (structureModule (Spec (CommRingCat.of k)))) := by
  obtain ⟨hp₁, I₁, x₁, hx₁, h₁'⟩ := ho₁
  obtain ⟨hp₂, I₂, x₂, hx₂, h₂'⟩ := ho₂
  choose n₁ z₁ i₁ c₁ a₁ using h₁'
  choose n₂ z₂ i₂ c₂ a₂ using h₂'
  -- the point over both points, and generators over them that agree there
  obtain ⟨o, q₁, q₂, ho⟩ := h o₁ o₂
  have hpo := ho.isIso_hom hp₁ hp₂
  obtain ⟨e₁, he₁, he₁'⟩ := hM₁
  obtain ⟨e₂, he₂, he₂', he⟩ := hM₂.exists_eq hpo q₂ (he₁ o q₁)
  -- the pairs of the objects over affine spaces
  choose w r₁ r₂ hw using fun i j ↦ h (z₁ i) (z₂ j)
  choose g hg hu using fun i j ↦ (hw i j).existsUnique_hom (q₁ ≫ (a₁ i).some) (q₂ ≫ (a₂ j).some)
  have hwa (i j) : Nonempty (p.obj (w i j) ≅
      (Spec (.of (MvPolynomial (Fin (n₁ i + n₂ j)) k))).asOver (Spec (.of k))) :=
    nonempty_iso_affineSpace_of_isLimit (hw i j).nonempty_isLimit.some (i₁ i) (i₂ j)
  choose s hs hsu using fun i j ↦
    StackModule.existsUnique_isGenerator hM (g i j) hpo (hwa i j) (he₁ o q₁)
  -- the pairs of charts
  choose x t₁ t₂ hx using fun i : I₁ × I₂ ↦ h (x₁ i.1) (x₂ i.2)
  choose c hc _ using fun i : I₁ × I₂ ↦
    (hw i.1 i.2).existsUnique_hom (t₁ i ≫ c₁ i.1) (t₂ i ≫ c₂ i.2)
  refine StackModule.nonempty_iso_const_of_points (hx₁.pair hx₂ hx) hM
    (fun i ↦ restrictSection M (c i) (s i.1 i.2))
    (fun i ↦ isGenerator_restrictSection hM _ (hs i.1 i.2).1) fun z hz i j f f' ↦ ?_
  rw [← restrictSection_comp f hM, ← restrictSection_comp f' hM]
  obtain ⟨m, ⟨hm₁, hm₂⟩, -⟩ := (hw i.1 j.2).existsUnique_hom
    (F₁.map (f ≫ c i) ≫ r₁ i.1 i.2) (F₂.map (f' ≫ c j) ≫ r₂ j.1 j.2)
  have E₁ (i j) {y : Y} {f : F₁.obj y ⟶ o₁} {m : y ⟶ w i j} (hm : F₁.map m ≫ r₁ i j = f ≫ _) :
      restrictSection M m (s i j) = e₁ y f :=
    h.restrictSection_eq_of_point hM hp₁ he₁ he₁' hpo ⟨i₂ j⟩ (hw i j) (hs i j).1 (hg i j).1
      (hs i j).2 hm
  have E₂ (i j) {y : Y} {f : F₂.obj y ⟶ o₂} {m : y ⟶ w i j} (hm : F₂.map m ≫ r₂ i j = f ≫ _) :
      restrictSection M m (s i j) = e₂ y f :=
    h.symm.restrictSection_eq_of_point hM hp₂ he₂ he₂' hpo ⟨i₁ i⟩ (hw i j).symm (hs i j).1
      (hg i j).2 ((hs i j).2.trans he.symm) hm
  exact (h.restrictSection_eq hM hp₁ ⟨i₁ i.1⟩ (hw _ _) (hw _ _) (hs _ _).1 (hs _ _).1 (E₁ _ _)
    (E₁ _ _) hz hm₁.symm).trans (h.symm.restrictSection_eq hM hp₂ ⟨i₂ j.2⟩ (hw _ _).symm
      (hw _ _).symm (hs _ _).1 (hs _ _).1 (E₂ _ _) (E₂ _ _) hz hm₂)

end Points

end AlgebraicGeometry
