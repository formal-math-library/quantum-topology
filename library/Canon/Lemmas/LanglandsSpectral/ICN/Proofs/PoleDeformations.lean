import Canon.Lemmas.LanglandsSpectral.ICN.PoleDiagram
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.CoveredDiagramDeformations
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.Presentation
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.VertexDeformations

/-!
# Connected deformations of bundles and connections with poles on two charts

Maps out of a diagram whose vertices all come from two of them, with one least common vertex, have
connected deformations over `T ⊕ N[n]`, `n ≥ 1`, when the target has them for all `n ≥ 0`.  So do
bundles on two charts and bundles with a polar part; connections with poles have them for `n ≥ 2`.

## Main results

* `LanglandsSpectral.injectiveOnShift_diagramStack_of_two`
* `LanglandsSpectral.PoleChart.injectiveOnShift_bundleStack`
* `LanglandsSpectral.PoleChart.injectiveOnShift_polarStack`
* `LanglandsSpectral.PoleChart.injectiveOnShift_poleStack_of_two_le`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k}

section

variable {J : Type (u + 1)} [Category.{u} J] [Quiver.IsThin J] (F : J ⥤ ReductionPoint X)

/-- A full part with a least vertex has the deformations of the target. -/
theorem injectiveOnShift_diagramStack_of_least (P : ObjectProperty J) {v : J} (hv : P v)
    (h : ∀ w, P w → Nonempty (v ⟶ w)) {n : ℕ} (hZ : InjectiveOnShift Z.obj n) :
    InjectiveOnShift (diagramStack (P.ι ⋙ F) Z).obj n :=
  injectiveOnShift_diagramStack (P.ι ⋙ F) Z
    (j₀ := (⟨v, hv⟩ : P.FullSubcategory))
    (IsInitial.ofUniqueHom (fun w => ObjectProperty.homMk (h w.obj w.property).some)
      fun _ _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
    hZ

/-- **Two starting vertices with one least common vertex**: connected deformations in positive
degrees. -/
theorem injectiveOnShift_diagramStack_of_two {a b m : J} (ha : Nonempty (a ⟶ m))
    (hb : Nonempty (b ⟶ m)) (hcov : ∀ w, Nonempty (a ⟶ w) ∨ Nonempty (b ⟶ w))
    (hm : ∀ w, Nonempty (a ⟶ w) → Nonempty (b ⟶ w) → Nonempty (m ⟶ w))
    (hZ : IsPostnikovLocal Z.obj) (hi : ∀ n : ℕ, InjectiveOnShift Z.obj n) (n : ℕ) :
    InjectiveOnShift (diagramStack F Z).obj ((n : ℤ) + 1) :=
  injectiveOnShift_diagramStack_of_cover (P := fun w => Nonempty (a ⟶ w))
    (Q := fun w => Nonempty (b ⟶ w))
    (fun x _ f hx => ((hcov x).resolve_left hx).map (· ≫ f))
    (fun x _ f hx => ((hcov x).resolve_right hx).map (· ≫ f)) hZ
    (injectiveOnShift_diagramStack_of_least F _ (v := a) ⟨𝟙 a⟩ (fun _ h => h) (hi (n + 1)))
    (injectiveOnShift_diagramStack_of_least F _ (v := b) ⟨𝟙 b⟩ (fun _ h => h) (hi (n + 1)))
    (injectiveOnShift_diagramStack_of_least F _ (v := m) ⟨ha, hb⟩
      (fun w h => hm w h.1 h.2) (hi (n + 1)))
    (injectiveOnShift_diagramStack_of_least F _ (v := m) ⟨ha, hb⟩
      (fun w h => hm w h.1 h.2) (hi n))

end

/-- An arrow of the ambient category is one of a full part. -/
theorem nonempty_hom_fullSubcategory {J : Type (u + 1)} [Category.{u} J] {P : ObjectProperty J}
    {v w : P.FullSubcategory} (h : Nonempty (v.obj ⟶ w.obj)) : Nonempty (v ⟶ w) :=
  h.map ObjectProperty.homMk

namespace PoleChart

/-- The common vertices of the first chart and the second are those under the overlap. -/
theorem nonempty_overlap_hom {w : PoleVertex.{u}} (hw : IsPolarVertex w) (f : .chart₀ ⟶ w)
    (g : .chart₁ ⟶ w) : Nonempty (PoleVertex.overlap ⟶ w) := by
  change PoleArrow _ w at f g
  cases f <;> cases g <;> first
    | exact ⟨PoleArrow.id_overlap⟩
    | (simp [IsPolarVertex] at hw)

/-- The common vertices of the two copies of the first chart are those under its dual numbers. -/
theorem nonempty_dual₀_hom {w : PoleVertex.{u}} (f : .chart₀ ⟶ w) (g : .chart₀' ⟶ w) :
    Nonempty (PoleVertex.dual₀ ⟶ w) := by
  change PoleArrow _ w at f g
  cases f <;> cases g <;> first
    | exact ⟨PoleArrow.id_dual₀⟩
    | exact ⟨PoleArrow.dual₀_dual⟩
    | exact ⟨PoleArrow.dual₀_polar⟩

/-- The common vertices of the two copies of the second chart are those under its dual numbers. -/
theorem nonempty_dual₁_hom {w : PoleVertex.{u}} (f : .chart₁ ⟶ w) (g : .chart₁' ⟶ w) :
    Nonempty (PoleVertex.dual₁ ⟶ w) := by
  change PoleArrow _ w at f g
  cases f <;> cases g <;> first
    | exact ⟨PoleArrow.id_dual₁⟩
    | exact ⟨PoleArrow.dual₁_dual⟩

variable (P : PoleChart X) (hZ : IsPostnikovLocal Z.obj)
  (hi : ∀ n : ℕ, InjectiveOnShift Z.obj n)

include hZ hi

/-- **Deformations of bundles on two charts are connected in positive degrees**: no second
cohomology. -/
theorem injectiveOnShift_bundleStack (n : ℕ) :
    InjectiveOnShift (P.bundleStack Z).obj ((n : ℤ) + 1) := by
  refine injectiveOnShift_diagramStack_of_two P.bundleDiagram
    (a := ⟨.chart₀, Or.inl rfl⟩) (b := ⟨.chart₁, Or.inr (Or.inl rfl)⟩)
    (m := ⟨.overlap, Or.inr (Or.inr (Or.inl rfl))⟩)
    (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀_overlap⟩)
    (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₁_overlap⟩)
    ?_ ?_ hZ hi n
  · rintro ⟨w, rfl | rfl | rfl | rfl⟩
    exacts [Or.inl ⟨𝟙 _⟩, Or.inr ⟨𝟙 _⟩,
      Or.inl (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀_overlap⟩),
      Or.inl (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀_polar⟩)]
  · exact fun w f g => nonempty_hom_fullSubcategory
      (nonempty_overlap_hom (isBundleVertex_le _ w.property) f.some.hom g.some.hom)

/-- **Deformations of bundles with a polar part are connected in positive degrees.** -/
theorem injectiveOnShift_polarStack (n : ℕ) :
    InjectiveOnShift (P.polarStack Z).obj ((n : ℤ) + 1) := by
  let Q : ObjectProperty IsPolarVertex.{u}.FullSubcategory :=
    fun w => w.obj = .chart₀' ∨ w.obj = .polar
  let R : ObjectProperty IsPolarVertex.{u}.FullSubcategory := fun w => IsBundleVertex w.obj
  let e : IsPolarVertex.{u}.FullSubcategory := ⟨.polar, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have least : ∀ w, (R ⊓ Q) w → Nonempty (e ⟶ w) := by
    rintro ⟨w, _⟩ ⟨h₁ : IsBundleVertex w, rfl | rfl⟩
    · simp [IsBundleVertex] at h₁
    · exact ⟨𝟙 _⟩
  have hR : InjectiveOnShift (diagramStack (R.ι ⋙ P.polarDiagram) Z).obj ((n : ℤ) + 1) := by
    refine injectiveOnShift_diagramStack_of_two _
      (a := ⟨⟨.chart₀, Or.inl rfl⟩, Or.inl rfl⟩)
      (b := ⟨⟨.chart₁, Or.inr (Or.inr (Or.inl rfl))⟩, Or.inr (Or.inl rfl)⟩)
      (m := ⟨⟨.overlap, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, Or.inr (Or.inr (Or.inl rfl))⟩)
      (nonempty_hom_fullSubcategory (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀_overlap⟩))
      (nonempty_hom_fullSubcategory (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₁_overlap⟩))
      ?_ ?_ hZ hi n
    · rintro ⟨⟨w, hw'⟩, hw : IsBundleVertex w⟩
      rcases hw with rfl | rfl | rfl | rfl
      exacts [Or.inl ⟨𝟙 _⟩, Or.inr ⟨𝟙 _⟩,
        Or.inl (nonempty_hom_fullSubcategory
          (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀_overlap⟩)),
        Or.inl (nonempty_hom_fullSubcategory
          (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀_polar⟩))]
    · exact fun w f g => nonempty_hom_fullSubcategory (nonempty_hom_fullSubcategory
        (nonempty_overlap_hom w.obj.property f.some.hom.hom g.some.hom.hom))
  refine injectiveOnShift_diagramStack_of_cover (P := R) (Q := Q) ?_ ?_ hZ hR
    (injectiveOnShift_diagramStack_of_least _ Q (v := ⟨.chart₀', Or.inr (Or.inl rfl)⟩)
      (Or.inl rfl) ?_ (hi (n + 1)))
    (injectiveOnShift_diagramStack_of_least _ (R ⊓ Q) (v := e)
      ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr rfl⟩ least (hi (n + 1)))
    (injectiveOnShift_diagramStack_of_least _ (R ⊓ Q) (v := e)
      ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr rfl⟩ least (hi n))
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ f h
    have f' : PoleArrow x y := f.hom
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      cases f' <;> simp_all [R, Q, IsBundleVertex]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ f h
    have f' : PoleArrow x y := f.hom
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      cases f' <;> simp_all [R, Q, IsBundleVertex]
  · rintro ⟨w, hw⟩ (rfl | rfl)
    exacts [⟨𝟙 _⟩, nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀'_polar⟩]

/-- **Deformations of connections with poles are connected from degree two on.** -/
theorem injectiveOnShift_poleStack_of_two_le (n : ℕ) :
    InjectiveOnShift (P.poleStack Z).obj ((n : ℤ) + 2) := by
  let A : ObjectProperty PoleVertex.{u} := fun w =>
    Nonempty (PoleVertex.chart₀ ⟶ w) ∨ Nonempty (PoleVertex.chart₀' ⟶ w)
  let B : ObjectProperty PoleVertex.{u} := fun w =>
    Nonempty (PoleVertex.chart₁ ⟶ w) ∨ Nonempty (PoleVertex.chart₁' ⟶ w)
  have hA : InjectiveOnShift (diagramStack (A.ι ⋙ P.poleDiagram) Z).obj
      (((n + 1 : ℕ) : ℤ) + 1) :=
    injectiveOnShift_diagramStack_of_two _
      (a := ⟨.chart₀, Or.inl ⟨𝟙 _⟩⟩) (b := ⟨.chart₀', Or.inr ⟨𝟙 _⟩⟩)
      (m := ⟨.dual₀, Or.inl ⟨PoleArrow.chart₀_dual₀⟩⟩)
      (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀_dual₀⟩)
      (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀'_dual₀⟩)
      (fun w => w.property.imp nonempty_hom_fullSubcategory nonempty_hom_fullSubcategory)
      (fun w f g => nonempty_hom_fullSubcategory (nonempty_dual₀_hom f.some.hom g.some.hom))
      hZ hi _
  have hB : InjectiveOnShift (diagramStack (B.ι ⋙ P.poleDiagram) Z).obj
      (((n + 1 : ℕ) : ℤ) + 1) :=
    injectiveOnShift_diagramStack_of_two _
      (a := ⟨.chart₁, Or.inl ⟨𝟙 _⟩⟩) (b := ⟨.chart₁', Or.inr ⟨𝟙 _⟩⟩)
      (m := ⟨.dual₁, Or.inl ⟨PoleArrow.chart₁_dual₁⟩⟩)
      (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₁_dual₁⟩)
      (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₁'_dual₁⟩)
      (fun w => w.property.imp nonempty_hom_fullSubcategory nonempty_hom_fullSubcategory)
      (fun w f g => nonempty_hom_fullSubcategory (nonempty_dual₁_hom f.some.hom g.some.hom))
      hZ hi _
  have hS : ∀ m : ℕ, InjectiveOnShift (diagramStack ((A ⊓ B).ι ⋙ P.poleDiagram) Z).obj
      ((m : ℤ) + 1) := by
    refine fun m => injectiveOnShift_diagramStack_of_two _
      (a := ⟨.overlap, Or.inl ⟨PoleArrow.chart₀_overlap⟩, Or.inl ⟨PoleArrow.chart₁_overlap⟩⟩)
      (b := ⟨.overlap', Or.inr ⟨PoleArrow.chart₀'_overlap'⟩,
        Or.inr ⟨PoleArrow.chart₁'_overlap'⟩⟩)
      (m := ⟨.dual, Or.inl ⟨PoleArrow.chart₀_dual⟩, Or.inl ⟨PoleArrow.chart₁_dual⟩⟩)
      (nonempty_hom_fullSubcategory ⟨PoleArrow.overlap_dual⟩)
      (nonempty_hom_fullSubcategory ⟨PoleArrow.overlap'_dual⟩) ?_ ?_ hZ hi m
    · rintro ⟨w, h₁, h₂⟩
      have h : w = .overlap ∨ w = .overlap' ∨ w = .dual := by
        rcases h₁ with h₁ | h₁ <;> obtain ⟨f⟩ := h₁ <;> rcases h₂ with h₂ | h₂ <;>
          obtain ⟨g⟩ := h₂ <;> change PoleArrow _ w at f g <;> cases f <;> cases g <;> simp
      rcases h with rfl | rfl | rfl
      exacts [Or.inl ⟨𝟙 _⟩, Or.inr ⟨𝟙 _⟩,
        Or.inl (nonempty_hom_fullSubcategory ⟨PoleArrow.overlap_dual⟩)]
    · rintro ⟨w, _⟩ hf hg
      obtain ⟨f⟩ := hf
      obtain ⟨g⟩ := hg
      have f' : PoleArrow PoleVertex.overlap w := f.hom
      have g' : PoleArrow PoleVertex.overlap' w := g.hom
      cases f' <;> cases g'
      exact ⟨𝟙 _⟩
  have hcov : ∀ w : PoleVertex.{u}, A w ∨ B w := by
    intro w
    cases w <;>
      first
        | exact Or.inl (Or.inl ⟨by constructor⟩)
        | exact Or.inl (Or.inr ⟨by constructor⟩)
        | exact Or.inr (Or.inl ⟨by constructor⟩)
        | exact Or.inr (Or.inr ⟨by constructor⟩)
  rw [show (n : ℤ) + 2 = ((n + 1 : ℕ) : ℤ) + 1 by push_cast; ring]
  exact injectiveOnShift_diagramStack_of_cover (P := A) (Q := B)
    (fun x _ f hx => ((hcov x).resolve_left hx).imp (·.map (· ≫ f)) (·.map (· ≫ f)))
    (fun x _ f hx => ((hcov x).resolve_right hx).imp (·.map (· ≫ f)) (·.map (· ≫ f)))
    hZ hA hB (hS (n + 1)) (hS n)

end PoleChart

end LanglandsSpectral

end
