import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Coverings
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Local

/-!
# Direct sums of coherent sections

Coherent sections of a diagram have direct sums if their values do, also over the sheets of a finite
covering of the index category.

## Main definitions

* `TwoDiagram.ofFamily`: a family of coherent sections as one on a trivial covering;
* `TwoDiagram.Section.appFunctor`: the functor to the values at an object.
-/

universe w u

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D : TwoDiagram.{w, u} k P}

namespace TwoDiagram

section

variable {I : Type u} (X : I → D.Section)

/-- The comparisons of a family of coherent sections, as those of one on a trivial covering. -/
def familyMap {p q : P} (u : p ⟶ q) {i j : I} (h : i = j) :
    D.onObj u ((X i).obj p) ⟶ (X j).obj q := by
  subst h; exact (X i).map u

/-- A family of coherent sections, as one on a trivial covering. -/
def ofFamily : (D.restrict (CategoryOfElements.π ((Functor.const P).obj I))).Section where
  obj e := (X e.2).obj e.1
  map w := familyMap X w.1 w.2
  isEquivalence {e e'} w := by
    obtain ⟨p, i⟩ := e
    obtain ⟨q, j⟩ := e'
    obtain ⟨u, h⟩ := w
    change i = j at h
    subst h
    exact (X i).isEquivalence u
  comp {e e' e''} w w' := by
    obtain ⟨p, i⟩ := e
    obtain ⟨q, j⟩ := e'
    obtain ⟨r, l⟩ := e''
    obtain ⟨u, h⟩ := w
    obtain ⟨v, h'⟩ := w'
    change i = j at h
    change j = l at h'
    subst h h'
    exact (X i).comp u v
  assoc {e₀ e₁ e₂ e₃} w₁ w₂ w₃ := by
    obtain ⟨p, i⟩ := e₀
    obtain ⟨q, j⟩ := e₁
    obtain ⟨r, l⟩ := e₂
    obtain ⟨s, m⟩ := e₃
    obtain ⟨u, h⟩ := w₁
    obtain ⟨v, h'⟩ := w₂
    obtain ⟨w, h''⟩ := w₃
    change i = j at h
    change j = l at h'
    change l = m at h''
    subst h h' h''
    exact (X i).assoc u v w

end

/-- The functor to the values at an object. -/
def Section.appFunctor (x y : D.Section) (p : P) : (x ⟶ y) ⥤ (x.obj p ⟶ y.obj p) where
  obj f := f.app p
  map η := η.app p

/-- Projections of coherent sections are those of their values. -/
theorem Section.areProjections {I : Type*} {y : D.Section} {z : I → D.Section} {π : ∀ i, y ⟶ z i}
    (hπ : ∀ p, AreProjections fun i => (π i).app p) : AreProjections π where
  ext h := hom₂_ext fun p => (hπ p).ext fun i => congrArg (fun η => Hom₂.app η p) (h i)
  exists_iso {x f g} γ := by
    choose e he using fun p => (hπ p).exists_iso fun i => (appFunctor x (z i) p).mapIso (γ i)
    obtain ⟨η, hη⟩ := Section.exists_hom₂ π (fun p => (hπ p).ext) (fun p => (e p).hom)
      (fun i => (γ i).hom) fun i p => (he p i).symm
    exact ⟨isoOfCells e fun u => by rw [← hη, ← hη, η.cell_naturality],
      fun i => hom₂_ext fun p => he p i⟩
  exists_lift {x} g := by
    choose h j using fun p => (hπ p).exists_lift fun i => (g i).app p
    choose κ hκ using fun {p q : P} (u : p ⟶ q) => (hπ q).exists_iso fun i =>
      (exists_square D ((π i).naturality u) ((g i).naturality u) (j p i).some (j q i).some).choose
    obtain ⟨f, -, hf⟩ := Section.exists_hom π (fun p => (hπ p).ext) (fun i p => (j p i).some)
      (fun {p q} u => κ u) fun i {p q} u => by
        rw [right_cell ((π i).app q), hκ]
        exact (exists_square D ((π i).naturality u) ((g i).naturality u) (j p i).some
          (j q i).some).choose_spec
    exact ⟨f, hf⟩

/-- A family of coherent sections has a product if the families of values have direct sums. -/
theorem Section.exists_areProjections (h : ∀ p, HasFiniteDirectSums (D.cat p)) {I : Type u}
    [Finite I] (X : I → D.Section) :
    ∃ (x : D.Section) (π : ∀ i, x ⟶ X i), AreProjections π := by
  have (p : P) : Finite (((Functor.const P).obj I).obj p) := inferInstanceAs (Finite I)
  have {p q : P} (u : p ⟶ q) : IsIso (((Functor.const P).obj I).map u) :=
    inferInstanceAs (IsIso (𝟙 I))
  obtain ⟨x, f, hf⟩ := exists_projections h (ofFamily X)
  let π (i : I) : x ⟶ X i :=
    { app := fun p => f.app (Functor.elementsMk _ p i)
      naturality := fun {p q} u => f.naturality (CategoryOfElements.homMk
        (Functor.elementsMk ((Functor.const P).obj I) p i) (Functor.elementsMk _ q i) u rfl)
      comp := fun {p q r} u v => f.comp (CategoryOfElements.homMk
        (Functor.elementsMk ((Functor.const P).obj I) p i) (Functor.elementsMk _ q i) u rfl)
          (CategoryOfElements.homMk (Functor.elementsMk ((Functor.const P).obj I) q i)
            (Functor.elementsMk _ r i) v rfl) }
  exact ⟨x, π, areProjections hf⟩

variable (D)

/-- Coherent sections have direct sums if their values do. -/
theorem hasFiniteDirectSums (h : ∀ p, HasFiniteDirectSums (D.cat p)) :
    HasFiniteDirectSums D.Section :=
  have : IsLocallyAdditive D.Section :=
    { homBiproducts := fun x y => Section.hasFiniteBiproducts D x y fun p =>
        (h p).homBiproducts _ _
      whiskerLeft_add := fun _ _ _ _ _ => Section.hom₂_ext fun _ =>
        LocallyLinear.whiskerLeft_add (k := k) _ _ _
      add_whiskerRight := fun _ _ _ => Section.hom₂_ext fun _ =>
        LocallyLinear.add_whiskerRight (k := k) _ _ _ }
  hasFiniteDirectSums_of_projections fun _ _ X => Section.exists_areProjections h X

variable (Φ : P ⥤ Type u) [∀ p, Finite (Φ.obj p)] [∀ {p q : P} (u : p ⟶ q), IsIso (Φ.map u)]

/-- The sum over the sheets of a coherent section on a finite covering. -/
theorem exists_section_of_covering (h : ∀ p, HasFiniteDirectSums (D.cat p))
    (L : (D.restrict (CategoryOfElements.π Φ)).Section) :
    ∃ x : D.Section, ∀ e : Φ.Elements, ∃ (i : L.obj e ⟶ x.obj e.1) (r : x.obj e.1 ⟶ L.obj e),
      Nonempty (i ≫ r ≅ 𝟙 (L.obj e)) := by
  classical
  obtain ⟨x, f, hf⟩ := exists_projections h L
  refine ⟨x, fun ⟨p, s⟩ => ?_⟩
  have (t : Φ.obj p) : Nonempty (sheetObj L s ⟶ sheetObj L t) :=
    have := (h p).homBiproducts (sheetObj L s) (sheetObj L t)
    ⟨(HasZeroObject.zero (C := sheetObj L s ⟶ sheetObj L t)).choose⟩
  let ρ (t : Φ.obj p) : sheetObj L s ⟶ sheetObj L t :=
    if h : s = t then eqToHom (congrArg (sheetObj L) h) else (this t).some
  have hρ : ρ s = 𝟙 (sheetObj L s) := dif_pos rfl
  obtain ⟨i, hi⟩ := (hf p).exists_lift ρ
  exact ⟨i, f.app (Φ.elementsMk p s), ⟨(hi s).some ≪≫ eqToIso hρ⟩⟩

end TwoDiagram

end FurtherProofs.CoherentSections
