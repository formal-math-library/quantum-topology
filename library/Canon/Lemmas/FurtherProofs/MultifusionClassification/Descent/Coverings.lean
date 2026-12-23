import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Gluing

/-!
# Products over the sheets of a covering

A coherent section on a finite covering of the index category gives one on the index category: its
values are the products over the fibres (`TwoDiagram.exists_projections`).

## Main definitions

* `TwoDiagram.sheetObj`, `TwoDiagram.sheetMap`, `TwoDiagram.sheetComp`: the values and comparisons
  of a coherent section on a covering.
-/

universe w u

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D : TwoDiagram.{w, u} k P}
  {Φ : P ⥤ Type u}

namespace TwoDiagram

section

variable (L : (D.restrict (CategoryOfElements.π Φ)).Section) {p q r : P}

/-- The values of a coherent section on a covering at the points of a fibre. -/
def sheetObj (s : Φ.obj p) : D.cat p := L.obj (Φ.elementsMk p s)

/-- The comparisons of a coherent section on a covering. -/
def sheetMap (u : p ⟶ q) {s : Φ.obj p} {t : Φ.obj q} (h : Φ.map u s = t) :
    D.onObj u (sheetObj L s) ⟶ sheetObj L t :=
  L.map (CategoryOfElements.homMk (Φ.elementsMk p s) (Φ.elementsMk q t) u h)

/-- The composition of the comparisons of a coherent section on a covering. -/
def sheetComp (u : p ⟶ q) (v : q ⟶ r) {s : Φ.obj p} {t : Φ.obj q} {t' : Φ.obj r}
    (h : Φ.map u s = t) (h' : Φ.map v t = t') (h'' : Φ.map (u ≫ v) s = t') :
    D.act v (sheetMap L u h) ≫ sheetMap L v h' ≅
      eqToHom (D.onObj_comp u v (sheetObj L s)).symm ≫ sheetMap L (u ≫ v) h'' :=
  L.comp (CategoryOfElements.homMk (Φ.elementsMk p s) (Φ.elementsMk q t) u h)
    (CategoryOfElements.homMk (Φ.elementsMk q t) (Φ.elementsMk r t') v h')

theorem isEquivalence_sheetMap (u : p ⟶ q) {s : Φ.obj p} {t : Φ.obj q} (h : Φ.map u s = t) :
    Bicategory.IsEquivalence (sheetMap L u h) :=
  L.isEquivalence _

end

variable [∀ {p q : P} (u : p ⟶ q), IsIso (Φ.map u)]

/-- Comparisons of products with a coherent section on a covering. -/
theorem exists_sumMap (h : ∀ p, HasFiniteDirectSums (D.cat p))
    {L : (D.restrict (CategoryOfElements.π Φ)).Section} {x : ∀ p, D.cat p}
    {f : ∀ p (s : Φ.obj p), x p ⟶ sheetObj L s} (hf : ∀ p, AreProjections (f p))
    (hf' : ∀ p {C : LinearTwoCat.{w, u} k} {F : D.cat p → C} (G : LinearTwoFun (D.cat p) C F)
      [IsLocallyAdditive C.Obj], AreProjections fun s => (G.map _ _).obj (f p s))
    {p q : P} (u : p ⟶ q) :
    ∃ m : D.onObj u (x p) ⟶ x q, Bicategory.IsEquivalence m ∧
      ∀ {s : Φ.obj p} {t : Φ.obj q} (h : Φ.map u s = t),
        Nonempty (D.act u (f p s) ≫ sheetMap L u h ≅ m ≫ f q t) := by
  let σ := (asIso (Φ.map u)).toEquiv
  obtain ⟨m, hm⟩ := (hf q).exists_lift fun t =>
    D.act u (f p (σ.symm t)) ≫ sheetMap L u (σ.apply_symm_apply t)
  have n {s : Φ.obj p} {t : Φ.obj q} (h : Φ.map u s = t) :
      Nonempty (D.act u (f p s) ≫ sheetMap L u h ≅ m ≫ f q t) := by
    obtain rfl : σ.symm t = s := (Equiv.symm_apply_eq σ).2 h.symm
    exact ⟨(hm t).some.symm⟩
  have := h q
  exact ⟨m, (hf' p (D.fn u)).isEquivalence (hf q) σ (fun s => sheetMap L u rfl)
    (fun s => isEquivalence_sheetMap L u rfl) m fun s => n rfl, n⟩

/-- A family of products with comparisons with a coherent section on a covering has coherent
comparisons. -/
theorem exists_sumComp {L : (D.restrict (CategoryOfElements.π Φ)).Section} {x : ∀ p, D.cat p}
    {f : ∀ p (s : Φ.obj p), x p ⟶ sheetObj L s} (hf : ∀ p, AreProjections (f p))
    {m : ∀ {p q : P} (u : p ⟶ q), D.onObj u (x p) ⟶ x q}
    (n : ∀ {p q : P} (u : p ⟶ q) {s : Φ.obj p} {t : Φ.obj q} (h : Φ.map u s = t),
      D.act u (f p s) ≫ sheetMap L u h ≅ m u ≫ f q t) {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
    ∃ c : D.act v (m u) ≫ m v ≅ eqToHom (D.onObj_comp u v (x p)).symm ≫ m (u ≫ v),
      ∀ {s : Φ.obj p} {t : Φ.obj q} {t' : Φ.obj r} (h : Φ.map u s = t) (h' : Φ.map v t = t')
        (h'' : Φ.map (u ≫ v) s = t'),
        left (D.act v (D.act u (f p s))) (cell (sheetComp L u v h h' h'').hom) *
            cell (n (u ≫ v) h'').hom =
          right (sheetMap L v h') (cell (D.act₂ v (n u h).hom)) *
            left (D.act v (m u)) (cell (n v h').hom) * right (f r t') (cell c.hom) := by
  have key (t' : Φ.obj r) : ∃ d : (D.act v (m u) ≫ m v) ≫ f r t' ≅
      (eqToHom (D.onObj_comp u v (x p)).symm ≫ m (u ≫ v)) ≫ f r t',
      ∀ {s : Φ.obj p} {t : Φ.obj q} (h : Φ.map u s = t) (h' : Φ.map v t = t')
        (h'' : Φ.map (u ≫ v) s = t'),
        left (D.act v (D.act u (f p s))) (cell (sheetComp L u v h h' h'').hom) *
            cell (n (u ≫ v) h'').hom =
          right (sheetMap L v h') (cell (D.act₂ v (n u h).hom)) *
            left (D.act v (m u)) (cell (n v h').hom) * cell d.hom := by
    obtain ⟨t, ht⟩ := map_surjective v t'
    obtain ⟨s, rfl⟩ := map_surjective u t
    have h : Φ.map (u ≫ v) s = t' := (ConcreteCategory.congr_hom (Φ.map_comp u v) s).trans ht
    obtain ⟨d, hd⟩ := exists_prism D (sheetComp L u v rfl ht h) (n u rfl) (n v ht) (n (u ≫ v) h)
    refine ⟨d, fun {s' t''} h h' h'' => ?_⟩
    obtain rfl := map_injective v (h'.trans ht.symm)
    obtain rfl := map_injective u h
    exact hd
  choose d hd using key
  obtain ⟨c, hc⟩ := (hf r).exists_iso d
  exact ⟨c, fun h h' h'' => (hd _ h h' h'').trans (by rw [right_cell (f r _) c.hom, hc])⟩

/-- The products of the values of a coherent section on a finite covering form a coherent
section. -/
theorem exists_projections [∀ p, Finite (Φ.obj p)] (h : ∀ p, HasFiniteDirectSums (D.cat p))
    (L : (D.restrict (CategoryOfElements.π Φ)).Section) : ∃ (x : D.Section) (f : x.elements Φ ⟶ L),
      ∀ p, AreProjections fun s : Φ.obj p => f.app (Φ.elementsMk p s) := by
  have (p : P) := h p
  choose x f hf hf' using fun p => exists_areProjections fun s : Φ.obj p => sheetObj L s
  choose m hm n using fun {p q : P} (u : p ⟶ q) => exists_sumMap h hf hf' u
  choose c hc using fun {p q r : P} (u : p ⟶ q) (v : q ⟶ r) =>
    exists_sumComp (m := fun {p q} u => m u) hf (fun {p q} u {s t} h => (n u h).some) u v
  let X : PreSection D := { obj := x, map := fun u => m u, comp := fun u v => c u v }
  let F : PreSection.Hom (X.elements Φ) L :=
    { app := fun e => f e.1 e.2
      naturality := fun w => (n w.1 w.2).some
      comp := fun {e e' e''} w w' => hc w.1 w'.1 w.2 w'.2 (w ≫ w').2 }
  exact ⟨X.toSection (PreSection.isCoherent_of_covering F fun p => (hf p).ext) hm,
    ⟨F.app, F.naturality, F.comp⟩, hf⟩

end TwoDiagram

end FurtherProofs.CoherentSections
