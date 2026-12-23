/-
The complex of a diagram changed in consecutive layers.
-/
import Canon.FoamCategories.LadderComplex
import Canon.Lemmas.FoamCategories.Complexes.HorizontalLaws

/-!
# The complex of a diagram changed in consecutive layers

The complex of a sequence of layers is the composite of the complexes of its parts, so a change
of consecutive layers that keeps their complex up to homotopy keeps the complex of the whole.

* `FoamCat.IsTanglePath.exists_of_append`, `FoamCat.IsTanglePath.target_unique`,
  `FoamCat.IsTanglePath.source_unique`: sequences of layers and their words.
* `FoamCat.nonempty_pathComplex_append`: the complex of a concatenation.
* `FoamCat.nonempty_pathComplex_congr`: a change of consecutive layers.
-/

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Limits

namespace FoamCat

variable {n : ℕ}

namespace IsTanglePath

/-- A concatenation of two sequences of layers passes through a word. -/
theorem exists_of_append : ∀ {A A' : List (LinkLayer n)} {u v : List (Strand n)},
    IsTanglePath u (A ++ A') v → ∃ w, IsTanglePath u A w ∧ IsTanglePath w A' v
  | [], _, u, _, h => ⟨u, rfl, h⟩
  | _ :: _, _, _, _, h =>
    let ⟨w, h₁, h₂⟩ := exists_of_append h.2
    ⟨w, ⟨h.1, h₁⟩, h₂⟩

/-- A sequence of layers has one target from a given word. -/
theorem target_unique : ∀ {A : List (LinkLayer n)} {u v v' : List (Strand n)},
    IsTanglePath u A v → IsTanglePath u A v' → v = v'
  | [], _, _, _, h, h' => h.symm.trans h'
  | _ :: _, _, _, _, h, h' => target_unique h.2 h'.2

/-- A sequence of layers has one source to a given word. -/
theorem source_unique : ∀ {A : List (LinkLayer n)} {u u' v : List (Strand n)},
    IsTanglePath u A v → IsTanglePath u' A v → u = u'
  | [], _, _, _, h, h' => h.trans h'.symm
  | _ :: _, _, _, _, h, h' => h.1.trans h'.1.symm

end IsTanglePath

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B]
  (o : List (Strand n) → B)
  (piece : ∀ l : LinkLayer n, BoundedHomComplex (o (l.dom Strand.reverse PEmpty.elim))
    (o (l.cod Strand.reverse PEmpty.elim)))

/-- The complex of a concatenation is the composite of the complexes of the two parts. -/
theorem nonempty_pathComplex_append : ∀ (A A' : List (LinkLayer n)) {u w v : List (Strand n)}
    (hA : IsTanglePath u A w) (hA' : IsTanglePath w A' v) (h : IsTanglePath u (A ++ A') v),
    Nonempty (HomotopyEquiv (pathComplex o piece (A ++ A') u v h).1
      (hcompComplex (pathComplex o piece A u w hA) (pathComplex o piece A' w v hA')).1)
  | [], A', u, w, v, hA, hA', h => by
    obtain rfl : u = w := hA
    exact ⟨.ofIso (hcompComplexLeftUnitor (pathComplex o piece A' u v hA')).symm⟩
  | l :: A, A', u, w, v, hA, hA', h => by
    obtain ⟨rfl, hA₂⟩ := hA
    obtain ⟨e⟩ := nonempty_pathComplex_append A A' hA₂ hA' h.2
    exact ⟨(hcompComplexHomotopyEquiv (HomotopyEquiv.refl (piece l).1) e).trans
      (.ofIso (hcompComplexAssociator (piece l) (pathComplex o piece A _ w hA₂)
        (pathComplex o piece A' w v hA')).symm)⟩

/-- Changing consecutive layers without changing their complex up to homotopy keeps the complex
of the whole up to homotopy. -/
theorem nonempty_pathComplex_congr {A C M M' : List (LinkLayer n)} {u v : List (Strand n)}
    (h : IsTanglePath u (A ++ M ++ C) v) (h' : IsTanglePath u (A ++ M' ++ C) v)
    (hM : ∀ (w w' : List (Strand n)), IsTanglePath u A w →
      ∀ (p : IsTanglePath w M w') (p' : IsTanglePath w M' w'),
          Nonempty (HomotopyEquiv (pathComplex o piece M w w' p).1
        (pathComplex o piece M' w w' p').1)) :
    Nonempty (HomotopyEquiv (pathComplex o piece (A ++ M ++ C) u v h).1
      (pathComplex o piece (A ++ M' ++ C) u v h').1) := by
  obtain ⟨w', hAM, hC⟩ := IsTanglePath.exists_of_append h
  obtain ⟨w, hA, hM₁⟩ := IsTanglePath.exists_of_append hAM
  obtain ⟨w₁', hAM', hC'⟩ := IsTanglePath.exists_of_append h'
  obtain ⟨w₁, hA', hM₂⟩ := IsTanglePath.exists_of_append hAM'
  obtain rfl := IsTanglePath.target_unique hA hA'
  obtain rfl := IsTanglePath.source_unique hC hC'
  obtain ⟨e₁⟩ := nonempty_pathComplex_append o piece (A ++ M) C hAM hC h
  obtain ⟨e₂⟩ := nonempty_pathComplex_append o piece A M hA hM₁ hAM
  obtain ⟨e₁'⟩ := nonempty_pathComplex_append o piece (A ++ M') C hAM' hC h'
  obtain ⟨e₂'⟩ := nonempty_pathComplex_append o piece A M' hA hM₂ hAM'
  obtain ⟨f⟩ := hM w w' hA hM₁ hM₂
  exact ⟨(e₁.trans (hcompComplexHomotopyEquiv
    ((e₂.trans (hcompComplexHomotopyEquiv (HomotopyEquiv.refl _) f)).trans e₂'.symm)
      (HomotopyEquiv.refl _))).trans e₁'.symm⟩

end FoamCat

end
