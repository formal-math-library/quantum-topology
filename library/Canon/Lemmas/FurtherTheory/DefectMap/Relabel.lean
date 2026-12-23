import Canon.DefectTQFT.Bord.Bordism
import Canon.DefectTQFT.Bord.Monoidal
import Canon.Lemmas.DefectTQFT.Bord.MapLabel

/-!
# Change of labels in bordisms

Renaming of vertices, unions, cylinders and end cones commute with changes of labels.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u v

namespace FurtherTheory

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {L' : Fin (n + 1) → Type v} (f : ∀ i, L i → L' i)

/-- The signs on top simplices do not depend on the labels. -/
theorem topOrient_mapLabel {lab : Finset ℕ → Option (Σ i, L i)}
    {lab' : Finset ℕ → Option (Σ i, L' i)} (c : ℕ) {g g' : Finset ℕ → ℤˣ}
    (h : ∀ s, lab' s = (lab s).map fun x => (⟨x.1, f x.1 x.2⟩ : Σ i, L' i))
    (hg : ∀ s, (lab s).isSome → g' s = g s) (s : Finset ℕ) :
    topOrient lab' c g' s = topOrient lab c g s := by
  rw [show lab' = fun s => (lab s).map fun x => (⟨x.1, f x.1 x.2⟩ : Σ i, L' i) from funext h,
    StratifiedComplex.topOrient_map f lab c g' s]
  simp only [topOrient]
  split_ifs with hs
  · obtain ⟨x, hx, -⟩ := hs
    exact hg s (by rw [hx]; rfl)
  · rfl

/-- Renaming of vertices commutes with a change of labels. -/
theorem map_mapLabel (P : StratifiedComplex L c) (g : ℕ → ℕ) :
    (P.mapLabel f).map g = (P.map g).mapLabel f := by
  have hl : ∀ s, ((P.mapLabel f).map g).label s = ((P.map g).mapLabel f).label s := fun s => by
    change (if (((P.mapLabel f).vertexFinset.filter (g · ∈ s)).image g = s) then
      (P.mapLabel f).label ((P.mapLabel f).vertexFinset.filter (g · ∈ s)) else none) =
      Option.map _ (if ((P.vertexFinset.filter (g · ∈ s)).image g = s) then
        P.label (P.vertexFinset.filter (g · ∈ s)) else none)
    rw [vertexFinset_mapLabel]
    split_ifs <;> rfl
  refine StratifiedComplex.ext (funext hl) (funext fun s => ?_)
  refine topOrient_mapLabel f c hl (g := fun s =>
    P.orient (P.vertexFinset.filter (g · ∈ s)) * relabelSign g (P.vertexFinset.filter (g · ∈ s)))
    (g' := fun s => (P.mapLabel f).orient ((P.mapLabel f).vertexFinset.filter (g · ∈ s)) *
      relabelSign g ((P.mapLabel f).vertexFinset.filter (g · ∈ s))) (fun s _ => ?_) s
  rw [vertexFinset_mapLabel]
  rfl

/-- Unions commute with a change of labels. -/
theorem union_mapLabel (P Q : StratifiedComplex L c) :
    (P.mapLabel f).union (Q.mapLabel f) = (P.union Q).mapLabel f := by
  refine StratifiedComplex.ext (funext fun s => ?_) (funext fun s => ?_)
  · simp only [StratifiedComplex.union, StratifiedComplex.mapLabel]
    cases P.label s <;> simp
  · simp only [StratifiedComplex.union, StratifiedComplex.mapLabel, Option.isSome_map]

/-- The end cone commutes with a change of labels. -/
theorem endCone_mapLabel (P : StratifiedComplex L (c + 1)) (v : ℕ) (κ : ℤˣ) :
    (P.mapLabel f).endCone v κ = (P.endCone v κ).mapLabel f := by
  have hl : ∀ s, ((P.mapLabel f).endCone v κ).label s = ((P.endCone v κ).mapLabel f).label s :=
    fun s => by
      simp only [StratifiedComplex.endCone, StratifiedComplex.mapLabel]
      split_ifs <;> simp
  exact StratifiedComplex.ext (funext hl) (funext fun s =>
    topOrient_mapLabel f (c + 1) hl
      (g := fun u => κ * P.orient (insert v ((u.erase 0).image (· - 1))) *
        shuffleSign ((u.erase 0).image (· - 1)) {v} * (-1) ^ ((u.erase 0).card))
      (fun s _ => rfl) s)

/-- The vertices do not depend on the labels. -/
theorem vertices_mapLabel (P : StratifiedComplex L c) : (P.mapLabel f).vertices = P.vertices := by
  rw [StratifiedComplex.vertices, StratifiedComplex.vertices, faces_mapLabel]

/-- An isomorphism relative to marked simplices stays one after a change of labels. -/
theorem EquivalentRel.mapLabel {B : Set (Finset ℕ)} {P Q : StratifiedComplex L c × (ℕ → ℕ)}
    (h : EquivalentRel B P Q) :
    EquivalentRel B (P.1.mapLabel f, P.2) (Q.1.mapLabel f, Q.2) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.mapLabel f, fun s hs w h0 h1 => ?_⟩
  obtain ⟨x, hx, hx'⟩ := he s hs w h0 h1
  exact ⟨(Homeomorph.setCongr (points_mapLabel f P.1)).symm x, hx, hx'⟩

section Spheres

variable {L : Fin 4 → Type u} {L' : Fin 4 → Type v} (f : ∀ i, L i → L' i)

/-- The two points around a surface change their labels. -/
theorem twoPointSphere_mapLabel (a b : L 3) :
    (twoPointSphere a b).mapLabel f = twoPointSphere (f 3 a) (f 3 b) := by
  simp only [mapLabel, twoPointSphere, StratifiedComplex.mk.injEq, and_true]
  funext s
  split_ifs <;> rfl

/-- The circle around a line changes the labels of its walls and regions. -/
theorem circleSphere_mapLabel {n : ℕ} (wall : Fin n → L 2 × ℤˣ) (region : ℕ → L 3) :
    (circleSphere wall region).mapLabel f =
      circleSphere (fun i => (f 2 (wall i).1, (wall i).2)) fun j => f 3 (region j) := by
  have hl : ∀ s, (circleLabel (fun i => (f 2 (wall i).1, (wall i).2)) (fun j => f 3 (region j)) s :
      Option (Σ i, L' i)) =
      (circleLabel wall region s).map fun x => (⟨x.1, f x.1 x.2⟩ : Σ i, L' i) := fun s => by
    simp only [circleLabel, circleVertexLabel]
    split_ifs <;> rfl
  exact StratifiedComplex.ext (funext fun s => (hl s).symm) (funext fun s =>
    (topOrient_mapLabel f 2 hl (g := fun s => if s = {0, circleSize n - 1} then -1
      else if s.card = 1 then circleVertexSign wall (s.sup id) else 1) (fun _ _ => rfl) s).symm)

end Spheres

end FurtherTheory
