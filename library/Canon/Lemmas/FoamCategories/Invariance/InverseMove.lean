/-
The second Reidemeister move keeps the complexes of its layers.
-/
import Canon.Lemmas.FoamCategories.Invariance.CrossingLayer
import Canon.Lemmas.FoamCategories.Invariance.Inverse
import Canon.Lemmas.FoamCategories.Invariance.InverseSlides

/-!
# The second Reidemeister move

A crossing followed by the crossing back has the complex of straight strands, at a stage with a
spare pair of labels `n`, `0`, because the composites of opposite Rickard complexes commute
along the raising thin letters right of their node.

* `FoamCat.crossingShift_add_swap`: the shifts of the two crossings cancel.
* `FoamCat.nonempty_pathComplex_opposite_crossings`: the two crossings of an R2 move.
* `FoamCat.nonempty_pathComplex_inverse`: the move.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory Limits KacMoody QuantumGroup
  Diagram.Layered HomologicalComplex

namespace FoamCat

/-- The shifts of a crossing and of the crossing back cancel. -/
theorem crossingShift_add_swap {n : ℕ} (x y : Strand n) (over : Bool) :
    crossingShift x y over + crossingShift y x (!over) = 0 := by
  unfold crossingShift strandCrossingSign
  rcases x with ⟨a, _, _, fx⟩
  rcases y with ⟨b, _, _, fy⟩
  cases over <;> cases fx <;> cases fy <;> simp [min_comm a b, add_comm a b]

variable {k : Type u} [Field k] {n s : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- Two shifted Rickard complexes that undo each other go to the identity. -/
theorem IsFoamation.nonempty_killedImage_pair (hΦ : IsFoamation n Φ) (i : Fin (2 * s - 1))
    (inverse : Bool) {lam mu : Fin (2 * s) → ℤ} (h₁ : glReflect i lam = mu)
    (h₂ : glReflect i mu = lam) {a b : ℤ} (hab : a + b = 0)
    (hid : Nonempty (HomotopyEquiv (killedCrossingPair k n i inverse lam).1
      (identityComplex (killedWeight n lam)).1)) :
    Nonempty (HomotopyEquiv
      (hcompComplex
        (hΦ.killedImage (killedShifted (killedRickard (k := k) n i lam mu h₁ inverse) a))
        (hΦ.killedImage (killedShifted (killedRickard n i mu lam h₂ (!inverse)) b))).1
      (identityComplex (completedObj Φ lam)).1) := by
  subst h₁
  obtain ⟨e₀⟩ := hid
  obtain ⟨e₁⟩ := hΦ.nonempty_killedImage_hcompComplex
    (killedShifted (killedRickard (k := k) n i lam (glReflect i lam) rfl inverse) a)
    (killedShifted (killedRickard n i (glReflect i lam) lam h₂ (!inverse)) b)
  obtain ⟨e₂⟩ := nonempty_hcompComplex_killedShifted
    (killedRickard (k := k) n i lam (glReflect i lam) rfl inverse)
    (killedRickard n i (glReflect i lam) lam h₂ (!inverse)) hab
  obtain ⟨e₃⟩ := hΦ.nonempty_killedImage_identity lam
  exact ⟨((HomotopyEquiv.ofIso e₁).trans
    (hΦ.killedImageHomotopyEquiv ((HomotopyEquiv.ofIso e₂).trans e₀))).trans (.ofIso e₃)⟩

/-- Two layers whose complexes compose to the identity have the complex of no layers. -/
theorem nonempty_pathComplex_of_hcompComplex {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, HasFiniteBiproducts (a ⟶ b)]
    [LocallyPreadditive B] (o : List (Strand n) → B)
    (piece : ∀ l : LinkLayer n, BoundedHomComplex (o (l.dom Strand.reverse PEmpty.elim))
      (o (l.cod Strand.reverse PEmpty.elim))) {l₁ l₂ : LinkLayer n} {u w : List (Strand n)}
    (h₁ : l₁.dom Strand.reverse PEmpty.elim = u) (h₂ : l₁.cod Strand.reverse PEmpty.elim = w)
    (h₃ : l₂.dom Strand.reverse PEmpty.elim = w) (h₄ : l₂.cod Strand.reverse PEmpty.elim = u)
    (h : IsTanglePath u [l₁, l₂] u)
    (e : Nonempty (HomotopyEquiv
      (hcompComplex (castHomComplex (congrArg o h₁) (congrArg o h₂) (piece l₁))
        (castHomComplex (congrArg o h₃) (congrArg o h₄) (piece l₂))).1
      (identityComplex (o u)).1)) :
    Nonempty (HomotopyEquiv (pathComplex o piece [l₁, l₂] u u h).1
      (pathComplex o piece [] u u rfl).1) := by
  have key : ∀ {a b a₁ b₁ b₂ c₂ : B} (K : BoundedHomComplex a₁ b₁) (L : BoundedHomComplex b₂ c₂)
      (p₁ : a₁ = a) (p₂ : b₁ = b) (p₃ : b₂ = b) (p₄ : c₂ = a) (q₁ : b₂ = b₁) (q₂ : c₂ = a),
      Nonempty (HomotopyEquiv (hcompComplex (castHomComplex p₁ p₂ K) (castHomComplex p₃ p₄ L)).1
        (identityComplex a).1) →
      Nonempty (HomotopyEquiv (hcompComplex (castHomComplex p₁ rfl K)
        (hcompComplex (castHomComplex q₁ rfl L) (castHomComplex rfl q₂ (identityComplex c₂)))).1
          (identityComplex a).1) := by
    intro a b a₁ b₁ b₂ c₂ K L p₁ p₂ p₃ p₄ q₁ q₂ e
    subst p₁ p₂ p₃ p₄
    obtain ⟨e⟩ := e
    exact ⟨((HomotopyEquiv.ofIso (hcompComplexAssociator K L (identityComplex _)).symm).trans
      (hcompComplexHomotopyEquiv e (.refl _))).trans
        (.ofIso (hcompComplexLeftUnitor (identityComplex _)))⟩
  exact key (piece l₁) (piece l₂) (congrArg o h₁) (congrArg o h₂) (congrArg o h₃) (congrArg o h₄)
    (congrArg o h.2.1.symm) (congrArg o h.2.2) e

/-- The two crossings of a second Reidemeister move have the complex of straight strands. -/
theorem nonempty_pathComplex_opposite_crossings (hΦ : IsFoamation n Φ) (x y : Strand n)
    (over : Bool)
    (p q : List (Strand n))
    (h : IsTanglePath (p ++ [x, y] ++ q)
      [((p, Piece.cross x y over, q) : LinkLayer n), (p, Piece.cross y x (!over), q)]
      (p ++ [x, y] ++ q))
    (hs : p.length + q.length + 2 ≤ 2 * (s - 1))
    (he : Even (p ++ [x, y] ++ q).length) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ _ _ h).1
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) []
          (p ++ [x, y] ++ q) (p ++ [x, y] ++ q) rfl).1) := by
  have hp : p.length < 2 * s - 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j, s - (p ++ [x, y] ++ q).length / 2 = j + 1 :=
    ⟨s - (p ++ [x, y] ++ q).length / 2 - 1, by simp; omega⟩
  have hlabel : ∀ z : Strand n, z.label ≤ n := fun z => by
    have := z.colour_lt
    unfold Strand.label
    split <;> omega
  refine nonempty_pathComplex_of_hcompComplex _ _ (l₁ := (p, Piece.cross x y over, q))
    (l₂ := (p, Piece.cross y x (!over), q)) (u := p ++ [x, y] ++ q) (w := p ++ [y, x] ++ q)
    rfl rfl rfl rfl h ?_
  obtain ⟨e₁⟩ := hΦ.nonempty_layerComplex_cross x y over p q hp
    (stageWeight_cross p x y q hp)
  obtain ⟨e₂⟩ := hΦ.nonempty_layerComplex_cross y x (!over) p q hp
    (stageWeight_cross p y x q hp)
  obtain ⟨e⟩ := hΦ.nonempty_killedImage_pair (k := k) ⟨p.length, hp⟩ over
    (stageWeight_cross p x y q hp) (stageWeight_cross p y x q hp)
    (crossingShift_add_swap x y over) (by
      have hl : stageObject s (p ++ [x, y] ++ q) = p.map Strand.label ++
          x.label :: y.label :: q.map Strand.label ++
            n :: (List.replicate j n ++ List.replicate (j + 1) 0) := by
        rw [stageObject, hj, List.replicate_succ]
        simp
      have hw : stageWeight s (p ++ [x, y] ++ q) = fun z : Fin (2 * s) =>
          (((p.map Strand.label ++ x.label :: y.label :: q.map Strand.label ++
            n :: (List.replicate j n ++ List.replicate (j + 1) 0)).getD z 0 : ℕ) : ℤ) := by
        rw [← hl]
        rfl
      rw [hw]
      refine nonempty_killedCrossingPair_identity (k := k) _ over _ _ _ _ _ (by simp) ?_ ?_
        (fun j' hj' => commutesAlong_killedCrossingPair hj' over)
      · rw [← hl]
        exact length_stageObject he (by simp; omega)
      · intro c hc
        simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_replicate] at hc
        rcases hc with (⟨z, -, rfl⟩ | rfl | rfl | ⟨z, -, rfl⟩) | rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact hlabel z
        · exact hlabel x
        · exact hlabel y
        · exact hlabel z
        · exact le_rfl
        · exact le_rfl
        · exact Nat.zero_le n)
  exact ⟨(hcompComplexHomotopyEquiv (HomotopyEquiv.ofIso e₁) (.ofIso e₂)).trans e⟩

/-- **The second Reidemeister move**, at a stage with one pair to spare. -/
theorem nonempty_pathComplex_inverse (hΦ : IsFoamation n Φ) (x y : Strand n) (over : Bool)
    (p q w w' : List (Strand n))
    (h : IsTanglePath w ([(([], Piece.cross x y over, []) : LinkLayer n),
      ([], Piece.cross y x (!over), [])].map (Layer.whisker p q)) w')
    (h' : IsTanglePath w ([] : List (LinkLayer n)) w') (he : Even w.length)
    (hfit : FitsStage (s - 1) ([(([], Piece.cross x y over, []) : LinkLayer n),
      ([], Piece.cross y x (!over), [])].map (Layer.whisker p q))) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h).1
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h').1) := by
  obtain rfl : w = w' := h'
  obtain rfl : w = p ++ [x, y] ++ q := by
    rw [h.1]
    simp [Layer.whisker, Layer.dom, Piece.cross, Piece.dom]
  have hl := (hfit _ (List.mem_map_of_mem (List.mem_cons_self ..))).1
  simp [Layer.whisker, Layer.dom, Piece.cross, Piece.dom] at hl
  have hls : [(([], Piece.cross x y over, []) : LinkLayer n),
      ([], Piece.cross y x (!over), [])].map (Layer.whisker p q) =
        [(p, Piece.cross x y over, q), (p, Piece.cross y x (!over), q)] := by
    simp [Layer.whisker]
  revert h
  rw [hls]
  intro h
  exact nonempty_pathComplex_opposite_crossings hΦ x y over p q h (by omega) he

end FoamCat

end
