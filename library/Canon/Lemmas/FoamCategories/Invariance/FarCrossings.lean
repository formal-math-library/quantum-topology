/-
Two crossings far apart can be met in either order.
-/
import Canon.FoamCategories.FoamComplex
import Canon.Lemmas.FoamCategories.Complexes.HorizontalLaws
import Canon.Lemmas.FoamCategories.Invariance.FarKilled
import Canon.Lemmas.FoamCategories.Link.StageWeight

/-!
# The interchange of two crossings

* `FoamCat.nonempty_pathComplex_swap`: two layers whose complexes can be exchanged.
* `FoamCat.glCrossingModel`: the complex of a crossing is a complex of blocks.
* `FoamCat.nonempty_pathComplex_crossings`: **two crossings side by side can be met in either
  order**.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory Limits KacMoody Diagram.Layered

noncomputable section

namespace FoamCat

section Swap

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B]

/-- Two layers whose complexes can be exchanged up to homotopy. -/
theorem nonempty_pathComplex_swap {n : ℕ} (o : List (Strand n) → B)
    (piece : ∀ l : LinkLayer n, BoundedHomComplex (o (l.dom Strand.reverse PEmpty.elim))
      (o (l.cod Strand.reverse PEmpty.elim))) {l₁ l₂ l₁' l₂' : LinkLayer n}
    {u w w' v : List (Strand n)}
    (h₁ : l₁.dom Strand.reverse PEmpty.elim = u) (h₂ : l₁.cod Strand.reverse PEmpty.elim = w)
    (h₃ : l₂.dom Strand.reverse PEmpty.elim = w) (h₄ : l₂.cod Strand.reverse PEmpty.elim = v)
    (h₁' : l₁'.dom Strand.reverse PEmpty.elim = u) (h₂' : l₁'.cod Strand.reverse PEmpty.elim = w')
    (h₃' : l₂'.dom Strand.reverse PEmpty.elim = w') (h₄' : l₂'.cod Strand.reverse PEmpty.elim = v)
    (h : IsTanglePath u [l₁, l₂] v) (h' : IsTanglePath u [l₁', l₂'] v)
    (e : Nonempty (HomotopyEquiv
      (hcompComplex (castHomComplex (congrArg o h₁) (congrArg o h₂) (piece l₁))
        (castHomComplex (congrArg o h₃) (congrArg o h₄) (piece l₂))).1
      (hcompComplex (castHomComplex (congrArg o h₁') (congrArg o h₂') (piece l₁'))
        (castHomComplex (congrArg o h₃') (congrArg o h₄') (piece l₂'))).1)) :
    Nonempty (HomotopyEquiv (pathComplex o piece [l₁, l₂] u v h).1
      (pathComplex o piece [l₁', l₂'] u v h').1) := by
  have key : ∀ {a b b' c a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' : B}
      (K : BoundedHomComplex a₁ b₁) (L : BoundedHomComplex a₂ b₂)
      (L' : BoundedHomComplex a₁' b₁') (K' : BoundedHomComplex a₂' b₂')
      (p₁ : a₁ = a) (p₂ : b₁ = b) (p₃ : a₂ = b) (p₄ : b₂ = c)
      (p₁' : a₁' = a) (p₂' : b₁' = b') (p₃' : a₂' = b') (p₄' : b₂' = c)
      (q₁ : a₂ = b₁) (q₂ : b₂ = c) (q₁' : a₂' = b₁') (q₂' : b₂' = c),
      Nonempty (HomotopyEquiv
        (hcompComplex (castHomComplex p₁ p₂ K) (castHomComplex p₃ p₄ L)).1
        (hcompComplex (castHomComplex p₁' p₂' L') (castHomComplex p₃' p₄' K')).1) →
      Nonempty (HomotopyEquiv (hcompComplex (castHomComplex p₁ rfl K)
        (hcompComplex (castHomComplex q₁ rfl L) (castHomComplex rfl q₂ (identityComplex b₂)))).1
        (hcompComplex (castHomComplex p₁' rfl L')
          (hcompComplex (castHomComplex q₁' rfl K')
            (castHomComplex rfl q₂' (identityComplex b₂')))).1) := by
    intro a b b' c a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' K L L' K' p₁ p₂ p₃ p₄ p₁' p₂' p₃' p₄' q₁ q₂ q₁' q₂'
      ⟨f⟩
    subst p₁
    subst p₂
    subst p₃
    subst p₄
    subst p₁'
    subst p₂'
    subst p₃'
    subst p₄'
    exact ⟨((HomotopyEquiv.ofIso (hcompComplexAssociator K L (identityComplex _)).symm).trans
      (hcompComplexHomotopyEquiv f (HomotopyEquiv.refl _))).trans
        (.ofIso (hcompComplexAssociator L' K' (identityComplex _)))⟩
  exact key (piece l₁) (piece l₂) (piece l₁') (piece l₂') (congrArg o h₁) (congrArg o h₂)
    (congrArg o h₃) (congrArg o h₄) (congrArg o h₁') (congrArg o h₂') (congrArg o h₃')
    (congrArg o h₄') (congrArg o h.2.1.symm) (congrArg o h.2.2) (congrArg o h'.2.1.symm)
    (congrArg o h'.2.2) e

end Swap

section Crossing

variable {k : Type w} [CommRing k] {m n : ℕ}

variable (k) in
/-- The pattern of the complex of a crossing. -/
def glCrossingShape (x y : Strand n) (over : Bool) (i : Fin (m - 1)) (lam : Fin m → ℤ) :
    GlBlockShape k i :=
  (glRickardShape k i lam over).shift (crossingShift x y over) (crossingShift x y over)

/-- The complex of a crossing is a complex of blocks. -/
def glCrossingModel (x y : Strand n) (over : Bool) (i : Fin (m - 1)) {lam mu : Fin m → ℤ}
    (h : glReflect i lam = mu) :
    GlBlockModel (glCrossingShape k x y over i lam) lam mu
      (glCrossingComplex (k := k) x y over i lam mu) := by
  subst h
  rw [glCrossingComplex, dif_pos rfl]
  exact (glRickardModel i lam over).shift _ _

/-- The pattern of a crossing does not change along a crossing of a distant colour. -/
theorem glCrossingShape_reflect (x y : Strand n) (over : Bool) {i j : Fin (m - 1)}
    (hd : IsDistant (glQ k m) (QuantumGroup.glCartan m) i j) (lam : Fin m → ℤ) :
    glCrossingShape k x y over i (glReflect j lam) = glCrossingShape k x y over i lam := by
  rw [glCrossingShape, glCrossingShape, glRickardShape_eq_of_isDistant
    (fun t ht => ?_) ((glRickardModel (k := k) j lam false).weight 0 le_rfl) over]
  rw [(glRickardShape k j lam false).colour 0 t ht]
  exact hd

end Crossing

section Layers

variable {k : Type w} [CommRing k] {n s : ℕ} {C : Type u} [Bicategory.{w, v} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, HasFiniteBiproducts (a ⟶ b)]
  [LocallyPreadditive C] (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) C)
  (hΦ : ∀ a b : CategorifiedGl k (2 * s), (Φ.mapFunctor a b).Additive)
  (hbd : RickardBounded Φ)

/-- The complex of a crossing layer is the image of the complex of its crossing. -/
theorem exists_layerComplex_cross {p q : List (Strand n)} {x y : Strand n} {over : Bool}
    {u w : List (Strand n)}
    (h₁ : Layer.dom Strand.reverse PEmpty.elim (p, Piece.cross x y over, q) = u)
    (h₂ : Layer.cod Strand.reverse PEmpty.elim (p, Piece.cross x y over, q) = w)
    {i : Fin (2 * s - 1)} (hp : p.length = i) :
    ∃ hJ, castHomComplex (congrArg (fun a => completedObj Φ (stageWeight s a)) h₁)
        (congrArg (fun a => completedObj Φ (stageWeight s a)) h₂)
        (layerComplex Φ hΦ hbd (p, Piece.cross x y over, q)) =
      imageComplex Φ hΦ (glCrossingComplex (k := k) x y over i (stageWeight s u)
        (stageWeight s w)) hJ := by
  obtain ⟨i, hi⟩ := i
  obtain rfl := hp
  subst h₁ h₂
  refine ⟨finite_image_crossing Φ hΦ hbd x y over _ _ _, Subtype.ext ?_⟩
  have e : glLayerComplex (k := k) s (p, Piece.cross x y over, q) =
      glCrossingComplex (k := k) x y over ⟨p.length, hi⟩ _ _ := dif_pos hi
  have := completedFunctor_additive Φ hΦ
    (stageWeight s (Layer.dom Strand.reverse PEmpty.elim (p, Piece.cross x y over, q)))
    (stageWeight s (Layer.cod Strand.reverse PEmpty.elim (p, Piece.cross x y over, q)))
  exact congrArg (fun J => ((completedFunctor Φ
    (stageWeight s (Layer.dom Strand.reverse PEmpty.elim (p, Piece.cross x y over, q)))
    (stageWeight s (Layer.cod Strand.reverse PEmpty.elim (p, Piece.cross x y over, q)))
    ).mapHomologicalComplex (ComplexShape.up ℤ)).obj J) e

include hΦ hbd in
/-- **Two crossings side by side can be met in either order.** -/
theorem nonempty_pathComplex_crossings (x y z t : Strand n) (o₁ o₂ : Bool)
    (mid p q : List (Strand n)) (w w' : List (Strand n))
    (h : IsTanglePath w ([(([], Piece.cross x y o₁, mid ++ [z, t]) : LinkLayer n),
      ([y, x] ++ mid, Piece.cross z t o₂, [])].map (Layer.whisker p q)) w')
    (h' : IsTanglePath w ([(([x, y] ++ mid, Piece.cross z t o₂, []) : LinkLayer n),
      ([], Piece.cross x y o₁, mid ++ [t, z])].map (Layer.whisker p q)) w')
    (hfit : FitsStage s ([(([], Piece.cross x y o₁, mid ++ [z, t]) : LinkLayer n),
      ([y, x] ++ mid, Piece.cross z t o₂, [])].map (Layer.whisker p q))) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u)) (layerComplex Φ hΦ hbd) _ w w' h).1
      (pathComplex (fun u => completedObj Φ (stageWeight s u)) (layerComplex Φ hΦ hbd) _ w w'
        h').1) := by
  obtain rfl : w = p ++ [x, y] ++ mid ++ [z, t] ++ q := by
    rw [h.1]
    simp [Layer.whisker, Layer.dom, Piece.cross, Piece.dom]
  obtain rfl : w' = p ++ [y, x] ++ mid ++ [t, z] ++ q := by
    refine h.2.2.symm.trans ?_
    simp [Layer.whisker, Layer.cod, Piece.cross, Piece.cod]
  have hl := (hfit _ (List.mem_map_of_mem (List.mem_cons_self ..))).1
  simp [Layer.whisker, Layer.dom, Piece.cross, Piece.dom] at hl
  let i : Fin (2 * s - 1) := ⟨p.length, by omega⟩
  let j : Fin (2 * s - 1) := ⟨p.length + (2 + mid.length), by omega⟩
  let u₁ := p ++ [y, x] ++ mid ++ [z, t] ++ q
  let u₂ := p ++ [x, y] ++ mid ++ [t, z] ++ q
  have hd : IsDistant (glQ k (2 * s)) (QuantumGroup.glCartan (2 * s)) i j :=
    isDistant_gl (.inl (by simp [i, j]; omega))
  obtain ⟨hK, eK⟩ := exists_layerComplex_cross Φ hΦ hbd (p := p ++ []) (q := mid ++ [z, t] ++ q)
    (x := x) (y := y) (over := o₁) (u := p ++ [x, y] ++ mid ++ [z, t] ++ q) (w := u₁)
    (by simp [Layer.dom, Piece.cross, Piece.dom])
    (by simp [u₁, Layer.cod, Piece.cross, Piece.cod]) (i := i) (by simp [i])
  obtain ⟨hL, eL⟩ := exists_layerComplex_cross Φ hΦ hbd (p := p ++ ([y, x] ++ mid))
    (q := [] ++ q) (x := z) (y := t) (over := o₂) (u := u₁)
    (w := p ++ [y, x] ++ mid ++ [t, z] ++ q)
    (by simp [u₁, Layer.dom, Piece.cross, Piece.dom])
    (by simp [Layer.cod, Piece.cross, Piece.cod]) (i := j) (by simp [j]; omega)
  obtain ⟨hL', eL'⟩ := exists_layerComplex_cross Φ hΦ hbd (p := p ++ ([x, y] ++ mid))
    (q := [] ++ q) (x := z) (y := t) (over := o₂) (u := p ++ [x, y] ++ mid ++ [z, t] ++ q)
    (w := u₂) (by simp [Layer.dom, Piece.cross, Piece.dom])
    (by simp [u₂, Layer.cod, Piece.cross, Piece.cod]) (i := j) (by simp [j]; omega)
  obtain ⟨hK', eK'⟩ := exists_layerComplex_cross Φ hΦ hbd (p := p ++ [])
    (q := mid ++ [t, z] ++ q) (x := x) (y := y) (over := o₁) (u := u₂)
    (w := p ++ [y, x] ++ mid ++ [t, z] ++ q)
    (by simp [u₂, Layer.dom, Piece.cross, Piece.dom])
    (by simp [Layer.cod, Piece.cross, Piece.cod]) (i := i) (by simp [i])
  have hr₁ : glReflect i (stageWeight s (p ++ [x, y] ++ mid ++ [z, t] ++ q)) =
      stageWeight s u₁ := by
    simpa [glReflect, i, u₁] using stageWeight_cross p x y (mid ++ [z, t] ++ q) (by omega)
  have hj : ∀ a b : Strand n, j = ⟨(p ++ ([a, b] ++ mid)).length, by simp; omega⟩ := fun a b =>
    Fin.ext (by simp [j]; omega)
  have hr₂ : glReflect j (stageWeight s u₁) =
      stageWeight s (p ++ [y, x] ++ mid ++ [t, z] ++ q) := by
    rw [hj y x]
    simpa [glReflect, u₁] using stageWeight_cross (p ++ ([y, x] ++ mid)) z t q (by simp; omega)
  have hr₃ : glReflect j (stageWeight s (p ++ [x, y] ++ mid ++ [z, t] ++ q)) =
      stageWeight s u₂ := by
    rw [hj x y]
    simpa [glReflect, u₂] using stageWeight_cross (p ++ ([x, y] ++ mid)) z t q (by simp; omega)
  have hr₄ : glReflect i (stageWeight s u₂) =
      stageWeight s (p ++ [y, x] ++ mid ++ [t, z] ++ q) := by
    simpa [glReflect, i, u₂] using stageWeight_cross p x y (mid ++ [t, z] ++ q) (by omega)
  have hsL := glCrossingShape_reflect (k := k) z t o₂ hd.symm
    (stageWeight s (p ++ [x, y] ++ mid ++ [z, t] ++ q))
  rw [hr₁] at hsL
  have hsK := glCrossingShape_reflect (k := k) x y o₁ hd
    (stageWeight s (p ++ [x, y] ++ mid ++ [z, t] ++ q))
  rw [hr₃] at hsK
  obtain ⟨e⟩ := nonempty_hcompComplex_exchange (glCrossingModel (k := k) x y o₁ i hr₁)
    (hsL ▸ glCrossingModel (k := k) z t o₂ j hr₂) (glCrossingModel (k := k) z t o₂ j hr₃)
    (hsK ▸ glCrossingModel (k := k) x y o₁ i hr₄) hd Φ hΦ hK hL hL' hK'
  rw [← eK, ← eL, ← eL', ← eK'] at e
  exact nonempty_pathComplex_swap (fun a => completedObj Φ (stageWeight s a))
    (layerComplex Φ hΦ hbd) (w := u₁) (w' := u₂)
    (by simp [Layer.whisker, Layer.dom, Piece.cross, Piece.dom])
    (by simp [u₁, Layer.whisker, Layer.cod, Piece.cross, Piece.cod])
    (by simp [u₁, Layer.whisker, Layer.dom, Piece.cross, Piece.dom])
    (by simp [Layer.whisker, Layer.cod, Piece.cross, Piece.cod])
    (by simp [Layer.whisker, Layer.dom, Piece.cross, Piece.dom])
    (by simp [u₂, Layer.whisker, Layer.cod, Piece.cross, Piece.cod])
    (by simp [u₂, Layer.whisker, Layer.dom, Piece.cross, Piece.dom])
    (by simp [Layer.whisker, Layer.cod, Piece.cross, Piece.cod]) h h' ⟨HomotopyEquiv.ofIso e⟩

end Layers

end FoamCat

end
