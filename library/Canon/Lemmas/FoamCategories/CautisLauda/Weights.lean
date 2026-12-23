/-
The diagrams of Cautis and Lauda over two groups of weights.
-/
import Canon.Lemmas.Bicategory.PresentedCopies
import Canon.Lemmas.FoamCategories.CautisLauda.Degree

/-!
# The diagrams of Cautis and Lauda over other weights

The relations `FoamCat.CautisLauda.Rel` use only the numbers `h i lam` of a weight. So a map `π` of
weights that respects the simple roots and these numbers carries diagrams and relations along, in
both directions. If `n` is an invariant of weights that the simple roots do not change, and a weight
is determined by `n` and its image under `π`, then the diagrams over the first weights are a sum of
copies of those over the second.

* `FoamCat.CautisLauda.Rel.lift`: the relations do not depend on the weights.
* `FoamCat.CautisLauda.copiesFunctor`: the 2-functor to the sum of copies.
* `FoamCat.CautisLauda.copiesFunctor_isIsomorphism`: it is an isomorphism.
-/

universe u v v' w w'

open CategoryTheory Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat.CautisLauda

variable {I : Type u} {X : Type v} {X' : Type v'} [AddCommGroup X] [AddCommGroup X'] {k : Type w}
  [CommRing k] {α : I → X} {h : I → X →+ ℤ} {α' : I → X'} {h' : I → X' →+ ℤ}

/-- Algebra maps commute with the inverse of a series. -/
theorem map_inverseCoeff {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
    (q : ℕ → A) (n : ℕ) : f (inverseCoeff q n) = inverseCoeff (fun b => f (q b)) n := by
  rw [← KLGraded.invSeries_one_eq_inverseCoeff (k := k),
    ← KLGraded.invSeries_one_eq_inverseCoeff (k := k), map_invSeries]

/-- A piece of a diagram with another weight on its right. -/
def moved (g : Piece I × X) (lam' : X') : Piece I × X' := (g.1, lam')

variable (lam : X) (lam' : X') (i j : I)

/-- The piece at the same place, with another weight. -/
@[simp]
theorem lift_layer (u v : List (Letter I)) (p : Piece I) :
    lift (act α') (moved (X := X)) lam' (layer k α lam u p v) = layer k α' lam' u p v := by
  simp [layer, moved]

/-- The sideways crossing with other weights. -/
@[simp]
theorem lift_crossEF : lift (act α') (moved (X := X)) lam' (crossEF k α lam i j) =
    crossEF k α' lam' i j := by
  simp [crossEF]

/-- The other sideways crossing with other weights. -/
@[simp]
theorem lift_crossFE : lift (act α') (moved (X := X)) lam' (crossFE k α lam i j) =
    crossFE k α' lam' i j := by
  simp [crossFE]

/-- The clockwise bubble with another weight. -/
@[simp]
theorem lift_cw (m : ℕ) : lift (act α') (moved (X := X)) lam' (cw k α lam i m) =
    cw k α' lam' i m := by
  simp [cw]

/-- The counterclockwise bubble with another weight. -/
@[simp]
theorem lift_ccw (m : ℕ) : lift (act α') (moved (X := X)) lam' (ccw k α lam i m) =
    ccw k α' lam' i m := by
  simp [ccw]

/-- The curl on the right of a strand with another weight. -/
@[simp]
theorem lift_curlRight : lift (act α') (moved (X := X)) lam' (curlRight k α lam i) =
    curlRight k α' lam' i := by
  simp [curlRight]

/-- The curl on the left of a strand with another weight. -/
@[simp]
theorem lift_curlLeft : lift (act α') (moved (X := X)) lam' (curlLeft k α lam i) =
    curlLeft k α' lam' i := by
  simp [curlLeft]

variable {lam lam'}

/-- The clockwise bubble of a degree, with a weight that has the same numbers. -/
theorem lift_cwDeg (hl : ∀ i, h i lam = h' i lam') (n : ℕ) :
    lift (act α') (moved (X := X)) lam' (cwDeg k α h lam i n) = cwDeg k α' h' lam' i n := by
  rw [cwDeg, cwDeg, hl]
  split_ifs
  · exact lift_cw ..
  · rw [map_inverseCoeff]
    simp

/-- The counterclockwise bubble of a degree, with a weight that has the same numbers. -/
theorem lift_ccwDeg (hl : ∀ i, h i lam = h' i lam') (n : ℕ) :
    lift (act α') (moved (X := X)) lam' (ccwDeg k α h lam i n) = ccwDeg k α' h' lam' i n := by
  rw [ccwDeg, ccwDeg, hl]
  split_ifs
  · exact lift_ccw ..
  · rw [map_inverseCoeff]
    simp

variable {t : I → I → kˣ}

/-- The relations hold with every weight that has the same numbers. -/
theorem Rel.lift (hC : ∀ i j, h i (α j) = h' i (α' j)) (hl : ∀ i, h i lam = h' i lam')
    {x y : List (Letter I)} {m n : PreCell k (Letter I) (Piece I × X)}
    (hr : Rel k α h t lam x y m n) :
    Rel k α' h' t lam' x y (PresentedBicategory.lift (act α') moved lam' m)
      (PresentedBicategory.lift (act α') moved lam' n) := by
  have hl' (i : I) : h i (lam + α i) = h' i (lam' + α' i) := by rw [map_add, map_add, hl, hC]
  cases hr with
  | zigzagE i => simpa using Rel.zigzagE i
  | zigzagF i => simpa using Rel.zigzagF i
  | zagzigE i => simpa using Rel.zagzigE i
  | zagzigF i => simpa using Rel.zagzigF i
  | dotF_left i => simpa using Rel.dotF_left i
  | dotF_right i => simpa using Rel.dotF_right i
  | crossF_left i j =>
    simpa [Units.smul_def] using Rel.crossF_left (α := α') (h := h') (t := t) (lam := lam') i j
  | crossF_right i j =>
    simpa [Units.smul_def] using Rel.crossF_right (α := α') (h := h') (t := t) (lam := lam') i j
  | double_self i => simpa using Rel.double_self i
  | dot_cross_self i => simpa using Rel.dot_cross_self i
  | cross_dot_self i => simpa using Rel.cross_dot_self i
  | double_far i j hij ha => simpa using Rel.double_far i j hij (hC i j ▸ ha)
  | double_near i j hij ha =>
    simpa [Units.smul_def] using Rel.double_near (t := t) (lam := lam') i j hij (hC i j ▸ ha)
  | dot_cross i j hij => simpa using Rel.dot_cross i j hij
  | cross_dot i j hij => simpa using Rel.cross_dot i j hij
  | braid i j l hij => simpa using Rel.braid i j l (hC i j ▸ hij)
  | braid_near i j hij => simpa using Rel.braid_near i j (hC i j ▸ hij)
  | mixedEF i j hij => simpa using Rel.mixedEF i j hij
  | mixedFE i j hij => simpa using Rel.mixedFE i j hij
  | cw_neg i m hm => simpa using Rel.cw_neg i m (hl i ▸ hm)
  | cw_zero i m hm => simpa using Rel.cw_zero i m (hl i ▸ hm)
  | ccw_neg i m hm => simpa using Rel.ccw_neg i m (hl i ▸ hm)
  | ccw_zero i m hm => simpa using Rel.ccw_zero i m (hl i ▸ hm)
  | curl_right_pos i hi => simpa using Rel.curl_right_pos i (hl i ▸ hi)
  | curl_right_zero i hi => simpa using Rel.curl_right_zero i (hl i ▸ hi)
  | curl_left_neg i hi => simpa using Rel.curl_left_neg i (hl' i ▸ hi)
  | curl_left_zero i hi => simpa using Rel.curl_left_zero i (hl' i ▸ hi)
  | idEF i => simpa [hl, lift_ccwDeg _ hl] using Rel.idEF (t := t) (lam := lam') i
  | idFE i => simpa [hl, lift_cwDeg _ hl] using Rel.idFE (t := t) (lam := lam') i

/-- The two words of a piece reach the same weight. -/
theorem Piece.wordAct_dom_eq (p : Piece I) (lam : X) :
    wordAct (act α) p.dom lam = wordAct (act α) p.cod lam := by
  cases p <;> simp [Piece.dom, Piece.cod, wordAct, act] <;> abel

/-- A relation with another weight is a relation. -/
theorem lift_mem_ideal (hC : ∀ i j, h i (α j) = h' i (α' j)) (hl : ∀ i, h i lam = h' i lam')
    {x y : List (Letter I)} {ρ : PreCell k (Letter I) (Piece I × X)}
    (hρ : ∃ m n, Rel k α h t lam x y m n ∧ ρ = m - n)
    (hc : ρ ∈ cells k (act α) Prod.snd (fun g => g.1.dom) (fun g => g.1.cod) lam x y) :
    PresentedBicategory.lift (act α') moved lam' ρ ∈
      ideal k (act α') Prod.snd (fun g => g.1.dom) (fun g => g.1.cod)
        (fun lam x y => {ρ | ∃ m n, Rel k α' h' t lam x y m n ∧ ρ = m - n}) lam' x y := by
  have hc' := lift_mem_cells (act' := act α') (γ := moved (X := X)) (reg' := Prod.snd)
    (dom' := fun g : Piece I × X' => g.1.dom) (cod' := fun g => g.1.cod) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun g => g.1.wordAct_dom_eq) lam' hc
  obtain ⟨m, n, hr, rfl⟩ := hρ
  exact mem_ideal_of_mem ⟨_, _, hr.lift hC hl, map_sub _ m n⟩ hc'

/-- Weights with the same numbers can be exchanged. -/
theorem isReplacement (hC : ∀ i j, h i (α j) = h' i (α' j)) {P : X → X' → Prop}
    (hP : ∀ l b b', P b b' → P (act α l b) (act α' l b'))
    (hP' : ∀ b b', P b b' → ∀ i, h i b = h' i b') :
    IsReplacement (k := k) (act α) Prod.snd (fun g : Piece I × X => g.1.dom) (fun g => g.1.cod)
      (fun lam x y => {ρ | ∃ m n, Rel k α h t lam x y m n ∧ ρ = m - n}) (act α') Prod.snd
      (fun g => g.1.dom) (fun g => g.1.cod)
      (fun lam x y => {ρ | ∃ m n, Rel k α' h' t lam x y m n ∧ ρ = m - n}) moved P where
  reg_eq _ _ := rfl
  dom_eq _ _ := rfl
  cod_eq _ _ := rfl
  target_eq g := g.1.wordAct_dom_eq
  act_rel := hP
  map_rel _ _ _ _ _ hb hρ hc := lift_mem_ideal hC (hP' _ _ hb) hρ hc

section Functor

variable {π : X →+ X'} (hπ : ∀ i, π (α i) = α' i) (hh : ∀ i lam, h i lam = h' i (π lam))
  {N : Type w'} {n : X → N} (hn : ∀ l a, n (act α l a) = n a)

include hπ in
/-- The map of weights respects the letters. -/
theorem map_act (l : Letter I) (lam : X) : π (act α l lam) = act α' l (π lam) := by
  rw [act, act, map_add, map_zsmul, hπ]

/-- The 2-functor from the diagrams over the first weights to the sum of copies of those over the
second. -/
def copiesFunctor : StrictPseudofunctor (Diagrams k α h t)
    (Copies n fun lam => (mk (π lam) : Diagrams k α' h' t)) :=
  toCopies (isReplacement (fun i j => by rw [hh, hπ])
    (fun l b b' e => e ▸ map_act hπ l b) fun b b' e i => e ▸ hh i b) hn

/-- The 2-functor is linear on 2-morphisms. -/
theorem copiesFunctor_map₂_smul_add {a b : Diagrams k α h t} {f g : a ⟶ b} (r : k) (η θ : f ⟶ g) :
    (copiesFunctor hπ hh hn).map₂ (r • η + θ) =
      r • (copiesFunctor hπ hh hn).map₂ η + (copiesFunctor hπ hh hn).map₂ θ :=
  toCopies_map₂_smul_add _ hn r η θ

/-- The 2-functor preserves degrees. -/
theorem copiesFunctor_map₂_mem_deg (hα : IsSimplyLaced α h) (hα' : IsSimplyLaced α' h')
    {a b : Diagrams k α h t} {f g : a ⟶ b} {η : f ⟶ g} {d : ℤ}
    (hη : η ∈ (grading t hα).deg f g d) :
    (copiesFunctor hπ hh hn).map₂ η ∈ (grading t hα').deg ((copiesFunctor hπ hh hn).map f).hom
      ((copiesFunctor hπ hh hn).map g).hom d :=
  toCopies_map₂_mem_deg _ hn _ _ (fun g => by
    obtain ⟨p, lam⟩ := g
    cases p <;> simp [moved, deg, hh, hπ]) hη

/-- If a weight is determined by the index of its copy and its image, the 2-functor is an
isomorphism. -/
theorem copiesFunctor_isIsomorphism (hi : ∀ a b, n a = n b → π a = π b → a = b) :
    (copiesFunctor (k := k) (t := t) hπ hh hn).IsIsomorphism :=
  toCopies_isIsomorphism _ hn (γ' := moved)
    (isReplacement (fun i j => by rw [hh, hπ]) (fun l b b' e => e ▸ map_act hπ l b')
      fun b b' e i => e ▸ (hh i b').symm)
    (fun _ _ => rfl) (fun _ _ => rfl) hi

end Functor

end FoamCat.CautisLauda
