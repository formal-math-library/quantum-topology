/-
Lemmas only: exactness on both sides of a layered chain of squares gives the greatest grading.
-/
import Canon.Lemmas.Grid.CubicalTiles.LayeredSquares
import Canon.Lemmas.Grid.CubicalTiles.NegativeSide

/-!
# Exactness on both sides of layered squares

Signed squares in a box are *exact on the negative side* (`Grid.Cubical.IsExactSide`) if round
every odd vertex each cube reaches a negative side without crossing a square, and a function on
the squares of the box that is round every odd vertex the coboundary of a function on the cubes, the squares of
the chain seen from their negative side only, is one globally.  Both for the signs of a layered
chain and for the opposite ones this makes the two counts of states nonzero, so the chain gives
the greatest grading of nonzero hat homology of its knot
(`Grid.Cubical.Records.isGreatest_nontrivial_gridHomology_of_isExactSide`).
-/

open scoped DirectSum Manifold

namespace Grid.Cubical

variable {ι : Type*}

/-- The squares `sq` with signs `τ` are exact on their negative side in the box. -/
def IsExactSide (lo hi : Vertex) (sq : ι → Square) (τ : ι → ℤˣ) : Prop :=
  ∀ neg : Square → Bool, (∀ t, neg (sq t) = (sq t).negSide (τ t)) →
    (∀ t v c, (sq t).IsRowEnd v → IsBoxCube lo hi c → HasCorner c v →
      ∃ t', (sq t').IsRowEnd v ∧ Relation.ReflTransGen (Joined lo hi (Set.range sq) v) c
        ((sq t').cubeOn (neg (sq t')))) ∧
    ∀ A : Square → ℚ,
      (∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
        IsCubeCoboundary lo hi (Set.range sq) neg A u fun s => s.IsRowEnd b) →
      ∃ G : Vertex → ℚ, IsCubeCoboundary lo hi (Set.range sq) neg A G fun _ => True

variable [Fintype ι] {n : ℕ} {cols rows : Fin n → Vertex} {G : Diagram n} {S : Finset Vertex}
  {next : Equiv.Perm Vertex} {sq : ι → Square} {τ : ι → ℤˣ} {a : ι → ℤ} {lev : ι → ℕ}
  {lo hi : Vertex} {T : ι → RectB n} {σ : ι → ℤˣ}

/-- The sign of the tile of an oriented square is minus the sign times the corner sign. -/
theorem Square.sign_eq_of_cornerChain {s : Square} {T₀ : RectB n} {τ₀ σ₀ : ℤˣ}
    (hT : s.IsTileOf cols rows T₀) (h : IsStraightened cols rows) (hp : IsBipartite cols rows)
    (hσ : ∀ p, (σ₀ : ℤ) * cornerChain T₀ p = -((τ₀ : ℤ) * s.boundary (cols p.1) (rows p.2))) :
    (σ₀ : ℤ) = -((τ₀ : ℤ) * s.cornerSign) := by
  set p : Fin n × Fin n := (T₀.left, T₀.bottom)
  have h₁ := hT.cornerChain_eq h hp p
  have h₂ : cornerChain T₀ p = 1 := by
    simp [cornerChain, cornerSum, p, T₀.left_ne_right.symm, T₀.bottom_ne_top.symm]
  have h₃ := hσ p
  rw [h₂] at h₁ h₃
  have hcs : s.cornerSign = 1 ∨ s.cornerSign = -1 := by
    rcases s.sideSign_eq with e | e <;> cases hpl : s.plane <;>
      simp [cornerSign, Plane.orientation, e, hpl]
  rcases hcs with e | e <;> rw [e] at h₁ ⊢
  · rw [show s.boundary (cols p.1) (rows p.2) = 1 by linarith] at h₃
    linarith
  · rw [show s.boundary (cols p.1) (rows p.2) = -1 by linarith] at h₃
    linarith

open Classical in
/-- Exactness on the negative side makes the count of top states nonzero. -/
theorem Records.sum_sign_ne_zero_of_isExactSide (h : Records G cols rows S next)
    (hsq : Function.Injective sq) (hlt : lo.x < hi.x ∧ lo.y < hi.y ∧ lo.z < hi.z)
    (hbox : ∀ v ∈ S, v ∈ box lo hi) (hinner : ∀ t, (sq t).IsInner lo hi)
    (hused : ∀ v ∈ S, v.level % 2 = 1 → ∃ t, (sq t).IsRowEnd v)
    (hT : ∀ t, (sq t).IsTileOf cols rows (T t))
    (hσ : ∀ t p, (σ t : ℤ) * cornerChain (T t) p =
      -((τ t : ℤ) * (sq t).boundary (cols p.1) (rows p.2)))
    (hside : IsExactSide lo hi sq τ) :
    ∑ x ∈ Finset.univ.filter (fun x => x ∈ topStates T σ Set.univ),
      (Equiv.Perm.sign x : ℤ) ≠ 0 := by
  set neg : Square → Bool := Function.extend sq (fun t => (sq t).negSide (τ t)) fun _ => false
  have hneg : ∀ t, neg (sq t) = (sq t).negSide (τ t) := fun t => hsq.extend_apply _ _ t
  obtain ⟨hsector, hexact⟩ := hside neg hneg
  set P := Finset.univ.filter fun t => σ t = 1 with hP
  have hdet := det_bordered_ne_zero_of_cubes h.straightened h.bipartite hT hsq P hlt hinner
    (fun i => hbox _ ((h.mem_iff _).2 (Or.inl ⟨i, rfl⟩)))
    (fun i => hbox _ ((h.mem_iff _).2 (Or.inr ⟨i, rfl⟩)))
    (fun j => hused _ ((h.mem_iff _).2 (Or.inr ⟨j, rfl⟩)) (h.bipartite.rows_level j)) neg
    (fun t => by
      rw [hneg, Square.corrected_negSide, ← (sq t).sign_eq_of_cornerChain (hT t) h.straightened
        h.bipartite (hσ t)]
      simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        Units.val_eq_one])
    hsector hexact
  have e := sum_sign_squares_eq_det h.straightened hT hsq P
  intro h0
  refine mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0)) hdet (e.symm.trans (Eq.trans ?_ h0))
  refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp [topStates, hP]

open Classical in
/-- **The greatest grading from exactness on both sides.**  A layered chain of distinct squares on
a curve recorded by a diagram `G` of the knot, with `R` squares of level `0` and
`R - n + 1 = 2 g`, exact on both sides in a box, makes `g` the greatest Alexander grading of
nonzero hat homology of every diagram of the knot. -/
theorem Records.isGreatest_nontrivial_gridHomology_of_isExactSide
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : G.Presents K) (h : Records G cols rows S next) (hcv : IsCurve S next)
    (hc : IsLayeredChain S next sq τ a lev) {g : ℤ}
    (hg : ((Finset.univ.filter fun t => lev t = 0).card : ℤ) - n + 1 = 2 * g)
    (hsq : Function.Injective sq) (hlt : lo.x < hi.x ∧ lo.y < hi.y ∧ lo.z < hi.z)
    (hbox : ∀ v ∈ S, v ∈ box lo hi) (hinner : ∀ t, (sq t).IsInner lo hi)
    (hused : ∀ v ∈ S, v.level % 2 = 1 → ∃ t, (sq t).IsRowEnd v)
    (hneg : IsExactSide lo hi sq τ) (hpos : IsExactSide lo hi sq fun t => -τ t)
    {m : ℕ} (G' : Diagram m) (hK' : G'.Presents K) (S' : SignAssignment m) (i : Fin m) :
    IsGreatest {t : ℤ | Nontrivial (⨁ d : ℤ, G'.gridHomology ℤ S'.sign {i} d fun _ => (t : ℚ))}
      g :=
  h.isGreatest_nontrivial_gridHomology hK hcv hc hg
    (fun _ _ hT hσ => ⟨h.sum_sign_ne_zero_of_isExactSide hsq hlt hbox hinner hused hT hσ hneg,
      h.sum_sign_ne_zero_of_isExactSide hsq hlt hbox hinner hused hT
        (fun t p => by simp only [Units.val_neg, neg_mul, hσ t p]) hpos⟩)
    G' hK' S' i

end Grid.Cubical
