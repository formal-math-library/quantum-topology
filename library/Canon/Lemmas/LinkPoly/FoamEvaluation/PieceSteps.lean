/-
Steps of one pigment between webs on pieces.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceColouring

/-!
# Steps on pieces

A slab foam between two webs on pieces is a step of one pigment when its colourings are the
changes of colourings on pieces by one pigment.  Then an entry of its colour matrix is not zero
exactly at such a change between fillable colourings, and its square is a product of powers of
differences of variables times the quotient of the numbers of the two ends.  The membrane of a
step at a crossing and the step round a cycle of thickness one are of this kind.

* `GlFoam.DrawnDiagram.IsPieceStep`: the property.
* `GlFoam.DrawnDiagram.IsPieceStep.colourMatrix_ne_zero_iff`: the entries that are not zero.
* `GlFoam.DrawnDiagram.IsPieceStep.exists_sq`: their squares.
* `GlFoam.int_sq_eq_one`: an integer whose square is a product of powers of differences.
-/

namespace GlFoam

open Triangulation

variable {N : ℕ}

/-- A product of integral powers of the differences `x_i - x_j`, `i < j`. -/
def IsDiagonalPower (u : FractionRing (MvPolynomial (Fin N) ℤ)) : Prop :=
  ∃ e : Fin N × Fin N → ℤ, u = ∏ p ∈ pigmentPairs N, algebraMap (MvPolynomial (Fin N) ℤ) _
    (MvPolynomial.X p.1 - MvPolynomial.X p.2) ^ e p

/-- A product of two such products. -/
theorem IsDiagonalPower.mul {u v : FractionRing (MvPolynomial (Fin N) ℤ)}
    (hu : IsDiagonalPower u) (hv : IsDiagonalPower v) : IsDiagonalPower (u * v) := by
  obtain ⟨e, rfl⟩ := hu
  obtain ⟨f, rfl⟩ := hv
  refine ⟨e + f, ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Pi.add_apply, zpow_add₀ (algebraMap_X_sub_X_ne_zero (Finset.mem_filter.1 hp).2.ne)]

/-- The square weight is such a product. -/
theorem isDiagonalPower_squareWeight {α : Type} [DecidableEq α] {F : Foam α}
    (c : Colouring N F) : IsDiagonalPower c.squareWeight :=
  ⟨_, rfl⟩

/-- The differences stay non-zero modulo a prime, so an integer whose square is a product of their
powers has no prime factor. -/
theorem int_sq_eq_one {z : ℤ} (hz : z ≠ 0)
    (h : IsDiagonalPower ((z : FractionRing (MvPolynomial (Fin N) ℤ)) ^ 2)) : z ^ 2 = 1 := by
  obtain ⟨e, he⟩ := h
  set f : Fin N × Fin N → MvPolynomial (Fin N) ℤ := fun p =>
    MvPolynomial.X p.1 - MvPolynomial.X p.2
  have hpoly : MvPolynomial.C (z ^ 2) * ∏ p ∈ pigmentPairs N, f p ^ (-e p).toNat =
      ∏ p ∈ pigmentPairs N, f p ^ (e p).toNat := by
    refine IsFractionRing.injective (MvPolynomial (Fin N) ℤ)
      (FractionRing (MvPolynomial (Fin N) ℤ)) ?_
    rw [map_mul, eq_intCast MvPolynomial.C (z ^ 2), map_intCast, Int.cast_pow, he]
    simp only [map_prod, map_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ (algebraMap_X_sub_X_ne_zero (Finset.mem_filter.1 hp).2.ne)]
    congr 1
    omega
  by_contra hne
  have hu : z.natAbs ≠ 1 := fun h1 => hne (by
    rcases Int.natAbs_eq_iff.1 h1 with rfl | rfl <;> norm_num)
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hu
  have : Fact p.Prime := ⟨hp⟩
  have h0 := congrArg (MvPolynomial.map (Int.castRingHom (ZMod p))) hpoly
  rw [map_mul, MvPolynomial.map_C, eq_intCast (Int.castRingHom (ZMod p)), Int.cast_pow,
    (ZMod.intCast_zmod_eq_zero_iff_dvd z p).2 (Int.natCast_dvd.2 hdvd), zero_pow two_ne_zero,
    map_zero, zero_mul] at h0
  simp only [f, map_prod, map_pow, map_sub, MvPolynomial.map_X] at h0
  refine Finset.prod_ne_zero_iff.2 (fun x hx => pow_ne_zero _ ?_) h0.symm
  exact sub_ne_zero.2 fun hxx => (Finset.mem_filter.1 hx).2.ne (MvPolynomial.X_injective hxx)

namespace DrawnDiagram

variable {D : DrawnDiagram} {r r' : D.State} {g g' : D.Piece → ℕ} {a : Fin N}

open Classical in
/-- The flows of a pigment in a web on pieces are those of the pieces that carry it. -/
theorem pigmentFlow_pieceWeb (hg : D.IsThinning r g)
    (γ : Fin (D.pieceWeb hg).numEdges → Finset (Fin N)) (i : Fin N) (p q : ℝ × ℝ) :
    (D.pieceWeb hg).pigmentFlow γ i p q =
      ∑ x, (if i ∈ D.webColour g γ x then (1 : ℤ) else 0) * D.pieceSign x p q := by
  rw [← sum_supportAt (g := g) (fun x =>
    (if i ∈ D.webColour g γ x then (1 : ℤ) else 0) * D.pieceSign x p q) fun x hx => by
      simp [webColour_of_absent (g := g) γ hx]]
  simp only [pieceSign, mul_sub, Finset.sum_sub_distrib, PlaneWeb.pigmentFlow, Finset.sum_filter]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;>
    simp only [mul_ite, mul_one, mul_zero] <;>
    rw [show D.webColour g γ (D.supportAt g e) = γ e from webColour_supportAt γ e] <;> rfl

/-- A piece that cannot be present has no thickness. -/
theorem IsThinning.of_not_valid (hg : D.IsThinning r g) {x : D.Piece}
    (hx : ¬ D.IsValidPiece x) : g x = 0 :=
  hg.vanish x (D.pieceThickness_of_not_valid hx)

open Classical in
/-- Round a cycle of thickness one the flows change as the thicknesses do on the pieces. -/
theorem isPigmentStep_iff (hg : D.IsThinning r g) (hg' : D.IsThinning r' g') {n : ℕ} [NeZero n]
    {P : Fin n → ℝ × ℝ} {left : Bool} (h : IsCycleStep (D.pieceWeb hg) (D.pieceWeb hg') 1 P left)
    (γ : Fin (D.pieceWeb hg).numEdges → Finset (Fin N))
    (γ' : Fin (D.pieceWeb hg').numEdges → Finset (Fin N)) :
    IsPigmentStep γ γ' {a} P ↔
      D.IsPigmentChange a g g' (D.webColour g γ) (D.webColour g' γ') := by
  have hturn : ∀ p q, polygonTurns P p q = ∑ x, ((g' x : ℤ) - g x) * D.pieceSign x p q := by
    intro p q
    have e := h.step p q
    rw [netFlow_pieceWeb, netFlow_pieceWeb, Nat.cast_one, one_mul] at e
    rw [polygonTurns, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    simp only [pieceSign, sub_mul, Finset.sum_sub_distrib]
    exact eq_sub_iff_add_eq'.2 e.symm
  constructor
  · intro hs x i
    by_cases hx : D.IsValidPiece x
    · have e := hs i (D.pieceTail x) (D.pieceHead x)
      rw [pigmentFlow_pieceWeb hg', pigmentFlow_pieceWeb hg, hturn,
        D.sum_pieceSign (fun y hy => by
          simp [webColour_of_absent (g := g') γ' (hg'.of_not_valid hy)]) hx,
        D.sum_pieceSign (fun y hy => by
          simp [webColour_of_absent (g := g) γ (hg.of_not_valid hy)]) hx,
        D.sum_pieceSign (fun y hy => by simp [hg'.of_not_valid hy, hg.of_not_valid hy]) hx] at e
      refine e.trans ?_
      by_cases hi : a = i
      · simp [hi]
      · simp [hi, Ne.symm hi]
    · simp [webColour_of_absent (g := g) γ (hg.of_not_valid hx),
        webColour_of_absent (g := g') γ' (hg'.of_not_valid hx), hg'.of_not_valid hx,
        hg.of_not_valid hx]
  · intro hs i p q
    rw [pigmentFlow_pieceWeb hg', pigmentFlow_pieceWeb hg]
    by_cases hi : a = i
    · rw [if_pos (by simp [hi]), hturn, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hs x i, if_pos hi, add_mul]
    · rw [if_neg (by simp [Ne.symm hi]), add_zero]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hs x i, if_neg hi, add_zero]

open Classical in
/-- The colourings of the slab foam are the changes of colourings on pieces by one pigment. -/
structure IsPieceStep (N : ℕ) {hg : D.IsThinning r g} {hg' : D.IsThinning r' g'}
    (W : SlabFoam (D.pieceWeb hg) (D.pieceWeb hg')) : Prop where
  /-- A colouring changes the pigments by one. -/
  change : ∀ c : Colouring N W.toFoam, ∃ a, D.IsPigmentChange a g g'
    (D.webColour g (W.bottomPigments c)) (D.webColour g' (W.topPigments c))
  /-- Every change is coloured. -/
  exists_colouring : ∀ γ γ', (D.pieceWeb hg).IsColouring γ → (D.pieceWeb hg').IsColouring γ' →
    ∀ a : Fin N, D.IsPigmentChange a g g' (D.webColour g γ) (D.webColour g' γ') →
      ∃ c : Colouring N W.toFoam, W.bottomPigments c = γ ∧ W.topPigments c = γ'
  /-- The colourings of the two webs determine that of the foam. -/
  ext : ∀ c c' : Colouring N W.toFoam, W.bottomPigments c = W.bottomPigments c' →
    W.topPigments c = W.topPigments c' → c = c'
  /-- There are no decorations. -/
  numerator : ∀ c : Colouring N W.toFoam, W.numerator c = 1

namespace IsPieceStep

variable {hg : D.IsThinning r g} {hg' : D.IsThinning r' g'}
  {W : SlabFoam (D.pieceWeb hg) (D.pieceWeb hg')}
  {γ : Fin (D.pieceWeb hg).numEdges → Finset (Fin N)}
  {γ' : Fin (D.pieceWeb hg').numEdges → Finset (Fin N)}

/-- The entry at the ends of a colouring. -/
theorem colourMatrix_eq (hW : IsPieceStep N W) (c : Colouring N W.toFoam) :
    SlabFoam.colourMatrix N W (W.bottomPigments c) (W.topPigments c) =
      SlabFoam.transferWeight W c := by
  classical
  refine (Finset.sum_eq_single (M := FractionRing (MvPolynomial (Fin N) ℤ)) c ?_ ?_).trans ?_
  · intro c' hc' hne
    obtain ⟨-, hb, ht⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hc'
    exact absurd (hW.ext _ _ hb ht) hne
  · intro hc
    exact absurd ((@Finset.mem_filter _ _ (_) _ _).2 ⟨@Finset.mem_univ _ (_) _, rfl, rfl⟩) hc
  · rw [hW.numerator c, map_one, one_mul]

/-- An entry without a change vanishes. -/
theorem exists_of_ne_zero (hW : IsPieceStep N W)
    (hne : SlabFoam.colourMatrix N W γ γ' ≠ 0) :
    (D.pieceWeb hg).IsColouring γ ∧ (D.pieceWeb hg').IsColouring γ' ∧
      ∃ a, D.IsPigmentChange a g g' (D.webColour g γ) (D.webColour g' γ') := by
  classical
  obtain ⟨c, hc, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.1 hc).2
  exact ⟨W.isColouring_bottomPigments c, W.isColouring_topPigments c, hW.change c⟩

/-- **The entries that are not zero.** -/
theorem colourMatrix_ne_zero_iff (hW : IsPieceStep N W)
    (hb : FoamBetween.IsFillable γ) (ht : FoamBetween.IsFillable γ') :
    SlabFoam.colourMatrix N W γ γ' ≠ 0 ↔
      (D.pieceWeb hg).IsColouring γ ∧ (D.pieceWeb hg').IsColouring γ' ∧
        ∃ a, D.IsPigmentChange a g g' (D.webColour g γ) (D.webColour g' γ') := by
  refine ⟨hW.exists_of_ne_zero, fun ⟨hγ, hγ', a, ha⟩ => ?_⟩
  obtain ⟨c, rfl, rfl⟩ := hW.exists_colouring γ γ' hγ hγ' a ha
  rw [hW.colourMatrix_eq]
  exact SlabFoam.transferWeight_ne_zero W c hb ht

/-- **The squares of the entries.** -/
theorem exists_sq (hW : IsPieceStep N W) (hb : FoamBetween.IsFillable γ)
    (ht : FoamBetween.IsFillable γ') (hne : SlabFoam.colourMatrix N W γ γ' ≠ 0) :
    ∃ u, IsDiagonalPower u ∧ SlabFoam.colourMatrix N W γ γ' ^ 2 * FoamBetween.webSquare γ =
      u * FoamBetween.webSquare γ' := by
  obtain ⟨hγ, hγ', a, ha⟩ := hW.exists_of_ne_zero hne
  obtain ⟨c, rfl, rfl⟩ := hW.exists_colouring γ γ' hγ hγ' a ha
  rw [hW.colourMatrix_eq]
  exact ⟨_, isDiagonalPower_squareWeight c, SlabFoam.transferWeight_sq W c hb ht⟩

end IsPieceStep

/-- **A cycle step of thickness one** without decoration. -/
theorem isPieceStep_slab (hg : D.IsThinning r g) (hg' : D.IsThinning r' g') {n : ℕ} [NeZero n]
    {P : Fin n → ℝ × ℝ} {left : Bool} (h : IsCycleStep (D.pieceWeb hg) (D.pieceWeb hg') 1 P left) :
    IsPieceStep N (h.slab 1) where
  change c := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (h.card_membrane c)
    refine ⟨a, (isPigmentStep_iff hg hg' h _ _).1 ?_⟩
    have := h.isPigmentStep 1 c
    rwa [ha] at this
  exists_colouring γ γ' hγ hγ' a ha := by
    obtain ⟨c, hb, ht, -⟩ := h.exists_colouring 1 hγ hγ' (Finset.card_singleton a)
      ((isPigmentStep_iff hg hg' h γ γ').2 ha)
    exact ⟨c, hb, ht⟩
  ext _ _ hb ht := h.colouring_ext 1 hb ht
  numerator c := (h.numerator_slab 1 c).trans (map_one _)

open Classical in
/-- **The membrane of a step at a crossing.** -/
theorem isPieceStep_membrane {P : Fin 4 → ℝ × ℝ}
    (hs : IsSquareStep (D.resolution r) (D.resolution r') P) {x : D.Piece}
    (hx : D.pieceThickness r' x ≠ D.pieceThickness r x) :
    IsPieceStep (hg := D.isThinning_pieceThickness r) (hg' := D.isThinning_pieceThickness r') N
      (FoamBetween.membrane hs).toSlab where
  change c := by
    obtain ⟨a, ha⟩ := exists_membranePigment hs c
    refine ⟨a, ?_⟩
    erw [webColour_pieceThickness, webColour_pieceThickness]
    exact D.isColourStep_of_membrane c ha
  exists_colouring γ γ' hγ hγ' a ha := by
    erw [webColour_pieceThickness, webColour_pieceThickness] at ha
    obtain ⟨c, hb, ht, -⟩ := D.exists_stepColouring (hs := hs) hγ hγ' ha
    exact ⟨c, hb, ht⟩
  ext c c' hb ht := by
    obtain ⟨a, ha⟩ := exists_membranePigment hs c
    obtain ⟨b, hb'⟩ := exists_membranePigment hs c'
    refine membraneColouring_ext hs hb ht ?_
    have s := D.isColourStep_of_membrane c ha x a
    have s' := D.isColourStep_of_membrane c' hb' x a
    have eb : (FoamBetween.membrane hs).bottomPigments c =
      (FoamBetween.membrane hs).bottomPigments c' := hb
    have et : (FoamBetween.membrane hs).topPigments c =
      (FoamBetween.membrane hs).topPigments c' := ht
    rw [ha, hb', Finset.singleton_inj]
    rw [if_pos rfl, eb, et] at s
    by_contra hab
    rw [if_neg (Ne.symm hab), add_zero] at s'
    omega
  numerator c := numerator_membrane hs c

end DrawnDiagram

end GlFoam
