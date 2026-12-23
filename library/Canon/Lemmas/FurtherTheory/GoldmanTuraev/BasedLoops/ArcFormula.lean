/-
The crossings of two plane loops at base points to the right of the rays.
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.ArcCrossings
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.ArcWords
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.BasedWords

/-!
# Crossings of two based plane loops

The sum over the crossings of two loops of the plane without the feet, at two base points to the
right of all rays, of the sign times the two loops that join them there is minus the double
bracket of their words.

## Main result

* `FurtherTheory.GoldmanTuraev.sum_arc_crossings`.
-/

open Set Filter Topology
open FreeGroup (mk)
open Diagram (planeDet)

noncomputable section

namespace FurtherTheory.GoldmanTuraev

open _root_.GoldmanTuraev _root_.GoldmanTuraev.Gap

variable {n : ℕ} {R : Rays n}

/-- A loop of the plane without the feet at a base point, on the unit interval, differentiable
inside and nowhere vertical on the rays. -/
structure IsArc (R : Rays n) (o : EuclideanSpace ℝ (Fin 2)) (X X' : ℝ → EuclideanSpace ℝ (Fin 2)) :
    Prop where
  continuous : Continuous X
  hasDerivAt : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt X (X' t) t
  mem_space : ∀ t, X t ∈ R.space
  zero : X 0 = o
  one : X 1 = o
  fst_ne_zero : ∀ t ∈ Ioo (0 : ℝ) 1, X t ∉ R.slit → X' t 0 ≠ 0

/-- A differentiable loop which meets no ray is an arc, whatever its directions. -/
theorem IsArc.of_mem_slit {X X' : ℝ → EuclideanSpace ℝ (Fin 2)} {o : EuclideanSpace ℝ (Fin 2)}
    (hc : Continuous X) (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt X (X' t) t)
    (hslit : ∀ t, X t ∈ R.slit) (h₀ : X 0 = o) (h₁ : X 1 = o) : IsArc R o X X' :=
  ⟨hc, hd, fun t => R.slit_subset_space (hslit t), h₀, h₁, fun t _ ht => absurd (hslit t) ht⟩

/-- So is the constant loop at a point on no ray. -/
theorem isArc_const {o : EuclideanSpace ℝ (Fin 2)} (ho : o ∈ R.slit) :
    IsArc R o (fun _ => o) 0 :=
  .of_mem_slit continuous_const (fun t _ => hasDerivAt_const t o) (fun _ => ho) rfl rfl

/-- The end at which a piece starts. -/
def pieceStart (w : List (Letter n)) : ℕ → Option (Letter n)
  | 0 => none
  | i + 1 => w[i]?

/-- The end at which a piece stops. -/
def pieceLast (w : List (Letter n)) (i : ℕ) : Option (Letter n) := w[i]?.map fun l => (l.1, !l.2)

variable {X X' Y Y' : ℝ → EuclideanSpace ℝ (Fin 2)} {o o' : EuclideanSpace ℝ (Fin 2)}

/-- The ends of the pieces of an arc. -/
theorem isPieceEnd_piece (hX : IsArc R o X X') {w : List (Letter n)} (c : ArcCrossings R X w)
    {i : ℕ} (hi : i ≤ w.length) :
    IsPieceEnd R X o (c.time i) (𝓝[>] c.time i) (pieceStart w i) ∧
      IsPieceEnd R X o (c.time (i + 1)) (𝓝[<] c.time (i + 1)) (pieceLast w i) := by
  constructor
  · cases i with
    | zero => exact c.time_zero ▸ hX.zero
    | succ i =>
      rw [pieceStart, List.getElem?_eq_getElem hi]
      have h := c.crossesAt i hi
      exact ⟨h.1, h.2.1, eventually_onSide_right h⟩
  · rcases hi.eq_or_lt with rfl | hi
    · rw [pieceLast, List.getElem?_eq_none le_rfl]
      exact c.time_last ▸ hX.one
    · rw [pieceLast, List.getElem?_eq_getElem hi]
      have h := c.crossesAt i hi
      exact ⟨h.1, h.2.1, eventually_onSide_left h⟩

/-- The places of the ends of the pieces. -/
theorem endPlace_piece (o : ℤ × ℝ) (h : ℕ → ℝ) (w : List (Letter n)) :
    (∀ i (hi : i < w.length), endPlace o (h (i + 1)) (pieceStart w (i + 1)) =
      (Gap.exit w[i], h (i + 1))) ∧
    (∀ x, endPlace o x (pieceLast w w.length) = o) ∧
    ∀ i (hi : i < w.length), endPlace o (h (i + 1)) (pieceLast w i) =
      (Gap.entry w[i], h (i + 1)) := by
  refine ⟨fun i hi => ?_, fun x => ?_, fun i hi => ?_⟩
  · rw [pieceStart, List.getElem?_eq_getElem hi]
    rfl
  · rw [pieceLast, List.getElem?_eq_none le_rfl]
    rfl
  · rw [pieceLast, List.getElem?_eq_getElem hi, entry_eq_exit]
    rfl

variable (K : Type*) [Field K] [CharZero K]

/-- **The crossings of two based plane loops** are minus the double bracket of their words. -/
theorem sum_arc_crossings (hX : IsArc R o X X') (hY : IsArc R o' Y Y')
    (hfoot : ∀ k, R.foot k 0 < o' 0) (hoo : o' 0 < o 0)
    (hXup : ∀ s, ¬IsUp (X s - o')) (hYup : ∀ t, ¬IsUp (Y t - o))
    (hcross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, X s = Y t →
      s ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1 ∧ X s ∈ R.slit ∧ planeDet (X' s) (Y' t) ≠ 0)
    (S : Finset (ℝ × ℝ))
    (hS : ∀ z, z ∈ S ↔ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ X z.1 = Y z.2)
    (f g : C(ℝ, R.space)) (hf : ∀ t, (f t).1 = X t) (hg : ∀ t, (g t).1 = Y t) :
    ∃ w v : FreeGroup (Fin n), R.hol f 0 1 = R.toPi w ∧ R.hol g 0 1 = R.toPi v ∧
      ∑ z ∈ S, Finsupp.single (R.hol g 0 z.2 * R.hol f z.1 1, R.hol f 0 z.1 * R.hol g z.2 1)
        ((SignType.sign (planeDet (X' z.1) (Y' z.2)) : ℤ) : K) =
      -Finsupp.mapDomain (Prod.map R.toPi R.toPi) (intersectionBracket K w v) := by
  classical
  have hslit : ∀ {a : EuclideanSpace ℝ (Fin 2)}, (∀ k, R.foot k 0 < a 0) → a ∈ R.slit :=
    fun h k hk => absurd hk (h k).ne'
  have ho' := hslit hfoot
  have ho := hslit fun k => (hfoot k).trans hoo
  obtain ⟨w, ⟨c⟩⟩ := exists_arcCrossings hX.continuous hX.hasDerivAt hX.mem_space
    (hX.zero.symm ▸ ho) (hX.one.symm ▸ ho) hX.fst_ne_zero
  obtain ⟨v, ⟨d⟩⟩ := exists_arcCrossings hY.continuous hY.hasDerivAt hY.mem_space
    (hY.zero.symm ▸ ho') (hY.one.symm ▸ ho') hY.fst_ne_zero
  refine ⟨mk w, mk v, c.hol_all f hf, d.hol_all g hg, ?_⟩
  have hgap : ∀ z ∈ S, ∃ i ≤ w.length, ∃ j ≤ v.length,
      z.1 ∈ Ioo (c.time i) (c.time (i + 1)) ∧ z.2 ∈ Ioo (d.time j) (d.time (j + 1)) :=
    fun z hz => by
      obtain ⟨⟨h1, h2⟩, he⟩ := (hS z).1 hz
      obtain ⟨h3, h4, h5, -⟩ := hcross _ h1 _ h2 he
      obtain ⟨i, hi, h6⟩ := c.exists_gap h3 h5
      obtain ⟨j, hj, h7⟩ := d.exists_gap h4 (he ▸ h5)
      exact ⟨i, hi, j, hj, h6, h7⟩
  choose! I hI J hJ h1 h2 using hgap
  obtain ⟨ew, ew', ew''⟩ := endPlace_piece (2 * n + 1, 0) (fun i => X (c.time i) 1) w
  obtain ⟨ev, ev', ev''⟩ := endPlace_piece (2 * n, 0) (fun j => Y (d.time j) 1) v
  have key := sum_endLinking_eq_neg_intersectionBracket (K := K) w v
    (a := fun i => endPlace (2 * n + 1, 0) (X (c.time i) 1) (pieceStart w i))
    (b := fun i => endPlace (2 * n + 1, 0) (X (c.time (i + 1)) 1) (pieceLast w i))
    (c := fun j => endPlace (2 * n, 0) (Y (d.time j) 1) (pieceStart v j))
    (d := fun j => endPlace (2 * n, 0) (Y (d.time (j + 1)) 1) (pieceLast v j))
    (o := (2 * n + 1, 0)) (o' := (2 * n, 0)) le_rfl (by simp) rfl ew (ew' _) ew'' rfl ev (ev' _)
    ev''
  rw [← Finsupp.lmapDomain_apply K K, ← map_neg, ← key, map_sum,
    ← Finset.sum_fiberwise_of_maps_to (s := S) (g := fun z => (I z, J z))
      (t := Finset.range (w.length + 1) ×ˢ Finset.range (v.length + 1)) (fun z hz => by
        simpa [Nat.lt_succ_iff] using ⟨hI z hz, hJ z hz⟩), Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' : i ≤ w.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hj' : j ≤ v.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  set F := S.filter fun z => (I z, J z) = (i, j)
  have hF : ∀ z, z ∈ F ↔ z ∈ Ioo (c.time i) (c.time (i + 1)) ×ˢ Ioo (d.time j) (d.time (j + 1)) ∧
      X z.1 = Y z.2 := fun z => by
    rw [Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨hz, rfl, rfl⟩
      exact ⟨⟨h1 z hz, h2 z hz⟩, ((hS z).1 hz).2⟩
    · rintro ⟨⟨hz1, hz2⟩, he⟩
      have hz := (hS z).2 ⟨⟨(c.gap_subset hi').1 (Ioo_subset_Icc_self hz1),
        (d.gap_subset hj').1 (Ioo_subset_Icc_self hz2)⟩, he⟩
      exact ⟨hz, (c.gap_unique (Ioo_subset_Icc_self hz1) (h1 z hz)).symm,
        (d.gap_unique (Ioo_subset_Icc_self hz2) (h2 z hz)).symm⟩
  have hpair := two_mul_sum_sign_eq_endLinking_of_ends (c.strictMono (Nat.lt_succ_self i))
    (d.strictMono (Nat.lt_succ_self j)) hfoot hoo hX.continuous.continuousOn
    hY.continuous.continuousOn (fun s hs => hX.hasDerivAt s ((c.gap_subset hi').2 hs))
    (fun t ht => hY.hasDerivAt t ((d.gap_subset hj').2 ht))
    (isPieceEnd_piece hX c hi').1 (isPieceEnd_piece hX c hi').2
    (isPieceEnd_piece hY d hj').1 (isPieceEnd_piece hY d hj').2
    (fun s hs => ⟨c.mem_slit_of_mem_gap hi' hs, hXup s⟩)
    (fun t ht => ⟨d.mem_slit_of_mem_gap hj' ht, hYup t⟩) (fun s hs t ht he => ?_) F hF
    (fun z hz => ?_) 0 0
  · have hval : ∀ z ∈ F, Finsupp.single (R.hol g 0 z.2 * R.hol f z.1 1,
          R.hol f 0 z.1 * R.hol g z.2 1)
          ((SignType.sign (planeDet (X' z.1) (Y' z.2)) : ℤ) : K) =
        ((SignType.sign (planeDet (X' z.1) (Y' z.2)) : ℤ) : K) •
          Finsupp.lmapDomain K K (Prod.map R.toPi R.toPi) (joined K w v i j) := fun z hz => by
      obtain ⟨⟨h3, h4⟩, -⟩ := (hF z).1 hz
      rw [c.hol_zero f hf hi' (Ioo_subset_Ioc_self h3) (c.mem_slit_of_mem_gap hi' h3),
        c.hol_one f hf hi' h3, d.hol_one g hg hj' h4,
        d.hol_zero g hg hj' (Ioo_subset_Ioc_self h4) (d.mem_slit_of_mem_gap hj' h4), joined,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.smul_single_one, Prod.map_apply,
        map_mul, map_mul]
    rw [Finset.sum_congr rfl hval, ← Finset.sum_smul, map_smul, ← hpair]
    push_cast
    rw [mul_div_cancel_left₀ _ two_ne_zero]
  · obtain ⟨h3, h4, h5, -⟩ := hcross s ((c.gap_subset hi').1 hs) t ((d.gap_subset hj').1 ht) he
    obtain ⟨i', -, h6⟩ := c.exists_gap h3 h5
    obtain ⟨j', -, h7⟩ := d.exists_gap h4 (he ▸ h5)
    exact ⟨c.gap_unique hs h6 ▸ h6, d.gap_unique ht h7 ▸ h7⟩
  · obtain ⟨⟨h3, h4⟩, he⟩ := (hF z).1 hz
    exact (hcross _ ((c.gap_subset hi').1 (Ioo_subset_Icc_self h3)) _
      ((d.gap_subset hj').1 (Ioo_subset_Icc_self h4)) he).2.2.2

end FurtherTheory.GoldmanTuraev

end
