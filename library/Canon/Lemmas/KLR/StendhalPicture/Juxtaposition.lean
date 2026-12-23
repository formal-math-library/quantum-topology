import Canon.Lemmas.KLR.StendhalJuxtaposition
import Canon.Lemmas.KLR.StendhalPicture.DrawnAlgebras
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Drawn diagrams side by side between the red strands

Pictures of black strands are placed side by side, with a vertical red strand between each two
neighbours. On the algebras of drawn diagrams this is the map `℘_ν` from the tensor product of
Khovanov–Lauda–Rouquier algebras to Webster's algebra `T̃^λ`.

## Main definitions

* `KLR.StendhalPicture.juxtapose lam D`: the pictures `D 0, …, D ℓ` side by side.

## Main results

* `KLR.StendhalAlgebra.exists_ofTensorKLR_iff_juxtapose`: the map `KLR.StendhalAlgebra.ofTensorKLR`
  is the linear map that places drawn diagrams side by side.
-/

universe u v

open Real (pi arctan)
open scoped TensorProduct

noncomputable section

namespace KLR

open KLRAlgebra (Seq)
open StendhalAlgebra (Gen blockPair blockPos blockTriples equivKLR ofTensorKLR)
open StendhalAlgebra.ofTensorKLR (bijective_blockPos exists_mem_splitTriples
  isBlock_splitTriples mem_splitTriples segStart segStart_add_card_le segStart_add_card_le_segStart
  segStart_le_segStart segmentHom splitTriples)
open StendhalDiagram (Piece)
open StendhalDiagramAlgebra (isStack_genPieces ofDiagram toStendhal)

variable {I : Type u} {l : ℕ} (lam : Fin l → I → ℕ) {ν : Fin (l + 1) → Multiset I}

namespace StendhalPicture

/-! ### The picture -/

/-- The black strands of the pictures number `0, …, ℓ` placed side by side, numbered from the
left. -/
def sideEquiv (ν : Fin (l + 1) → Multiset I) :
    (Σ j, Fin (Multiset.card (ν j))) ≃ Fin (Multiset.card (∑ j, ν j)) :=
  Equiv.ofBijective _ (bijective_blockPos ν)

/-- The red strands and the black strands of the pictures placed side by side. -/
def sideStrand (ν : Fin (l + 1) → Multiset I) :
    Fin l ⊕ (Σ j, Fin (Multiset.card (ν j))) ≃ Strand l (∑ j, ν j) :=
  (Equiv.refl _).sumCongr (sideEquiv ν)

theorem sideStrand_inr (x : Σ j, Fin (Multiset.card (ν j))) :
    sideStrand ν (Sum.inr x) = Sum.inr (sideEquiv ν x) := rfl

variable (D : ∀ j, StendhalPicture (![] : Fin 0 → I → ℕ) (ν j))

/-- The curves of the pictures `D 0, …, D ℓ` of black strands side by side, each squeezed into an
interval of length `π`, with vertical lines between them. -/
def sideCurve : Fin l ⊕ (Σ j, Fin (Multiset.card (ν j))) → C(unitInterval, ℝ)
  | Sum.inl m => ContinuousMap.const _ (pi * m + pi / 2)
  | Sum.inr x => ⟨fun y => pi * x.1 + arctan ((D x.1).curve (Sum.inr x.2) y), by fun_prop⟩

/-- The order of the pictures and of the lines between them from the left. -/
def sideColumn : Fin l ⊕ (Σ j, Fin (Multiset.card (ν j))) → ℕ
  | Sum.inl m => 2 * m + 1
  | Sum.inr x => 2 * x.1

theorem sideCurve_lt {s t : Fin l ⊕ (Σ j, Fin (Multiset.card (ν j)))}
    (h : sideColumn s < sideColumn t) (y : unitInterval) : sideCurve D s y < sideCurve D t y := by
  have hp := Real.pi_pos
  have key {a b : ℕ} (h : a < b) : pi * a + pi ≤ pi * b := by
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    nlinarith
  have key' {a b : ℕ} (h : a ≤ b) : pi * a ≤ pi * b := by
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    nlinarith
  have h1 := Real.arctan_lt_pi_div_two
  have h2 := Real.neg_pi_div_two_lt_arctan
  rcases s with m | x <;> rcases t with m' | x' <;> simp only [sideColumn] at h
  · have := key (a := m) (b := m') (by omega)
    show pi * m + pi / 2 < pi * m' + pi / 2
    linarith
  · have := key (a := m) (b := x'.1) (by omega)
    show pi * m + pi / 2 < pi * x'.1 + arctan _
    linarith [h2 ((D x'.1).curve (Sum.inr x'.2) y)]
  · have := key' (a := x.1) (b := m') (by omega)
    show pi * x.1 + arctan _ < pi * m' + pi / 2
    linarith [h1 ((D x.1).curve (Sum.inr x.2) y)]
  · have := key (a := x.1) (b := x'.1) (by omega)
    show pi * x.1 + arctan _ < pi * x'.1 + arctan _
    linarith [h1 ((D x.1).curve (Sum.inr x.2) y), h2 ((D x'.1).curve (Sum.inr x'.2) y)]

theorem sideCurve_lt_iff {j : Fin (l + 1)} (a b : Fin (Multiset.card (ν j))) (y : unitInterval) :
    sideCurve D (Sum.inr ⟨j, a⟩) y < sideCurve D (Sum.inr ⟨j, b⟩) y ↔
      (D j).curve (Sum.inr a) y < (D j).curve (Sum.inr b) y :=
  (add_lt_add_iff_left _).trans Real.arctan_lt_arctan_iff

/-- Curves that meet belong to the same picture. -/
theorem exists_of_sideCurve_eq {s t : Fin l ⊕ (Σ j, Fin (Multiset.card (ν j)))} (hst : s ≠ t)
    {y : unitInterval} (h : sideCurve D s y = sideCurve D t y) :
    ∃ j a b, s = Sum.inr ⟨j, a⟩ ∧ t = Sum.inr ⟨j, b⟩ ∧
      (D j).curve (Sum.inr a) y = (D j).curve (Sum.inr b) y := by
  have hc : sideColumn s = sideColumn t := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (sideCurve_lt D hlt y).ne h
    · exact (sideCurve_lt D hlt y).ne' h
  rcases s with m | ⟨j, a⟩ <;> rcases t with m' | ⟨j', b⟩ <;> simp only [sideColumn] at hc
  · exact absurd (congrArg Sum.inl (Fin.ext (by omega))) hst
  · omega
  · omega
  · obtain rfl : j = j' := Fin.ext (by omega)
    exact ⟨j, a, b, rfl, rfl, Real.arctan_injective (add_left_cancel h)⟩

/-- The pictures `D 0, …, D ℓ` of black strands **side by side, with a vertical red strand between
each two neighbours**. -/
def juxtapose : StendhalPicture lam (∑ j, ν j) where
  label := (exists_mem_splitTriples lam ν fun j => (D j).label).choose.seq
  curve s := sideCurve D ((sideStrand ν).symm s)
  dots c := (D ((sideEquiv ν).symm c).1).dots ((sideEquiv ν).symm c).2
  red_lt {m m'} h :=
    sideCurve_lt D (s := Sum.inl m) (t := Sum.inl m') (by simp only [sideColumn]; omega)
  black_lt {c c'} h := by
    obtain ⟨⟨j, a⟩, rfl⟩ := (sideEquiv ν).surjective c
    obtain ⟨⟨j', b⟩, rfl⟩ := (sideEquiv ν).surjective c'
    have h : segStart ν j + a < segStart ν j' + b := h
    rw [← sideStrand_inr, ← sideStrand_inr, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases lt_trichotomy j j' with hj | rfl | hj
    · exact sideCurve_lt D (by simp only [sideColumn]; omega) 0
    · exact (sideCurve_lt_iff D a b 0).2 ((D j).black_lt (by omega))
    · have := segStart_add_card_le_segStart ν hj
      omega
  crosses {s t} hst y h := by
    obtain ⟨s, rfl⟩ := (sideStrand ν).surjective s
    obtain ⟨t, rfl⟩ := (sideStrand ν).surjective t
    simp only [Equiv.symm_apply_apply] at h ⊢
    obtain ⟨j, a, b, rfl, rfl, e⟩ := exists_of_sideCurve_eq D (ne_of_apply_ne _ hst) h
    have hab : (Sum.inr a : Strand 0 (ν j)) ≠ Sum.inr b := fun e' => hst
      (by rw [Sum.inr_injective e'])
    simpa only [Crosses, sideCurve_lt_iff] using (D j).crosses hab e
  eq_or_eq {s t r y} hst h h' := by
    obtain ⟨s, rfl⟩ := (sideStrand ν).surjective s
    obtain ⟨t, rfl⟩ := (sideStrand ν).surjective t
    obtain ⟨r, rfl⟩ := (sideStrand ν).surjective r
    simp only [Equiv.symm_apply_apply] at h h'
    obtain ⟨j, a, b, rfl, rfl, e⟩ := exists_of_sideCurve_eq D (ne_of_apply_ne _ hst) h
    by_contra! hr
    obtain ⟨j', c, a', rfl, hs', e'⟩ := exists_of_sideCurve_eq D (ne_of_apply_ne _ hr.1) h'
    cases hs'
    have hab : (Sum.inr a : Strand 0 (ν j)) ≠ Sum.inr b := fun e' => hst
      (by rw [Sum.inr_injective e'])
    rcases (D j).eq_or_eq hab e e' with h1 | h1
    · exact hr.1 (by rw [Sum.inr_injective h1])
    · exact hr.2 (by rw [Sum.inr_injective h1])
  dot_free {c y} hy := by
    obtain ⟨⟨j, a⟩, rfl⟩ := (sideEquiv ν).surjective c
    rw [Equiv.symm_apply_apply] at hy
    refine ⟨((D j).dot_free hy).1, ((D j).dot_free hy).2.1, fun s hs h => ?_⟩
    obtain ⟨s, rfl⟩ := (sideStrand ν).surjective s
    rw [← sideStrand_inr] at hs h
    simp only [Equiv.symm_apply_apply] at h
    obtain ⟨j', b, a', rfl, ha, e⟩ := exists_of_sideCurve_eq D (ne_of_apply_ne _ hs) h
    cases ha
    exact ((D j).dot_free hy).2.2 (Sum.inr b) (fun e' => hs (by rw [Sum.inr_injective e'])) e

theorem label_juxtapose (j : Fin (l + 1)) (a : Fin (Multiset.card (ν j))) :
    (juxtapose lam D).label (sideEquiv ν ⟨j, a⟩) = (D j).label a :=
  (exists_mem_splitTriples lam ν fun j => (D j).label).choose_spec.2 j a

theorem curve_juxtapose (s : Fin l ⊕ (Σ j, Fin (Multiset.card (ν j)))) :
    (juxtapose lam D).curve (sideStrand ν s) = sideCurve D s :=
  congrArg (sideCurve D) ((sideStrand ν).symm_apply_apply s)

theorem dots_juxtapose (j : Fin (l + 1)) (a : Fin (Multiset.card (ν j))) :
    (juxtapose lam D).dots (sideEquiv ν ⟨j, a⟩) = (D j).dots a :=
  congrArg (fun x : Σ j, Fin (Multiset.card (ν j)) => (D x.1).dots x.2)
    ((sideEquiv ν).symm_apply_apply ⟨j, a⟩)

end StendhalPicture

namespace StrandRow

open StendhalPicture (sideEquiv)

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-! ### The value of a run -/

section HasValue

variable {lam} {N : Multiset I} {i : Seq N} {r : StrandRow l N} {e : Sym2 (Strand l N)}
  {M : List (Sym2 (Strand l N))} {x y : StendhalAlgebra Q lam N}

/-- The events `M`, from the bottom to the top, are drawn over the row `r` as a diagram with the
value `x` in the algebra `T̃^λ`. -/
def HasValue (i : Seq N) (r : StrandRow l N) (M : List (Sym2 (Strand l N)))
    (x : StendhalAlgebra Q lam N) : Prop :=
  ∃ (w : List (Piece lam N)) (r' : StrandRow l N) (h : Run i r M w r'),
    toStendhal k lam Q (ofDiagram k (.mk w h.isStack)) = x

theorem HasValue.unique (h : HasValue Q i r M x) (h' : HasValue Q i r M y) : x = y := by
  obtain ⟨w, s, h, rfl⟩ := h
  obtain ⟨w', s', h', rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := h.unique h'
  rfl

theorem HasValue.mul_idem (h : HasValue Q i r M x) :
    x * StendhalAlgebra.idem Q lam (r.triple i) = x := by
  obtain ⟨w, s, h, rfl⟩ := h
  have h1 := StendhalDiagramAlgebra.ofDiagram_mul_idem k (.mk w h.isStack)
  have h2 := StendhalDiagramAlgebra.toStendhal_mk k lam Q (StendhalAlgebra.idemF (r.triple i))
  exact (congrArg (_ * ·) h2.symm).trans ((map_mul _ _ _).symm.trans (congrArg _ h1))

theorem hasValue_nil : HasValue Q i r [] (StendhalAlgebra.idem Q lam (r.triple i)) :=
  ⟨[], r, .nil r, (congrArg _ (StendhalDiagramAlgebra.ofDiagram_nil k _)).trans
    (StendhalDiagramAlgebra.toStendhal_mk k lam Q _)⟩

theorem hasValue_cons : HasValue Q i r (e :: M) x ↔ ∃ (p : Piece lam N) (r' : StrandRow l N)
    (h : Draws i r e p r') (y : StendhalAlgebra Q lam N), HasValue Q i r' M y ∧
      y * StendhalAlgebra.mk Q lam (FreeAlgebra.ι k (p.gen h.isValid.1)) = x := by
  have key {p : Piece lam N} {w : List (Piece lam N)} {r' r'' : StrandRow l N}
      (h : Draws i r e p r') (hM : Run i r' M w r'') :
      toStendhal k lam Q (ofDiagram k (.mk (w ++ [p]) (Run.cons h hM).isStack)) =
        toStendhal k lam Q (ofDiagram k (.mk w hM.isStack)) *
          StendhalAlgebra.mk Q lam (FreeAlgebra.ι k (p.gen h.isValid.1)) := by
    obtain ⟨h1, h2, h3⟩ := h.isValid
    have h4 {s t : StendhalTriple lam N} (hs : p.bottom = s) (ht : p.top = t)
        (h : StendhalDiagram.IsStack [p] s t) : ofDiagram k (.mk [p] h) =
          StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k (p.gen h1)) := by
      subst hs ht
      exact StendhalDiagramAlgebra.ofDiagram_piece k h1
    have h5 : StendhalDiagram.IsStack [p] (r.triple i) (r'.triple i) := ⟨h1, h3, h2.symm⟩
    rw [← StendhalDiagramAlgebra.toStendhal_mk, ← h4 h2 h3 h5, ← map_mul,
      StendhalDiagramAlgebra.ofDiagram_mul]
  constructor
  · rintro ⟨w, r'', h, rfl⟩
    cases h with
    | cons h hM => exact ⟨_, _, h, _, ⟨_, _, hM, rfl⟩, (key h hM).symm⟩
  · rintro ⟨p, r', h, _, ⟨w, r'', hM, rfl⟩, rfl⟩
    exact ⟨_, _, .cons h hM, key h hM⟩

end HasValue

/-! ### Rows side by side -/

variable {lam} {j : Fin (l + 1)} {s : StendhalTriple lam (∑ j, ν j)} {b : Seq (ν j)}

/-- A dot of the `j`-th diagram below straight strands. -/
theorem idem_mul_segmentHom_dot
    (hs : s ∈ blockTriples (splitTriples lam ν) (segStart ν j) (segStart_add_card_le ν j) b)
    (a : Fin (Multiset.card (ν j))) :
    StendhalAlgebra.idem Q lam s * segmentHom Q lam ν j (KLRAlgebra.dot Q a b) =
      StendhalAlgebra.dot Q lam (blockPos (segStart ν j) (segStart_add_card_le ν j) a) s := by
  rw [segmentHom, StendhalAlgebra.blockHom_dot, StendhalAlgebra.mul_finsetSum,
    Finset.sum_eq_single_of_mem s hs fun t _ ht =>
      StendhalAlgebra.idem_mul_dot_of_ne Q lam _ ht.symm, StendhalAlgebra.idem_mul_dot]

/-- A crossing of the `j`-th diagram below straight strands. -/
theorem idem_mul_segmentHom_cross
    (hs : s ∈ blockTriples (splitTriples lam ν) (segStart ν j) (segStart_add_card_le ν j) b)
    (a : Fin (Multiset.card (ν j) - 1))
    (h : s.Adjacent (blockPair (segStart ν j) (segStart_add_card_le ν j) a)) :
    StendhalAlgebra.idem Q lam (s.swap (blockPair (segStart ν j) (segStart_add_card_le ν j) a)) *
        segmentHom Q lam ν j (KLRAlgebra.cross Q a b) =
      StendhalAlgebra.cross Q lam
        (blockPair (segStart ν j) (segStart_add_card_le ν j) a) s h := by
  rw [segmentHom, StendhalAlgebra.blockHom_cross, StendhalAlgebra.mul_finsetSum,
    Finset.sum_eq_single_of_mem ⟨s, hs⟩ (Finset.mem_attach _ _) fun t _ ht =>
      StendhalAlgebra.idem_mul_cross_of_ne Q lam _ fun e => ht (Subtype.ext ?_),
    StendhalAlgebra.idem_mul_cross]
  rw [← StendhalTriple.swap_swap _ t.1, ← e, StendhalTriple.swap_swap]

variable {r : StrandRow l (∑ j, ν j)} {r' : ∀ j, StrandRow 0 (ν j)} {i : Seq (∑ j, ν j)}
  {i' : ∀ j, Seq (ν j)}

/-- The strands of the `j`-th picture among those of the pictures side by side. -/
def sideMap (ν : Fin (l + 1) → Multiset I) (j : Fin (l + 1)) :
    Strand 0 (ν j) → Strand l (∑ j, ν j) :=
  Sum.elim Fin.elim0 fun a => Sum.inr (sideEquiv ν ⟨j, a⟩)

/-- The row `r` has the rows `r' 0, …, r' ℓ` of black strands side by side, with a red strand
between each two neighbours. -/
structure IsSide (r : StrandRow l (∑ j, ν j)) (r' : ∀ j, StrandRow 0 (ν j)) : Prop where
  /-- The red strands stand between the rows. -/
  kappa_eq : ∀ m, (r.kappa m : ℕ) = segStart ν m.succ
  /-- The black strands stand as in the rows. -/
  order_eq : ∀ j a, r.order (sideEquiv ν ⟨j, a⟩) = sideEquiv ν ⟨j, (r' j).order a⟩

theorem IsSide.triple_mem (h : IsSide r r') (hi : ∀ j a, i (sideEquiv ν ⟨j, a⟩) = i' j a) :
    (r.triple i : StendhalTriple lam _) ∈ splitTriples lam ν ∧ ∀ j a,
      (r.triple i : StendhalTriple lam _).seq
          (blockPos (segStart ν j) (segStart_add_card_le ν j) a) =
        ((r' j).triple (i' j) : StendhalTriple ![] _).seq a := by
  have h1 (j) (a) : (r.triple i : StendhalTriple lam _).seq
      (blockPos (segStart ν j) (segStart_add_card_le ν j) a) =
        ((r' j).triple (i' j) : StendhalTriple ![] _).seq a :=
    (congrArg i (h.order_eq j a)).trans (hi j _)
  refine ⟨mem_splitTriples.2 ⟨h.kappa_eq, fun j => ?_⟩, h1⟩
  rw [funext (h1 j)]
  exact ((r' j).triple (i' j) : StendhalTriple ![] _).seq.2

/-- A dot or crossing of the `j`-th picture is drawn in the same way in the pictures side by side,
and its value there is given by `segmentHom`. -/
theorem IsSide.exists_draws (h : IsSide r r') (hi : ∀ j a, i (sideEquiv ν ⟨j, a⟩) = i' j a)
    {e : Sym2 (Strand 0 (ν j))} {p : Piece (![] : Fin 0 → I → ℕ) (ν j)} {q : StrandRow 0 (ν j)}
    (hd : Draws (i' j) (r' j) e p q) :
    ∃ (p' : Piece lam (∑ j, ν j)) (r'' : StrandRow l (∑ j, ν j))
      (hd' : Draws i r (e.map (sideMap ν j)) p' r''), IsSide r'' (Function.update r' j q) ∧
        StendhalAlgebra.idem Q lam (r''.triple i) * segmentHom Q lam ν j (equivKLR Q ![]
          (StendhalAlgebra.mk Q ![] (FreeAlgebra.ι k (p.gen hd.isValid.1)))) =
            StendhalAlgebra.mk Q lam (FreeAlgebra.ι k (p'.gen hd'.isValid.1)) := by
  obtain ⟨hs, hseq⟩ := h.triple_mem (lam := lam) hi
  have hb := StendhalAlgebra.mem_blockTriples.2 ⟨hs, hseq j⟩
  cases hd with
  | dot _ a =>
    have hd' := Draws.dot (lam := lam) (i := i) r (sideEquiv ν ⟨j, a⟩)
    rw [h.order_eq] at hd'
    exact ⟨_, r, hd', by rwa [Function.update_eq_self],
      (congrArg (fun y => _ * segmentHom Q lam ν j y) (StendhalAlgebra.toKLR_dot Q ![] a _)).trans
        (idem_mul_segmentHom_dot Q hb a)⟩
  | cross _ a hn =>
    have hd' := Draws.cross (lam := lam) (i := i) r _ (StendhalTriple.neighbours_of_adjacent
      ((isBlock_splitTriples lam ν j).adjacent _ hs a))
    have hb' (b : Fin (Multiset.card (ν j))) :
        blockPos (segStart ν j) (segStart_add_card_le ν j) b = sideEquiv ν ⟨j, b⟩ := rfl
    rw [StendhalAlgebra.lo_blockPair, StendhalAlgebra.hi_blockPair, hb', hb', h.order_eq,
      h.order_eq] at hd'
    have hS : Function.Injective fun b => sideEquiv ν ⟨j, b⟩ :=
      (sideEquiv ν).injective.comp sigma_mk_injective
    refine ⟨_, _, hd', ⟨h.kappa_eq, fun j' b => ?_⟩, ?_⟩
    · rw [Equiv.trans_apply]
      rcases eq_or_ne j' j with rfl | hj
      · rw [Function.update_self, hS.swap_apply, h.order_eq]
        rfl
      · have hne (c) : sideEquiv ν ⟨j', b⟩ ≠ sideEquiv ν ⟨j, c⟩ :=
          fun e => hj (congrArg Sigma.fst ((sideEquiv ν).injective e))
        rw [Function.update_of_ne hj, Equiv.swap_apply_of_ne_of_ne (hne _) (hne _), h.order_eq]
    · exact (congrArg₂ (fun x y => StendhalAlgebra.idem Q lam x * segmentHom Q lam ν j y)
        hd'.isValid.2.2.symm (StendhalAlgebra.toKLR_cross Q ![] a _ _)).trans
          (idem_mul_segmentHom_cross Q hb a _)
  | left _ _ m ho h => exact m.elim0
  | right _ _ m ho h => exact m.elim0

open Classical in
/-- The events of the `j`-th picture in a list of the events of all the pictures. -/
def sidePart (j : Fin (l + 1)) (M : List (unitInterval × Σ j, Sym2 (Strand 0 (ν j)))) :
    List (unitInterval × Sym2 (Strand 0 (ν j))) :=
  M.filterMap fun q => if h : q.2.1 = j then some (q.1, h ▸ q.2.2) else none

theorem mem_sidePart {M : List (unitInterval × Σ j, Sym2 (Strand 0 (ν j)))}
    {p : unitInterval × Sym2 (Strand 0 (ν j))} : p ∈ sidePart j M ↔ (p.1, ⟨j, p.2⟩) ∈ M := by
  refine List.mem_filterMap.trans ⟨?_, fun h => ⟨_, h, by simp⟩⟩
  rintro ⟨⟨y, j', e⟩, h, h'⟩
  split_ifs at h' with hj
  subst hj
  cases h'
  exact h

/-- The map `℘_ν` takes the values of the events of each picture to the value of all the events,
drawn side by side. -/
theorem IsSide.hasValue (M : List (unitInterval × Σ j, Sym2 (Strand 0 (ν j)))) (h : IsSide r r')
    (hi : ∀ j a, i (sideEquiv ν ⟨j, a⟩) = i' j a)
    {x : ∀ j, StendhalAlgebra Q (![] : Fin 0 → I → ℕ) (ν j)}
    (hx : ∀ j, HasValue Q (i' j) (r' j) ((sidePart j M).map Prod.snd) (x j)) :
    HasValue Q i r (M.map fun q => q.2.2.map (sideMap ν q.2.1))
      (ofTensorKLR Q lam ν (⨂ₜ[k] j, equivKLR Q ![] (x j))) := by
  induction M generalizing r r' x with
  | nil =>
    obtain ⟨hs, hseq⟩ := h.triple_mem (lam := lam) hi
    have h1 (j) : equivKLR Q ![] (x j) =
        KLRAlgebra.idem Q ((r' j).triple (i' j) : StendhalTriple ![] _).seq :=
      (congrArg _ ((hx j).unique Q (hasValue_nil Q))).trans (StendhalAlgebra.toKLR_idem Q ![] _)
    rw [funext h1, StendhalAlgebra.ofTensorKLR_tprod_idem_of_seq Q lam ν hs _ hseq]
    exact hasValue_nil Q
  | cons q M ih =>
    obtain ⟨y, j, e⟩ := q
    have hj := hx j
    have h0 : sidePart j ((y, ⟨j, e⟩) :: M) = (y, e) :: sidePart j M := by simp [sidePart]
    rw [h0, List.map_cons, hasValue_cons] at hj
    obtain ⟨p, q, hd, z, hz, e1⟩ := hj
    obtain ⟨p', r'', hd', hs, h1⟩ := h.exists_draws (lam := lam) Q hi hd
    have h2 := ih hs (x := Function.update x j z) fun j' => by
      rcases eq_or_ne j' j with rfl | hne
      · simpa only [Function.update_self] using hz
      · have h3 : sidePart j' ((y, ⟨j, e⟩) :: M) = sidePart j' M := by simp [sidePart, hne.symm]
        simpa only [Function.update_of_ne hne, h3] using hx j'
    refine (hasValue_cons Q).2 ⟨p', r'', hd', _, h2, ?_⟩
    rw [← h1, ← mul_assoc, h2.mul_idem, ← StendhalAlgebra.ofTensorKLR_mulSingle, ← map_mul,
      PiTensorProduct.tprod_mul_tprod]
    congr 2
    funext j'
    rcases eq_or_ne j' j with rfl | hne
    · rw [Pi.mul_apply, Pi.mulSingle_eq_same, Function.update_self, ← map_mul, e1]
    · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hne, Function.update_of_ne hne, mul_one]

end StrandRow

namespace StendhalPicture

open StrandRow

/-! ### The value of the pictures side by side -/

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (D : ∀ j, StendhalPicture (![] : Fin 0 → I → ℕ) (ν j))

/-- The value of a picture is that of its crossings and dots. -/
theorem WeaklyReads.hasValue {lam : Fin l → I → ℕ} {N : Multiset I} {P : StendhalPicture lam N}
    {L : List (unitInterval × Sym2 (Strand l N))} (hL : P.WeaklyReads L) :
    HasValue Q P.label (P.row 0) (L.map Prod.snd)
      (toStendhal k lam Q (equivBlock k lam N (draw k P))) := by
  obtain ⟨w, hw⟩ := hL.exists_run
  exact ⟨w, _, hw, congrArg _ (equivBlock_draw k ⟨rfl, rfl, L, w, hw.isStack, hL, hw, rfl⟩).symm⟩

/-- The crossings and dots of the pictures side by side are those of the pictures. -/
theorem hasEvent_juxtapose {y : unitInterval} {e : Sym2 (Strand l (∑ j, ν j))} :
    (juxtapose lam D).HasEvent y e ↔ ∃ j e', (D j).HasEvent y e' ∧ e'.map (sideMap ν j) = e := by
  constructor
  · rintro (⟨s, t, hst, h, rfl⟩ | ⟨c, hc, rfl⟩)
    · obtain ⟨s, rfl⟩ := (sideStrand ν).surjective s
      obtain ⟨t, rfl⟩ := (sideStrand ν).surjective t
      rw [curve_juxtapose, curve_juxtapose] at h
      obtain ⟨j, a, b, rfl, rfl, e⟩ := exists_of_sideCurve_eq D (ne_of_apply_ne _ hst) h
      exact ⟨j, s(Sum.inr a, Sum.inr b), Or.inl ⟨_, _, fun e' => hst
        (by rw [Sum.inr_injective e']), e, rfl⟩, rfl⟩
    · obtain ⟨⟨j, a⟩, rfl⟩ := (sideEquiv ν).surjective c
      rw [dots_juxtapose] at hc
      exact ⟨j, s(Sum.inr a, Sum.inr a), Or.inr ⟨a, hc, rfl⟩, rfl⟩
  · rintro ⟨j, _, ⟨s | a, t | b, hst, h, rfl⟩ | ⟨a, ha, rfl⟩, rfl⟩
    · exact s.elim0
    · exact s.elim0
    · exact t.elim0
    · refine Or.inl ⟨sideStrand ν (Sum.inr ⟨j, a⟩), sideStrand ν (Sum.inr ⟨j, b⟩), fun e => hst ?_,
        ?_, rfl⟩
      · cases (sideStrand ν).injective e
        rfl
      · rw [curve_juxtapose, curve_juxtapose]
        exact congrArg (fun x => pi * (j : ℕ) + arctan x) h
    · exact Or.inr ⟨sideEquiv ν ⟨j, a⟩, by rwa [dots_juxtapose], rfl⟩

theorem injective_map_sideMap : Function.Injective fun x : Σ j, Sym2 (Strand 0 (ν j)) =>
    (x.2.map (sideMap ν x.1) : Sym2 (Strand l (∑ j, ν j))) := by
  have key {j j' : Fin (l + 1)} {s : Strand 0 (ν j)} {s' : Strand 0 (ν j')}
      (h : sideMap ν j s = sideMap ν j' s') : (⟨j, s⟩ : Σ j, Strand 0 (ν j)) = ⟨j', s'⟩ := by
    rcases s with m | a
    · exact m.elim0
    rcases s' with m | a'
    · exact m.elim0
    cases (sideEquiv ν).injective (Sum.inr_injective h)
    rfl
  rintro ⟨j, e⟩ ⟨j', e'⟩ h
  induction e using Sym2.ind with | _ s t =>
  induction e' using Sym2.ind with | _ s' t' =>
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases key h1 <;> cases key h2
  · rfl
  · exact congrArg _ Sym2.eq_swap

/-- The list of the crossings and dots of the pictures side by side has those of each picture. -/
theorem WeaklyReads.exists_sidePart {L : List (unitInterval × Sym2 (Strand l (∑ j, ν j)))}
    (hL : (juxtapose lam D).WeaklyReads L) :
    ∃ M : List (unitInterval × Σ j, Sym2 (Strand 0 (ν j))),
      (M.map fun q => (q.1, q.2.2.map (sideMap ν q.2.1))) = L ∧
        ∀ j, (D j).WeaklyReads (sidePart j M) := by
  let f : unitInterval × (Σ j, Sym2 (Strand 0 (ν j))) → unitInterval × Sym2 (Strand l (∑ j, ν j)) :=
    Prod.map id fun x => x.2.map (sideMap ν x.1)
  have hf : Function.Injective f := Function.injective_id.prodMap injective_map_sideMap
  obtain ⟨M, rfl⟩ : L ∈ Set.range (List.map f) := by
    rw [Set.range_list_map]
    rintro ⟨y, e⟩ h
    obtain ⟨j, e', -, rfl⟩ := (hasEvent_juxtapose lam D).1 ((hL.2.2 y e).2 h)
    exact ⟨(y, ⟨j, e'⟩), rfl⟩
  refine ⟨M, rfl, fun j => ⟨?_, ?_, fun y e => ?_⟩⟩
  · refine (hL.1.of_map f).filterMap ?_
    rintro ⟨y, i, e⟩ ⟨y', i', e'⟩ p h h'
    simp only [Option.mem_def] at h h'
    split_ifs at h with hi
    split_ifs at h' with hi'
    subst hi hi'
    cases h
    cases h'
    rfl
  · refine List.pairwise_filterMap.2 ((List.pairwise_map.1 hL.2.1).imp ?_)
    intro q q' hq p h p' h'
    split_ifs at h with hi
    split_ifs at h' with hi'
    cases h
    cases h'
    exact hq
  · rw [mem_sidePart, ← List.mem_map_of_injective hf, ← hL.2.2, hasEvent_juxtapose]
    refine ⟨fun h => ⟨j, e, h, rfl⟩, ?_⟩
    rintro ⟨j', e', h, h'⟩
    cases injective_map_sideMap (a₁ := ⟨j', e'⟩) (a₂ := ⟨j, e⟩) h'
    exact h

theorem isSide_row_zero : ((juxtapose lam D).row 0).IsSide fun j => (D j).row 0 := by
  refine ⟨fun m => ?_, fun j a => by rw [order_row_zero, order_row_zero]; rfl⟩
  have key (c : Fin (Multiset.card (∑ j, ν j))) :
      (c : ℕ) < (((juxtapose lam D).row 0).kappa m : ℕ) ↔ (c : ℕ) < segStart ν m.succ := by
    rw [(juxtapose lam D).fits_row_zero.lt_kappa_iff, order_row_zero, Equiv.Perm.one_apply]
    obtain ⟨⟨j, a⟩, rfl⟩ := (sideEquiv ν).surjective c
    have h1 : (sideEquiv ν ⟨j, a⟩ : ℕ) = segStart ν j + a := rfl
    show (juxtapose lam D).curve (sideStrand ν (Sum.inr ⟨j, a⟩)) 0 <
      (juxtapose lam D).curve (sideStrand ν (Sum.inl m)) 0 ↔ _
    rw [curve_juxtapose, curve_juxtapose, h1]
    rcases le_or_gt (j : ℕ) m with hj | hj
    · have h2 := segStart_add_card_le_segStart ν (show j < m.succ from Nat.lt_succ_of_le hj)
      exact iff_of_true (sideCurve_lt D (by simp only [sideColumn]; omega) 0) (by omega)
    · have h2 := segStart_le_segStart ν (show m.succ ≤ j from hj)
      exact iff_of_false (sideCurve_lt D (by simp only [sideColumn]; omega) 0).not_gt (by omega)
  have h1 := (((juxtapose lam D).row 0).kappa m).is_le
  have h2 := (Nat.le_add_right _ _).trans (segStart_add_card_le ν m.succ)
  refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
  · exact lt_irrefl _ ((key ⟨_, h.trans_le h1⟩).1 h)
  · exact lt_irrefl _ ((key ⟨_, h.trans_le h2⟩).2 h)

/-- The map `℘_ν` takes the values of the pictures to the value of the pictures side by side. -/
theorem toStendhal_juxtapose :
    toStendhal k lam Q (equivBlock k lam _ (draw k (juxtapose lam D))) =
      ofTensorKLR Q lam ν (⨂ₜ[k] j,
        equivKLR Q ![] (toStendhal k ![] Q (equivBlock k ![] _ (draw k (D j))))) := by
  obtain ⟨L, hL⟩ := (juxtapose lam D).exists_weaklyReads
  obtain ⟨M, rfl, hM⟩ := hL.exists_sidePart lam D
  refine (hL.hasValue Q).unique Q ?_
  have h := (isSide_row_zero lam D).hasValue (lam := lam) Q M (label_juxtapose lam D)
    fun j => (hM j).hasValue Q
  rw [List.map_map]
  exact h

/-- The algebra of drawn diagrams has a basis of pictures. -/
theorem exists_basis_draw {lam : Fin l → I → ℕ} (N : Multiset I) :
    ∃ (ι : Type u) (b : Module.Basis ι k (DrawnAlgebra k lam N)), ∀ v, ∃ P, b v = draw k P := by
  refine ⟨_, (Finsupp.basisSingleOne :
    Module.Basis (Σ s t : PictureCat lam N, s ⟶ t) k ((Σ s t : PictureCat lam N, s ⟶ t) →₀ k)),
    fun ⟨s, t, q⟩ => ?_⟩
  obtain ⟨s⟩ := s
  obtain ⟨t⟩ := t
  obtain ⟨⟨P, hs, ht⟩, rfl⟩ := Quot.exists_rep q
  dsimp only at hs ht
  subst hs ht
  exact ⟨P, congrFun Finsupp.coe_basisSingleOne _⟩

end StendhalPicture

open StendhalPicture (DrawnAlgebra equivBlock juxtapose)

/-- **The map (4.3) of Webster.** The map `℘_ν` is the only linear map that takes drawn diagrams of
Khovanov–Lauda–Rouquier algebras to the picture that shows them side by side, with a vertical red
strand between each two neighbours. Here `f` identifies the drawn diagrams, up to isotopy and
modulo the local relations, with the elements of `T̃^λ`: it takes the picture of a generator to the
generator. Without red strands these are the elements of a Khovanov–Lauda–Rouquier algebra. -/
theorem StendhalAlgebra.exists_ofTensorKLR_iff_juxtapose {k : Type v} [CommRing k]
    (Q : I → I → MvPolynomial (Fin 2) k) :
    ∃ f : ∀ {l : ℕ} (lam : Fin l → I → ℕ) (N : Multiset I),
        DrawnStendhalAlgebra Q lam N ≃ₐ[k] StendhalAlgebra Q lam N,
      (∀ {l : ℕ} (lam : Fin l → I → ℕ) (N : Multiset I) (g : Gen lam N) (P : StendhalPicture lam N),
        P.Shows (.mk _ (isStack_genPieces g)) →
          f lam N (DrawnStendhalAlgebra.mk Q P) = StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)) ∧
      ∀ {l : ℕ} (lam : Fin l → I → ℕ) (ν : Fin (l + 1) → Multiset I)
        (F : (⨂[k] j, KLRAlgebra Q (ν j)) →ₗ[k] StendhalAlgebra Q lam (∑ j, ν j)),
        (∀ x, F x = ofTensorKLR Q lam ν x) ↔ ∀ D : ∀ j, StendhalPicture ![] (ν j),
          F (⨂ₜ[k] j, equivKLR Q ![] (f ![] (ν j) (DrawnStendhalAlgebra.mk Q (D j)))) =
            f lam _ (DrawnStendhalAlgebra.mk Q (juxtapose lam D)) := by
  refine ⟨fun lam N => StendhalDiagramAlgebra.quotientEquivStendhal Q (equivBlock k lam N)
    (StendhalPicture.image_localRelations Q lam N),
    fun lam N g P h => (congrArg _ (StendhalPicture.equivBlock_draw_gen k h)).trans
      (StendhalDiagramAlgebra.toStendhal_mk k lam Q _), fun lam ν F => ⟨fun h D => ?_, fun h => ?_⟩⟩
  · exact (h _).trans (StendhalPicture.toStendhal_juxtapose lam Q D).symm
  · choose ι b hb using fun j => StendhalPicture.exists_basis_draw (k := k) (lam := ![]) (ν j)
    let g (j) : DrawnAlgebra k ![] (ν j) →ₗ[k] KLRAlgebra Q (ν j) :=
      ((equivKLR Q ![]).toAlgHom.comp ((toStendhal k ![] Q).comp
        (equivBlock k ![] (ν j)).toAlgHom)).toLinearMap
    let G : (⨂[k] j, KLRAlgebra Q (ν j)) →ₗ[k] StendhalAlgebra Q lam (∑ j, ν j) :=
      { ofTensorKLR Q lam ν with map_smul' := map_smul (ofTensorKLR Q lam ν) }
    have hg (j) : Function.Surjective (g j) := (equivKLR Q ![]).surjective.comp
      ((StendhalDiagramAlgebra.toStendhal_surjective Q).comp (equivBlock k ![] (ν j)).surjective)
    have h1 : (F.compMultilinearMap (PiTensorProduct.tprod k)).compLinearMap g =
        (G.compMultilinearMap (PiTensorProduct.tprod k)).compLinearMap g := by
      refine Module.Basis.ext_multilinear b fun v => ?_
      choose D hD using fun j => hb j (v j)
      simp only [hD]
      exact (h D).trans (StendhalPicture.toStendhal_juxtapose lam Q D)
    refine LinearMap.congr_fun (f := F) (g := G)
      (PiTensorProduct.ext (MultilinearMap.ext fun x => ?_))
    choose y hy using fun j => hg j (x j)
    obtain rfl := funext hy
    exact MultilinearMap.congr_fun h1 y

end KLR
