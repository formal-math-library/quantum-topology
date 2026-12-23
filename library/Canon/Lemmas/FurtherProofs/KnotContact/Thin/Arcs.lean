/-
Open arcs of the annular algebra of a thin knot are contractible.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Annulus

/-!
# Open arcs of annular algebras

The short chords of an open arc of slices form a subalgebra.  A word in them can be moved to the
last slice of the arc, by the passages on the way; this value decides whether a cycle is a boundary.

## Main definition

* `KnotContact.Thin.endValue t s l`: the value of a word at the last slice.

## Main results

* `KnotContact.Thin.endValue_signedDer`: boundaries have the value zero.
* `KnotContact.Thin.exists_signedDer_eq`: cycles with the value zero are boundaries.
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA Windows

variable {R : Type*} [CommRing R] {n m : ℕ}

/-- The value of a word of the arc of `l` steps from `s` on: its cords are moved to the last slice,
and the chords at wide slices vanish. -/
def endValue (t : ZMod (2 * m) → Twist R (Fin n)) (s : ZMod (2 * m)) (l : ℕ) :
    FreeAlgebra R (SlicedChord n m) →ₐ[R] CordAlg R (Fin n) :=
  FreeAlgebra.lift R fun
    | .a σ p => (steps t σ (l - ZMod.val (σ - s))).φ (FreeAlgebra.ι R p)
    | _ => 0

variable {t : ZMod (2 * m) → Twist R (Fin n)}
  {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)} {s : ZMod (2 * m)} {l : ℕ}
  {x : FreeAlgebra R (SlicedChord n m)}

/-- The number of steps from the beginning of an open arc. -/
theorem val_add_sub (s : ZMod (2 * m)) {k : ℕ} (hk : k < 2 * m) :
    ZMod.val (s + (k : ZMod (2 * m)) - s) = k := by
  rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt hk]

/-- The cords of a slice, moved to the last slice. -/
theorem endValue_cords (hl : l < 2 * m) {k : ℕ} (hk : k ≤ l) (x : CordAlg R (Fin n)) :
    endValue t s l (cords R (s + (k : ZMod (2 * m))) x) =
      (steps t (s + (k : ZMod (2 * m))) (l - k)).φ x := by
  have : (endValue t s l).comp (cords R (s + (k : ZMod (2 * m)))) =
      (steps t (s + (k : ZMod (2 * m))) (l - k)).φ := by
    ext p
    simp only [cords, endValue, Function.comp_apply, AlgHom.coe_comp, FreeAlgebra.lift_ι_apply,
      val_add_sub s (hk.trans_lt hl)]
  exact DFunLike.congr_fun this x

/-- Words of positive degree have the value zero. -/
theorem endValue_eq_zero {k : ℕ} (hk : k ≠ 0) (hx : x ∈ homog R SlicedChord.degree k) :
    endValue t s l x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ w, SlicedChord.degree y ≠ 0 := by
      by_contra! hc
      exact hk (hw.symm.trans (List.sum_eq_zero (by simpa using hc)))
    rw [map_list_prod, List.map_map]
    refine List.prod_eq_zero (List.mem_map.2 ⟨y, hy, ?_⟩)
    rw [Function.comp_apply, endValue, FreeAlgebra.lift_ι_apply]
    cases y with
    | a => exact absurd rfl hy'
    | _ => rfl
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => simp [ha]

/-- The value of a cord is that of the cords after the next step. -/
theorem endValue_a (hl : l < 2 * m) {k : ℕ} (hk : k < l) (p : OffDiag (Fin n)) :
    endValue t s l (FreeAlgebra.ι R (.a (s + (k : ZMod (2 * m))) p)) =
      endValue t s l (cords R (s + (k : ZMod (2 * m)) + 1)
        ((t (s + (k : ZMod (2 * m)))).φ (FreeAlgebra.ι R p))) := by
  have h1 := endValue_cords (t := t) (s := s) hl hk.le (FreeAlgebra.ι R p)
  have h2 := endValue_cords (t := t) (s := s) hl (k := k + 1) hk
    ((t (s + (k : ZMod (2 * m)))).φ (FreeAlgebra.ι R p))
  rw [Nat.cast_succ, ← add_assoc] at h2
  rw [h2, ← show cords R (s + (k : ZMod (2 * m))) (FreeAlgebra.ι R p) =
    FreeAlgebra.ι R (.a (s + (k : ZMod (2 * m))) p) by simp [cords], h1,
    show l - k = l - (k + 1) + 1 by omega]
  rfl

/-- Boundaries in an open arc have the value zero. -/
theorem endValue_signedDer (ha : ∀ s p, d (.a s p) = 0)
    (hb : ∀ s p, d (.b s p) =
      FreeAlgebra.ι R (.a s p) - cords R (s + 1) ((t s).φ (FreeAlgebra.ι R p)))
    (hl : l < 2 * m) (hx : x ∈ arc R s l) :
    endValue t s l (signedDer SlicedChord.degree d x) = 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, p, rfl⟩ | ⟨k, hk, p, rfl⟩
    · rw [signedDer_ι, ha, map_zero]
    · rw [signedDer_ι, hb, map_sub, endValue_a hl hk, sub_self]
  | algebraMap r => rw [signedDer_algebraMap, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [signedDer_mul, map_add, map_mul, map_mul, hx, hy, mul_zero, zero_mul,
      add_zero]

/-- The words of the arc, moved to its last slice. -/
private def retraction (t : ZMod (2 * m) → Twist R (Fin n)) (s : ZMod (2 * m)) (l : ℕ) :
    FreeAlgebra R (SlicedChord n m) →ₐ[R] FreeAlgebra R (SlicedChord n m) :=
  (cords R (s + (l : ZMod (2 * m)))).comp (endValue t s l)

/-- The values of the contraction on the cords `j` steps before the last slice. -/
private def contractionValue (t : ZMod (2 * m) → Twist R (Fin n)) (s : ZMod (2 * m)) (l : ℕ) :
    ℕ → OffDiag (Fin n) → FreeAlgebra R (SlicedChord n m)
  | 0, _ => 0
  | j + 1, p => FreeAlgebra.ι R (.b (s + ((l - (j + 1) : ℕ) : ZMod (2 * m))) p) +
      twistedDer ((retraction t s l).comp (cords R (s + ((l - j : ℕ) : ZMod (2 * m)))))
        (cords R (s + ((l - j : ℕ) : ZMod (2 * m)))) (contractionValue t s l j)
        ((t (s + ((l - (j + 1) : ℕ) : ZMod (2 * m)))).φ (FreeAlgebra.ι R p))

/-- The contraction of the arc to its last slice. -/
private def contraction (t : ZMod (2 * m) → Twist R (Fin n)) (s : ZMod (2 * m)) (l : ℕ) :
    FreeAlgebra R (SlicedChord n m) →ₗ[R] FreeAlgebra R (SlicedChord n m) :=
  twistedDer (retraction t s l) (AlgHom.id R _) fun
    | .a σ p => contractionValue t s l (l - ZMod.val (σ - s)) p
    | _ => 0

private theorem contraction_mul (x y : FreeAlgebra R (SlicedChord n m)) :
    contraction t s l (x * y) =
      retraction t s l x * contraction t s l y + contraction t s l x * y :=
  twistedDer_mul ..

private theorem contraction_cords (hl : l < 2 * m) {k : ℕ} (hk : k ≤ l)
    (x : CordAlg R (Fin n)) :
    contraction t s l (cords R (s + (k : ZMod (2 * m))) x) =
      twistedDer ((retraction t s l).comp (cords R (s + (k : ZMod (2 * m)))))
        (cords R (s + (k : ZMod (2 * m)))) (contractionValue t s l (l - k)) x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [contraction]
  | grade1 p =>
    rw [twistedDer_ι, cords, FreeAlgebra.lift_ι_apply, contraction, twistedDer_ι]
    exact congrArg (fun j => contractionValue t s l (l - j) p) (val_add_sub s (hk.trans_lt hl))
  | mul x y hx hy => rw [map_mul, contraction_mul, hx, hy, twistedDer_mul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

private theorem contraction_last (hl : l < 2 * m) (p : OffDiag (Fin n)) :
    contraction t s l (FreeAlgebra.ι R (.a (s + (l : ZMod (2 * m))) p)) = 0 := by
  have h := contraction_cords (t := t) (s := s) hl le_rfl (FreeAlgebra.ι R p)
  rwa [twistedDer_ι, Nat.sub_self, cords, FreeAlgebra.lift_ι_apply] at h

private theorem contraction_a (hl : l < 2 * m) {k : ℕ} (hk : k < l)
    (p : OffDiag (Fin n)) :
    contraction t s l (FreeAlgebra.ι R (.a (s + (k : ZMod (2 * m))) p)) =
      FreeAlgebra.ι R (.b (s + (k : ZMod (2 * m))) p) + contraction t s l
        (cords R (s + (k : ZMod (2 * m)) + 1) ((t (s + (k : ZMod (2 * m)))).φ
          (FreeAlgebra.ι R p))) := by
  have h := contraction_cords (t := t) (s := s) hl hk.le (FreeAlgebra.ι R p)
  have h' := contraction_cords (t := t) (s := s) hl (k := k + 1) hk
    ((t (s + (k : ZMod (2 * m)))).φ (FreeAlgebra.ι R p))
  rw [Nat.cast_succ, ← add_assoc] at h'
  rw [twistedDer_ι, cords, FreeAlgebra.lift_ι_apply, show l - k = l - (k + 1) + 1 by omega,
    contractionValue, show l - (l - (k + 1) + 1) = k by omega,
    show l - (l - (k + 1)) = k + 1 by omega, Nat.cast_succ, ← add_assoc] at h
  rw [h, h']

/-- The values of a twisted derivation lie in each module that contains those on the generators. -/
private theorem twistedDer_mem {X S : Type*} [Ring S] [Algebra R S]
    {f g : FreeAlgebra R X →ₐ[R] S} {h : X → S} {M : Submodule R S}
    (hf : ∀ x, ∀ y ∈ M, f x * y ∈ M) (hg : ∀ x, ∀ y ∈ M, y * g x ∈ M) (hh : ∀ x, h x ∈ M)
    (x : FreeAlgebra R X) : twistedDer f g h x ∈ M := by
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [twistedDer_algebraMap]; exact zero_mem M
  | grade1 x => rw [twistedDer_ι]; exact hh x
  | mul x y hx hy => rw [twistedDer_mul]; exact add_mem (hf x _ hy) (hg y _ hx)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- The cords of a slice of an arc lie in the algebra of the arc. -/
theorem cords_mem_arc {k : ℕ} (hk : k ≤ l) (x : CordAlg R (Fin n)) :
    cords R (s + (k : ZMod (2 * m))) x ∈ arc R s l := by
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact (arc R s l).algebraMap_mem r
  | grade1 p =>
    rw [cords, FreeAlgebra.lift_ι_apply]
    exact Algebra.subset_adjoin (.inl ⟨k, hk, p, rfl⟩)
  | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- Cords have degree zero. -/
theorem cords_mem_homog (s : ZMod (2 * m)) (x : CordAlg R (Fin n)) :
    cords R s x ∈ homog R SlicedChord.degree 0 := by
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact algebraMap_mem_homog r
  | grade1 p =>
    rw [cords, FreeAlgebra.lift_ι_apply]
    exact ι_mem_homog SlicedChord.degree (.a s p : SlicedChord n m)
  | mul x y hx hy => simpa using mul_mem_homog hx hy
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

private theorem retraction_ι_mem_homog (x : SlicedChord n m) :
    retraction t s l (FreeAlgebra.ι R x) ∈ homog R SlicedChord.degree x.degree := by
  cases x with
  | a => exact cords_mem_homog _ _
  | _ => simp [retraction, endValue]

private theorem contractionValue_mem_homog (j : ℕ) (p : OffDiag (Fin n)) :
    contractionValue t s l j p ∈ homog R SlicedChord.degree 1 := by
  induction j generalizing p with
  | zero => exact zero_mem _
  | succ j ih =>
    refine add_mem (ι_mem_homog SlicedChord.degree (.b _ p : SlicedChord n m)) (twistedDer_mem
      (fun x y hy => ?_) (fun x y hy => ?_) ih _)
    · exact zero_add 1 ▸ mul_mem_homog (cords_mem_homog _ _) hy
    · exact add_zero 1 ▸ mul_mem_homog hy (cords_mem_homog _ _)

private theorem contractionValue_mem_arc {j : ℕ} (hj : j ≤ l)
    (p : OffDiag (Fin n)) : contractionValue t s l j p ∈ arc R s l := by
  induction j generalizing p with
  | zero => exact zero_mem _
  | succ j ih =>
    rw [contractionValue]
    refine add_mem (Algebra.subset_adjoin (.inr ⟨l - (j + 1), by omega, p, rfl⟩)) ?_
    refine twistedDer_mem (M := Subalgebra.toSubmodule (arc R s l)) (fun x y hy => ?_)
      (fun x y hy => ?_) (ih (by omega)) _
    · exact (arc R s l).mul_mem (cords_mem_arc le_rfl _) hy
    · exact (arc R s l).mul_mem hy (cords_mem_arc (Nat.sub_le _ _) _)

private theorem contraction_mem_arc (hx : x ∈ arc R s l) : contraction t s l x ∈ arc R s l := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, p, rfl⟩ | ⟨k, hk, p, rfl⟩
    · rw [contraction, twistedDer_ι]
      exact contractionValue_mem_arc (Nat.sub_le _ _) p
    · rw [contraction, twistedDer_ι]
      exact zero_mem _
  | algebraMap r => rw [contraction, twistedDer_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [contraction_mul]
    exact add_mem (mul_mem (cords_mem_arc le_rfl _) hy) (mul_mem hx hy')

private theorem contraction_ι_mem_homog (x : SlicedChord n m) :
    contraction t s l (FreeAlgebra.ι R x) ∈ homog R SlicedChord.degree (x.degree + 1) := by
  rw [contraction, twistedDer_ι]
  cases x with
  | a => exact contractionValue_mem_homog _ _
  | _ => exact zero_mem _

private theorem contraction_mem_homog {k : ℕ} (hx : x ∈ homog R SlicedChord.degree k) :
    contraction t s l x ∈ homog R SlicedChord.degree (k + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl, rfl⟩ := hx
    induction u with
    | nil =>
      simp only [List.map_nil, List.prod_nil, contraction, twistedDer_one]
      exact zero_mem _
    | cons a u ih =>
      have hu : (u.map (FreeAlgebra.ι R)).prod ∈
          homog R SlicedChord.degree (u.map SlicedChord.degree).sum :=
        Submodule.subset_span ⟨u, rfl, rfl⟩
      simp only [List.map_cons, List.prod_cons, List.sum_cons, contraction_mul]
      refine add_mem ?_ ?_
      · rw [add_assoc]
        exact mul_mem_homog (retraction_ι_mem_homog a) ih
      · rw [add_right_comm]
        exact mul_mem_homog (contraction_ι_mem_homog a) hu
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

private theorem parity_retraction (x : FreeAlgebra R (SlicedChord n m)) :
    parity R SlicedChord.degree (retraction t s l x) = retraction t s l x := by
  rw [retraction, AlgHom.comp_apply, parity_of_mem_homog (cords_mem_homog _ _), pow_zero, one_smul]

private theorem retraction_parity (x : FreeAlgebra R (SlicedChord n m)) :
    retraction t s l (parity R SlicedChord.degree x) = retraction t s l x := by
  rw [← parity_map retraction_ι_mem_homog, parity_retraction]

private theorem contraction_parity (x : FreeAlgebra R (SlicedChord n m)) :
    contraction t s l (parity R SlicedChord.degree x) =
      -parity R SlicedChord.degree (contraction t s l x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, contraction, twistedDer_algebraMap, map_zero, neg_zero]
  | grade1 x =>
    rw [parity_ι, map_smul, parity_of_mem_homog (contraction_ι_mem_homog x), pow_succ, mul_neg_one,
      neg_smul, neg_neg]
  | mul x y hx hy =>
    rw [map_mul, contraction_mul, hx, hy, retraction_parity, contraction_mul, map_add, map_mul,
      map_mul, parity_retraction]
    noncomm_ring
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]

/-- The contraction joins the identity and the retraction on products once it does so on the
factors. -/
private theorem homotopy_mul {x y : FreeAlgebra R (SlicedChord n m)}
    (h : ∀ z, signedDer SlicedChord.degree d (retraction t s l z) = 0)
    (h0 : retraction t s l (signedDer SlicedChord.degree d x) = 0)
    (hx : signedDer SlicedChord.degree d (contraction t s l x) +
      contraction t s l (signedDer SlicedChord.degree d x) = x - retraction t s l x)
    (hy : signedDer SlicedChord.degree d (contraction t s l y) +
      contraction t s l (signedDer SlicedChord.degree d y) = y - retraction t s l y) :
    signedDer SlicedChord.degree d (contraction t s l (x * y)) +
      contraction t s l (signedDer SlicedChord.degree d (x * y)) =
        x * y - retraction t s l (x * y) := by
  rw [contraction_mul, map_add, signedDer_mul, signedDer_mul, signedDer_mul, map_add,
    contraction_mul, contraction_mul, h, h0, parity_retraction, retraction_parity,
    contraction_parity, map_mul]
  linear_combination (norm := noncomm_ring) congrArg (fun z => retraction t s l x * z) hy +
    congrArg (fun z => z * y) hx

/-- The differential of cords is zero. -/
theorem signedDer_cords (ha : ∀ s p, d (.a s p) = 0) (s : ZMod (2 * m))
    (x : CordAlg R (Fin n)) : signedDer SlicedChord.degree d (cords R s x) = 0 := by
  refine signedDer_eq_zero_of_mem_homog_zero (fun x hx => ?_) (cords_mem_homog s x)
  cases x with
  | a => exact ha _ _
  | _ => simp [SlicedChord.degree] at hx

/-- The contraction joins the identity and the retraction on the cords of each slice of the arc. -/
private theorem homotopy_cords (ha : ∀ s p, d (.a s p) = 0)
    (hb : ∀ s p, d (.b s p) =
      FreeAlgebra.ι R (.a s p) - cords R (s + 1) ((t s).φ (FreeAlgebra.ι R p)))
    (hl : l < 2 * m) {k : ℕ} (hk : k ≤ l) (x : CordAlg R (Fin n)) :
    signedDer SlicedChord.degree d (contraction t s l (cords R (s + (k : ZMod (2 * m))) x)) =
      cords R (s + (k : ZMod (2 * m))) x -
        retraction t s l (cords R (s + (k : ZMod (2 * m))) x) := by
  have h (z) : signedDer SlicedChord.degree d (retraction t s l z) = 0 := signedDer_cords ha _ _
  have step {σ : ZMod (2 * m)} (H : ∀ p, signedDer SlicedChord.degree d (contraction t s l
      (FreeAlgebra.ι R (.a σ p))) = FreeAlgebra.ι R (.a σ p) -
        retraction t s l (FreeAlgebra.ι R (.a σ p))) (x : CordAlg R (Fin n)) :
      signedDer SlicedChord.degree d (contraction t s l (cords R σ x)) =
        cords R σ x - retraction t s l (cords R σ x) := by
    induction x using FreeAlgebra.induction with
    | grade0 r => simp [contraction]
    | grade1 p => rw [cords, FreeAlgebra.lift_ι_apply]; exact H p
    | mul x y hx hy =>
      have hz (z) : contraction t s l (signedDer SlicedChord.degree d (cords R σ z)) = 0 := by
        rw [signedDer_cords ha, map_zero]
      have := homotopy_mul (x := cords R σ x) (y := cords R σ y) h
        (by rw [signedDer_cords ha, map_zero]) (by rw [hz, add_zero, hx]) (by rw [hz, add_zero, hy])
      rwa [← map_mul, hz, add_zero] at this
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]; abel
  induction hk using Nat.decreasingInduction generalizing x with
  | self =>
    refine step (fun p => ?_) x
    have := endValue_cords (t := t) (s := s) hl le_rfl (FreeAlgebra.ι R p)
    rw [cords, FreeAlgebra.lift_ι_apply, Nat.sub_self] at this
    rw [contraction_last hl, map_zero, retraction, AlgHom.comp_apply, this]
    simp [steps, cords]
  | of_succ k hk ih =>
    refine step (fun p => ?_) x
    have := ih ((t (s + (k : ZMod (2 * m)))).φ (FreeAlgebra.ι R p))
    rw [Nat.cast_succ, ← add_assoc] at this
    rw [contraction_a hl hk, map_add, signedDer_ι, hb, this, retraction, AlgHom.comp_apply,
      AlgHom.comp_apply, endValue_a hl hk]
    abel

/-- **Open arcs are contractible**: a cycle in the short chords of an open arc whose value at the
last slice is zero is a boundary. -/
theorem exists_signedDer_eq (ha : ∀ s p, d (.a s p) = 0)
    (hb : ∀ s p, d (.b s p) =
      FreeAlgebra.ι R (.a s p) - cords R (s + 1) ((t s).φ (FreeAlgebra.ι R p)))
    (hl : l < 2 * m) (hx : x ∈ arc R s l) (hd : signedDer SlicedChord.degree d x = 0)
    (h0 : endValue t s l x = 0) :
    ∃ y ∈ arc R s l, signedDer SlicedChord.degree d y = x ∧
      ∀ k, x ∈ homog R SlicedChord.degree k → y ∈ homog R SlicedChord.degree (k + 1) := by
  have key : signedDer SlicedChord.degree d (contraction t s l x) +
      contraction t s l (signedDer SlicedChord.degree d x) = x - retraction t s l x := by
    clear hd h0
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨k, hk, p, rfl⟩ | ⟨k, hk, p, rfl⟩
      · have := homotopy_cords (s := s) ha hb hl hk (FreeAlgebra.ι R p)
        rw [cords, FreeAlgebra.lift_ι_apply] at this
        rw [signedDer_ι, ha, map_zero, add_zero, this]
      · rw [signedDer_ι, hb, map_sub, contraction_a hl hk, add_sub_cancel_right]
        simp [contraction, retraction, endValue]
    | algebraMap r => simp [contraction]
    | add x y _ _ hx hy =>
      rw [map_add, map_add, map_add, map_add, map_add]
      linear_combination (norm := abel) hx + hy
    | mul x y hx' _ hx hy =>
      refine homotopy_mul (fun z => signedDer_cords ha _ _) ?_ hx hy
      rw [retraction, AlgHom.comp_apply, endValue_signedDer ha hb hl hx', map_zero]
  refine ⟨contraction t s l x, contraction_mem_arc hx, ?_, fun k hk => contraction_mem_homog hk⟩
  rwa [hd, map_zero, add_zero, retraction, AlgHom.comp_apply, h0, map_zero, sub_zero] at key

end KnotContact.Thin
