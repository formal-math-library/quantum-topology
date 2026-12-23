/-
An invariant of the moves of the Kirby calculus that sees the orientation.
-/
import Canon.Lemmas.HandleCalculus.KirbyMove.DotInvariant
import Canon.Lemmas.HandleCalculus.KirbyMove.Examples
import Canon.Lemmas.HandleCalculus.KirbyMove.SlideData
import Canon.Lemmas.Kirby.SlideLinking

/-!
# Squares modulo four

A combination of framed circles with coefficients modulo 4 that links every dotted circle evenly
has a square modulo 4 in the linking matrix of the diagram.

* `HandleCalculus.SquareInvariant.HasSquare c`: some such combination has square `c`.
* `HandleCalculus.SquareInvariant.hasSquare_iff_of_moveEquivalent`: the moves keep this.
* `HandleCalculus.SquareInvariant.not_moveEquivalent_hopfLink_empty`: the Hopf link with framings
  `0`, for `S² × S²`, is not related to the empty diagram, so stabilising is no move.
* `HandleCalculus.SquareInvariant.not_moveEquivalent_mirror`: the unknots with framings `1` and
  `-1`, the two orientations of the projective plane, are not related.
-/

open scoped Manifold ContDiff Matrix
open Metric Set Matrix

noncomputable section

namespace HandleCalculus.SquareInvariant

open KirbyDiagram DotInvariant

/-- The linking matrix of a diagram modulo 4, the framings on the diagonal. -/
def intersection (D : KirbyDiagram) :
    Matrix (Fin D.numComponents) (Fin D.numComponents) (ZMod 4) :=
  (D.link.toLink.linkingMatrix D.link.framing).map (Int.cast : ℤ → ZMod 4)

/-- A combination of the framed circles that links every dotted circle evenly. -/
def IsCycle (D : KirbyDiagram) (v : Fin D.numComponents → ZMod 4) : Prop :=
  (∀ d ∈ D.dotted, v d = 0) ∧ ∀ d ∈ D.dotted, 2 * (intersection D *ᵥ v) d = 0

/-- The square of a combination. -/
def quad (D : KirbyDiagram) (v : Fin D.numComponents → ZMod 4) : ZMod 4 :=
  v ⬝ᵥ intersection D *ᵥ v

/-- Some combination that links the dotted circles evenly has square `c` modulo 4. -/
def HasSquare (c : ZMod 4) (D : KirbyDiagram) : Prop := ∃ v, IsCycle D v ∧ quad D v = c

theorem intersection_self (D : KirbyDiagram) (k : Fin D.numComponents) :
    intersection D k k = (D.link.framing k : ZMod 4) := by
  simp [intersection, Knot.Link.linkingMatrix]

theorem intersection_of_ne (D : KirbyDiagram) {k l : Fin D.numComponents} (h : k ≠ l) :
    intersection D k l = (D.link.toLink.sphereLinkingNumber k l : ZMod 4) := by
  simp [intersection, Knot.Link.linkingMatrix, h]

theorem intersection_symm (D : KirbyDiagram) (k l : Fin D.numComponents) :
    intersection D k l = intersection D l k := by
  rcases eq_or_ne k l with rfl | h
  · rfl
  · rw [intersection_of_ne D h, intersection_of_ne D h.symm,
      D.link.toLink.sphereLinkingNumber_symm]

/-- Integers of equal parity have equal doubles modulo 4. -/
theorem two_mul_cast_eq {a b : ℤ} (h : (a : ZMod 2) = b) : 2 * (a : ZMod 4) = 2 * b := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b 2).1 h
  obtain rfl : b = a + 2 * c := by push_cast at hc; omega
  push_cast
  have h4 : (4 : ZMod 4) = 0 := rfl
  linear_combination (-(c : ZMod 4)) * h4

/-- A combination read through a matching of the components. -/
theorem reindexed {D D' : KirbyDiagram} (e : Fin D.numComponents ≃ Fin D'.numComponents)
    (hd : ∀ k, e k ∈ D'.dotted ↔ k ∈ D.dotted) (v : Fin D'.numComponents → ZMod 4) :
    (IsCycle D' v ↔ (∀ d ∈ D.dotted, v (e d) = 0) ∧
      ∀ d ∈ D.dotted, 2 * ((intersection D').submatrix e e *ᵥ (v ∘ e)) d = 0) ∧
    quad D' v = (v ∘ e) ⬝ᵥ (intersection D').submatrix e e *ᵥ (v ∘ e) := by
  have h : ∀ k, ((intersection D').submatrix e e *ᵥ (v ∘ e)) k = (intersection D' *ᵥ v) (e k) :=
    fun k => e.sum_comp fun l => intersection D' (e k) l * v l
  refine ⟨⟨fun ⟨h0, h1⟩ => ⟨fun d hdd => h0 _ ((hd d).2 hdd), fun d hdd => ?_⟩,
    fun ⟨h0, h1⟩ => ⟨fun d hdd => ?_, fun d hdd => ?_⟩⟩, ?_⟩
  · rw [h]
    exact h1 _ ((hd d).2 hdd)
  · obtain ⟨d, rfl⟩ := e.surjective d
    exact h0 d ((hd d).1 hdd)
  · obtain ⟨d, rfl⟩ := e.surjective d
    rw [← h]
    exact h1 d ((hd d).1 hdd)
  · refine (e.sum_comp fun k => v k * (intersection D' *ᵥ v) k).symm.trans
      (Finset.sum_congr rfl fun k _ => ?_)
    rw [Function.comp_apply, h]

/-- Isotopy keeps the property. -/
theorem hasSquare_of_isIsotopic {q : ZMod 4} {D D' : KirbyDiagram} (h : D.IsIsotopic D')
    (h' : HasSquare q D') : HasSquare q D := by
  obtain ⟨e, ε, hi, hfr, hd⟩ := h
  obtain ⟨v, ⟨hv0, hv1⟩, hq⟩ := h'
  let σ : Fin D'.numComponents → ZMod 4 := fun k => if ε k then -1 else 1
  have hσ : ∀ k, σ k * σ k = 1 := fun k => by
    cases hε : ε k <;> simp [σ, hε]
  have hM : ∀ k l, intersection D' k l = σ k * σ l * intersection D (e k) (e l) := fun k l => by
    rcases eq_or_ne k l with rfl | hkl
    · rw [intersection_self, intersection_self, hσ, hfr, one_mul]
    · rw [intersection_of_ne D' hkl, intersection_of_ne D (e.injective.ne hkl),
        ← hi.sphereLinkingNumber_eq, Knot.Link.sphereLinkingNumber_reorient,
        Knot.Link.sphereLinkingNumber_sublink]
      cases hk : ε k <;> cases hl : ε l <;> simp [σ, hk, hl]
  let w : Fin D.numComponents → ZMod 4 := fun l => σ (e.symm l) * v (e.symm l)
  have hw : ∀ k, (intersection D' *ᵥ v) k = σ k * (intersection D *ᵥ w) (e k) := fun k => by
    simp only [mulVec, dotProduct, Finset.mul_sum, hM]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [w, e.symm_apply_apply]
    ring
  refine ⟨w, ⟨fun d hdd => ?_, fun d hdd => ?_⟩, ?_⟩
  · obtain ⟨k, rfl⟩ := e.surjective d
    simp [w, hv0 k ((hd k).2 hdd)]
  · obtain ⟨k, rfl⟩ := e.surjective d
    have h1 := hv1 k ((hd k).2 hdd)
    rw [hw] at h1
    calc 2 * (intersection D *ᵥ w) (e k)
        = σ k * σ k * (2 * (intersection D *ᵥ w) (e k)) := by rw [hσ, one_mul]
      _ = σ k * (2 * (σ k * (intersection D *ᵥ w) (e k))) := by ring
      _ = 0 := by rw [h1, mul_zero]
  · rw [← hq]
    refine (e.sum_comp fun l => w l * (intersection D *ᵥ w) l).symm.trans
      (Finset.sum_congr rfl fun k _ => ?_)
    simp only [hw, w, e.symm_apply_apply]
    ring

/-- The effect of a slide on a combination: in the old matrix it is the combination with the
coefficient of `i` changed by its sign and added, with a sign, to that of `j`. -/
theorem slide_mulVec {n : Type*} [Fintype n] [DecidableEq n] {M N : Matrix n n (ZMod 4)}
    (hM : ∀ k l, M k l = M l k) (hN : ∀ k l, N k l = N l k) {i j : n} (hij : i ≠ j) {s t : ZMod 4}
    (hs : s * s = 1) (ht : t * t = 1) (h0 : ∀ k l, k ≠ i → l ≠ i → N k l = M k l)
    (h1 : ∀ k, k ≠ i → N i k = s * M i k + t * M j k)
    (h2 : N i i = M i i + M j j + 2 * (s * t * M i j)) (v : n → ZMod 4) :
    let z := v + Pi.single i ((s - 1) * v i) + Pi.single j (t * v i)
    N *ᵥ v = M *ᵥ z + Pi.single i ((s - 1) * (M *ᵥ z) i + t * (M *ᵥ z) j) ∧
      v ⬝ᵥ N *ᵥ v = z ⬝ᵥ M *ᵥ z := by
  intro z
  have hz : ∀ k, (M *ᵥ z) k = (M *ᵥ v) k + M k i * ((s - 1) * v i) + M k j * (t * v i) :=
    fun k => by
      simp [z, mulVec_add, mulVec_single]
  have hvec : N *ᵥ v = M *ᵥ z + Pi.single i ((s - 1) * (M *ᵥ z) i + t * (M *ᵥ z) j) := by
    funext k
    rcases eq_or_ne k i with rfl | hk
    · rw [Pi.add_apply, Pi.single_eq_same, hz, hz]
      have hrow : ∀ l, N k l * v l = s * (M k l * v l) + t * (M j l * v l) +
          if l = k then (N k k - (s * M k k + t * M j k)) * v k else 0 := fun l => by
        rcases eq_or_ne l k with rfl | hl
        · rw [if_pos rfl]
          ring
        · rw [if_neg hl, h1 l hl]
          ring
      have hsum : (N *ᵥ v) k = s * (M *ᵥ v) k + t * (M *ᵥ v) j +
          (N k k - (s * M k k + t * M j k)) * v k := by
        simp only [mulVec, dotProduct, hrow, Finset.sum_add_distrib, Finset.mul_sum,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hsum, h2, hM j k]
      linear_combination (-(v k * M k k)) * hs + (-(v k * M j j)) * ht
    · rw [Pi.add_apply, Pi.single_eq_of_ne hk, add_zero, hz]
      have hrow : ∀ l, N k l * v l = M k l * v l +
          if l = i then ((s - 1) * M k i + t * M k j) * v i else 0 := fun l => by
        rcases eq_or_ne l i with rfl | hl
        · rw [if_pos rfl, hN k l, h1 k hk, hM l k, hM j k]
          ring
        · rw [if_neg hl, h0 k l hk hl, add_zero]
      simp only [mulVec, dotProduct, hrow, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      ring
  refine ⟨hvec, ?_⟩
  rw [hvec, dotProduct_add, dotProduct_single]
  simp only [z, add_dotProduct, single_dotProduct]
  ring

/-- Slides of framed circles keep the property. -/
theorem hasSquare_iff_of_isHandleSlideAt {q : ZMod 4} {D D' : KirbyDiagram}
    {e : Fin D.numComponents ≃ Fin D'.numComponents} {i j : Fin D.numComponents}
    (hd : ∀ k, e k ∈ D'.dotted ↔ k ∈ D.dotted) (hi : i ∉ D.dotted)
    (h : Kirby.IsHandleSlideAt e i j D.link D'.link) : HasSquare q D ↔ HasSquare q D' := by
  obtain ⟨hij, hkeep, ε, T, b, hfr, hbk, -, ⟨⟨hb, hbi, -, hb₁, hb₂⟩, -, hsub, h₁, h₂, -⟩, hc₁,
    hc₂, hfr'⟩ := h
  obtain ⟨s, t, hs, ht, hfi, hij', hik⟩ :=
    Kirby.exists_sign_slide e hij hkeep ε T hfr hbk hb hbi hb₁ hb₂ hsub h₁ h₂ hc₁ hc₂ hfr'
  obtain ⟨m0, m1, m2⟩ := Kirby.submatrix_linkingMatrix_of_sign_slide e hij hkeep hfi hij' hik
  set M := intersection D with hMdef
  set N := (intersection D').submatrix e e with hNdef
  have hs' : (s : ZMod 4) * s = 1 := by rcases hs with rfl | rfl <;> simp
  have ht' : (t : ZMod 4) * t = 1 := by rcases ht with rfl | rfl <;> simp
  have key := fun v => slide_mulVec (M := M) (N := N) (intersection_symm D)
    (fun k l => intersection_symm D' _ _) hij hs' ht'
    (fun k l hk hl => congrArg (Int.cast : ℤ → ZMod 4) (m0 k l hk hl))
    (fun k hk => (congrArg (Int.cast : ℤ → ZMod 4) (m1 k hk)).trans (by
      push_cast; rfl))
    ((congrArg (Int.cast : ℤ → ZMod 4) m2).trans (by push_cast; rfl)) v
  have hjj : j ∈ D.dotted → M j j = 0 := fun hjd => by
    rw [hMdef, intersection_self, D.framing_dotted j hjd, Int.cast_zero]
  have hdd' : ∀ d ∈ D.dotted, j ∈ D.dotted → M d j = 0 := fun d hdd hjd => by
    rcases eq_or_ne d j with rfl | hdj
    · exact hjj hjd
    · rw [hMdef, intersection_of_ne D hdj, D.sphereLinkingNumber_eq_zero_of_mem_dotted hdd hjd,
        Int.cast_zero]
  -- the old combination `w` of a new one `v`, which differs from `z` at a dotted `j` alone
  have step : ∀ (v w : Fin D.numComponents → ZMod 4) (a : ZMod 4),
      (a ≠ 0 → j ∈ D.dotted) →
      v + Pi.single i (((s : ZMod 4) - 1) * v i) + Pi.single j ((t : ZMod 4) * v i) =
        w + Pi.single j a →
      (∀ d ∈ D.dotted, w d = v d) →
      (((∀ d ∈ D.dotted, v d = 0) ∧ ∀ d ∈ D.dotted, 2 * (N *ᵥ v) d = 0) ↔ IsCycle D w) ∧
        (IsCycle D w → v ⬝ᵥ N *ᵥ v = quad D w) := by
    intro v w a ha hz hvw
    obtain ⟨hv1, hv2⟩ := key v
    rw [hz] at hv1 hv2
    have hcol : ∀ d ∈ D.dotted, (M *ᵥ Pi.single j a) d = 0 := fun d hdd => by
      by_cases ha0 : a = 0
      · simp [ha0]
      · simp [mulVec_single, hdd' d hdd (ha ha0)]
    have hrow : ∀ d ∈ D.dotted, (N *ᵥ v) d = (M *ᵥ w) d := fun d hdd => by
      rw [hv1, Pi.add_apply, Pi.single_eq_of_ne (show d ≠ i from fun he => hi (he ▸ hdd)), add_zero,
        mulVec_add,
        Pi.add_apply, hcol d hdd, add_zero]
    refine ⟨and_congr (forall₂_congr fun d hdd => by rw [hvw d hdd])
      (forall₂_congr fun d hdd => by rw [hrow d hdd]), fun hw => ?_⟩
    rw [hv2, quad, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      single_dotProduct, single_dotProduct]
    by_cases ha0 : a = 0
    · simp [ha0, hMdef]
    · have hwj := hw.2 j (ha ha0)
      have e1 : w ⬝ᵥ M *ᵥ Pi.single j a = a * (M *ᵥ w) j := by
        rw [dotProduct_mulVec, dotProduct_single, mul_comm a]
        refine congrArg (· * a) ?_
        simp only [vecMul, mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hMdef, intersection_symm D k j, mul_comm]
      have e2 : (M *ᵥ Pi.single j a) j = 0 := hcol j (ha ha0)
      rw [e1, e2]
      linear_combination a * hwj
  constructor
  · rintro ⟨w, hw, hq⟩
    classical
    let c : ZMod 4 := if j ∈ D.dotted then 0 else -((t : ZMod 4) * (s * w i))
    let v := w + Pi.single i (((s : ZMod 4) - 1) * w i) + Pi.single j c
    have hvi : v i = s * w i := by
      simp [v, Pi.single_eq_of_ne hij]
      ring
    obtain ⟨hiff, hquad⟩ := step v w ((t : ZMod 4) * v i + c) (fun h => by
        by_contra hjd
        simp [c, hjd, hvi] at h) (by
        funext k
        simp only [Pi.add_apply, hvi]
        rcases eq_or_ne k i with rfl | hk
        · simp [v, Pi.single_eq_of_ne hij]
          linear_combination (w k) * hs'
        · rcases eq_or_ne k j with rfl | hkj
          · simp [v, Pi.single_eq_of_ne hk]
            ring
          · simp [v, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hkj]) (fun d hdd => by
        rcases eq_or_ne d j with rfl | hdj
        · simp [v, c, hdd, Pi.single_eq_of_ne (Ne.symm hij)]
        · simp [v, Pi.single_eq_of_ne hdj, Pi.single_eq_of_ne (fun he : d = i => hi (he ▸ hdd))])
    refine ⟨v ∘ e.symm, (reindexed e hd _).1.2 ?_, ?_⟩
    · simpa [Function.comp_assoc] using hiff.2 hw
    · rw [(reindexed e hd _).2, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      exact (hquad hw).trans hq
  · rintro ⟨v', hv', hq⟩
    classical
    let v := v' ∘ e
    let a : ZMod 4 := if j ∈ D.dotted then (t : ZMod 4) * v i else 0
    let w := v + Pi.single i (((s : ZMod 4) - 1) * v i) + Pi.single j ((t : ZMod 4) * v i - a)
    obtain ⟨hiff, hquad⟩ := step v w a (fun h => by
        by_contra hjd
        exact h (if_neg hjd)) (by
        funext k
        simp only [w, Pi.add_apply]
        rcases eq_or_ne k j with rfl | hkj
        · simp only [Pi.single_eq_same]
          ring
        · simp [Pi.single_eq_of_ne hkj]) (fun d hdd => by
        rcases eq_or_ne d j with rfl | hdj
        · simp [w, a, hdd, Pi.single_eq_of_ne (Ne.symm hij)]
        · simp [w, Pi.single_eq_of_ne hdj, Pi.single_eq_of_ne (fun he : d = i => hi (he ▸ hdd))])
    have hw := hiff.1 ((reindexed e hd v').1.1 hv')
    refine ⟨w, hw, ?_⟩
    rw [← hquad hw, ← hq, (reindexed e hd v').2]

/-- Slides of dotted circles keep the property. -/
theorem hasSquare_iff_of_isDottedSlideAt {q : ZMod 4} {D D' : KirbyDiagram}
    {e : Fin D.numComponents ≃ Fin D'.numComponents} {i j : Fin D.numComponents}
    (hd : ∀ k, e k ∈ D'.dotted ↔ k ∈ D.dotted) (h : D.IsDottedSlideAt D' e i j) :
    HasSquare q D ↔ HasSquare q D' := by
  obtain ⟨hij, hi, hj, hkeep, -⟩ := id h
  have hsame : ∀ k l, k ≠ i → l ≠ i → intersection D' (e k) (e l) = intersection D k l := by
    intro k l hk hl
    rcases eq_or_ne k l with rfl | hkl
    · rw [intersection_self, intersection_self, (hkeep k hk).2]
    · rw [intersection_of_ne D' (e.injective.ne hkl), intersection_of_ne D hkl,
        Kirby.sphereLinkingNumber_eq_of_eq hkl (hkeep k hk).1 (hkeep l hl).1]
  have key : ∀ v : Fin D.numComponents → ZMod 4, (∀ d ∈ D.dotted, v d = 0) →
      ((∀ d ∈ D.dotted, 2 * ((intersection D').submatrix e e *ᵥ v) d = 0) ↔
        ∀ d ∈ D.dotted, 2 * (intersection D *ᵥ v) d = 0) ∧
      v ⬝ᵥ (intersection D').submatrix e e *ᵥ v = v ⬝ᵥ intersection D *ᵥ v := by
    intro v hv
    have hrow : ∀ k, k ≠ i →
        ((intersection D').submatrix e e *ᵥ v) k = (intersection D *ᵥ v) k := fun k hk => by
      simp only [mulVec, dotProduct, submatrix_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases eq_or_ne l i with rfl | hl
      · simp [hv l hi]
      · rw [hsame k l hk hl]
    have hi2 : 2 * ((intersection D').submatrix e e *ᵥ v) i =
        2 * (intersection D *ᵥ v) i + 2 * (intersection D *ᵥ v) j := by
      simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l ∈ D.dotted
      · simp [hv l hl]
      have hli : l ≠ i := fun he => hl (he ▸ hi)
      have hlj : l ≠ j := fun he => hl (he ▸ hj)
      rw [submatrix_apply, intersection_symm D', intersection_symm D i, intersection_symm D j,
        intersection_of_ne D' (e.injective.ne hli), intersection_of_ne D hli,
        intersection_of_ne D hlj]
      have e1 : (D'.link.toLink.sphereLinkingNumber (e l) (e i) : ZMod 2) =
          ((D.link.toLink.sphereLinkingNumber l i + D.link.toLink.sphereLinkingNumber l j : ℤ) :
            ZMod 2) := by
        rw [Int.cast_add]
        exact parity_dottedSlide h hl
      have e2 := two_mul_cast_eq e1
      push_cast at e2
      linear_combination (v l) * e2
    refine ⟨⟨fun hs d hdd => ?_, fun hs d hdd => ?_⟩, Finset.sum_congr rfl fun k _ => ?_⟩
    · rcases eq_or_ne d i with rfl | hdi
      · have h1 := hs d hdd
        have h2 := hs j hj
        rw [hrow j (Ne.symm hij)] at h2
        rw [hi2, h2, add_zero] at h1
        exact h1
      · rw [← hrow d hdi]
        exact hs d hdd
    · rcases eq_or_ne d i with rfl | hdi
      · rw [hi2, hs d hdd, hs j hj, add_zero]
      · rw [hrow d hdi]
        exact hs d hdd
    · rcases eq_or_ne k i with rfl | hk
      · simp [hv k hi]
      · rw [hrow k hk]
  constructor
  · rintro ⟨w, ⟨h0, h1⟩, hq⟩
    refine ⟨w ∘ e.symm, (reindexed e hd _).1.2 ?_, ?_⟩
    · simpa [Function.comp_assoc] using And.intro h0 ((key w h0).1.2 h1)
    · rw [(reindexed e hd _).2, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      exact (key w h0).2.trans hq
  · rintro ⟨v, hv, hq⟩
    obtain ⟨h0, h1⟩ := (reindexed e hd v).1.1 hv
    exact ⟨v ∘ e, ⟨h0, (key _ h0).1.1 h1⟩,
      (key _ h0).2.symm.trans ((reindexed e hd v).2.symm.trans hq)⟩

/-- Slides keep the property. -/
theorem hasSquare_iff_of_isSlide {q : ZMod 4} {D D' : KirbyDiagram} (h : D.IsSlide D') :
    HasSquare q D ↔ HasSquare q D' := by
  obtain ⟨e, i, j, hd, h⟩ := h
  have hd' : ∀ k, e k ∈ D'.dotted ↔ k ∈ D.dotted := fun k => by
    rw [hd, e.injective.mem_set_image]
  rcases h with ⟨hi, h⟩ | h
  · exact hasSquare_iff_of_isHandleSlideAt hd' hi h
  · exact hasSquare_iff_of_isDottedSlideAt hd' h

/-- A sum over the components of a larger diagram, split at the old ones. -/
theorem sum_eq_add_sum_range {m n : ℕ} {ι : Fin m ↪ Fin n} {s : Finset (Fin n)}
    (hι : range ι = (s : Set (Fin n))ᶜ) (g : Fin n → ZMod 4) :
    ∑ k, g k = ∑ k ∈ s, g k + ∑ l, g (ι l) := by
  rw [← Finset.sum_add_sum_compl s g, ← Finset.sum_map Finset.univ ι g]
  congr 2
  ext x
  simpa using (Set.ext_iff.1 hι x).symm

/-- The linking matrix of the old circles inside that of a larger diagram. -/
theorem intersection_range {D D' : KirbyDiagram}
    {ι : Fin D.numComponents ↪ Fin D'.numComponents}
    (hlink : D'.link.toLink.sublink ι = D.link.toLink)
    (hfr : ∀ k, D'.link.framing (ι k) = D.link.framing k) (k l : Fin D.numComponents) :
    intersection D' (ι k) (ι l) = intersection D k l := by
  rcases eq_or_ne k l with rfl | hkl
  · rw [intersection_self, intersection_self, hfr]
  · rw [intersection_of_ne D' (ι.injective.ne hkl), intersection_of_ne D hkl, ← hlink,
      Knot.Link.sphereLinkingNumber_sublink]

/-- Cancelling pairs keep the property. -/
theorem hasSquare_iff_of_isCancellingPair {q : ZMod 4} {D D' : KirbyDiagram}
    (h : D.IsCancellingPair D') :
    HasSquare q D ↔ HasSquare q D' := by
  obtain ⟨a, b, ι, hab, ha, hb, hι, hlink, hfr, hd, Δ, hΔ, hmiss, z, hz, s, hs, honly, htr⟩ := h
  classical
  obtain ⟨hsm, -, himm, hbd⟩ := hΔ
  have hιa : ∀ k, ι k ≠ a ∧ ι k ≠ b := fun k => by
    have : ι k ∈ ({a, b} : Set _)ᶜ := hι ▸ mem_range_self k
    exact ⟨fun he => this (Or.inl he), fun he => this (Or.inr he)⟩
  have hpa : ∀ k, intersection D' a (ι k) = 0 := fun k => by
    rw [intersection_symm, intersection_of_ne D' (hιa k).1,
      D'.link.toLink.sphereLinkingNumber_eq_zero_of_disc (ι k) a hsm hbd
        fun w hw ⟨t, ht⟩ => hmiss _ (hιa k).1 (hιa k).2 t ⟨w, hw, ht.symm⟩, Int.cast_zero]
  have hba : intersection D' a b * intersection D' a b = 1 := by
    rw [intersection_symm, intersection_of_ne D' hab.symm]
    rcases DiscCrossing.sphereLinkingNumber_eq_one_or_neg_one D'.link.toLink hab.symm hsm himm
      hbd hz hs honly htr with h1 | h1 <;> simp [h1]
  have hsum : ∀ g : Fin D'.numComponents → ZMod 4, ∑ k, g k = g a + g b + ∑ l, g (ι l) :=
    fun g => by
      rw [sum_eq_add_sum_range (ι := ι) (s := {a, b}) (by simpa using hι), Finset.sum_pair hab]
  have hrow : ∀ v : Fin D'.numComponents → ZMod 4, v a = 0 →
      (intersection D' *ᵥ v) a = intersection D' a b * v b ∧
      ∀ l, (intersection D' *ᵥ v) (ι l) =
        intersection D' (ι l) b * v b + (intersection D *ᵥ (v ∘ ι)) l := fun v hva =>
    ⟨by simp only [mulVec, dotProduct, hsum]; simp [hva, hpa],
      fun l => by
        simp only [mulVec, dotProduct, hsum]
        simp [hva, intersection_range hlink hfr]⟩
  have key : ∀ v : Fin D'.numComponents → ZMod 4, v a = 0 → 2 * v b = 0 →
      quad D' v = quad D (v ∘ ι) := by
    intro v hva hvb
    have hvv : v b * v b = 0 := by
      have hv : ∀ x : ZMod 4, 2 * x = 0 → x * x = 0 := by decide
      exact hv _ hvb
    have hb' : (intersection D' *ᵥ v) b =
        intersection D' b b * v b + ∑ l, intersection D' b (ι l) * v (ι l) := by
      simp only [mulVec, dotProduct, hsum]
      simp [hva]
    simp only [quad, dotProduct]
    rw [hsum, hva, hb']
    simp only [(hrow v hva).2, zero_mul, zero_add, Function.comp_apply, mul_add, Finset.mul_sum,
      Finset.sum_add_distrib]
    have e : ∑ l, v b * (intersection D' b (ι l) * v (ι l)) +
        ∑ l, v (ι l) * (intersection D' (ι l) b * v b) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [intersection_symm D' (ι l) b]
      linear_combination (intersection D' b (ι l) * v (ι l)) * hvb
    linear_combination e + intersection D' b b * hvv
  constructor
  · rintro ⟨w, ⟨h0, h1⟩, hq⟩
    let v : Fin D'.numComponents → ZMod 4 := Function.extend ι w 0
    have hva : v a = 0 := Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => (hιa l).1 hl
    have hvb : v b = 0 := Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => (hιa l).2 hl
    have hvw : v ∘ ι = w := funext fun l => ι.injective.extend_apply _ _ l
    refine ⟨v, ⟨fun k hk => ?_, fun k hk => ?_⟩, by rw [key v hva (by simp [hvb]), hvw, hq]⟩ <;>
      by_cases hr : k ∈ range ι
    · obtain ⟨l, rfl⟩ := hr
      exact (congrFun hvw l).trans (h0 l ((hd l).1 hk))
    · exact Function.extend_apply' _ _ _ hr
    · obtain ⟨l, rfl⟩ := hr
      rw [(hrow v hva).2, hvb, mul_zero, zero_add, hvw]
      exact h1 l ((hd l).1 hk)
    · rw [hι, notMem_compl_iff] at hr
      rcases hr with rfl | rfl
      · rw [(hrow v hva).1, hvb, mul_zero, mul_zero]
      · exact absurd hk hb
  · rintro ⟨v, ⟨h0, h1⟩, hq⟩
    have hva := h0 a ha
    have hvb : 2 * v b = 0 := by
      have h2 := h1 a ha
      rw [(hrow v hva).1] at h2
      linear_combination intersection D' a b * h2 - 2 * v b * hba
    refine ⟨v ∘ ι, ⟨fun d hdd => h0 _ ((hd d).2 hdd), fun d hdd => ?_⟩,
      (key v hva hvb).symm.trans hq⟩
    have h2 := h1 (ι d) ((hd d).2 hdd)
    rw [(hrow v hva).2] at h2
    linear_combination h2 - intersection D' (ι d) b * hvb

/-- Unknot additions keep the property. -/
theorem hasSquare_iff_of_isUnknotAddition {q : ZMod 4} {D D' : KirbyDiagram}
    (h : D.IsUnknotAddition D') :
    HasSquare q D ↔ HasSquare q D' := by
  obtain ⟨a, ι, ha, hι, hlink, hfr, hd, hfa, Δ, hsm, -, -, hbd, hmiss⟩ := h
  classical
  have hιa : ∀ k, ι k ≠ a := fun k he => by
    have : ι k ∈ ({a} : Set _)ᶜ := hι ▸ mem_range_self k
    exact this he
  have hpa : ∀ k, intersection D' (ι k) a = 0 := fun k => by
    rw [intersection_of_ne D' (hιa k), D'.link.toLink.sphereLinkingNumber_eq_zero_of_disc (ι k) a
      hsm hbd fun w hw ⟨t, ht⟩ => hmiss _ (hιa k) t ⟨w, hw, ht.symm⟩, Int.cast_zero]
  have haa : intersection D' a a = 0 := by rw [intersection_self, hfa, Int.cast_zero]
  have hsum : ∀ g : Fin D'.numComponents → ZMod 4, ∑ k, g k = g a + ∑ l, g (ι l) := fun g => by
    rw [sum_eq_add_sum_range (ι := ι) (s := {a}) (by simpa using hι), Finset.sum_singleton]
  have hrow : ∀ v : Fin D'.numComponents → ZMod 4,
      (intersection D' *ᵥ v) a = 0 ∧
      ∀ l, (intersection D' *ᵥ v) (ι l) = (intersection D *ᵥ (v ∘ ι)) l := fun v =>
    ⟨by
        simp only [mulVec, dotProduct, hsum]
        simp [haa, intersection_symm D' a, hpa],
      fun l => by
        simp only [mulVec, dotProduct, hsum]
        simp [hpa, intersection_range hlink hfr]⟩
  have key : ∀ v : Fin D'.numComponents → ZMod 4, quad D' v = quad D (v ∘ ι) := fun v => by
    simp only [quad, dotProduct]
    rw [hsum]
    simp [(hrow v).1, (hrow v).2]
  have hdot : ∀ d ∈ D'.dotted, ∃ l ∈ D.dotted, ι l = d := fun d hdd => by
    by_cases hr : d ∈ range ι
    · obtain ⟨l, rfl⟩ := hr
      exact ⟨l, (hd l).1 hdd, rfl⟩
    · rw [hι, notMem_compl_iff] at hr
      exact absurd hdd ((mem_singleton_iff.1 hr).symm ▸ ha)
  constructor
  · rintro ⟨w, ⟨h0, h1⟩, hq⟩
    let v : Fin D'.numComponents → ZMod 4 := Function.extend ι w 0
    have hvw : v ∘ ι = w := funext fun l => ι.injective.extend_apply _ _ l
    refine ⟨v, ⟨fun k hk => ?_, fun k hk => ?_⟩, by rw [key, hvw, hq]⟩ <;>
      obtain ⟨l, hl, rfl⟩ := hdot k hk
    · exact (congrFun hvw l).trans (h0 l hl)
    · rw [(hrow v).2, hvw]
      exact h1 l hl
  · rintro ⟨v, ⟨h0, h1⟩, hq⟩
    refine ⟨v ∘ ι, ⟨fun d hdd => h0 _ ((hd d).2 hdd), fun d hdd => ?_⟩, (key v).symm.trans hq⟩
    rw [← (hrow v).2]
    exact h1 _ ((hd d).2 hdd)

/-- **The moves keep the existence of a square of a given value modulo 4.** -/
theorem hasSquare_iff_of_moveEquivalent {q : ZMod 4} {D D' : KirbyDiagram}
    (h : MoveEquivalent D D') :
    HasSquare q D ↔ HasSquare q D' := by
  induction h with
  | rel _ _ h =>
    rcases h with h | h | h | h
    exacts [⟨hasSquare_of_isIsotopic h.symm, hasSquare_of_isIsotopic h⟩,
      hasSquare_iff_of_isSlide h, hasSquare_iff_of_isCancellingPair h,
      hasSquare_iff_of_isUnknotAddition h]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The unknot has such a square exactly when some `x² f` is `1` modulo 4. -/
theorem hasSquare_unknot_iff (f : ℤ) :
    HasSquare 1 (MoveWitness.unknot f) ↔ (f : ZMod 4) = 1 := by
  have hq : ∀ v : Fin 1 → ZMod 4, quad (MoveWitness.unknot f) v = v 0 * ((f : ZMod 4) * v 0) := by
    intro v
    have hM : intersection (MoveWitness.unknot f) (0 : Fin 1) (0 : Fin 1) = (f : ZMod 4) :=
      intersection_self (MoveWitness.unknot f) (0 : Fin 1)
    show ∑ k : Fin 1, v k * ∑ l : Fin 1, intersection (MoveWitness.unknot f) k l * v l = _
    rw [Fin.sum_univ_one, Fin.sum_univ_one, hM]
  constructor
  · rintro ⟨v, -, h⟩
    rw [hq v] at h
    revert h
    generalize (v (0 : Fin 1)) = x
    generalize (f : ZMod 4) = c
    revert x c
    decide
  · intro hf
    exact ⟨fun _ => 1, ⟨fun _ hd => hd.elim, fun _ hd => hd.elim⟩,
      (hq fun _ => 1).trans (by simp [hf])⟩

/-- **The two orientations of the projective plane are not related.** -/
theorem not_moveEquivalent_mirror :
    ¬ MoveEquivalent (MoveWitness.unknot 1) (MoveWitness.unknot (-1)) := fun h =>
  absurd ((hasSquare_unknot_iff (-1)).1 ((hasSquare_iff_of_moveEquivalent h).1
    ((hasSquare_unknot_iff 1).2 (by simp)))) (by decide)

/-- **The Hopf link with framings `0`, for `S² × S²`, is not related to the empty diagram, for
`S⁴`**: stabilising by `S² × S²` is no move. -/
theorem not_moveEquivalent_hopfLink_empty :
    ¬ MoveEquivalent (MoveWitness.framedHopf 0 0) MoveWitness.empty := fun h => by
  have h2 : HasSquare 2 (MoveWitness.framedHopf 0 0) := by
    refine ⟨fun _ => 1, ⟨fun _ hd => hd.elim, fun _ hd => hd.elim⟩, ?_⟩
    have hd : ∀ k : Fin 2, intersection (MoveWitness.framedHopf 0 0) k k = 0 := fun k =>
      (intersection_self (MoveWitness.framedHopf 0 0) k).trans (by
        change (((![0, 0] : Fin 2 → ℤ) k : ℤ) : ZMod 4) = 0
        fin_cases k <;> simp)
    have hne : ∀ k l : Fin 2, k ≠ l → intersection (MoveWitness.framedHopf 0 0) k l = 1 :=
      fun k l hkl => (intersection_of_ne (MoveWitness.framedHopf 0 0) hkl).trans (by
        change ((Kirby.complexHopf.sphereLinkingNumber k l : ℤ) : ZMod 4) = 1
        rw [Kirby.sphereLinkingNumber_complexHopf_of_ne k l hkl, Int.cast_one])
    have key : ∀ M : Fin 2 → Fin 2 → ZMod 4, (∀ k, M k k = 0) →
        (∀ k l, k ≠ l → M k l = 1) → ∑ k : Fin 2, (1 : ZMod 4) * ∑ l : Fin 2, M k l * 1 = 2 :=
      fun M h0 h1 => by
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h0, h0, h1 0 1 (by decide),
          h1 1 0 (by decide)]
        decide
    exact key (fun k l => intersection (MoveWitness.framedHopf 0 0) k l) hd hne
  obtain ⟨v, -, hv⟩ := (hasSquare_iff_of_moveEquivalent h).1 h2
  exact (by decide : (0 : ZMod 4) ≠ 2) ((show quad MoveWitness.empty v = 0 from rfl).symm.trans hv)

end HandleCalculus.SquareInvariant

end
