/-
Necks around surfaces with the opposite frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckWords
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TurnedNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.BandedCover
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Rate

/-!
# Necks with the opposite frame

The neck with the opposite frame of the surface is the same neck, if the plane is reflected.  This
turns the orientation of the surface, so that the numbers change by signs.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.HasRate.reframe_neg`
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The opposite surfaces** give the same number up to a sign. -/
theorem IsInvariant.places_replicate_inv {n : Counting} (hn : IsInvariant n) {X : TwistedSpace}
    (hX : X.IsConnected) {S : Slab X.toPiece} {E F : S.angles}
    (hEF : ∀ x ∈ S.region, E.1 x * F.1 x = 1) {k : ℕ} {l : List (Place X.toPiece)}
    (hl : IsSeparated l) (h : S.IsFree l (slotTime (4 * k)) 1) (m : ℕ) :
    n X (S.places k (List.replicate m F) ++ l) =
      (-1) ^ m * n X (S.places k (List.replicate m E) ++ l) := by
  have h1 (w : List S.angles) :
      n X (S.places k (F :: w) ++ l) = -n X (S.places k (E :: w) ++ l) := by
    have h2 := hn.places_mul hX (k := k) E F w hl h
    have h3 := hn.places_congr hX (k := k) (w := (E * F) :: w) (w' := 1 :: w) (.cons
      ⟨fun _ => 0, contMDiffOn_const, fun _ _ _ => rfl, fun x hx => by
        show (1 : ℂ) = E.1 x * F.1 x * _
        rw [hEF x hx]
        simp⟩ (List.forall₂_same.2 fun E _ => ⟨fun _ => 0, contMDiffOn_const, fun _ _ _ => rfl,
          fun x _ => by simp⟩)) hl h
    have h4 := hn.places_prod hX (k := k) (fun _ : Fin 0 => (1 : S.angles)) ∅ w hl h
    rw [Finset.prod_empty, Finset.sum_empty] at h4
    rw [h4, h2] at h3
    exact eq_neg_of_add_eq_zero_right h3
  have h2 : ∀ a b : ℕ, n X (S.places k (List.replicate a F ++ List.replicate b E) ++ l) =
      (-1) ^ a * n X (S.places k (List.replicate (a + b) E) ++ l) := fun a => by
    induction a with
    | zero => exact fun b => by simp
    | succ a ih =>
      intro b
      rw [List.replicate_succ, List.cons_append, h1, ← hn.places_perm hX (List.perm_middle (a := E)
        (l₁ := List.replicate a F) (l₂ := List.replicate b E)) hl h, ← List.replicate_succ, ih,
        add_right_comm, add_assoc]
      ring
  simpa using h2 m 0

namespace SurfaceNeck

variable (K : SurfaceNeck)

/-- **The neck with the opposite frame** is the same neck with the reflected plane. -/
theorem exists_conj : ∃ c : K.piece → (K.reframe K.isStableFrame.neg).piece, Piece.IsPart c ∧
    Surjective c ∧ ∀ x, (K.reframe K.isStableFrame.neg).plane (c x) = conj (K.plane x) := by
  let K' := K.reframe K.isStableFrame.neg
  let g : ℂ × K → ℂ × K' := fun p => (conj p.1, p.2)
  let r : Fin 2 → ℂ × K → ℂ := ![fun p => conj p.1 / ‖p.1‖, fun _ => 1]
  have hg : MapsTo g K.region K'.region := fun p hp => by
    show _ < ‖conj p.1‖ ∧ ‖conj p.1‖ < _
    rw [Complex.norm_conj]
    exact hp
  have hr : ∀ i, ∀ p ∈ K.region, K'.label i (g p) = r i p ^ 2 * K.label i p := by
    refine Fin.forall_fin_two.2 ⟨fun p hp => ?_, fun p _ => ?_⟩
    · have h1 : (‖p.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ne_zero_of_mem hp))
      show K.left p.2 * conj p.1 = (conj p.1 / ‖p.1‖) ^ 2 * (K.left p.2 * p.1)
      rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 h1)]
      linear_combination K.left p.2 * conj p.1 * -Complex.conj_mul' p.1
    · show K.right p.2 = 1 ^ 2 * K.right p.2
      rw [one_pow, one_mul]
  have hgs : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ g :=
    (Complex.conjCLE.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hrc : ∀ i, ContinuousOn (r i) K.region := by
    refine Fin.forall_fin_two.2 ⟨?_, continuousOn_const⟩
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ne_zero_of_mem hp))
  have hB : ∀ p ∈ K.region, ∃ M : Matrix (Fin 4) (Fin 4) ℝ, 0 < M.det ∧ ∀ i,
      mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) g p
        (stableFrame planeFrame K.normal K.tangent i p) =
          ∑ j, M i j • stableFrame planeFrame K'.normal K'.tangent j (g p) := fun p _ => by
    let n (i : Fin 3) := K.normal i p.2
    let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => 2 * n i * n j - if i = j then 1 else 0
    let M : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of (Fin.cons (Fin.cons 1 fun _ => 0) fun i => Fin.cons 0 (N i))
    have h1 : ∑ i, n i * n i = 1 := K.isStableFrame.sum_mul_self p.2
    refine ⟨M, ?_, fun i => ?_⟩
    · have h2 : M.det = N.det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by
          show _ * (0 : ℝ) * _ = 0
          rw [mul_zero, zero_mul], Fin.succAbove_zero, add_zero]
        show (-1) ^ 0 * 1 * N.det = N.det
        rw [pow_zero, one_mul, one_mul]
      have h3 : N.det = 1 := by
        rw [Fin.sum_univ_three] at h1
        simp only [Matrix.det_fin_three, N, Matrix.of_apply, Fin.reduceEq, if_true, if_false]
        linear_combination 2 * h1
      rw [h2, h3]
      exact one_pos
    · have h2 : mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) g p
          (stableFrame planeFrame K.normal K.tangent i p) =
          ((conj (stableFrame planeFrame K.normal K.tangent i p).1,
            (stableFrame planeFrame K.normal K.tangent i p).2) : ℂ × EuclideanSpace ℝ (Fin 2)) := by
        have h3 := mfderiv_prodMap (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (I' := 𝓡 2) (J' := 𝓡 2) (p := p)
          (Complex.conjCLE.differentiableAt.mdifferentiableAt (x := p.1))
            (mdifferentiableAt_id (x := p.2))
        rw [mfderiv_eq_fderiv, Complex.conjCLE.fderiv, mfderiv_id] at h3
        exact congrArg (fun L => L (stableFrame planeFrame K.normal K.tangent i p)) h3
      rw [sum_smul_stableFrame, h2]
      refine Fin.cases (Prod.ext ?_ ?_) (fun i => Prod.ext ?_ ?_) i
      · show conj (1 : ℂ) = (1 : ℝ) • (1 : ℂ) + (∑ i : Fin 3, 0 * -n i) • Complex.I
        simp
      · show (0 : EuclideanSpace ℝ (Fin 2)) = ∑ i : Fin 3, (0 : ℝ) • -K.tangent i p.2
        exact (Finset.sum_eq_zero fun i _ => zero_smul ℝ (-K.tangent i p.2)).symm
      · have h3 : ∑ j, N i j * -n j = -n i := by
          have h4 (j) : N i j * -n j = (if i = j then n j else 0) - 2 * n i * (n j * n j) := by
            show (2 * n i * n j - if i = j then 1 else 0) * -n j = _
            split_ifs <;> ring
          simp only [h4, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, Finset.sum_ite_eq,
            Finset.mem_univ, if_true]
          ring
        show conj (n i • Complex.I) = (0 : ℝ) • (1 : ℂ) + (∑ j, N i j * -n j) • Complex.I
        rw [h3]
        simp
      · have h3 : ∑ j, N i j • -K.tangent j p.2 = K.tangent i p.2 := by
          have h4 (j) : N i j • -K.tangent j p.2 =
              (if i = j then K.tangent j p.2 else 0) - (2 * n i) • n j • K.tangent j p.2 := by
            show (2 * n i * n j - if i = j then 1 else 0) • -K.tangent j p.2 = _
            split_ifs <;> module
          simp only [h4, Finset.sum_sub_distrib, ← Finset.smul_sum, n, K.isStableFrame.sum_smul,
            Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_zero, sub_zero]
        exact h3.symm
  refine ⟨IsLabelling.map K.isLabelling finrank_neck K.isLocalFrameOn K'.isLabelling finrank_neck
    K'.isLocalFrameOn hg hr, IsLabelling.isPart_map hg hr hgs.contMDiffOn hrc (fun p _ q _ h =>
      Prod.ext ((starRingEnd ℂ).injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2) hB, ?_,
        fun x => congrArg Prod.fst (IsLabelling.base_map hg hr x)⟩
  refine range_eq_univ.1 ((IsLabelling.range_map hg hr).trans (eq_univ_of_forall fun y => ?_))
  refine ⟨(conj (K'.base y).1, (K'.base y).2), ?_, Prod.ext (Complex.conj_conj _) rfl⟩
  show _ < ‖conj (K'.base y).1‖ ∧ ‖conj (K'.base y).1‖ < _
  rw [Complex.norm_conj]
  exact base_mem y

variable {K} {n : Counting} (hn : IsInvariant n)

include hn

/-- The numbers for the neck with the opposite frame. -/
theorem number_places_reframe_neg {c : K.piece → (K.reframe K.isStableFrame.neg).piece}
    (hc : Piece.IsPart c) (hcs : Surjective c)
    (hcp : ∀ x, (K.reframe K.isStableFrame.neg).plane (c x) = conj (K.plane x)) {X : TwistedSpace}
    (hX : X.IsConnected) {k : (K.reframe K.isStableFrame.neg).piece → X.toPiece}
    (hk : Piece.IsPart k) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlk : ∀ p ∈ l, Disjoint p.zeros (range k)) (m : ℕ) :
    n X ((K.reframe K.isStableFrame.neg).places hk m ++ l) =
      (-1) ^ m * n X (K.places (hk.comp hc) m ++ l) := by
  let K' := K.reframe K.isStableFrame.neg
  let S := K'.slab.map hk
  let F : S.angles := ⟨_, K'.isAngle_slab.map hk⟩
  let E : S.angles := ⟨fun x => conj (F.1 x), {
    contMDiffOn := Complex.conjCLE.contDiff.contMDiff.comp_contMDiffOn F.2.contMDiffOn
    norm_eq_one := fun x hx => (Complex.norm_conj _).trans (F.2.norm_eq_one x hx)
    apply_smul := fun g x hx => congrArg conj (F.2.apply_smul g x hx) }⟩
  have hS : S.region = range k := image_univ
  have hE : K.IsNeckAngle S (k ∘ c) E.1 := {
    isPart := hk.comp hc
    mem_region := fun y => hS.ge ⟨c y, rfl⟩
    time_eq := fun y => by
      refine (hk.injective.extend_apply _ _ (c y)).trans ?_
      show (Real.log ‖K'.plane (c y)‖ + 1) / 2 = (Real.log ‖K.plane y‖ + 1) / 2
      rw [hcp, Complex.norm_conj]
    apply_eq := fun y => by
      refine (congrArg conj (hk.injective.extend_apply
        (fun y => K'.plane y / ‖K'.plane y‖) _ (c y))).trans ?_
      rw [hcp, map_div₀, Complex.conj_conj, Complex.conj_ofReal, Complex.norm_conj]
    eq_one := fun {x} hx h => by
      obtain ⟨y, rfl⟩ := hS.le hx
      obtain ⟨y, rfl⟩ := hcs y
      exact (h ⟨y, rfl⟩).elim }
  have hf : S.IsFree l (slotTime (4 * 0)) 1 := fun p hp x hx hxS =>
    (disjoint_left.1 (hlk p hp) hx (hS.le hxS)).elim
  refine (hn.places_replicate_inv hX (E := E) (F := F) (fun x hx => ?_) hl hf m).trans ?_
  · show conj (F.1 x) * F.1 x = 1
    rw [Complex.conj_mul', F.2.norm_eq_one x hx]
    simp
  · rw [hE.places_eq hn hX m 0 hl fun p hp => (hlk p hp).mono_right (range_comp_subset_range c k)]

/-- The neck with the opposite frame has the same rate. -/
theorem HasRate.reframe_neg {R : ℚ} (h : K.HasRate n R) :
    (K.reframe K.isStableFrame.neg).HasRate n R := fun X k hk hX => by
  obtain ⟨c, hc, hcs, hcp⟩ := K.exists_conj
  obtain ⟨a, ha, h1⟩ := h (hk.comp hc) hX
  refine ⟨a, ha, fun l hl hlk m => ?_⟩
  rw [number_places_reframe_neg hn hc hcs hcp hX hk hl hlk,
    number_places_reframe_neg hn hc hcs hcp hX hk hl hlk]
  push_cast
  rw [h1 l hl fun p hp => (hlk p hp).mono_right (range_comp_subset_range c k)]
  ring

end SurfaceNeck

end FurtherProofs.PropertyP
