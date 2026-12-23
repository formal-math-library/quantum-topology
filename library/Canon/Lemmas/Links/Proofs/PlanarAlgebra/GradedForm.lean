import Canon.Lemmas.SharedLemmas.PresentationOperations.Levels
import Canon.Lemmas.GJS.Adjoint
import Canon.Lemmas.Links.PlanarAlgebra.GradedScalars
import Canon.Lemmas.Links.Proofs.PlanarAlgebra.GradedBoxes

/-!
# The inner product of the graded algebras of a planar algebra

In a planar algebra presented on labelled tangles, the inner product `PlanarAlgebraB.GJS.gram` of
two boxes `u`, `v` is the trace of `v` above the reflection of `u`. It is extended to combinations
of boxes of all levels, and `PlanarAlgebraB.GJS.gramCore` says that it is a positive semidefinite
Hermitian form. On the boxes of one level `k` it is the inner product
`Published.PlanarAlgebra.gradedForm` of the graded algebra `Gr_k` of the planar algebra, with the
arguments exchanged: the one is linear in its second argument and the other in its first.

## Main results

* `Published.Links.GradedForm.gram_eq`, `Published.Links.GradedForm.gramCore_inner_eq`: the inner
  products agree on the boxes of one level.
* `Published.Links.GradedForm.exists_gram_eq`: this determines the inner product of any two
  combinations.
-/

universe u v

open PlanarAlgebraB PlanarAlgebraB.GJS SharedLemmas.PresentedBoxes
open Published.PlanarAlgebra Published.Links.GradedBoxes
open ShadedPlanar (Colour Operations IsSubfactor)
open scoped ComplexConjugate

namespace Published.Links.GradedForm

/-! ### The trace form -/

section Operations

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ)

include h

/-- The trace form of the mirror image of a planar algebra. -/
theorem traceForm_mirror {n : ℕ} (x y : P (false, n)) :
    (MirrorImage.mirror O).traceForm x y = conj (O.traceForm y x) := by
  have e : O.rightTrace (O.mul y (O.star x)) = O.rightTrace (O.mul (O.star x) y) := by
    rw [PlanarEmbedding.trace_eq_closure h, PlanarEmbedding.trace_eq_closure h,
      PlanarEmbedding.boxEquiv_mul, PlanarEmbedding.boxEquiv_mul,
      PlanarEmbedding.SubfactorCalculus.EndBox.closure_mul_comm]
  rw [Operations.traceForm, Operations.traceForm, MirrorImage.rightTrace_mirror h,
    MirrorImage.mul_mirror h.toIsPlanarStarAlgebra, h.star_star, ← e]
  exact congrArg (fun z => conj (O.rightTrace (O.mul z (O.star x)))) (h.star_star y)

/-- The inner product is linear in its first argument. -/
theorem gradedForm_smul_left {k : ℕ} (c : ℂ) (a b : GradedBoxes P k) :
    gradedForm O (c • a) b = c * gradedForm O a b := by
  induction a using DirectSum.induction_on with
  | zero => rw [smul_zero, gradedForm_zero_left, mul_zero]
  | add a a' ha ha' => rw [smul_add, gradedForm_add_left h, gradedForm_add_left h, ha, ha', mul_add]
  | of n x =>
    rw [← of_smul, gradedForm_of_left h, gradedForm_of_left h, traceForm_eq h, traceForm_eq h]
    simp [mul_left_comm]

/-- The inner product is conjugate linear in its second argument. -/
theorem gradedForm_smul_right {k : ℕ} (c : ℂ) (a b : GradedBoxes P k) :
    gradedForm O a (c • b) = conj c * gradedForm O a b := by
  induction a using DirectSum.induction_on with
  | zero => rw [gradedForm_zero_left, gradedForm_zero_left, mul_zero]
  | add a a' ha ha' => rw [gradedForm_add_left h, gradedForm_add_left h, ha, ha', mul_add]
  | of n x =>
    rw [gradedForm_of_left h, gradedForm_of_left h, DirectSum.smul_apply, traceForm_eq h,
      traceForm_eq h]
    simp [mul_left_comm]

end Operations

/-- The trace of a product, in a calculus of cups, caps and insertions. -/
theorem rightTrace_mul {W : Bool → Type u} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
    (K : PlanarEmbedding.SubfactorCalculus W) {n : ℕ} (x y : K.gr false (2 * n)) :
    (operations K).rightTrace (s := false) ((operations K).mul (s := false) x y) =
      K.coeff (K.contract 0 n (K.contract n n (K.ins 0 (x : W false) (y : W false)))) := by
  have h := K.rightTrace_eq (operations K) (fun c => (K.gr c.1 (2 * c.2)).subtype)
    (fun _ => Subtype.val_injective) (fun _ z => z.2) (fun _ _ => rfl) (s := false)
    ((operations K).mul (s := false) x y)
  rw [h]
  exact congrArg (fun z : K.EndBox n => K.coeff (K.contract 0 n z.val)) (boxesEquiv_mul K x y)

/-! ### Boxes of one level -/

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl} [∀ k, InvolutiveStar (L k)]
  [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ} (h : Std Φ δ)

/-- The trace form of two boxes. -/
theorem traceForm_boxOf {m : ℕ} {u v : List (Slice L)} (hu : Valid false (2 * m) u 0)
    (hv : Valid false (2 * m) v 0) :
    (planarAlgebra h).traceForm (s := false) (n := m)
      ⟨boxOf Φ false u, boxOf_mem_gr hu⟩ ⟨boxOf Φ false v, boxOf_mem_gr hv⟩ =
      closedValue Φ false (WordCalc.wd (starWord v ++ u)) := by
  refine (traceForm_mirror (isSubfactor_operations _) _ _).trans ?_
  have hu' := hu
  have hv' := hv
  rw [two_mul] at hu' hv'
  have e := (rightTrace_mul (subfactorCalculus h) ((operations (subfactorCalculus h)).star
    (c := (false, m)) ⟨boxOf Φ false u, boxOf_mem_gr hu⟩) ⟨boxOf Φ false v, boxOf_mem_gr hv⟩).trans
    (coeff_contract_boxOf h hu' hv')
  refine (congrArg conj e).trans ?_
  rw [← closedValue_starWord h, starWord_append, starWord_starWord_eq]

include h in
/-- The value of two boxes of level `k`, with the points below led around the right and joined. -/
theorem closedValue_bent {n k : ℕ} {x y : List (Slice L)} (hx : Valid false k x (2 * n + k))
    (hy : Valid false k y (2 * n + k)) : closedValue Φ false (WordCalc.wd
      (starWord (y ++ nestCups (2 * n + k)) ++ (x ++ nestCups (2 * n + k)))) =
      δ ^ k * gram Φ (WordCalc.wd y) (WordCalc.wd x) := by
  have hyx := hy.star.append hx
  have e : closedValue Φ false (WordCalc.wd (nestCaps (2 * n + k) ++ ((starWord y ++ x) ++
      nestCups (2 * n + k)))) = δ ^ (2 * n + k) * tau Φ (starWord y ++ x) := by
    rw [← closure_value_eq h hyx, closure_value h hyx, tau_of_valid h hyx, ev_of_valid Φ hyx]
  rw [gram_of_mem (Nat.le_add_left k (2 * n)) (wd_mem_hom hy) (wd_mem_hom hx), starL_wd,
    tauL_mul_comm_add h (wd_mem_hom hx) (wd_mem_hom hy.star), ← WordCalc.wd_append, tauL_wd,
    ← mul_assoc, ← pow_add, add_comm k, ← e, starWord_append, starWord_nestCups]
  simp only [List.append_assoc]

/-- The inner product of two boxes of one level. -/
theorem gram_wd_eq {k : ℕ} {x y : List (Slice L)} (hx : IsAt k x) (hy : IsAt k y) :
    gram Φ (WordCalc.wd x) (WordCalc.wd y) = gradedForm (planarAlgebra h)
      (gradedBox Φ k (WordCalc.wd y)) (gradedBox Φ k (WordCalc.wd x)) := by
  have hO := isSubfactor_planarAlgebra h
  have key : ∀ {w : List (Slice L)}, IsAt k w → ∃ n, deg w = 2 * n ∧ Valid false k w (2 * n + k) ∧
      Valid false (2 * (n + k)) (w ++ nestCups (2 * n + k)) 0 := fun {w} hw => by
    obtain ⟨n, hn⟩ := (IsGJS.even_deg ⟨k, hw⟩).two_dvd
    have hv : Valid false k w (2 * n + k) := hn ▸ hw
    exact ⟨n, hn, hv, ((hv.add_right (2 * n + k)).cast (by omega) rfl).append
      ((valid_nestCups false 0 _).cast (Nat.zero_add _) rfl)⟩
  obtain ⟨n, hn, hx', hxm⟩ := key hx
  obtain ⟨m, hm, hy', hym⟩ := key hy
  rw [gradedBox_of_valid h hx' (boxOf_mem_gr hxm), gradedBox_of_valid h hy' (boxOf_mem_gr hym),
    gradedForm_of_left hO]
  rcases eq_or_ne n m with rfl | hne
  · rw [DirectSum.of_eq_same, traceForm_boxOf h hym hxm, closedValue_bent h hy' hx',
      Operations.loopParameter_of_isSubfactor _ hO, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 h.pos.ne'), one_pow, one_mul]
  · rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, traceForm_zero_right hO, mul_zero,
      gram_wd_eq_zero_of_deg_ne (by omega)]

/-- **The inner product.** On combinations of boxes of level `k` the inner product is that of the
graded algebra. -/
theorem gram_eq {k : ℕ} {u v : V L} (hu : u ∈ boxes k) (hv : v ∈ boxes k) :
    gram Φ u v =
      gradedForm (planarAlgebra h) (gradedBox Φ k v) (gradedBox Φ k u) := by
  have hO := isSubfactor_planarAlgebra h
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, hy, rfl⟩ := hy
      exact gram_wd_eq h hx hy
    | zero => rw [gram_zero_right, map_zero, gradedForm_zero_left]
    | add y y' _ _ hy hy' => rw [gram_add_right, map_add, gradedForm_add_left hO, hy, hy']
    | smul c y _ hy => rw [gram_smul_right, map_smul, gradedForm_smul_left hO, hy]
  | zero => rw [gram_zero_left, map_zero, gradedForm_zero_right hO]
  | add x x' _ _ hx hx' => rw [gram_add_left, map_add, gradedForm_add_right hO, hx, hx']
  | smul c x _ hx => rw [gram_smul_left, map_smul, gradedForm_smul_right hO, hx]

/-- The pre-inner product on boxes of level `k` is that of the graded algebra. -/
theorem gramCore_inner_eq {k : ℕ} {u v : V L} (hu : u ∈ boxes k) (hv : v ∈ boxes k) :
    (gramCore h).inner u v =
      gradedForm (planarAlgebra h) (gradedBox Φ k v) (gradedBox Φ k u) :=
  gram_eq h hu hv

/-- The inner product of any two combinations of lists of slices is that of their boxes, in the
graded algebra of some level. -/
theorem exists_gram_eq (u v : V L) : ∃ k, cut 0 u ∈ boxes k ∧ cut 0 v ∈ boxes k ∧
    gram Φ u v =
      gradedForm (planarAlgebra h) (gradedBox Φ k (cut 0 v)) (gradedBox Φ k (cut 0 u)) := by
  have key : ∀ u : V L, ∃ k, ∀ k', k ≤ k' → cut 0 u ∈ boxes k' := fun u => by
    obtain ⟨k, n, f, hf, hu⟩ := exists_cut_eq_sum u
    exact ⟨k, fun k' hk => hu ▸ Submodule.sum_mem _ fun d _ =>
      boxes_le_of_le hk (hom_le_boxes (Nat.le_add_left k d) (hf d))⟩
  obtain ⟨k, hk⟩ := key u
  obtain ⟨l, hl⟩ := key v
  have hu := hk _ (le_max_left k l)
  have hv := hl _ (le_max_right k l)
  exact ⟨max k l, hu, hv, by rw [← gram_eq h hu hv, gram_cut_left, gram_cut_right]⟩

end Published.Links.GradedForm
