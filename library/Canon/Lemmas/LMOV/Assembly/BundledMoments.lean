/-
The values of decorated bundles as multilinear moments, and configurations with all classes marked.
-/
import Canon.Lemmas.LMOV.Configuration.GeneralLemmas
import Canon.Lemmas.LMOV.Congruence.Characteristic
import Canon.Lemmas.LMOV.Cumulant.Multilinear

/-!
# The moments of decorated bundles

The values of the sublinks of decorated bundles are moments that are linear in each decoration,
and they see a decoration only through its block traces.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Bundled.isMultilinearMoments_value`.
* `LMOV.Configuration.Bundled.cumulant_eq_of_blockTrace_eq`.
* `LMOV.Configuration.Config.khat_eq_mul_cumulant`: the cumulant of a configuration.
-/

noncomputable section

namespace LMOV.Cable

open Braid

/-- The braid of a word on empty bundles is trivial. -/
theorem wordBraid_eq_one_of_zero (N : ℕ) : ∀ (w : List (ℕ × Bool)) (sz : ℕ → ℕ),
    (∀ p, sz p = 0) → wordBraid N w sz = 1
  | [], _, _ => rfl
  | l :: w, sz, h => by
    rw [wordBraid, wordBraid_eq_one_of_zero N w (sz ∘ swapPos l.1) fun p => h _,
      letterBraid_eq_one N (Or.inl (h _)), one_mul]

end LMOV.Cable

namespace LMOV.Configuration.Bundled

open Finset Function Congruence Cable Cumulant HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

variable (B : Bundled)

/-- Fewer classes have fewer strands. -/
theorem strands_mono {S T : Finset ℕ} (h : S ⊆ T) : B.strands S ≤ B.strands T := by
  refine sum_le_sum fun p _ => ?_
  rw [sizes, sizes]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h h1.2⟩ h2
  all_goals exact Nat.zero_le _

variable {R : Type*} [CommRing R] (s : Rˣ) (circle param : R)

/-- The empty sublink has the value `1`. -/
theorem value_empty (N : ℕ) (D : ∀ c, Hk s (B.size c)) :
    B.value s circle param N D ∅ = 1 := by
  have hz : ∀ p, B.sizes ∅ p = 0 := fun p => by simp [sizes]
  have hd : B.decoProd s N ∅ D = 1 := List.prod_eq_one fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    simp
  rw [value, hd, wordBraid_eq_one_of_zero N _ _ hz, map_one, Units.val_one, mul_one,
    Induced.family_one, mul_one, strands, sum_eq_zero fun p _ => hz p, pow_zero]

variable {B}

/-- The values of the sublinks are linear in each decoration. -/
theorem isMultilinearMoments_value (hB : B.IsValid) {N : ℕ} (hN : B.strands B.classes ≤ N) :
    IsMultilinearMoments (fun D S => B.value s circle param N D S) B.classes where
  empty := B.value_empty s circle param N
  congr D D' S _ h := value_congr s circle param fun c _ hc => h c hc
  linear D S hS c hc r₁ r₂ x₁ x₂ := by
    obtain ⟨τ, hτ, -⟩ := exists_trace_eq_value_update s circle param hB
      ((B.strands_mono hS).trans hN) (hS hc) hc D
    simp only [hτ, map_add, map_smul, smul_eq_mul]

variable {K : Type*} [Field K] [CharZero K] (u : Kˣ) (cK pK : K)

omit [CharZero K] in
/-- A value sees the decorations only through their block traces. -/
theorem value_eq_of_blockTrace_eq [DecidableEq YoungDiagram] (ht : Admissible (u ^ 2))
    (hB : B.IsValid) {N : ℕ} (hN : B.strands B.classes ≤ N) {S : Finset ℕ} (hS : S ⊆ B.classes)
    {D D' : ∀ c, Hk u (B.size c)}
    (h : ∀ c ∈ S, ∀ ν : YoungDiagram, ν.card = B.size c →
      Matrix.blockTrace (seminormalRep ht (B.size c) (D c)) Std.shape ν =
        Matrix.blockTrace (seminormalRep ht (B.size c) (D' c)) Std.shape ν) :
    B.value u cK pK N D S = B.value u cK pK N D' S := by
  classical
  have key : ∀ T ⊆ S,
      B.value u cK pK N D S = B.value u cK pK N (T.piecewise D' D) S := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | insert c T hcT ih =>
      intro hT
      rw [insert_subset_iff] at hT
      obtain ⟨τ, hτ, hcomm⟩ := exists_trace_eq_value_update u cK pK hB
        ((B.strands_mono hS).trans hN) (hS hT.1) hT.1 (T.piecewise D' D)
      rw [piecewise_insert, hτ, trace_eq_sum_blockTrace ht τ hcomm]
      conv_lhs => rw [ih hT.2, ← update_eq_self c (T.piecewise D' D), hτ,
        trace_eq_sum_blockTrace ht τ hcomm]
      refine sum_congr rfl fun ν hν => ?_
      rw [piecewise_eq_of_notMem T _ _ hcT, h c hT.1 ν (LMOV.mem_diagramsOfSize.1 hν)]
  exact (key S subset_rfl).trans (value_congr u cK pK fun c _ hc =>
    piecewise_eq_of_mem S _ _ hc)

omit [CharZero K] in
/-- A cumulant sees the decorations only through their block traces. -/
theorem cumulant_eq_of_blockTrace_eq [DecidableEq YoungDiagram] (ht : Admissible (u ^ 2))
    (hB : B.IsValid) {N : ℕ} (hN : B.strands B.classes ≤ N) {D D' : ∀ c, Hk u (B.size c)}
    (h : ∀ c ∈ B.classes, ∀ ν : YoungDiagram, ν.card = B.size c →
      Matrix.blockTrace (seminormalRep ht (B.size c) (D c)) Std.shape ν =
        Matrix.blockTrace (seminormalRep ht (B.size c) (D' c)) Std.shape ν) :
    cumulant (B.value u cK pK N D) B.classes = cumulant (B.value u cK pK N D') B.classes :=
  cumulant_congr fun _ hS _ =>
    value_eq_of_blockTrace_eq u cK pK ht hB hN hS fun c hc => h c (hS hc)

end LMOV.Configuration.Bundled

namespace LMOV.Configuration.Config

open Finset Cumulant

variable (C : Config) {R : Type*} [CommRing R] (P : Setting R)

/-- The weight of a class. -/
def classWeight (c : ℕ) : R :=
  if C.marked c = true then P.weight ^ ((C.positions c).card - 1) else 1

/-- The weight of a sublink is the product of those of its classes. -/
theorem weightProd_eq_prod {S : Finset ℕ} (hS : S ⊆ C.classes) :
    C.weightProd P S = ∏ c ∈ S, C.classWeight P c := by
  simp only [weightProd, classWeight, prod_ite, prod_const_one, mul_one]
  exact prod_congr (by ext c; simp [markedClasses]; aesop) fun _ _ => rfl

/-- **The cumulant of a configuration** is the product of the weights times that of its bundles. -/
theorem khat_eq_mul_cumulant {N : ℕ} {A : Finset ℕ} (hA : A ⊆ C.classes) :
    C.khat P N A = (∏ c ∈ A, C.classWeight P c) *
      cumulant ((C.toBundled P.n).value P.s P.circle P.param N (C.bundledDeco P)) A := by
  rw [khat, ← cumulant_prod_mul]
  exact cumulant_congr fun S hS _ => by
    rw [value_eq_bundled, weightProd_eq_prod C P (hS.trans hA)]

end LMOV.Configuration.Config

end
