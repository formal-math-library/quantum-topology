/-
The diagrams of the strands of a box among other strands.
-/
import Canon.Lemmas.FurtherNotions.WebsterBox.Insert
import Canon.Lemmas.FurtherNotions.WebsterBox.Mirror
import Canon.Lemmas.FurtherNotions.WebsterBox.RowOps

/-!
# Diagrams of a box among other strands

The diagrams of the strands of a box, which stands among other black strands, are vectors of a
module of the diagrams of all strands. If the diagrams in which a strand leaves it are zero, another
strand may pass the box, with dots at the end, and the diagrams of the box stay such vectors.

## Main definitions

* `FurtherNotions.Webster.IsBoxMap`: the diagrams of a box as vectors.
* `FurtherNotions.Webster.IsBoxIdeal`: strands that leave the box are zero.

## Main results

* `FurtherNotions.Webster.IsBoxMap.ext`: the straight diagram determines the others.
* `FurtherNotions.Webster.IsBoxMap.pass`, `FurtherNotions.Webster.IsBoxMap.passLeft`: a strand passes.
-/

namespace FurtherNotions.Webster

open KLRAlgebra FloerLinks.Webster

variable {I k N : Type*} [CommRing k] [AddCommGroup N] [Module k N]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν g : Multiset I}

/-- The diagrams of the strands of a box as vectors of a module of the diagrams of all strands: the
box stands after the first `q` of the other strands, whose labels are those of `i`. -/
structure IsBoxMap (ρ : KLRAlgebra Q (ν + g) →ₐ[k] Module.End k N) (i : Seq ν) (q : ℕ)
    (φ : KLRAlgebra Q g →ₗ[k] N) : Prop where
  idem : ∀ s d, ρ (idem Q (insertSeq i q s)) (φ d) = φ (KLRAlgebra.idem Q s * d)
  dot : ∀ c < Multiset.card g, ∀ d, ρ (dotAt Q (ν + g) (q + c)) (φ d) = φ (dotAt Q g c * d)
  tau : ∀ c, c + 1 < Multiset.card g → ∀ d,
    ρ (tau Q (ν + g) (q + c)) (φ d) = φ (KLRAlgebra.tau Q g c * d)

/-- A set of diagrams of the strands of a box that contains those in which the first strand, with
the label `a`, has `μ a` dots, and those in which the last one has `μ' a` dots. -/
structure IsBoxIdeal (J : Set (KLRAlgebra Q g)) (μ μ' : I → ℕ) : Prop where
  first : ∀ s a, label s 0 = some a → ∀ d, dotAt Q g 0 ^ μ a * (idem Q s * d) ∈ J
  last : ∀ s a c, c + 1 = Multiset.card g → label s c = some a → ∀ d,
    dotAt Q g c ^ μ' a * (idem Q s * d) ∈ J

/-- A strand that leaves gives zero on vectors on which it does so without further dots. -/
theorem leaves_of_forall {O : StrandOps I k N} {n p c : ℕ} {V : Set N}
    (h0 : ∀ v ∈ V, O.ev (MvPolynomial.X n ^ p) (nilCyc (fun r => O.T (c + r)) (n - c) v) = 0)
    (h : ∀ b, (∀ v ∈ V, O.ev (MvPolynomial.X b) v ∈ V) ∨ Commute (O.ev (MvPolynomial.X b))
      (O.ev (MvPolynomial.X n ^ p) * nilCyc (fun r => O.T (c + r)) (n - c)))
    {v : N} (hv : v ∈ V) : Leaves O n p c v := by
  intro f
  induction f using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply, map_smul,
      map_smul, h0 v hv, smul_zero]
  | add f f' hf hf' => rw [map_add, LinearMap.add_apply, map_add, map_add, hf hv, hf' hv, add_zero]
  | mul_X f b hf =>
    rcases h b with h1 | h1
    · rw [map_mul, Module.End.mul_apply]
      exact hf (h1 v hv)
    · have h2 := LinearMap.congr_fun h1.eq (O.ev f v)
      simp only [Module.End.mul_apply] at h2
      rw [mul_comm, map_mul, Module.End.mul_apply, ← h2, hf hv, map_zero]

namespace IsBoxMap

variable {ρ : KLRAlgebra Q (ν + g) →ₐ[k] Module.End k N} {i : Seq ν} {q r : ℕ}
  {φ ψ : KLRAlgebra Q g →ₗ[k] N}

/-- The straight diagram determines the others. -/
theorem ext (hφ : IsBoxMap ρ i q φ) (hψ : IsBoxMap ρ i q ψ) (h : φ 1 = ψ 1) : φ = ψ := by
  let S : Subalgebra k (KLRAlgebra Q g) :=
    { carrier := {a | ∀ d, φ d = ψ d → φ (a * d) = ψ (a * d)}
      mul_mem' := fun {a b} ha hb d hd => by rw [mul_assoc]; exact ha _ (hb _ hd)
      add_mem' := fun {a b} ha hb d hd => by rw [add_mul, map_add, map_add, ha d hd, hb d hd]
      algebraMap_mem' := fun c d hd => by
        rw [← Algebra.smul_def, map_smul, map_smul, hd] }
  have hidem : ∀ s, KLRAlgebra.idem Q s ∈ S := fun s d hd => by rw [← hφ.idem, ← hψ.idem, hd]
  refine LinearMap.ext fun a => ?_
  have ha : a ∈ S := by
    refine mem_of_generators Q S hidem (fun c s => ?_) (fun c s => ?_) a
    · rw [← dotSum_mul_idem]
      refine S.mul_mem (fun d hd => ?_) (hidem s)
      rw [← dotAt_val, ← hφ.dot c c.isLt, ← hψ.dot c c.isLt, hd]
    · rw [← crossSum_mul_idem]
      refine S.mul_mem (fun d hd => ?_) (hidem s)
      rw [← tau_of_lt Q c.isLt, ← hφ.tau c (by omega), ← hψ.tau c (by omega), hd]
  simpa using ha 1 h

/-- A multiple. -/
theorem smul (hφ : IsBoxMap ρ i q φ) (c : k) : IsBoxMap ρ i q (c • φ) where
  idem s d := by rw [LinearMap.smul_apply, map_smul, hφ.idem, LinearMap.smul_apply]
  dot a ha d := by rw [LinearMap.smul_apply, map_smul, hφ.dot a ha, LinearMap.smul_apply]
  tau a ha d := by rw [LinearMap.smul_apply, map_smul, hφ.tau a ha, LinearMap.smul_apply]

/-- Several dots on a strand of the box. -/
theorem dot_pow (hφ : IsBoxMap ρ i q φ) {c : ℕ} (hc : c < Multiset.card g) (p : ℕ)
    (d : KLRAlgebra Q g) :
    ρ (dotAt Q (ν + g) (q + c) ^ p) (φ d) = φ (dotAt Q g c ^ p * d) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, hφ.dot c hc, pow_succ', mul_assoc]

/-- A strand of the box moves to the right. -/
theorem nilCyc (hφ : IsBoxMap ρ i q φ) {c r : ℕ} (hr : c + r < Multiset.card g)
    (d : KLRAlgebra Q g) : nilCyc (fun a => ρ (KLRAlgebra.tau Q (ν + g) (q + (c + a)))) r (φ d) =
      φ (KLRAlgebra.nilCyc (fun a => KLRAlgebra.tau Q g (c + a)) r * d) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [nilCyc_succ, Module.End.mul_apply, ih (by omega), hφ.tau _ (by omega), nilCyc_succ,
      mul_assoc]

/-- A strand of the box moves to the left. -/
theorem nilCycUp (hφ : IsBoxMap ρ i q φ) {r : ℕ} (hr : r < Multiset.card g)
    (d : KLRAlgebra Q g) : nilCycUp (fun a => ρ (KLRAlgebra.tau Q (ν + g) (q + a))) r (φ d) =
      φ (KLRAlgebra.nilCycUp (fun a => KLRAlgebra.tau Q g a) r * d) := by
  induction r generalizing d with
  | zero => simp [KLRAlgebra.nilCycUp]
  | succ r ih =>
    rw [nilCycUp_succ, Module.End.mul_apply, hφ.tau _ (by omega), ih (by omega), nilCycUp_succ,
      mul_assoc]

variable {J : Set (KLRAlgebra Q g)} {μ μ' : I → ℕ}

/-- The value of a dot of a row. -/
theorem _root_.FurtherNotions.Webster.rowOps_ev_X (b : ℕ) :
    (rowOps ρ q).ev (MvPolynomial.X b) = ρ (dotAt Q (ν + g) (q + b)) :=
  congrArg ρ (dots_X Q (ν + g) q b)

/-- A strand that leaves the box to the right gives zero. -/
theorem leaves (hφ : IsBoxMap ρ i (q + r) φ) (hJ : IsBoxIdeal J μ μ') (hφJ : ∀ d ∈ J, φ d = 0)
    {n : ℕ} (hn : n + 1 = r + Multiset.card g) {c : ℕ} (hc : c < Multiset.card g) {s : Seq g}
    {a : I} (ha : label s c = some a) (d : KLRAlgebra Q g) :
    Leaves (rowOps ρ q) n (μ' a) (r + c) (φ (KLRAlgebra.idem Q s * d)) := by
  have hT : (fun b => (rowOps ρ q).T (r + c + b)) =
      fun b => ρ (KLRAlgebra.tau Q (ν + g) (q + r + (c + b))) := funext fun b =>
    congrArg (fun a => ρ (KLRAlgebra.tau Q (ν + g) a)) (by omega)
  refine leaves_of_forall (V := Set.range fun d => φ (KLRAlgebra.idem Q s * d)) ?_ (fun b => ?_)
    ⟨d, rfl⟩
  · rintro _ ⟨d, rfl⟩
    obtain ⟨j, h1, h2⟩ := exists_nilCyc_mul_idem Q (q := c) (r := n - (r + c)) (by omega) s
    rw [hT, map_pow, rowOps_ev_X, ← map_pow]
    dsimp only
    rw [hφ.nilCyc (by omega), ← mul_assoc, h2, mul_assoc,
      show q + n = q + r + (c + (n - (r + c))) by omega, hφ.dot_pow (by omega)]
    exact hφJ _ (hJ.last j a _ (by omega) (h1.trans ha) _)
  · by_cases hb : r ≤ b ∧ b ≤ n
    · left
      rintro _ ⟨d, rfl⟩
      refine ⟨dotAt Q g (b - r) * d, ?_⟩
      rw [rowOps_ev_X, show q + b = q + r + (b - r) by omega]
      dsimp only
      rw [hφ.dot _ (by omega), ← mul_assoc, ← mul_assoc, dotAt_mul_idem_comm]
    · right
      refine Commute.mul_right ?_ (nilCyc_mul_comm _ fun a ha => ?_).symm
      · rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
      · rw [rowOps_ev_X]
        exact ((commute_tau_dotAt (by omega) (by omega)).map ρ).eq

/-- The straight strands of the box have labels. -/
theorem exists_state (hφ : IsBoxMap ρ i r φ) (q : ℕ) (a : I) (s : Seq g) (d : KLRAlgebra Q g) :
    ∃ L : ℕ → I, φ (KLRAlgebra.idem Q s * d) ∈ (rowOps ρ q).state L ∧
      ∀ b x, label (insertSeq i r s) (q + b) = some x → L b = x := by
  refine ⟨fun b => (label (insertSeq i r s) (q + b)).getD a, mem_state.2 fun j hj => ?_,
    fun b x h => by simp only [h, Option.getD_some]⟩
  rw [← hφ.idem, ← Module.End.mul_apply, ← map_mul, idem_mul_idem_of_ne, map_zero,
    LinearMap.zero_apply]
  rintro rfl
  exact hj fun b hb => (congrArg (Option.getD · a) (label_of_lt _ hb)).symm

variable (ρ q) in
/-- A strand that passes as a diagram. -/
theorem _root_.FurtherNotions.Webster.pass_rowOps (n p : ℕ) :
    Webster.pass (rowOps ρ q) n p = ρ (dotAt Q (ν + g) (q + n) ^ p *
      KLRAlgebra.nilCyc (fun b => KLRAlgebra.tau Q (ν + g) (q + b)) n) := by
  rw [Webster.pass, map_pow, rowOps_ev_X, map_mul, map_pow]
  exact congrArg (_ * ·) (map_nilCyc ρ.toRingHom _ _).symm

/-- The labels of diagrams of the box, whose strands give zero if they leave to the right as the one
in the place `q` does. -/
theorem exists_state_leaves (hφ : IsBoxMap ρ i (q + r) φ) (hJ : IsBoxIdeal J μ μ')
    (hφJ : ∀ d ∈ J, φ d = 0) (hr : 0 < r) (hq : q + r ≤ Multiset.card ν) {a : I}
    (ha : label i q = some a) {n : ℕ} (hn : n + 1 = r + Multiset.card g) (s : Seq g)
    (d : KLRAlgebra Q g) :
    ∃ L : ℕ → I, φ (KLRAlgebra.idem Q s * d) ∈ (rowOps ρ q).state L ∧ L 0 = a ∧
      (∀ b < r, label i (q + b) = some (L b)) ∧
      ∀ c, r ≤ c → c ≤ n → L c = L 0 →
        Leaves (rowOps ρ q) n (μ' a) c (φ (KLRAlgebra.idem Q s * d)) := by
  obtain ⟨L, h1, h2⟩ := hφ.exists_state q a s d
  have h3 : ∀ b < r, label i (q + b) = some (L b) := fun b hb => by
    have h3 := label_of_lt i (show q + b < Multiset.card ν by omega)
    rw [h3, h2 b _ (by rw [label_insertSeq i hq, if_pos (by omega), h3])]
  have h4 : L 0 = a := Option.some_injective _ ((h3 0 hr).symm.trans ha)
  refine ⟨L, h1, h4, h3, fun c h5 h6 h7 => ?_⟩
  have h8 := label_of_lt s (by omega : c - r < Multiset.card g)
  have h9 := h2 c _ (by
    rw [label_insertSeq i hq, if_neg (by omega), if_pos (by omega),
      show q + c - (q + r) = c - r by omega, h8])
  rw [show c = r + (c - r) by omega]
  refine hφ.leaves hJ hφJ hn (by omega) (h8.trans ?_) d
  rw [← h9, h7, h4]

/-- Dots move through a strand that passes the box to the right. -/
theorem dotAt_pass (hφ : IsBoxMap ρ i (q + 1) φ) (hJ : IsBoxIdeal J μ μ') (hφJ : ∀ d ∈ J, φ d = 0)
    (hq : q < Multiset.card ν) {a : I} (ha : label i q = some a) (b : ℕ) (d : KLRAlgebra Q g) :
    ρ (dotAt Q (ν + g) (q + b)) (Webster.pass (rowOps ρ q) (Multiset.card g) (μ' a) (φ d)) =
      Webster.pass (rowOps ρ q) (Multiset.card g) (μ' a)
        (ρ (dotAt Q (ν + g) (q + dragLabels id (Multiset.card g) b)) (φ d)) := by
  have hsum : d = ∑ s : Seq g, KLRAlgebra.idem Q s * d := by
    rw [← Finset.sum_mul, sum_idem, one_mul]
  rw [hsum, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨L, h1, -, -, h2⟩ := hφ.exists_state_leaves hJ hφJ one_pos hq ha (add_comm _ _) s d
  have h3 := ev_pass (isKLR_rowOps (by rw [Multiset.card_add]; omega)) h1 h2 (MvPolynomial.X b)
  rwa [MvPolynomial.rename_X, rowOps_ev_X, rowOps_ev_X] at h3

/-- **A strand passes the box to the right.** -/
theorem pass (hφ : IsBoxMap ρ i (q + 1) φ) (hJ : IsBoxIdeal J μ μ') (hφJ : ∀ d ∈ J, φ d = 0)
    (hq : q < Multiset.card ν) {a : I} (ha : label i q = some a) :
    IsBoxMap ρ i q (Webster.pass (rowOps ρ q) (Multiset.card g) (μ' a) ∘ₗ φ) := by
  refine ⟨fun s d => ?_, fun c hc d => ?_, fun c hc d => ?_⟩
  · have hd : Commute (KLRAlgebra.idem Q (insertSeq i q s))
        (dotAt Q (ν + g) (q + Multiset.card g) ^ μ' a) :=
      Commute.pow_right (dotAt_mul_idem_comm _ _).symm _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, pass_rowOps, ← Module.End.mul_apply, ← map_mul,
      ← mul_assoc, hd.eq, mul_assoc, idem_mul_nilCyc Q i hq, ← mul_assoc, map_mul,
      Module.End.mul_apply, hφ.idem]
  · refine (hφ.dotAt_pass hJ hφJ hq ha c d).trans (congrArg (Webster.pass _ _ _) ?_)
    rw [dragLabels, if_pos hc, id, show q + (c + 1) = q + 1 + c by omega, hφ.dot c hc]
  · have hsum : d = ∑ s : Seq g, KLRAlgebra.idem Q s * d := by
      rw [← Finset.sum_mul, sum_idem, one_mul]
    rw [hsum, Finset.mul_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨L, h1, -, -, h2⟩ := hφ.exists_state_leaves hJ hφJ one_pos hq ha (add_comm _ _) s d
    have h3 := T_pass (isKLR_rowOps (by rw [Multiset.card_add]; omega)) h1 (by omega : c + 2 ≤ _)
      (h2 (c + 2) (by omega) (by omega))
    refine h3.trans (congrArg (Webster.pass _ _ _) ?_)
    rw [← hφ.tau c hc]
    exact congrArg (fun b => ρ (KLRAlgebra.tau Q (ν + g) b) _) (by omega)

/-- A strand that leaves the box to the left gives zero. -/
theorem leavesLeft (hφ : IsBoxMap ρ i q φ) (hJ : IsBoxIdeal J μ μ') (hφJ : ∀ d ∈ J, φ d = 0)
    {c : ℕ} (hc : 1 ≤ c) (hc' : c ≤ Multiset.card g) {s : Seq g} {a : I}
    (ha : label s (Multiset.card g - c) = some a) (d : KLRAlgebra Q g) :
    Leaves (mirror (rowOps ρ q) (Multiset.card g)) (Multiset.card g) (μ a) c
      (φ (KLRAlgebra.idem Q s * d)) := by
  have hX : ∀ b, (mirror (rowOps ρ q) (Multiset.card g)).ev (MvPolynomial.X b) =
      ρ (dotAt Q (ν + g) (q + flipTo (Multiset.card g) b)) := fun b => by
    rw [← rowOps_ev_X]
    exact congrArg (rowOps ρ q).ev (MvPolynomial.rename_X _ _)
  refine leaves_of_forall (V := Set.range fun d => φ (KLRAlgebra.idem Q s * d)) ?_ (fun b => ?_)
    ⟨d, rfl⟩
  · rintro _ ⟨d, rfl⟩
    obtain ⟨j, h1, h2⟩ := exists_nilCycUp_mul_idem Q (q := 0) (r := Multiset.card g - c)
      (by omega) s
    have hT : (fun r => (rowOps ρ q).T (Multiset.card g - (c + (Multiset.card g - c)) + r)) =
        fun r => ρ (KLRAlgebra.tau Q (ν + g) (q + r)) := funext fun r =>
      congrArg (fun b => ρ (KLRAlgebra.tau Q (ν + g) b)) (by omega)
    simp only [zero_add] at h1 h2
    dsimp only
    rw [nilCyc_mirror _ _ (by omega), hT, LinearMap.smul_apply, hφ.nilCycUp (by omega), map_smul,
      map_pow, hX, ← map_pow, flipTo, if_pos le_rfl, Nat.sub_self, hφ.dot_pow (by omega),
      ← mul_assoc (KLRAlgebra.nilCycUp _ _), h2, mul_assoc, hφJ _ (hJ.first j a (h1.trans ha) _),
      smul_zero]
  · by_cases hb : 1 ≤ b ∧ b ≤ Multiset.card g
    · left
      rintro _ ⟨d, rfl⟩
      refine ⟨dotAt Q g (Multiset.card g - b) * d, ?_⟩
      rw [hX, flipTo, if_pos hb.2]
      dsimp only
      rw [hφ.dot _ (by omega), ← mul_assoc, ← mul_assoc, dotAt_mul_idem_comm]
    · right
      refine Commute.mul_right ?_ (nilCyc_mul_comm _ fun a ha => ?_).symm
      · rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
      · rw [hX]
        refine ((Commute.map (commute_tau_dotAt ?_ ?_) ρ).neg_left).eq <;>
        · unfold flipTo
          split_ifs <;> omega

variable (ρ q) in
/-- A strand that passes to the left as a diagram. -/
theorem _root_.FurtherNotions.Webster.passLeft_rowOps (n p : ℕ) :
    Webster.passLeft (rowOps ρ q) n p = ρ (dotAt Q (ν + g) q ^ p *
      KLRAlgebra.nilCycUp (fun b => KLRAlgebra.tau Q (ν + g) (q + b)) n) := by
  have h : ρ (KLRAlgebra.nilCycUp (fun b => KLRAlgebra.tau Q (ν + g) (q + b)) n) =
      KLRAlgebra.nilCycUp (rowOps ρ q).T n := by
    induction n with
    | zero => exact map_one ρ
    | succ n ih =>
      rw [nilCycUp_succ, nilCycUp_succ, map_mul, ih]
      rfl
  rw [Webster.passLeft, map_pow, rowOps_ev_X, map_mul, map_pow, h, add_zero]

/-- **A strand passes the box to the left.** -/
theorem passLeft (hQ : ∀ i j, Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j))
    (hφ : IsBoxMap ρ i q φ) (hJ : IsBoxIdeal J μ μ') (hφJ : ∀ d ∈ J, φ d = 0)
    (hq : q < Multiset.card ν) {a : I} (ha : label i q = some a) :
    IsBoxMap ρ i (q + 1) (Webster.passLeft (rowOps ρ q) (Multiset.card g) (μ a) ∘ₗ φ) := by
  have hK : (rowOps ρ q).IsKLR Q 0 (Multiset.card g) :=
    isKLR_rowOps (by rw [Multiset.card_add]; omega)
  have hsum : ∀ d, d = ∑ s : Seq g, KLRAlgebra.idem Q s * d := fun d => by
    rw [← Finset.sum_mul, sum_idem, one_mul]
  have hL : ∀ s d, ∃ L : ℕ → I, φ (KLRAlgebra.idem Q s * d) ∈ (rowOps ρ q).state L ∧
      ∀ c, 1 ≤ c → c ≤ Multiset.card g → L (Multiset.card g - c) = L (Multiset.card g) →
        Leaves (mirror (rowOps ρ q) (Multiset.card g)) (Multiset.card g) (μ a) c
          (φ (KLRAlgebra.idem Q s * d)) :=
    fun s d => by
      obtain ⟨L, h1, h2⟩ := hφ.exists_state q a s d
      refine ⟨L, h1, fun c h3 h4 h5 => ?_⟩
      have h6 := label_of_lt s (by omega : Multiset.card g - c < Multiset.card g)
      have h7 := h2 (Multiset.card g) a (by
        rw [label_insertSeq i hq.le, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel, ha])
      have h8 := h2 (Multiset.card g - c) _ (by
        rw [label_insertSeq i hq.le, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
          h6])
      refine hφ.leavesLeft hJ hφJ h3 h4 (h6.trans ?_) d
      rw [← h8, h5, h7]
  refine ⟨fun s d => ?_, fun c hc d => ?_, fun c hc d => ?_⟩
  · have hd : Commute (KLRAlgebra.idem Q (insertSeq i (q + 1) s)) (dotAt Q (ν + g) q ^ μ a) :=
      Commute.pow_right (dotAt_mul_idem_comm _ _).symm _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, passLeft_rowOps, ← Module.End.mul_apply,
      ← map_mul, ← mul_assoc, hd.eq, mul_assoc, idem_mul_nilCycUp Q i hq, ← mul_assoc, map_mul,
      Module.End.mul_apply, hφ.idem]
  · rw [hsum d, Finset.mul_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨L, h1, h2⟩ := hL s d
    have h3 := ev_passLeft hQ hK h1 h2 hc
    rw [rowOps_ev_X, rowOps_ev_X, show q + (c + 1) = q + 1 + c by omega, hφ.dot c hc] at h3
    exact h3
  · rw [hsum d, Finset.mul_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨L, h1, h2⟩ := hL s d
    have h3 := T_passLeft hQ hK h1 h2 (by omega : c + 2 ≤ _)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hφ.tau c hc]
    exact (congrArg (fun b => ρ (KLRAlgebra.tau Q (ν + g) b) _) (by omega)).trans h3

end IsBoxMap

end FurtherNotions.Webster
