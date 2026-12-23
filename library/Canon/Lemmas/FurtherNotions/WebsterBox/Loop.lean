/-
A black strand that passes a box and comes back.
-/
import Canon.Lemmas.FurtherNotions.WebsterBox.Blocks
import Canon.Lemmas.FurtherNotions.WebsterBox.BoxMap

/-!
# A strand that passes a box and comes back

A black strand on the left of a box passes it, gets dots, comes back and gets dots again. If the
labels of the box are those of an extremal sequence, the result is the straight diagram, up to the
scalar of a cap.

## Main definitions

* `FurtherNotions.Webster.boxVectors`: the sums of diagrams of a box.

## Main results

* `FurtherNotions.Webster.IsBoxMap.passLeft_pass`: the scalar.
-/

namespace FurtherNotions.Webster

open KLRAlgebra FloerLinks.Webster KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I k N : Type*} [Field k] [AddCommGroup N] [Module k N]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν g : Multiset I}

section Vectors

variable (ρ : KLRAlgebra Q (ν + g) →ₐ[k] Module.End k N) (i : Seq ν) (q : ℕ)
  (J : Set (KLRAlgebra Q g))

/-- The sums of vectors that are diagrams of a box after the first `q` of the other strands, for any
maps with the value zero on `J`. -/
def boxVectors : Submodule k N :=
  Submodule.span k {v | ∃ ψ, IsBoxMap ρ i q ψ ∧ (∀ d ∈ J, ψ d = 0) ∧ ∃ d, ψ d = v}

/-- The strands from the place `q` on, with the sums of diagrams of a box as vectors. -/
noncomputable def boxOps : StrandOps I k N :=
  { rowOps ρ q with state := fun L => (rowOps ρ q).state L ⊓ boxVectors ρ i (q + 1) J }

end Vectors

variable {ρ : KLRAlgebra Q (ν + g) →ₐ[k] Module.End k N} {i : Seq ν} {q : ℕ}
  {J : Set (KLRAlgebra Q g)}

/-- A linear map is zero on sums of diagrams of a box with given labels if it is on diagrams. -/
theorem apply_eq_zero_of_boxVectors {M : Type*} [AddCommGroup M] [Module k M] {E : N →ₗ[k] M}
    {L : ℕ → I}
    (h : ∀ t, Reads q L (insertSeq i (q + 1) t) → ∀ ψ, IsBoxMap ρ i (q + 1) ψ →
      (∀ d ∈ J, ψ d = 0) → ∀ d, E (ψ (KLRAlgebra.idem Q t * d)) = 0)
    {v : N} (hv : v ∈ (boxOps ρ i q J).state L) : E v = 0 := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv
  have h3 : v = ∑ t : Seq g, ρ (KLRAlgebra.idem Q (insertSeq i (q + 1) t)) v := by
    clear hv h1
    induction h2 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ψ, hψ, -, d, rfl⟩ := hx
      simp only [hψ.idem]
      rw [← map_sum, ← Finset.sum_mul, sum_idem, one_mul]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [map_add, Finset.sum_add_distrib]
      rw [← hx, ← hy]
    | smul c x _ hx =>
      simp only [map_smul]
      rw [← Finset.smul_sum, ← hx]
  rw [h3, map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : Reads q L (insertSeq i (q + 1) t)
  · clear hv h1 h3
    induction h2 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ψ, hψ, hψJ, d, rfl⟩ := hx
      rw [hψ.idem, h t ht ψ hψ hψJ]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, map_smul, hx, smul_zero]
  · rw [mem_state.1 h1 _ ht, map_zero]

/-- Diagrams of a box followed by a map that does not touch the box. -/
theorem IsBoxMap.comp {φ : KLRAlgebra Q g →ₗ[k] N} (hφ : IsBoxMap ρ i q φ) {G : Module.End k N}
    (h1 : ∀ s, Commute G (ρ (KLRAlgebra.idem Q s)))
    (h2 : ∀ c < Multiset.card g, Commute G (ρ (dotAt Q (ν + g) (q + c))))
    (h3 : ∀ c, c + 1 < Multiset.card g → Commute G (ρ (KLRAlgebra.tau Q (ν + g) (q + c)))) :
    IsBoxMap ρ i q (G ∘ₗ φ) where
  idem s d := by
    rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← (h1 _).eq, Module.End.mul_apply, hφ.idem]
    rfl
  dot c hc d := by
    rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← (h2 c hc).eq, Module.End.mul_apply,
      hφ.dot c hc]
    rfl
  tau c hc d := by
    rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← (h3 c hc).eq, Module.End.mul_apply,
      hφ.tau c hc]
    rfl

/-- **The relations of dots and crossings on sums of diagrams of a box.** -/
theorem isKLR_boxOps (hq : q < Multiset.card ν) :
    (boxOps ρ i q J).IsKLR Q 1 (Multiset.card g) := by
  have h : (rowOps ρ q).IsKLR Q 0 (Multiset.card g) :=
    isKLR_rowOps (by rw [Multiset.card_add]; omega)
  have hspan : ∀ G : Module.End k N, (∀ ψ, IsBoxMap ρ i (q + 1) ψ → (∀ d ∈ J, ψ d = 0) → ∀ d,
      G (ψ d) ∈ boxVectors ρ i (q + 1) J) → ∀ v ∈ boxVectors ρ i (q + 1) J,
        G v ∈ boxVectors ρ i (q + 1) J := fun G hG v hv => by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ψ, hψ, hψJ, d, rfl⟩ := hx
      exact hG ψ hψ hψJ d
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  have hX : ∀ b, ∀ v ∈ boxVectors ρ i (q + 1) J, ρ (dotAt Q (ν + g) (q + b)) v ∈
      boxVectors ρ i (q + 1) J := fun b => hspan _ fun ψ hψ hψJ d => by
    refine Submodule.subset_span ?_
    by_cases hb : 1 ≤ b ∧ b ≤ Multiset.card g
    · refine ⟨ψ, hψ, hψJ, dotAt Q g (b - 1) * d, ?_⟩
      rw [← hψ.dot _ (by omega), show q + 1 + (b - 1) = q + b by omega]
    · refine ⟨ρ (dotAt Q (ν + g) (q + b)) ∘ₗ ψ, hψ.comp (fun s => ?_) (fun c hc => ?_)
        (fun c hc => ?_), fun d hd => ?_, d, rfl⟩
      · exact Commute.map (dotAt_mul_idem_comm _ _) ρ
      · exact Commute.map (dotAt_comm Q _ _ _) ρ
      · exact (Commute.map (commute_tau_dotAt (by omega) (by omega)) ρ).symm
      · rw [LinearMap.comp_apply, hψJ d hd, map_zero]
  have hev : ∀ f, ∀ v ∈ boxVectors ρ i (q + 1) J, (rowOps ρ q).ev f v ∈ boxVectors ρ i (q + 1) J :=
    fun f => by
    induction f using MvPolynomial.induction_on with
    | C r =>
      intro v hv
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ _ hv
    | add f f' hf hf' =>
      intro v hv
      rw [map_add]
      exact Submodule.add_mem _ (hf v hv) (hf' v hv)
    | mul_X f b hf =>
      intro v hv
      rw [map_mul, Module.End.mul_apply, rowOps_ev_X]
      exact hf _ (hX b v hv)
  refine
    { ev_mem := fun f L v hv => ⟨h.ev_mem f L v hv.1, hev f v hv.2⟩
      T_mem := fun a ha ha' L v hv => ⟨h.T_mem a (Nat.zero_le _) ha' L v hv.1, ?_⟩
      T_comm := fun a b ha => h.T_comm a b (Nat.zero_le _)
      T_dot := fun a b ha => h.T_dot a b (Nat.zero_le _)
      dot_T_eq := fun a _ ha L hL v hv => h.dot_T_eq a (Nat.zero_le _) ha L hL v hv.1
      dot_T_ne := fun a _ ha L hL v hv => h.dot_T_ne a (Nat.zero_le _) ha L hL v hv.1
      T_sq_eq := fun a _ ha L hL v hv => h.T_sq_eq a (Nat.zero_le _) ha L hL v hv.1
      T_sq_ne := fun a _ ha L hL v hv => h.T_sq_ne a (Nat.zero_le _) ha L hL v hv.1
      braid := fun a _ ha L hL v hv => h.braid a (Nat.zero_le _) ha L hL v hv.1
      braid_corr := fun a _ ha L h1 h2 v hv => h.braid_corr a (Nat.zero_le _) ha L h1 h2 v hv.1 }
  refine hspan ((rowOps ρ q).T a) (fun ψ hψ hψJ d => Submodule.subset_span
    ⟨ψ, hψ, hψJ, KLRAlgebra.tau Q g (a - 1) * d, ?_⟩) v hv.2
  rw [← hψ.tau _ (by omega), show q + 1 + (a - 1) = q + a by omega]
  rfl

section Loop

variable {μ μ' : I → ℕ} (hJ : IsBoxIdeal J μ μ') (hq : q < Multiset.card ν) {a : I}
  (ha : label i q = some a)
include hJ hq ha

/-- The strand on the left of the box passes it and comes back. -/
theorem isPassSetting_boxOps : IsPassSetting Q (boxOps ρ i q J) (rowOps ρ q) LinearMap.id
    ((rowOps ρ q).ev (MvPolynomial.X 0 ^ μ a)) μ (Multiset.card g) := by
  have h : (rowOps ρ q).IsKLR Q 0 (Multiset.card g) :=
    isKLR_rowOps (by rw [Multiset.card_add]; omega)
  have hcard : ∀ {b}, b ≤ Multiset.card g → q + b < Multiset.card (ν + g) := fun hb => by
    rw [Multiset.card_add]; omega
  have hread : ∀ {L : ℕ → I} {t : Seq g} (_ : Reads q L (insertSeq i (q + 1) t)) {b : ℕ}
      (_ : b ≤ Multiset.card g), label (insertSeq i (q + 1) t) (q + b) = some (L b) :=
    fun ht b hb => by rw [label_of_lt _ (hcard hb), ht b (hcard hb)]
  have h0 : ∀ {L : ℕ → I} {t : Seq g} (_ : Reads q L (insertSeq i (q + 1) t)), L 0 = a :=
    fun ht => by
      have h1 := hread ht (Nat.zero_le _)
      rw [label_insertSeq i hq, if_pos (by omega), add_zero, ha] at h1
      exact (Option.some_injective _ h1).symm
  have hzero : ∀ {L : ℕ → I} (_ : L 0 ≠ a) {v : N} (_ : v ∈ (boxOps ρ i q J).state L), v = 0 :=
    fun hL v hv => apply_eq_zero_of_boxVectors (E := LinearMap.id)
      (fun t ht => absurd (h0 ht) hL) hv
  refine
    { klr₀ := isKLR_boxOps hq
      klr₁ := h
      U_mem := fun L v hv => hv.1
      U_ev := fun f v => rfl
      D_ev := fun f v => ?_
      U_T := fun a _ _ v => rfl
      D_T := fun b hb hb' v => ?_
      D_U := fun L v hv => ?_
      D_T_U := fun hg L hL v hv => ?_ }
  · show (rowOps ρ q).ev _ ((rowOps ρ q).ev f v) = (rowOps ρ q).ev f ((rowOps ρ q).ev _ v)
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]
  · rw [map_pow]
    exact LinearMap.congr_fun
      ((h.T_dot b 0 (Nat.zero_le _) hb' (by omega) (by omega)).pow_right _).eq.symm v
  · by_cases hL : L 0 = a
    · rw [hL]
      rfl
    · rw [hzero hL hv, map_zero, map_zero, map_zero]
  · by_cases hL0 : L 0 = a
    · have h1 : (rowOps ρ q).ev (MvPolynomial.X 1 ^ μ a) v = 0 := by
        refine apply_eq_zero_of_boxVectors (fun t ht ψ hψ hψJ d => ?_) hv
        rw [map_pow, rowOps_ev_X, ← map_pow, show q + 1 = q + 1 + 0 from rfl, hψ.dot_pow hg]
        refine hψJ _ (hJ.first t a ?_ d)
        have h2 := hread ht (b := 1) (by omega)
        rwa [hL, hL0, label_insertSeq i hq, if_neg (by omega), if_pos (by omega),
          Nat.sub_self] at h2
      have h2 := demazure_eval_left (σ := ℕ) (k := k) (a := 0) (b := 1) (by omega)
        (G := Polynomial.X ^ μ a) (by simp)
      rw [LinearMap.id_apply, h.ev_T_of_eq (Nat.zero_le _) hg hL.symm _ hv.1, map_pow,
        MvPolynomial.rename_X, Equiv.swap_apply_left, h1, map_zero, zero_add, hL0]
      rw [Polynomial.eval_pow, Polynomial.eval_X] at h2
      rw [h2]
      rfl
    · rw [hzero hL0 hv]
      simp only [map_zero]

end Loop

section Scalar

variable [Fintype I] [DecidableEq I] (C : CartanDatum I) {w : List I} (hw : C.IsLongestWord w)
  (hQ : IsParameterPolynomials C Q) {μ : I → ℕ} (hJ : IsBoxIdeal J μ (dualWeight C w μ))
  (hq : q < Multiset.card ν) {a : I} (ha : label i q = some a) {φ : KLRAlgebra Q g →ₗ[k] N}
  (hφ : IsBoxMap ρ i (q + 1) φ) (hφJ : ∀ d ∈ J, φ d = 0)
include hw hQ hJ hq ha hφ hφJ

/-- **A strand that passes a box and comes back gives the scalar of a cap**, if the box has the
labels of the extremal sequence and the crossings in its blocks are zero. -/
theorem IsBoxMap.passLeft_pass {s : Seq g}
    (hs : List.ofFn s.1 = blockLabels (extremalSequence C w fun j => (μ j : ℤ)))
    (h1 : φ (KLRAlgebra.idem Q s) = φ 1)
    (h2 : ∀ s₁ p s₂, extremalSequence C w (fun j => (μ j : ℤ)) = s₁ ++ p :: s₂ →
      ∀ r, r + 1 < p.2 → φ (KLRAlgebra.tau Q g ((blockLabels s₁).length + r)) = 0) :
    Webster.passLeft (rowOps ρ q) (Multiset.card g) (μ a)
        (Webster.pass (rowOps ρ q) (Multiset.card g) (dualWeight C w μ a) (φ 1)) =
      (g.map fun m => if m = a then (-1 : k) else
        (Q a m).coeff (Finsupp.single 0 (-C.cartan a m).toNat)).prod • φ 1 := by
  obtain ⟨S, hS⟩ : ∃ S, S = extremalSequence C w fun j => (μ j : ℤ) := ⟨_, rfl⟩
  rw [← hS] at hs h2
  have hlen : (blockLabels S).length = Multiset.card g := by rw [← hs, List.length_ofFn]
  obtain ⟨L, hL1, hL2⟩ := hφ.exists_state q a s 1
  rw [mul_one, h1] at hL1
  have hL0 : L 0 = a := hL2 0 a (by rw [label_insertSeq i hq, if_pos (by omega), add_zero, ha])
  have hLs : ∀ r (hr : r < (blockLabels S).length), L (r + 1) = (blockLabels S)[r] := fun r hr => by
    refine hL2 (r + 1) _ ?_
    rw [label_insertSeq i hq, if_neg (by omega), if_pos (by omega),
      show q + (r + 1) - (q + 1) = r by omega, label, hs, List.getElem?_eq_getElem hr]
  have hG : φ 1 ∈ (boxOps ρ i q J).state L :=
    ⟨hL1, Submodule.subset_span ⟨φ, hφ, hφJ, 1, rfl⟩⟩
  have hset := isPassSetting_boxOps (ρ := ρ) hJ hq ha
  obtain ⟨P, hP, hpm⟩ := hset.exists_passes C hQ (CartanDatum.IsLongestWord.isFiniteType C hw) hw.1
    (pre := L) (fun r hr => by simp only [← hS] at hr ⊢; exact hLs r hr) (by rw [← hS]; exact hlen)
  rw [← hS] at hP hpm
  obtain ⟨v, hv, hWv⟩ := exists_blocksLong_eq hset.klr₀ (L := L) a S 0 (by omega)
    (fun r hr => by rw [show 0 + 1 + r = r + 1 by omega]; exact hLs r hr) _ hG
    fun s₁ p s₂ he _ r hr => by
      have h3 := congrArg (fun t => (blockLabels t).length) he
      simp only [blockLabels_append, List.length_append, length_blockLabels_cons] at h3
      have h4 := hφ.tau ((blockLabels s₁).length + r) (by omega) 1
      rw [mul_one, h2 s₁ p s₂ he r hr] at h4
      rw [← h4]
      exact congrArg (fun b => ρ (KLRAlgebra.tau Q (ν + g) b) _) (by omega)
  have hexp : (dualWeight C w μ (L 0) : ℤ) +
      C.weightWord w.reverse (fun m => (μ m : ℤ)) (L 0) = 0 := by
    rw [natCast_dualWeight C hw, neg_add_cancel]
  have hloop := hP.loop_eq_smul hset hpm hexp (fun r _ => rfl) hv
  rw [hL0, hWv] at hloop
  have hg : g = (blockLabels S : Multiset I) := by
    rw [← hs]
    exact s.2.symm.trans (Fin.univ_val_map s.1)
  refine hloop.trans (congrArg (· • φ 1) ?_)
  conv_rhs => rw [hg]
  rw [Multiset.map_coe, Multiset.prod_coe]

/-- The same for all diagrams of the box. -/
theorem IsBoxMap.passLeft_comp_pass {s : Seq g}
    (hs : List.ofFn s.1 = blockLabels (extremalSequence C w fun j => (μ j : ℤ)))
    (h1 : φ (KLRAlgebra.idem Q s) = φ 1)
    (h2 : ∀ s₁ p s₂, extremalSequence C w (fun j => (μ j : ℤ)) = s₁ ++ p :: s₂ →
      ∀ r, r + 1 < p.2 → φ (KLRAlgebra.tau Q g ((blockLabels s₁).length + r)) = 0) :
    Webster.passLeft (rowOps ρ q) (Multiset.card g) (μ a) ∘ₗ
        (Webster.pass (rowOps ρ q) (Multiset.card g) (dualWeight C w μ a) ∘ₗ φ) =
      (g.map fun m => if m = a then (-1 : k) else
        (Q a m).coeff (Finsupp.single 0 (-C.cartan a m).toNat)).prod • φ :=
  ((hφ.pass hJ hφJ hq ha).passLeft hQ.symm hJ (fun d hd => by
    rw [LinearMap.comp_apply, hφJ d hd, map_zero]) hq ha).ext (hφ.smul _)
      (hφ.passLeft_pass C hw hQ hJ hq ha hφJ hs h1 h2)

end Scalar

end FurtherNotions.Webster
