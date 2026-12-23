import Canon.Lemmas.InvariantTheory.SchurWeyl
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.LinearAlgebra.Prod
import Mathlib.Order.PiLex

/-!
# Linear relations between permutations of tensor factors

A linear relation between the permutations of the factors of a tensor power of `Kⁿ` follows from
the vanishing of the antisymmetrizers of `n + 1` factors: this is the second fundamental theorem
of invariant theory for the general linear group, in multilinear form
(`InvariantTheory.sum_smul_eq_zero_of_permMatrix`).

The proof straightens a permutation with a decreasing subsequence of length `n + 1` into
permutations that are smaller in the lexicographic order; the permutations without such a
subsequence are independent, as their matrices are triangular at suitable entries.
-/

namespace InvariantTheory

open Equiv Finset Function Matrix

universe u v w

section Order

variable {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}

/-- A permutation has a decreasing subsequence of length `k`. -/
def HasDecreasing (σ : Perm ι) (k : ℕ) : Prop :=
  ∃ p : Fin k ↪o ι, StrictAnti (σ ∘ p)

/-- A permutation without decreasing subsequence of length `n + 1` is the union of `n`
increasing subsequences: colour a point by the longest decreasing subsequence that ends there. -/
theorem exists_colouring (σ : Perm ι) (h : ¬ HasDecreasing σ (n + 1)) :
    ∃ c : ι → Fin n, ∀ x y, x < y → c x = c y → σ x < σ y := by
  classical
  let F : ι → Finset (Finset ι) := fun x =>
    (Finset.univ : Finset ι).powerset.filter fun s =>
      x ∈ s ∧ (∀ y ∈ s, y ≤ x) ∧ StrictAntiOn σ (s : Set ι)
  have hF : ∀ x s, s ∈ F x ↔ x ∈ s ∧ (∀ y ∈ s, y ≤ x) ∧ StrictAntiOn σ (s : Set ι) := by
    simp [F]
  have hne : ∀ x, ({x} : Finset ι) ∈ F x := fun x => by simp [hF]
  have hle : ∀ x, ∀ s ∈ F x, s.card ≤ n := by
    intro x s hs
    by_contra hlt
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt (not_le.1 hlt))
    refine h ⟨t.orderEmbOfFin ht, fun a b hab => ((hF x s).1 hs).2.2 ?_ ?_ ?_⟩
    · exact hts (Finset.orderEmbOfFin_mem t ht a)
    · exact hts (Finset.orderEmbOfFin_mem t ht b)
    · exact (t.orderEmbOfFin ht).strictMono hab
  let L : ι → ℕ := fun x => (F x).sup Finset.card
  have hL1 : ∀ x, 1 ≤ L x := fun x => le_of_eq_of_le (card_singleton x).symm (le_sup (hne x))
  have hLn : ∀ x, L x ≤ n := fun x => Finset.sup_le (hle x)
  refine ⟨fun x => ⟨L x - 1, by have := hL1 x; have := hLn x; omega⟩, fun x y hxy hc => ?_⟩
  have hL : L x = L y := by
    have := congrArg Fin.val hc
    have := hL1 x
    have := hL1 y
    simp only at *
    omega
  by_contra hnot
  have hgt : σ y < σ x := lt_of_le_of_ne (not_lt.1 hnot) fun he => hxy.ne' (σ.injective he)
  obtain ⟨s, hs, hsL⟩ := Finset.exists_mem_eq_sup (F x) ⟨_, hne x⟩ Finset.card
  obtain ⟨hxs, hsx, hanti⟩ := (hF x s).1 hs
  have hys : y ∉ s := fun hy => (hsx y hy).not_gt hxy
  have hins : insert y s ∈ F y := by
    refine (hF y _).2 ⟨mem_insert_self _ _, fun z hz => ?_, fun a ha b hb hab => ?_⟩
    · rcases mem_insert.1 hz with rfl | hz
      · exact le_rfl
      · exact (hsx z hz).trans hxy.le
    · rcases mem_insert.1 (mem_coe.1 ha) with rfl | ha'
      · rcases mem_insert.1 (mem_coe.1 hb) with rfl | hb'
        · exact absurd hab (lt_irrefl _)
        · exact absurd ((hsx b hb').trans_lt hxy) hab.not_gt
      · rcases mem_insert.1 (mem_coe.1 hb) with rfl | hb'
        · rcases (hsx a ha').eq_or_lt with rfl | hlt
          · exact hgt
          · exact hgt.trans (hanti ha' hxs hlt)
        · exact hanti ha' hb' hab
  have hbig := le_sup (f := Finset.card) hins
  rw [card_insert_of_notMem hys, ← hsL] at hbig
  change L x + 1 ≤ L y at hbig
  omega

omit [Fintype ι] in
/-- Antisymmetrizing a decreasing subsequence gives lexicographically smaller permutations. -/
theorem toLex_viaEmbedding_mul_lt {k : ℕ} (σ : Perm ι) (p : Fin k ↪o ι)
    (hp : StrictAnti (σ ∘ p)) {π : Perm (Fin k)} (hπ : π ≠ 1) :
    toLex ⇑(π.viaEmbedding (p.toEmbedding.trans σ.toEmbedding) * σ) < toLex ⇑σ := by
  set e := p.toEmbedding.trans σ.toEmbedding with he
  have hne : (Finset.univ.filter fun r => π r ≠ r).Nonempty := by
    obtain ⟨r, hr⟩ := not_forall.1 fun h => hπ (Equiv.ext h)
    exact ⟨r, by simpa using hr⟩
  set r := (Finset.univ.filter fun r => π r ≠ r).min' hne
  have hr : π r ≠ r := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  have hfix : ∀ q < r, π q = q := fun q hq => by_contra fun hq' =>
    (Finset.min'_le _ q (Finset.mem_filter.2 ⟨mem_univ _, hq'⟩)).not_gt hq
  have hlt : r < π r := lt_of_le_of_ne
    (not_lt.1 fun hq => hr (π.injective (hfix _ hq))) (Ne.symm hr)
  have happ : ∀ q, (π.viaEmbedding e * σ) (p q) = σ (p (π q)) := fun q =>
    Perm.viaEmbedding_apply π e q
  refine ⟨p r, fun x hx => ?_, ?_⟩
  · change (π.viaEmbedding e * σ) x = σ x
    by_cases hmem : σ x ∈ Set.range e
    · obtain ⟨q, hq⟩ := hmem
      obtain rfl : p q = x := σ.injective hq
      rw [happ, hfix q (p.lt_iff_lt.1 hx)]
    · exact Perm.viaEmbedding_apply_of_notMem _ _ _ hmem
  · change (π.viaEmbedding e * σ) (p r) < σ (p r)
    rw [happ]
    exact hp hlt

variable (K : Type v) [Field K]

omit [LinearOrder ι] in
/-- The antisymmetrizer of `n + 1` factors vanishes on a tensor power of `Kⁿ`. -/
theorem sum_sign_permMatrix_eq_zero (e : Fin (n + 1) ↪ ι) (σ : Perm ι) :
    ∑ π : Perm (Fin (n + 1)),
      (Perm.sign π : ℤ) • (permMatrix (n := n) K (π.viaEmbedding e * σ)) = 0 := by
  ext i j
  obtain ⟨a, b, hab, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun r => i (e r)) (by simp)
  rw [Matrix.sum_apply, Matrix.zero_apply]
  refine Finset.sum_involution (fun π _ => Equiv.swap a b * π) (fun π _ => ?_) (fun π _ _ => ?_)
    (fun π _ => mem_univ _) (fun π _ => by simp [← mul_assoc])
  · have hcomp : i ∘ ⇑((Equiv.swap a b * π).viaEmbedding e * σ) =
        i ∘ ⇑(π.viaEmbedding e * σ) := by
      funext x
      simp only [Function.comp_apply, Perm.mul_apply]
      by_cases hmem : σ x ∈ Set.range e
      · obtain ⟨q, hq⟩ := hmem
        rw [← hq, Perm.viaEmbedding_apply, Perm.viaEmbedding_apply, Perm.mul_apply]
        rcases eq_or_ne (π q) a with h | h
        · rw [h, Equiv.swap_apply_left]; exact hi.symm
        · rcases eq_or_ne (π q) b with h' | h'
          · rw [h', Equiv.swap_apply_right]; exact hi
          · rw [Equiv.swap_apply_of_ne_of_ne h h']
      · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hmem,
          Perm.viaEmbedding_apply_of_notMem _ _ _ hmem]
    simp only [Matrix.smul_apply, permMatrix, of_apply, hcomp, Perm.sign_mul, Perm.sign_swap hab,
      neg_one_mul, Units.val_neg, neg_smul, add_neg_cancel]
  · intro hfix
    exact hab (Equiv.swap_eq_one_iff.1 (mul_eq_right.1 hfix))

/-- Linear relations between permutations follow from the antisymmetrizers, for an ordered index
type. -/
theorem sum_smul_eq_zero_of_permMatrix_of_linearOrder {M : Type w} [AddCommGroup M] [Module K M]
    (φ : Perm ι → M)
    (hφ : ∀ (e : Fin (n + 1) ↪ ι) (σ : Perm ι),
      ∑ π : Perm (Fin (n + 1)), (Perm.sign π : ℤ) • φ (π.viaEmbedding e * σ) = 0)
    {x : Perm ι → K} (hx : ∑ σ, x σ • permMatrix (n := n) K σ = 0) : ∑ σ, x σ • φ σ = 0 := by
  classical
  let ψ : Perm ι → Matrix (ι → Fin n) (ι → Fin n) K × M := fun σ => (permMatrix K σ, φ σ)
  have hψ : ∀ (e : Fin (n + 1) ↪ ι) (σ : Perm ι),
      ∑ π : Perm (Fin (n + 1)), (Perm.sign π : ℤ) • ψ (π.viaEmbedding e * σ) = 0 := fun e σ =>
    Prod.ext (by simpa [ψ, Prod.fst_sum] using sum_sign_permMatrix_eq_zero K e σ)
      (by simpa [ψ, Prod.snd_sum] using hφ e σ)
  let good : Set (Perm ι) := {σ | ¬ HasDecreasing σ (n + 1)}
  have hred : ∀ σ, ψ σ ∈ Submodule.span K (ψ '' good) := by
    intro σ
    induction h : toLex ⇑σ using WellFoundedLT.induction generalizing σ with
    | ind a ih =>
      subst h
      by_cases hg : σ ∈ good
      · exact Submodule.subset_span ⟨σ, hg, rfl⟩
      · obtain ⟨p, hp⟩ := not_not.1 hg
        have h1 := hψ (p.toEmbedding.trans σ.toEmbedding) σ
        rw [← Finset.add_sum_erase _ _ (mem_univ (1 : Perm (Fin (n + 1))))] at h1
        have hone : (1 : Perm (Fin (n + 1))).viaEmbedding (p.toEmbedding.trans σ.toEmbedding) = 1 :=
          map_one (Perm.viaEmbeddingHom _)
        rw [hone, one_mul, Perm.sign_one, Units.val_one, one_smul, add_eq_zero_iff_eq_neg] at h1
        rw [h1]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun π hπ => zsmul_mem
          (ih _ (toLex_viaEmbedding_mul_lt σ p hp (Finset.mem_erase.1 hπ).1) _ rfl) _)
  have hmem : (∑ σ, x σ • ψ σ) ∈ Submodule.span K (ψ '' good) :=
    Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (hred σ)
  obtain ⟨y, hy, hsum⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 hmem
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
  have hy0 : ∑ σ ∈ y.support, y σ • permMatrix (n := n) K σ = 0 := by
    have := congrArg Prod.fst hsum
    simpa [ψ, Prod.fst_sum, hx] using this
  suffices hsupp : y.support = ∅ by
    rw [hsupp, Finset.sum_empty] at hsum
    simpa [ψ, Prod.snd_sum] using (congrArg Prod.snd hsum).symm
  by_contra hne
  obtain ⟨σ, hσ, hmax⟩ :=
    Finset.exists_max_image y.support (fun σ => toLex ⇑σ) (Finset.nonempty_iff_ne_empty.2 hne)
  obtain ⟨c, hc⟩ := exists_colouring σ ((Finsupp.mem_supported K y).1 hy hσ : σ ∈ good)
  have hentry := congrFun (congrFun hy0 (c ∘ σ.symm)) c
  rw [Matrix.sum_apply, Matrix.zero_apply, Finset.sum_eq_single σ] at hentry
  · refine Finsupp.mem_support_iff.1 hσ ?_
    simpa [permMatrix, Function.comp_assoc] using hentry
  · intro τ hτ hne'
    suffices c ≠ (c ∘ σ.symm) ∘ τ by simp [permMatrix, this]
    intro heq
    have hlt : toLex ⇑τ < toLex ⇑σ := lt_of_le_of_ne (hmax τ hτ) fun h =>
      hne' (Equiv.ext fun z => congrFun (toLex.injective h) z)
    obtain ⟨x₀, hpre, hx₀⟩ := hlt
    have hpre' : ∀ z < x₀, τ z = σ z := hpre
    set z := σ.symm (τ x₀) with hz
    have hcz : c z = c x₀ := (congrFun heq x₀).symm
    have hσz : σ z = τ x₀ := σ.apply_symm_apply _
    have hzlt : σ z < σ x₀ := by rw [hσz]; exact hx₀
    rcases lt_trichotomy z x₀ with h | h | h
    · exact h.ne (τ.injective ((hpre' z h).trans hσz))
    · exact hzlt.ne (congrArg σ h)
    · exact hzlt.not_gt (hc x₀ z h hcz.symm)
  · exact fun h => absurd hσ h

end Order

/-- The second fundamental theorem, multilinear form: a linear relation between the permutations
of the factors of a tensor power of `Kⁿ` holds in every family in which the antisymmetrizers of
`n + 1` factors vanish. -/
theorem sum_smul_eq_zero_of_permMatrix {ι : Type u} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {K : Type v} [Field K] {M : Type w} [AddCommGroup M] [Module K M] (φ : Perm ι → M)
    (hφ : ∀ (e : Fin (n + 1) ↪ ι) (σ : Perm ι),
      ∑ π : Perm (Fin (n + 1)), (Perm.sign π : ℤ) • φ (π.viaEmbedding e * σ) = 0)
    {x : Perm ι → K} (hx : ∑ σ, x σ • permMatrix (n := n) K σ = 0) : ∑ σ, x σ • φ σ = 0 := by
  let o : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  convert sum_smul_eq_zero_of_permMatrix_of_linearOrder K φ hφ (x := x) (by convert hx)

end InvariantTheory
