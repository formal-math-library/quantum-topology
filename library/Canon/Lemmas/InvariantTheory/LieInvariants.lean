/-
Tensors annihilated by the Lie algebra of a bilinear form.
-/
import Canon.Lemmas.InvariantTheory.PairingInvariants
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Tensors annihilated by the Lie algebra of a form

Let `ω` be a complex matrix with `ω² = ±1`. A tensor annihilated by the derivations of a set of
matrices that preserve `ω` infinitesimally and whose span contains the elements
`E_ca - (ω a · ω c ·)` is, by induction on the number of factors, a combination of lifted
contractions and of harmonic tensors. A harmonic one vanishes if `ω² = -1`, and is alternating
and supported on the bijections between the factors and the coordinates if `ω² = 1`. So these
generate all invariant tensors, for the symplectic and for the special orthogonal Lie algebras.
-/

namespace InvariantTheory

open Matrix Function
open scoped ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d]

/-- A contraction by a form commutes with the derivation of a matrix that preserves the form. -/
theorem derivMatrix_mulVec_contractPair {R : Type*} [CommRing R] {ι : Type} [Fintype ι]
    [DecidableEq ι] {A ω : Matrix d d R} (hA : Aᵀ * ω + ω * A = 0) {k l : ι} (hkl : k ≠ l)
    (T : (ι → d) → R) :
    derivMatrix (RestTwo k l) A *ᵥ contractPair ω k l T =
      contractPair ω k l (derivMatrix ι A *ᵥ T) := by
  funext j
  rw [derivMatrix_mulVec]
  simp only [contractPair, derivMatrix_mulVec, Finset.mul_sum]
  symm
  have split : ∀ F : ι → R, ∑ x, F x = F k + F l + ∑ z : RestTwo k l, F z := fun F => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.2 ⟨hkl.symm, Finset.mem_univ l⟩), ← add_assoc]
    congr 1
    refine Finset.sum_subtype _ (fun z => ?_) F
    simp [and_comm]
  simp only [split, Finset.sum_add_distrib]
  have hk : ∀ b c e, update (insertTwo k l j b c) k e = insertTwo k l j e c := fun b c e => by
    funext z
    by_cases hz : z = k <;> by_cases hz' : z = l <;> simp_all [insertTwo, update]
  have hl : ∀ b c e, update (insertTwo k l j b c) l e = insertTwo k l j b e := fun b c e => by
    funext z
    by_cases hz : z = k <;> by_cases hz' : z = l <;> simp_all [insertTwo, update]
  have hz : ∀ (z : RestTwo k l) b c e,
      update (insertTwo k l j b c) (z : ι) e = insertTwo k l (update j z e) b c := fun z b c e => by
    funext w
    have h1 := z.2.1
    have h2 := z.2.2
    by_cases hw : w = k <;> by_cases hw' : w = l <;> by_cases hwz : w = z.1 <;>
      simp_all [insertTwo, update, Subtype.ext_iff]
  have vk : ∀ b c, insertTwo k l j b c k = b := fun b c => by simp [insertTwo]
  have vl : ∀ b c, insertTwo k l j b c l = c := fun b c => by simp [insertTwo, hkl.symm]
  have vz : ∀ (z : RestTwo k l) b c, insertTwo k l j b c (z : ι) = j z := fun z b c => by
    simp [insertTwo, z.2.1, z.2.2]
  simp only [hk, hl, hz, vk, vl, vz]
  have h0 : (∑ b, ∑ c, ∑ e, ω b c * (A b e * T (insertTwo k l j e c))) +
      ∑ b, ∑ c, ∑ e, ω b c * (A c e * T (insertTwo k l j b e)) = 0 := by
    have e1 : (∑ b, ∑ c, ∑ e, ω b c * (A b e * T (insertTwo k l j e c))) =
        ∑ b, ∑ c, (Aᵀ * ω) b c * T (insertTwo k l j b c) := by
      simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun e _ => by ring
    have e2 : (∑ b, ∑ c, ∑ e, ω b c * (A c e * T (insertTwo k l j b e))) =
        ∑ b, ∑ c, (ω * A) b c * T (insertTwo k l j b c) := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
    rw [e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← add_mul, ← Matrix.add_apply, hA, Matrix.zero_apply, zero_mul]
  rw [h0, zero_add, Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring

/-- Lifting by the form commutes with the derivation of a matrix that preserves the form. -/
theorem derivMatrix_mulVec_liftPair {A ω : Matrix d d ℂ} {ε : ℂ} (hA : Aᵀ * ω + ω * A = 0)
    (hε : ε = 1 ∨ ε = -1) (hω : ω * ω = ε • 1) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι}
    (hxy : x ≠ y) {U : (RestTwo x y → d) → ℂ} (hU : derivMatrix (RestTwo x y) A *ᵥ U = 0) :
    derivMatrix ι A *ᵥ liftPair ω x y U = 0 := by
  have hA' : A * ω + ω * Aᵀ = 0 := by
    have e : ω * (Aᵀ * ω + ω * A) * ω = 0 := by rw [hA, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc ω Aᵀ ω, Matrix.mul_assoc (ω * Aᵀ),
      ← Matrix.mul_assoc ω ω A, hω, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul] at e
    rw [← smul_add, smul_eq_zero, add_comm] at e
    refine e.resolve_left ?_
    rcases hε with rfl | rfl <;> norm_num
  funext i
  rw [derivMatrix_mulVec, Pi.zero_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ y⟩)]
  simp only [liftPair, LinearMap.coe_mk, AddHom.coe_mk]
  have hr : ∀ (w : ι), w = x ∨ w = y → ∀ b, (fun z : RestTwo x y => update i w b (z : ι)) =
      fun z : RestTwo x y => i (z : ι) := fun w hw b => funext fun z => by
    rcases hw with rfl | rfl
    · exact update_of_ne z.2.1 _ _
    · exact update_of_ne z.2.2 _ _
  simp only [hr x (Or.inl rfl), hr y (Or.inr rfl), update_self, update_of_ne hxy,
    update_of_ne hxy.symm]
  have e : (∑ b, A (i x) b * ω b (i y)) + ∑ b, A (i y) b * ω (i x) b = 0 := by
    have h := congrFun (congrFun hA' (i x)) (i y)
    simpa only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Matrix.zero_apply,
      mul_comm (ω (i x) _)] using h
  rw [← add_assoc]
  simp only [← mul_assoc, ← Finset.sum_mul]
  rw [← add_mul, e, zero_mul, zero_add]
  have hsub : ∀ F : ι → ℂ, ∑ z ∈ (Finset.univ.erase x).erase y, F z =
      ∑ z : RestTwo x y, F z := fun F => Finset.sum_subtype _ (fun z => by simp [and_comm]) F
  have h := congrFun hU fun z : RestTwo x y => i (z : ι)
  rw [derivMatrix_mulVec, Pi.zero_apply] at h
  rw [hsub]
  simp only [fun (z : RestTwo x y) (b : d) => show update i (z : ι) b x = i x from
    update_of_ne (Ne.symm z.2.1) _ _, fun (z : RestTwo x y) (b : d) =>
    show update i (z : ι) b y = i y from update_of_ne (Ne.symm z.2.2) _ _]
  rw [← mul_zero (ω (i x) (i y)), ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hu : (fun w : RestTwo x y => update i (z : ι) b (w : ι)) =
      update (fun w : RestTwo x y => i w) z b := funext fun w => by
    by_cases hw : w = z
    · subst hw; simp
    · simp [update_of_ne hw, update_of_ne (fun h => hw (Subtype.ext h))]
  rw [hu]
  ring

/-- A tensor is alternating and supported on the bijections between factors and coordinates. -/
def IsVolumeTensor {R : Type*} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : (ι → d) → R) : Prop :=
  (∀ i, T i ≠ 0 → Bijective i) ∧ ∀ x y, x ≠ y → ∀ i, T (i ∘ Equiv.swap x y) = -T i

/-- For `ω² = 1`, a harmonic invariant is a volume tensor; for `ω² = -1` it vanishes. -/
theorem isVolumeTensor_of_harmonic {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ω : Matrix d d ℂ} {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (hω : ω * ω = ε • 1) {T : (ι → d) → ℂ}
    (hder : ∀ a c, derivMatrix ι (single c a (1 : ℂ)) *ᵥ T =
      derivMatrix ι (of fun b f => ω a b * ω c f) *ᵥ T)
    (horth : ∀ x y, x ≠ y → star T ⬝ᵥ liftPair ω x y (contractPair ω x y T) = 0) :
    IsVolumeTensor T ∧ (ε = -1 → T = 0) := by
  set D : d → d → (ι → d) → ℂ := fun c a => derivMatrix ι (single c a (1 : ℂ)) *ᵥ T with hD
  have h := sum_derivMatrix_dot hω hder horth
  have hnn : 0 ≤ ∑ a, ∑ c, star (D c a) ⬝ᵥ D c a :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => dotProduct_star_self_nonneg _
  have hneg : ε = -1 → T = 0 := fun he => by
    have hnn' : 0 ≤ (-1 : ℂ) * Fintype.card ι * (star T ⬝ᵥ T) := by rw [← he, ← h]; exact hnn
    have h0 : (Fintype.card ι : ℂ) * (star T ⬝ᵥ T) = 0 := le_antisymm
      (by simpa using hnn') (mul_nonneg (Nat.cast_nonneg _) (dotProduct_star_self_nonneg T))
    exact dotProduct_star_self_eq_zero.1
      ((mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 Fintype.card_pos.ne'))
  refine ⟨?_, hneg⟩
  rcases hε with rfl | he
  swap
  · rw [hneg he]; exact ⟨fun i hi => absurd rfl hi, fun _ _ _ _ => by simp⟩
  set cnt : (ι → d) → d → ℕ := fun i a => (Finset.univ.filter fun x => i x = a).card with hcnt
  have hdiag : ∀ a i, D a a i = (cnt i a : ℂ) * T i := fun a i => by
    simp only [hD, hcnt, derivMatrix_mulVec, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : i x = a
    · subst hx; simp [single]
    · simp [single, hx, Ne.symm hx]
  have hcard : ∀ i, ∑ a, cnt i a = Fintype.card ι := fun i => by
    rw [hcnt, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := i) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  have hsum : ∑ a, ∑ c, star (D c a) ⬝ᵥ D c a =
      (∑ i, ((∑ a, cnt i a ^ 2 : ℕ) : ℂ) * (star (T i) * T i)) +
        ∑ a, ∑ c ∈ Finset.univ.erase a, star (D c a) ⬝ᵥ D c a := by
    rw [← Finset.sum_congr rfl fun a _ => Finset.add_sum_erase _ _ (Finset.mem_univ a),
      Finset.sum_add_distrib]
    congr 1
    simp only [dotProduct, Pi.star_apply, hdiag, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    simp
    ring
  rw [hsum, one_mul, dotProduct, Finset.mul_sum] at h
  have hoff0 : 0 ≤ ∑ a, ∑ c ∈ Finset.univ.erase a, star (D c a) ⬝ᵥ D c a :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => dotProduct_star_self_nonneg _
  have hle : ∀ i ∈ Finset.univ, (Fintype.card ι : ℂ) * ((star T) i * T i) ≤
      ((∑ a, cnt i a ^ 2 : ℕ) : ℂ) * (star (T i) * T i) := fun i _ => by
    refine mul_le_mul_of_nonneg_right ?_ (star_mul_self_nonneg _)
    rw [Nat.cast_le, ← hcard i]
    exact Finset.sum_le_sum fun a _ => Nat.le_self_pow two_ne_zero _
  have heq : ∑ i, (Fintype.card ι : ℂ) * ((star T) i * T i) =
      ∑ i, ((∑ a, cnt i a ^ 2 : ℕ) : ℂ) * (star (T i) * T i) :=
    le_antisymm (Finset.sum_le_sum hle) (h ▸ le_add_of_nonneg_right hoff0)
  have hoff : ∀ a c, c ≠ a → D c a = 0 := fun a c hca => by
    have h1 : ∑ a, ∑ c ∈ Finset.univ.erase a, star (D c a) ⬝ᵥ D c a = 0 := by
      rw [← heq] at h
      simpa using h
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun c _ => dotProduct_star_self_nonneg _).1 h1 a (Finset.mem_univ a)
    exact dotProduct_star_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
      dotProduct_star_self_nonneg _).1 h2 c (Finset.mem_erase.2 ⟨hca, Finset.mem_univ c⟩))
  have hinj : ∀ i, T i ≠ 0 → Injective i := fun i hi x y hxy => by
    have e := (Finset.sum_eq_sum_iff_of_le hle).1 heq i (Finset.mem_univ i)
    have e' : ((Fintype.card ι : ℕ) : ℂ) = ((∑ a, cnt i a ^ 2 : ℕ) : ℂ) :=
      mul_right_cancel₀ (mul_ne_zero (star_ne_zero.2 hi) hi) e
    rw [Nat.cast_inj, ← hcard i] at e'
    have e3 := (Finset.sum_eq_sum_iff_of_le fun a _ => Nat.le_self_pow two_ne_zero _).1 e'
      (i x) (Finset.mem_univ _)
    have hone : cnt i (i x) ≤ 1 := by nlinarith
    exact Finset.card_le_one.1 hone x (by simp) y (by simp [hxy])
  -- the vanishing of the translates off the diagonal
  have hmove : ∀ (i : ι → d) (x : ι) (c : d), c ≠ i x →
      ∑ z ∈ Finset.univ.filter (fun z => update i x c z = c),
        T (update (update i x c) z (i x)) = 0 := fun i x c hc => by
    have e := congrFun (hoff (i x) c hc) (update i x c)
    simp only [hD, derivMatrix_mulVec, Pi.zero_apply] at e
    rw [← e, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : update i x c z = c
    · simp [hz, single]
    · simp [single, hz, Ne.symm hz]
  refine ⟨fun i hi => ⟨hinj i hi, fun c => ?_⟩, fun x y hxy i => ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨x⟩ := ‹Nonempty ι›
    have e := hmove i x c (hc x).symm
    rw [Finset.sum_eq_single_of_mem x (by simp) (fun z hz hzx => absurd (by
      simpa [update_of_ne hzx] using (Finset.mem_filter.1 hz).2) (hc z))] at e
    rw [update_idem, update_eq_self] at e
    exact hi e
  · by_cases hxy' : i x = i y
    · have h0 : T i = 0 := by_contra fun hi => hxy (hinj i hi hxy')
      have : i ∘ Equiv.swap x y = i := funext fun z => by
        rw [Function.comp_apply, Equiv.swap_apply_def]
        split_ifs with h1 h2
        · rw [h1, hxy']
        · rw [h2, hxy']
        · rfl
      rw [this, h0, neg_zero]
    have e := hmove i x (i y) (Ne.symm hxy')
    have hsw : update (update i x (i y)) y (i x) = i ∘ Equiv.swap x y := funext fun z => by
      by_cases hzy : z = y
      · subst hzy; simp
      · by_cases hzx : z = x
        · subst hzx; simp [update_of_ne hzy]
        · simp [update_of_ne hzy, update_of_ne hzx, Equiv.swap_apply_of_ne_of_ne hzx hzy]
    by_cases h0 : ∀ z, z ≠ x → z ≠ y → i z ≠ i y
    · rw [show Finset.univ.filter (fun z => update i x (i y) z = i y) = {x, y} from ?_,
        Finset.sum_pair hxy, update_idem, update_eq_self, hsw] at e
      · rw [eq_neg_iff_add_eq_zero, add_comm]
        exact e
      · ext z
        by_cases hzx : z = x
        · simp [hzx]
        · by_cases hzy : z = y
          · simp [hzy, update_of_ne hxy.symm]
          · simp [hzx, hzy, h0 z hzx hzy]
    · push Not at h0
      obtain ⟨z, hzx, hzy, hz⟩ := h0
      have h1 : T i = 0 := by_contra fun hi => hzy (hinj i hi hz)
      have h2 : T (i ∘ Equiv.swap x y) = 0 := by_contra fun hi => by
        have := hinj _ hi (a₁ := z) (a₂ := x) (by
          simp [Equiv.swap_apply_of_ne_of_ne hzx hzy, hz])
        exact hzx this
      rw [h1, h2, neg_zero]

/-- Every invariant of the Lie algebra of a form lies in any family of subspaces of tensors that
contains the scalars and the volume tensors and is closed under lifting by the form. -/
theorem mem_of_forall_derivMatrix_eq_zero {ω : Matrix d d ℂ} {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hω : ω * ω = ε • 1) (L : Submodule ℂ (Matrix d d ℂ))
    (hL : ∀ A ∈ L, Aᵀ * ω + ω * A = 0)
    (hgen : ∀ a c, single c a (1 : ℂ) - of (fun b f => ω a b * ω c f) ∈ L)
    (S : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Submodule ℂ ((ι → d) → ℂ))
    (hS0 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [IsEmpty ι] (T : (ι → d) → ℂ), T ∈ S ι)
    (hSlift : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x y : ι), x ≠ y →
      ∀ U ∈ S (RestTwo x y), liftPair ω x y U ∈ S ι)
    (hSvol : ε = 1 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : (ι → d) → ℂ),
      IsVolumeTensor T → T ∈ S ι)
    {ι : Type} [Fintype ι] [DecidableEq ι] {T : (ι → d) → ℂ}
    (hT : ∀ A ∈ L, derivMatrix ι A *ᵥ T = 0) : T ∈ S ι := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ => exact hS0 ι T
    | inr _ =>
      let Inv : Submodule ℂ ((ι → d) → ℂ) :=
        ⨅ A : L, LinearMap.ker (Matrix.mulVecLin (derivMatrix ι (A : Matrix d d ℂ)))
      have hInv : ∀ U, U ∈ Inv ↔ ∀ A ∈ L, derivMatrix ι A *ᵥ U = 0 := fun U => by simp [Inv]
      obtain ⟨p, hp, horth⟩ := exists_mem_sub_orthogonal (S ι ⊓ Inv) T
      have hinv : ∀ A ∈ L, derivMatrix ι A *ᵥ (T - p) = 0 := fun A hA => by
        rw [mulVec_sub, hT A hA, (hInv p).1 hp.2 A hA, sub_zero]
      have hder : ∀ a c, derivMatrix ι (single c a (1 : ℂ)) *ᵥ (T - p) =
          derivMatrix ι (of fun b f => ω a b * ω c f) *ᵥ (T - p) := fun a c => by
        rw [← sub_eq_zero, ← sub_mulVec, ← derivMatrix_sub]
        exact hinv _ (hgen a c)
      have hlift : ∀ x y, x ≠ y → star (T - p) ⬝ᵥ liftPair ω x y (contractPair ω x y (T - p)) =
          0 := fun x y hxy => by
        have hc : ∀ A ∈ L, derivMatrix (RestTwo x y) A *ᵥ contractPair ω x y (T - p) = 0 :=
          fun A hA => by
            rw [derivMatrix_mulVec_contractPair (hL A hA) hxy, hinv A hA]
            funext j
            simp [contractPair]
        refine horth _ ⟨hSlift ι x y hxy _ (ih _ (hn ▸ Fintype.card_subtype_lt
          (p := fun z => z ≠ x ∧ z ≠ y) (x := x) (by simp)) hc rfl), ?_⟩
        exact (hInv _).2 fun A hA => derivMatrix_mulVec_liftPair (hL A hA) hε hω hxy (hc A hA)
      obtain ⟨hvol, hzero⟩ := isVolumeTensor_of_harmonic hε hω hder hlift
      have hmem : T - p ∈ S ι := by
        rcases hε with he | he
        · exact hSvol he ι _ hvol
        · rw [hzero he]; exact zero_mem _
      simpa using add_mem hmem hp.1

end InvariantTheory
