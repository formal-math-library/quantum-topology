/-
Modules on the product of an orbit and a slice.
-/
import Canon.Lemmas.LanglandsStatement.Semipurity.WeylTorsion
import Canon.Lemmas.LanglandsStatement.WeylSymbol
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Modules on the product of an orbit and a slice

Let a triangular family of operators acting locally nilpotently lift derivations for which
functions `z` are coordinates along an orbit. Then every vector is a combination by functions of
vectors killed by the family. If moreover the functions are polynomials in `z` and in slice
functions `σ`, and `ρ` is the action of the operators along the slice, a submodule over the slice
of the killed vectors is recovered from the submodule over all operators that it spans. So when
no proper submodule has its quotient torsion along `σ`, as for a middle extension, the module
over the slice of killed generators has no non-zero maps to modules torsion along the coordinates.

## Main results

* `Semipurity.mem_closure_smul_killed`: killed vectors generate.
* `Semipurity.eq_zero_of_hom_torsion`: no maps to torsion modules over the slice.
-/

noncomputable section

universe u

namespace Semipurity

variable {k R D N : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D]
  [AddCommGroup N] [Module D N] {ψ : R →+* D} {d : ℕ}

section Killed

variable {v : Fin d → D} {θ : Fin d → Derivation k R R}
  (hk : ∀ c, ψ (algebraMap k R c) = algebraMap k D c)
  (hv : ∀ a f, v a * ψ f = ψ f * v a + ψ (θ a f))
  (hbr : ∀ a b, a < b → v b * v a - v a * v b ∈ Submodule.span k (v '' Set.Ioi a))

include hbr in
omit [CharZero k] in
/-- A power of one operator of a triangular family keeps the vectors killed by the later ones. -/
theorem smul_pow_smul_eq_zero {a : Fin d} {m : N} (hm : ∀ l, a < l → v l • m = 0) (n : ℕ)
    {l : Fin d} (hl : a < l) : v l • v a ^ n • m = 0 := by
  induction n generalizing l with
  | zero => rw [pow_zero, one_smul]; exact hm l hl
  | succ n ih =>
    have h : (v l * v a - v a * v l) • v a ^ n • m = 0 := by
      refine Submodule.span_induction (p := fun B _ => B • v a ^ n • m = 0) ?_ (zero_smul _ _)
        (fun B B' _ _ h h' => ?_) (fun c B _ h => ?_) (hbr a l hl)
      · rintro _ ⟨l', hl', rfl⟩
        exact ih hl'
      · rw [add_smul, h, h', add_zero]
      · rw [Algebra.smul_def, mul_smul, h, smul_zero]
    rw [pow_succ', mul_smul]
    rwa [sub_smul, mul_smul, mul_smul, ih hl, smul_zero, sub_zero] at h

variable {z : Fin d → R} (hz : ∀ a, θ a (z a) = 1) (hz' : ∀ a b, b < a → θ a (z b) = 0)
  (hnil : ∀ a, ∀ m : N, ∃ n : ℕ, v a ^ n • m = 0)

include hv hz in
omit [CharZero k] in
/-- Differentiating a power of a coordinate times a killed vector as often as the power. -/
theorem pow_smul_pow_smul {a : Fin d} {g : N} (hg : v a • g = 0) (n : ℕ) :
    v a ^ n • ψ (z a ^ n) • g = algebraMap k D (n.factorial : k) • g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (v a), mul_smul, ← mul_smul (v a), hv, add_smul, mul_smul, hg, smul_zero,
      zero_add, Derivation.leibniz_pow, hz, Nat.add_sub_cancel, smul_eq_mul, mul_one, nsmul_eq_mul,
      map_mul, map_natCast, mul_smul, ← mul_smul (v a ^ n),
      ((Nat.cast_commute (n + 1) (v a ^ n)).symm).eq, mul_smul, ih, Nat.factorial_succ,
      Nat.cast_mul, map_mul, mul_smul, map_natCast (algebraMap k D) (n + 1)]

include hk hv hbr hz hz' hnil in
/-- **Killed vectors generate over the functions.** -/
theorem mem_closure_smul_killed (m : N) :
    m ∈ AddSubgroup.closure {x | ∃ (f : R) (h : N), (∀ a, v a • h = 0) ∧ ψ f • h = x} := by
  suffices key : ∀ (j t : ℕ), d ≤ t + j →
      m ∈ AddSubgroup.closure {x | ∃ (f : R) (h : N), (∀ a : Fin d, t ≤ a → v a • h = 0) ∧ ψ f • h = x} by
    refine AddSubgroup.closure_mono ?_ (key d 0 (Nat.le_add_left d 0))
    rintro x ⟨f, h, hh, he⟩
    exact ⟨f, h, fun a => hh a (Nat.zero_le _), he⟩
  intro j
  induction j with
  | zero =>
    exact fun t ht => AddSubgroup.subset_closure
      ⟨1, m, fun a ha => absurd a.2 (by omega), by rw [map_one, one_smul]⟩
  | succ j ih =>
    intro t ht
    by_cases htd : d ≤ t
    · exact AddSubgroup.subset_closure
        ⟨1, m, fun a ha => absurd a.2 (by omega), by rw [map_one, one_smul]⟩
    let a : Fin d := ⟨t, by omega⟩
    let L := AddSubgroup.closure {x | ∃ (f : R) (h : N), (∀ l : Fin d, t ≤ l → v l • h = 0) ∧ ψ f • h = x}
    have hL : ∀ f, ∀ x ∈ L, ψ f • x ∈ L := fun f x hx => by
      induction hx using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨g, h, hh, rfl⟩ := hx
        exact AddSubgroup.subset_closure ⟨f * g, h, hh, by rw [map_mul, mul_smul]⟩
      | zero => rw [smul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
      | neg x _ hx => rw [smul_neg]; exact neg_mem hx
    suffices step : ∀ n h, (∀ l : Fin d, a < l → v l • h = 0) → v a ^ n • h = 0 → h ∈ L by
      have hm := ih (t + 1) (by omega)
      clear ih
      induction hm using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨f, h, hh, rfl⟩ := hx
        obtain ⟨n, hn⟩ := hnil a h
        exact hL f h (step n h (fun l hl => hh l (Fin.lt_def.1 hl)) hn)
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | neg x _ hx => exact neg_mem hx
    intro n
    induction n with
    | zero => exact fun h _ hh => by rw [show h = 0 by simpa using hh]; exact zero_mem _
    | succ n ihn =>
      intro h hl hn
      let g := v a ^ n • h
      have hg : v a • g = 0 := by rwa [← mul_smul, ← pow_succ']
      have hgl : ∀ l, a < l → v l • g = 0 := fun l hl' => smul_pow_smul_eq_zero hbr hl n hl'
      let f : R := algebraMap k R (n.factorial : k)⁻¹ * z a ^ n
      have hfg : ψ f • g ∈ L := by
        refine AddSubgroup.subset_closure ⟨f, g, fun l hlt => ?_, rfl⟩
        rcases (show a ≤ l from hlt).eq_or_lt with rfl | hlt'
        · exact hg
        · exact hgl l hlt'
      have hsub : h - ψ f • g ∈ L := ihn _ (fun l hl' => by
        rw [smul_sub, hl l hl', ← mul_smul, hv, add_smul, mul_smul, hgl l hl', smul_zero,
          zero_add, show θ l f = 0 by
            simp [f, Derivation.leibniz, Derivation.leibniz_pow, hz' l a hl'],
          map_zero, zero_smul, sub_zero]) (by
        rw [smul_sub, map_mul, hk, mul_smul, ← mul_smul (v a ^ n) (algebraMap k D _),
          ← Algebra.commutes, mul_smul, pow_smul_pow_smul hv hz hg, ← mul_smul, ← map_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), map_one, one_smul, sub_self])
      simpa using add_mem hsub hfg

end Killed

section Slice

variable {p : ℕ} {w : Fin d → D} {δ : Fin d → Derivation k R R}
  {z : Fin d → R} {σ : Fin p → R} {E : Fin p → D} {ε : Fin p → Derivation k R R}
  (hk : ∀ c, ψ (algebraMap k R c) = algebraMap k D c)
  (hw : ∀ a f, w a * ψ f = ψ f * w a + ψ (δ a f))
  (hE : ∀ l f, E l * ψ f = ψ f * E l + ψ (ε l f))
  (hww : ∀ a b, Commute (w a) (w b)) (hEw : ∀ l a, Commute (E l) (w a))
  (hwz : ∀ a b, δ a (z b) = if a = b then 1 else 0) (hwσ : ∀ a l, δ a (σ l) = 0)
  (hR : Algebra.adjoin k (Set.range z ∪ Set.range σ) = ⊤)
  (hD : ∀ A : AddSubgroup N, (∀ f, ∀ m ∈ A, ψ f • m ∈ A) → (∀ a, ∀ m ∈ A, w a • m ∈ A) →
    (∀ l, ∀ m ∈ A, E l • m ∈ A) → ∀ (P : D), ∀ m ∈ A, P • m ∈ A)

include hk hw hwz hwσ hR hww hEw hD in
omit [CharZero k] in
/-- Fields killing generators act locally nilpotently. -/
theorem exists_pow_smul_eq_zero_of_killed {ι : Type*} {s : ι → N}
    (hgen : Submodule.span D (Set.range s) = ⊤) (hs : ∀ a i, w a • s i = 0) (a : Fin d) (m : N) :
    ∃ n : ℕ, w a ^ n • m = 0 := by
  let T : AddSubgroup N :=
    { carrier := {m | ∃ n : ℕ, w a ^ n • m = 0}
      zero_mem' := ⟨0, smul_zero _⟩
      add_mem' := fun {x y} ⟨n, hn⟩ ⟨n', hn'⟩ => ⟨n' + n, by
        rw [smul_add, show w a ^ (n' + n) • x = 0 by rw [pow_add, mul_smul, hn, smul_zero],
          show w a ^ (n' + n) • y = 0 by rw [add_comm n' n, pow_add, mul_smul, hn', smul_zero],
          add_zero]⟩
      neg_mem' := fun {x} ⟨n, hn⟩ => ⟨n, by rw [smul_neg, hn, neg_zero]⟩ }
  have hψ : ∀ f, ∀ x ∈ T, ψ f • x ∈ T := by
    intro f
    have hf : f ∈ Algebra.adjoin k (Set.range z ∪ Set.range σ) := hR ▸ Algebra.mem_top
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rintro x ⟨n, hn⟩
      obtain ⟨c, hc⟩ : ∃ c : k, δ a f = algebraMap k R c := by
        rcases hf with ⟨b, rfl⟩ | ⟨l, rfl⟩
        · exact ⟨if a = b then 1 else 0, by rw [hwz]; split_ifs <;> simp⟩
        · exact ⟨0, by rw [hwσ, map_zero]⟩
      have key : ∀ j, w a ^ (j + 1) * ψ f =
          ψ f * w a ^ (j + 1) + algebraMap k D ((j + 1 : ℕ) * c) * w a ^ j := fun j => by
        induction j with
        | zero => rw [pow_one, hw, hc, hk]; simp
        | succ j ihj =>
          rw [pow_succ' (w a) (j + 1), mul_assoc, ihj, mul_add, ← mul_assoc, hw, hc, hk,
            add_mul, mul_assoc, ← pow_succ', ← mul_assoc (w a) (algebraMap k D _),
            ← Algebra.commutes, mul_assoc, ← pow_succ', add_assoc, ← add_mul, ← map_add]
          congr 3
          push_cast
          ring
      exact ⟨n + 1, by
        rw [← mul_smul, key, add_smul, mul_smul, mul_smul, pow_succ', mul_smul, hn, smul_zero,
          smul_zero, smul_zero, add_zero]⟩
    | algebraMap c =>
      rintro x ⟨n, hn⟩
      exact ⟨n, by rw [hk, ← mul_smul, ← Algebra.commutes, mul_smul, hn, smul_zero]⟩
    | add f g _ _ hf hg =>
      exact fun x hx => by
        rw [map_add, add_smul]; exact add_mem (hf x hx) (hg x hx)
    | mul f g _ _ hf hg =>
      exact fun x hx => by
        rw [map_mul, mul_smul]; exact hf _ (hg x hx)
  have hcomm : ∀ P, Commute P (w a) → ∀ x ∈ T, P • x ∈ T := fun P hP x ⟨n, hn⟩ =>
    ⟨n, by rw [← mul_smul, ← (hP.pow_right n).eq, mul_smul, hn, smul_zero]⟩
  suffices h : m ∈ T from h
  have hm : m ∈ Submodule.span D (Set.range s) := hgen ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, by rw [pow_one, hs]⟩
  | zero => exact zero_mem T
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul P x _ hx =>
    exact hD T hψ (fun b => hcomm _ (hww b a)) (fun l => hcomm _ (hEw l a)) P x hx

variable [Module k N] [IsScalarTower k D N]

include hk hw hE hww hwz hR hD in
/-- The vectors killed by the fields in the submodule spanned by a submodule over the slice of
such vectors lie in it. -/
theorem mem_of_killed_of_mem_span (hnil : ∀ a, ∀ m : N, ∃ n : ℕ, w a ^ n • m = 0)
    {K : Submodule k N} (hKw : ∀ x ∈ K, ∀ a, w a • x = 0) (hKσ : ∀ x ∈ K, ∀ l, ψ (σ l) • x ∈ K)
    (hKE : ∀ x ∈ K, ∀ l, E l • x ∈ K) {h : N} (hh : ∀ a, w a • h = 0)
    (hmem : h ∈ Submodule.span D (K : Set N)) : h ∈ K := by
  classical
  let act : D →ₐ[k] Module.End k N := Algebra.lsmul k k N
  let x : Fin d → Module.End k N := fun a => act (w a)
  let y : Fin d → Module.End k N := fun a => act (-ψ (z a))
  have hwψ : ∀ a f, w a * ψ f - ψ f * w a = ψ (δ a f) := fun a f => by rw [hw]; abel
  have hc := WeylTorsion.isCompl_iInf_ker_iSup_range (x := x) (d := y)
    (fun a => by
      simp only [x, y, ← map_mul, ← map_sub, neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub,
        hwψ, hwz, if_true, map_one])
    (fun a b hab => by
      refine Commute.map ?_ act
      refine Commute.neg_right (sub_eq_zero.1 ?_)
      rw [hwψ, hwz, if_neg hab, map_zero])
    (fun a b => (hww a b).map act)
    (fun a b => ((((Commute.all (z a) (z b)).map ψ).neg_left).neg_right).map act)
    (fun a m => (hnil a m).imp fun n hn => by rw [← map_pow]; exact hn) Finset.univ
  let Rg : Submodule k N := ⨆ a ∈ (Finset.univ : Finset (Fin d)), LinearMap.range (y a)
  have hzRg : ∀ a m, ψ (z a) • m ∈ Rg := fun a m => by
    refine le_iSup₂ (f := fun a (_ : a ∈ (Finset.univ : Finset (Fin d))) => LinearMap.range (y a))
      a (Finset.mem_univ a) ⟨-m, ?_⟩
    simp [y, act]
  have hRg : ∀ f, ∀ m ∈ Rg, ψ f • m ∈ Rg := fun f m hm => by
    have hle : Rg.map (act (ψ f)) ≤ Rg := by
      simp only [Rg, Submodule.map_iSup]
      refine iSup₂_mono fun a _ => ?_
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      refine ⟨ψ f • m, ?_⟩
      simp only [y, act, Algebra.lsmul_coe, neg_smul, smul_neg, ← mul_smul]
      simp only [neg_mul, neg_smul, neg_inj]
      rw [((Commute.all (z a) f).map ψ).eq]
    exact hle ⟨m, hm, rfl⟩
  -- the functions times `K` lie in `K + Σ zN`
  have hsplit : ∀ f, ∀ m ∈ K, ψ f • m ∈ K ⊔ Rg := by
    intro f
    have hf : f ∈ Algebra.adjoin k (Set.range z ∪ Set.range σ) := hR ▸ Algebra.mem_top
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with ⟨b, rfl⟩ | ⟨l, rfl⟩
      · exact fun m _ => Submodule.mem_sup_right (hzRg b m)
      · exact fun m hm => Submodule.mem_sup_left (hKσ m hm l)
    | algebraMap c =>
      exact fun m hm => by
        rw [hk, algebraMap_smul]; exact Submodule.mem_sup_left (K.smul_mem c hm)
    | add f g _ _ hf hg =>
      exact fun m hm => by
        rw [map_add, add_smul]; exact add_mem (hf m hm) (hg m hm)
    | mul f g _ _ hf hg =>
      exact fun m hm => by
        obtain ⟨k₀, hk₀, r, hr, he⟩ := Submodule.mem_sup.1 (hg m hm)
        rw [map_mul, mul_smul, ← he, smul_add]
        exact add_mem (hf k₀ hk₀) (Submodule.mem_sup_right (hRg f r hr))
  -- the functions times `K` are stable under all operators
  let A := AddSubgroup.closure {m | ∃ f, ∃ m₀ ∈ K, ψ f • m₀ = m}
  have hA : ∀ (Q : D), (∀ f, ∀ m₀ ∈ K, Q • ψ f • m₀ ∈ A) → ∀ m ∈ A, Q • m ∈ A := fun Q hQ m hm => by
    induction hm using AddSubgroup.closure_induction with
    | mem m hm => obtain ⟨f, m₀, hm₀, rfl⟩ := hm; exact hQ f m₀ hm₀
    | zero => rw [smul_zero]; exact zero_mem _
    | add m m' _ _ h h' => rw [smul_add]; exact add_mem h h'
    | neg m _ h => rw [smul_neg]; exact neg_mem h
  have hgen : ∀ f, ∀ m₀ ∈ K, ψ f • m₀ ∈ A := fun f m₀ hm₀ =>
    AddSubgroup.subset_closure ⟨f, m₀, hm₀, rfl⟩
  have hstab := hD A
    (fun g => hA _ fun f m₀ hm₀ => by rw [← mul_smul, ← map_mul]; exact hgen _ m₀ hm₀)
    (fun a => hA _ fun f m₀ hm₀ => by
      rw [← mul_smul, hw, add_smul, mul_smul, hKw m₀ hm₀, smul_zero, zero_add]
      exact hgen _ m₀ hm₀)
    (fun l => hA _ fun f m₀ hm₀ => by
      rw [← mul_smul, hE, add_smul, mul_smul]
      exact add_mem (hgen _ _ (hKE m₀ hm₀ l)) (hgen _ m₀ hm₀))
  have hhA : h ∈ A := by
    suffices ∀ m ∈ Submodule.span D (K : Set N), m ∈ A from this h hmem
    intro m hmem
    induction hmem using Submodule.span_induction with
    | mem m hm => simpa using hgen 1 m hm
    | zero => exact zero_mem _
    | add m m' _ _ h h' => exact add_mem h h'
    | smul Q m _ h => exact hstab Q m h
  have hAK : h ∈ K ⊔ Rg :=
    (AddSubgroup.closure_le (K ⊔ Rg).toAddSubgroup).2
      (show {m | ∃ f, ∃ m₀ ∈ K, ψ f • m₀ = m} ⊆ ((K ⊔ Rg : Submodule k N) : Set N) by
        rintro m ⟨f, m₀, hm₀, rfl⟩
        exact hsplit f m₀ hm₀) hhA
  obtain ⟨k₀, hk₀, r, hr, rfl⟩ := Submodule.mem_sup.1 hAK
  have hr0 : r = 0 := Submodule.disjoint_def.1 hc.disjoint r (by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro a _
    change w a • r = 0
    simpa [smul_add, hKw k₀ hk₀ a] using hh a) hr
  rwa [hr0, add_zero]

end Slice

section Torsion

variable {k : Type u} [Field k] [CharZero k] {R D N : Type u} [CommRing R] [Algebra k R] [Ring D]
  [Algebra k D] [AddCommGroup N] [Module D N] {ψ : R →+* D} {p : ℕ}
  {w : Fin d → D} {δ : Fin d → Derivation k R R} {z : Fin d → R} {σ : Fin p → R}
  {ε : Fin p → Derivation k R R} (ρ : WeylAlgebra k (Fin p) →ₐ[k] D)
  (hρX : ∀ l, ρ (WeylAlgebra.X l) = ψ (σ l))
  (hk : ∀ c, ψ (algebraMap k R c) = algebraMap k D c)
  (hw : ∀ a f, w a * ψ f = ψ f * w a + ψ (δ a f))
  (hρD : ∀ l f, ρ (WeylAlgebra.D l) * ψ f = ψ f * ρ (WeylAlgebra.D l) + ψ (ε l f))
  (hww : ∀ a b, Commute (w a) (w b)) (hρw : ∀ l a, Commute (ρ (WeylAlgebra.D l)) (w a))
  (hwz : ∀ a b, δ a (z b) = if a = b then 1 else 0) (hwσ : ∀ a l, δ a (σ l) = 0)
  (hR : Algebra.adjoin k (Set.range z ∪ Set.range σ) = ⊤)
  (hD : ∀ A : AddSubgroup N, (∀ f, ∀ m ∈ A, ψ f • m ∈ A) → (∀ a, ∀ m ∈ A, w a • m ∈ A) →
    (∀ l, ∀ m ∈ A, ρ (WeylAlgebra.D l) • m ∈ A) → ∀ (P : D), ∀ m ∈ A, P • m ∈ A)

include hρX hk hw hρD hww hρw hwz hwσ hR hD in
/-- **No maps to torsion modules over the slice.** If every submodule with quotient torsion along
`σ` is everything, the module over the slice spanned by generators killed by the fields has no
non-zero map to a module torsion along the coordinates. -/
theorem eq_zero_of_hom_torsion
    (hmid : ∀ Q : Submodule D N,
      (∀ l m, ∃ a : ℕ, ψ (σ l ^ a) • m ∈ Q) → Q = ⊤)
    {r : ℕ} {s : Fin r → N} (hgen : Submodule.span D (Set.range s) = ⊤)
    {M₀ : Type u} [AddCommGroup M₀] [Module (WeylAlgebra k (Fin p)) M₀] (ι : M₀ →+ N)
    (hι : Function.Injective ι) (hιρ : ∀ P x, ι (P • x) = ρ P • ι x)
    (hιw : ∀ a x, w a • ι x = 0) (hs : ∀ i, s i ∈ Set.range ι)
    {T : Type u} [AddCommGroup T] [Module (WeylAlgebra k (Fin p)) T]
    (hT : ∀ l (y : T), ∃ a : ℕ, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • y = 0)
    (g : M₀ →ₗ[WeylAlgebra k (Fin p)] T) : g = 0 := by
  classical
  let : Module k N := Module.compHom N (algebraMap k D)
  have : IsScalarTower k D N := ⟨fun c P m => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  let K : Submodule k N :=
    { carrier := ι '' {x | g x = 0}
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, by simp only [Set.mem_ofPred_eq, map_add] at *; rw [hx, hy, add_zero],
          map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero g, map_zero ι⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        refine ⟨algebraMap k (WeylAlgebra k (Fin p)) c • x, ?_, ?_⟩
        · simp only [Set.mem_ofPred_eq] at *
          rw [map_smul, hx, smul_zero]
        · rw [hιρ, AlgHom.commutes]; rfl }
  let Q : Submodule D N := Submodule.span D (K : Set N)
  have hQ : Q = ⊤ := by
    refine hmid Q fun l => ?_
    let A : AddSubgroup N :=
      { carrier := {m | ∃ a : ℕ, ψ (σ l ^ a) • m ∈ Q}
        zero_mem' := ⟨0, by rw [smul_zero]; exact zero_mem _⟩
        add_mem' := fun {x y} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by
          rw [smul_add]
          refine add_mem ?_ ?_
          · rw [pow_add, mul_comm, map_mul, mul_smul]; exact Q.smul_mem _ ha
          · rw [pow_add, map_mul, mul_smul]; exact Q.smul_mem _ hb⟩
        neg_mem' := fun {x} ⟨a, ha⟩ => ⟨a, by rw [smul_neg]; exact neg_mem ha⟩ }
    have hder : ∀ (P : D) (θ : Derivation k R R), (∀ f, P * ψ f = ψ f * P + ψ (θ f)) →
        ∀ m ∈ A, P • m ∈ A := fun P θ hP m ⟨a, ha⟩ => by
      refine ⟨a + 1, ?_⟩
      have e : ψ (σ l ^ (a + 1)) * P = P * ψ (σ l ^ (a + 1)) - ψ (θ (σ l ^ (a + 1))) := by
        rw [hP]; abel
      rw [← mul_smul, e, sub_smul, mul_smul]
      refine sub_mem (Q.smul_mem _ ?_) ?_
      · rw [pow_succ', map_mul, mul_smul]; exact Q.smul_mem _ ha
      · rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, map_nsmul, map_mul,
          smul_assoc]
        rw [((Commute.all (σ l ^ a) (θ (σ l))).map ψ).eq, mul_smul]
        exact nsmul_mem (Q.smul_mem _ ha) _
    intro m
    have hm : m ∈ Submodule.span D (Set.range s) := hgen ▸ Submodule.mem_top
    suffices m ∈ A from this
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨x, hx⟩ := hs i
      obtain ⟨a, ha⟩ := hT l (g x)
      refine ⟨a, Submodule.subset_span ⟨(WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • x, ?_, ?_⟩⟩
      · simp only [Set.mem_ofPred_eq, map_smul, ha]
      · rw [hιρ, map_pow, hρX, ← map_pow, hx]
    | zero => exact zero_mem A
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul P x _ hx =>
      refine hD A (fun f m ⟨a, ha⟩ => ⟨a, ?_⟩) (fun b => hder _ (δ b) (hw b))
        (fun j => hder _ (ε j) (hρD j)) P x hx
      rw [← mul_smul, ((Commute.all (σ l ^ a) f).map ψ).eq, mul_smul]
      exact Q.smul_mem _ ha
  have hKw : ∀ m ∈ K, ∀ a, w a • m = 0 := by rintro _ ⟨x, -, rfl⟩ a; exact hιw a x
  have hnil := exists_pow_smul_eq_zero_of_killed (σ := σ) (E := fun l => ρ (WeylAlgebra.D l))
    hk hw hww hρw hwz hwσ hR hD hgen fun a i => by obtain ⟨x, hx⟩ := hs i; rw [← hx]; exact hιw a x
  refine LinearMap.ext fun x => ?_
  have hx : ι x ∈ K := by
    refine mem_of_killed_of_mem_span (σ := σ) (E := fun l => ρ (WeylAlgebra.D l)) (ε := ε)
      hk hw hρD hww hwz hR hD hnil hKw (fun m hm l => ?_) (fun m hm l => ?_) (fun a => hιw a x)
      (show ι x ∈ Q by rw [hQ]; exact Submodule.mem_top)
    · obtain ⟨y, hy, rfl⟩ := hm
      exact ⟨(WeylAlgebra.X l : WeylAlgebra k (Fin p)) • y, by
        simp only [Set.mem_ofPred_eq] at *; rw [map_smul, hy, smul_zero], by rw [hιρ, hρX]⟩
    · obtain ⟨y, hy, rfl⟩ := hm
      exact ⟨(WeylAlgebra.D l : WeylAlgebra k (Fin p)) • y, by
        simp only [Set.mem_ofPred_eq] at *; rw [map_smul, hy, smul_zero], hιρ _ _⟩
  obtain ⟨y, hy, he⟩ := hx
  rw [LinearMap.zero_apply, ← hι he]
  exact hy

end Torsion

end Semipurity
