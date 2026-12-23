/-
Automorphisms of the qubits on the square lattice that couple infinitely many pairs of sites.
-/
import Canon.Lemmas.Links.QuantumLattice.ProductAut
import Canon.Lemmas.Quantum.Lattice.IsingModel
import Canon.Lemmas.Quantum.Lattice.TwoDim.PlanarCone

/-!
# Couplings of infinitely many pairs of sites

The controlled phase of two qubits `p`, `q` multiplies `σ^x` at `p` with `σ^z` at `q`. The product
of the controlled phases of infinitely many pairs is an automorphism of the quasi-local algebra. It
belongs, up to an inner automorphism, to every region with almost all pairs, and it cannot be split
along a line that separates infinitely many pairs.

* `Published.QuantumLattice.exists_coupling`: the automorphism.
* `Published.QuantumLattice.coupling_not_split`: it cannot be split.
* `Published.QuantumLattice.exists_oblique_coupling`: a coupling of two half lines.
-/

namespace Published.QuantumLattice

open Quantum.Lattice Quantum.Lattice.PlanarModel

/-! ### Lines and cones -/

/-- Every cone contains almost all sites of each line parallel to the first axis. -/
theorem exists_forall_mem_cone {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (b : ℤ) :
    ∃ N : ℕ, ∀ a : ℤ, N ≤ |a| → ![a, b] ∈ planarCone θ := by
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  obtain ⟨N, hN⟩ := exists_nat_ge (|(b : ℝ)| / Real.tan θ)
  refine ⟨N, fun a ha => (mem_planarCone_iff (by linarith [hθ.1, Real.pi_pos]) hθ.2).2 ?_⟩
  rw [div_le_iff₀ ht] at hN
  have h1 : (N : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast ha
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

/-- No cone contains more than finitely many sites of a line parallel to the second axis. -/
theorem exists_forall_notMem_cone {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (a : ℤ) :
    ∃ N : ℕ, ∀ b : ℤ, N < |b| → ![a, b] ∉ planarCone θ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.tan θ * |(a : ℝ)|)
  refine ⟨N, fun b hb h => ?_⟩
  have h1 : |(b : ℝ)| ≤ Real.tan θ * |(a : ℝ)| := by
    simpa using (mem_planarCone_iff (by linarith [hθ.1, Real.pi_pos]) hθ.2).1 h
  have h2 : (N : ℝ) < |(b : ℝ)| := by exact_mod_cast hb
  linarith

/-- Below `π / 3` no cone contains the half lines of slope `3`. -/
theorem oblique_notMem_cone {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 3) {a b : ℤ} (ha : a ≠ 0)
    (hb : |b| = 3 * |a|) : ![a, b] ∉ planarCone θ := fun h => by
  have h2 : |(b : ℝ)| ≤ Real.tan θ * |(a : ℝ)| := by
    simpa using (mem_planarCone_iff (by linarith) (by linarith [Real.pi_pos])).1 h
  have h3 : |(b : ℝ)| = 3 * |(a : ℝ)| := by exact_mod_cast hb
  have h4 : Real.tan θ < Real.sqrt 3 := by
    rw [← Real.tan_pi_div_three]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith [Real.pi_pos]) h1
  have h5 : Real.sqrt 3 < 3 := by
    rw [Real.sqrt_lt' three_pos]
    norm_num
  have h6 : (0 : ℝ) < |(a : ℝ)| := abs_pos.2 (by exact_mod_cast ha)
  nlinarith

/-! ### Controlled phases -/

section gate

variable {A : Type*} [CStarAlgebra A]

/-- The controlled phase of two commuting self-adjoint unitaries. -/
noncomputable def phaseGate (s t : A) : A := (1 / 2 : ℂ) • (1 + s + t - s * t)

variable {s t x : A} (hs : s * s = 1) (ht : t * t = 1) (hst : t * s = s * t)

include hs ht hst in
/-- It squares to one. -/
theorem phaseGate_mul_self : phaseGate s t * phaseGate s t = 1 := by
  have hs' : ∀ y : A, s * (s * y) = y := fun y => by rw [← mul_assoc, hs, one_mul]
  have hst' : ∀ y : A, t * (s * y) = s * (t * y) := fun y => by
    rw [← mul_assoc, hst, mul_assoc]
  simp only [phaseGate, smul_mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    mul_assoc, hs, ht, hst, hs', hst']
  module

include hst in
/-- It is self-adjoint. -/
theorem star_phaseGate (hs : star s = s) (ht : star t = t) :
    star (phaseGate s t) = phaseGate s t := by
  simp [phaseGate, hs, ht, hst]

include hs ht hst in
/-- It multiplies what anticommutes with `s` and commutes with `t` with `t`. -/
theorem phaseGate_conj (hxs : s * x = -(x * s)) (hxt : t * x = x * t) :
    phaseGate s t * x * phaseGate s t = x * t := by
  have hs' : ∀ y : A, s * (s * y) = y := fun y => by rw [← mul_assoc, hs, one_mul]
  have hst' : ∀ y : A, t * (s * y) = s * (t * y) := fun y => by
    rw [← mul_assoc, hst, mul_assoc]
  have hxs' : ∀ y : A, s * (x * y) = -(x * (s * y)) := fun y => by
    rw [← mul_assoc, hxs, neg_mul, mul_assoc]
  simp only [phaseGate, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, one_mul,
    mul_one, mul_assoc, hs, ht, hst, hs', hst', hxs, hxt, hxs', neg_mul]
  module

end gate

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
  {p q : ℕ → Fin 2 → ℤ} {idx : (Fin 2 → ℤ) → ℕ}

/-- A matrix at a site of a region is in the algebra of the region. -/
theorem atSite_mem (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {Γ : Set (Fin 2 → ℤ)} {a : Fin 2 → ℤ}
    (ha : a ∈ Γ) (M : Matrix (Fin 2) (Fin 2) ℂ) : atSite ι a M ∈ hι.regionAlgebra Γ :=
  hι.apply_mem_regionAlgebra (by simpa using ha) _

/-- The phase of the second state of a qubit. -/
def sPhase : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

/-- It is unitary and conjugation with `σ^x` after it is minus conjugation with it after `σ^x`. -/
theorem sPhase_mul : star sPhase * sPhase = 1 ∧ sPhase * star sPhase = 1 ∧
    sx * (sPhase * sx * star sPhase) * sx = -(sPhase * (sx * sx * sx) * star sPhase) := by
  have h : star sPhase = !![1, 0; 0, -Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sPhase, Matrix.star_apply]
  rw [h]
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [sx, sPhase]

/-- At every site there are two automorphisms that do not commute. -/
theorem exists_not_commute (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (a : Fin 2 → ℤ) :
    ∃ e f : A ≃⋆ₐ[ℂ] A, hι.IsAutOn {a} e ∧ hι.IsAutOn {a} f ∧ ¬ Commute e f := by
  obtain ⟨h1, h2, h3⟩ := sPhase_mul
  let u : unitary A := ⟨atSite ι a sx, Unitary.mem_iff.2 (by
    rw [star_atSite, sx_mul.2.1, atSite_mul, sx_mul.1, atSite_one]
    exact ⟨rfl, rfl⟩)⟩
  let v : unitary A := ⟨atSite ι a sPhase, Unitary.mem_iff.2 (by
    rw [star_atSite, atSite_mul, atSite_mul, h1, h2, atSite_one]
    exact ⟨rfl, rfl⟩)⟩
  refine ⟨Unitary.conjStarAlgAut ℂ A u, Unitary.conjStarAlgAut ℂ A v,
    isAutOn_conj (atSite_mem hι (Set.mem_singleton _) _),
    isAutOn_conj (atSite_mem hι (Set.mem_singleton _) _), fun h => ?_⟩
  have := nontrivial hι
  have h4 := DFunLike.congr_fun h.eq (atSite ι a sx)
  change atSite ι a sx * (atSite ι a sPhase * atSite ι a sx * star (atSite ι a sPhase)) *
    star (atSite ι a sx) = atSite ι a sPhase * (atSite ι a sx * atSite ι a sx *
      star (atSite ι a sx)) * star (atSite ι a sPhase) at h4
  simp only [star_atSite, atSite_mul, sx_mul.2.1, h3, atSite_neg] at h4
  have h5 : atSite ι a (sPhase * (sx * sx * sx) * star sPhase) = 0 := by
    rw [neg_eq_iff_add_eq_zero, ← two_smul ℂ] at h4
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  have h6 : atSite ι a (sPhase * (sx * sx * sx) * star sPhase) ∈ unitary A := by
    rw [← atSite_mul, ← atSite_mul, ← atSite_mul, ← atSite_mul, ← star_atSite]
    exact mul_mem (mul_mem v.2 (mul_mem (mul_mem u.2 u.2) u.2)) (Unitary.star_mem v.2)
  exact one_ne_zero ((CStarRing.norm_of_mem_unitary h6).symm.trans (by rw [h5, norm_zero]))

/-- **Coupling pairs.** The controlled phases of disjoint pairs `p n`, `q n` have a product. -/
theorem exists_coupling (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (hp : ∀ n, idx (p n) = n) (hq : ∀ n, idx (q n) = n) (hpq : ∀ n, p n ≠ q n) :
    ∃ α : A ≃⋆ₐ[ℂ] A,
      (∀ n, α (atSite ι (p n) sx) = atSite ι (p n) sx * atSite ι (q n) sz) ∧
      ∀ (N : ℕ) (Γ : Set (Fin 2 → ℤ)), (∀ n, N ≤ n → p n ∈ Γ ∧ q n ∈ Γ) →
        ∃ (v : unitary A) (e : A ≃⋆ₐ[ℂ] A), hι.IsAutOn Γ e ∧
          α = Unitary.conjStarAlgAut ℂ A v * e := by
  set B : ℕ → Finset (Fin 2 → ℤ) := fun n => {p n, q n}
  have hB : ∀ n, ∀ s ∈ B n, idx s = n := fun n s hs => by
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hp n
    · rw [Finset.mem_singleton.1 hs, hq]
  have hz : ∀ a, atSite ι a sz * atSite ι a sz = 1 := fun a => by
    rw [atSite_mul, sz_mul.1, atSite_one]
  have hzs : ∀ a, star (atSite ι a sz) = atSite ι a sz := fun a => by rw [star_atSite, sz_mul.2]
  have hc : ∀ {a b : Fin 2 → ℤ}, a ≠ b → ∀ M N, atSite ι a M * atSite ι b N =
      atSite ι b N * atSite ι a M := fun h M N =>
    (hι.commute_apply (Finset.disjoint_singleton.2 h) _ _).eq
  have hg : ∀ n, phaseGate (atSite ι (p n) sz) (atSite ι (q n) sz) *
      phaseGate (atSite ι (p n) sz) (atSite ι (q n) sz) = 1 := fun n =>
    phaseGate_mul_self (hz _) (hz _) (hc (hpq n).symm _ _)
  have hgs : ∀ n, star (phaseGate (atSite ι (p n) sz) (atSite ι (q n) sz)) =
      phaseGate (atSite ι (p n) sz) (atSite ι (q n) sz) := fun n =>
    star_phaseGate (hc (hpq n).symm _ _) (hzs _) (hzs _)
  set g : ℕ → unitary A := fun n => ⟨phaseGate (atSite ι (p n) sz) (atSite ι (q n) sz),
    Unitary.mem_iff.2 ⟨by rw [hgs, hg], by rw [hgs, hg]⟩⟩
  have hmem : ∀ (C : StarSubalgebra ℂ A) n, atSite ι (p n) sz ∈ C → atSite ι (q n) sz ∈ C →
      (g n : A) ∈ C := fun C n h1 h2 =>
    C.toSubalgebra.smul_mem (sub_mem (add_mem (add_mem (one_mem C) h1) h2) (mul_mem h1 h2)) _
  have hgB : ∀ n, (g n : A) ∈ localRange ι (B n) := fun n => hmem _ n
    (hι.monotone_localRange (by simp [B]) (apply_mem_localRange {p n} _))
    (hι.monotone_localRange (by simp [B]) (apply_mem_localRange {q n} _))
  obtain ⟨E, hE⟩ := exists_blockHom hι hB
  refine ⟨E ⟨g, hgB⟩, fun n => ?_, fun N Γ hΓ => ?_⟩
  · rw [atSite, hE _ _ _ (n + 1) (fun s hs => by
        rw [Finset.mem_singleton.1 hs, hB n _ (Finset.mem_insert_self _ _)]
        exact n.lt_succ_self), ← dressEmbed_apply hι hB hgB _ (fun s hs => by
        rw [Finset.mem_singleton.1 hs, hB n _ (Finset.mem_insert_self _ _)]
        exact n.lt_succ_self), dressEmbed_eq hι hB hgB _ (n := n) (fun s hs => by
        rw [Finset.mem_singleton.1 hs, hB n _ (Finset.mem_insert_self _ _)])]
    change phaseGate _ _ * atSite ι (p n) sx * star (phaseGate _ _) = _
    have hxz : sz * sx = -(sx * sz) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sx, sz]
    rw [hgs]
    refine phaseGate_conj (hz _) (hz _) (hc (hpq n).symm _ _) ?_ (hc (hpq n).symm _ _)
    rw [atSite_mul, atSite_mul, hxz, atSite_neg]
  · set u : blockUnitary ι B := ⟨fun n => if n < N then g n else 1, fun n => by
      dsimp only
      split_ifs
      exacts [hgB n, one_mem _]⟩
    set w : blockUnitary ι B := ⟨fun n => if n < N then 1 else g n, fun n => by
      dsimp only
      split_ifs
      exacts [one_mem _, hgB n]⟩
    have huw : (⟨g, hgB⟩ : blockUnitary ι B) = u * w := Subtype.ext (funext fun n => by
      change g n = (if n < N then g n else 1) * if n < N then 1 else g n
      split_ifs <;> simp)
    have hu : ∀ n, N ≤ n → blockProd u.1 n = blockProd u.1 N := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih =>
        rw [← ih]
        change (if n < N then g n else 1) * blockProd u.1 n = _
        rw [if_neg hn.not_gt, one_mul]
    refine ⟨blockProd u.1 N, E w, isAutOn_iff.2 (blockHom_mem_supportedAut hE fun n => ?_), ?_⟩
    · change ((if n < N then 1 else g n : unitary A) : A) ∈ _
      split_ifs with hn
      · exact one_mem _
      · exact hmem _ n (atSite_mem hι (hΓ n (not_lt.1 hn)).1 _)
          (atSite_mem hι (hΓ n (not_lt.1 hn)).2 _)
    · rw [huw, map_mul]
      congr 1
      refine StarAlgEquiv.ext fun a => DFunLike.congr_fun (hι.hom_ext (f := (E u : A →⋆ₐ[ℂ] A))
        (g := (Unitary.conjStarAlgAut ℂ A (blockProd u.1 N) : A →⋆ₐ[ℂ] A)) fun X b => ?_) a
      change E u (ι X b) = _
      rw [hE u X b (max N (X.sup idx + 1)) fun s hs =>
        lt_max_of_lt_right (Nat.lt_succ_of_le (Finset.le_sup hs)), hu _ (le_max_left _ _)]
      rfl

/-- **An oblique coupling.** The controlled phases of the sites `(-1 - n, 3 + 3 n)` and
`(1 + n, 3 + 3 n)` have a product, in every region with these sites up to an inner automorphism. -/
theorem exists_oblique_coupling (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ α : A ≃⋆ₐ[ℂ] A, (∀ n : ℕ, α (atSite ι ![-1 - n, 3 + 3 * n] sx) =
      atSite ι ![-1 - n, 3 + 3 * n] sx * atSite ι ![1 + n, 3 + 3 * n] sz) ∧
      ∀ Γ : Set (Fin 2 → ℤ), (∀ a b : ℤ, a ≠ 0 → 0 ≤ b → |b| = 3 * |a| → ![a, b] ∈ Γ) →
        ∃ (v : unitary A) (e : A ≃⋆ₐ[ℂ] A), hι.IsAutOn Γ e ∧
          α = Unitary.conjStarAlgAut ℂ A v * e := by
  obtain ⟨α, hα, h⟩ := exists_coupling hι (p := fun n : ℕ => ![-1 - n, 3 + 3 * n])
    (q := fun n : ℕ => ![1 + n, 3 + 3 * n]) (idx := fun s => (s 0).natAbs - 1)
    (fun n => by
      simp only [Matrix.cons_val_zero]
      omega)
    (fun n => by
      simp only [Matrix.cons_val_zero]
      omega)
    fun n h => by
      have := congrFun h 0
      simp only [Matrix.cons_val_zero] at this
      omega
  refine ⟨α, hα, fun Γ hΓ => h 0 Γ fun n _ => ⟨hΓ _ _ (by omega) (by omega) ?_,
    hΓ _ _ (by omega) (by omega) ?_⟩⟩
  · rw [abs_of_nonneg (by omega), abs_of_neg (by omega)]
    ring
  · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
    ring

/-- **Couplings do not split.** If `α` multiplies `σ^x` at `p n` with `σ^z` at `q n`, then no
automorphism that agrees with it up to an inner one maps `σ^x` at `p n`, for almost all `n`, to
the algebra of a region without `q n`. -/
theorem coupling_not_split (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (hp : ∀ n, idx (p n) = n) (hq : ∀ n, idx (q n) = n) {α β : A ≃⋆ₐ[ℂ] A}
    (hα : ∀ n, α (atSite ι (p n) sx) = atSite ι (p n) sx * atSite ι (q n) sz) {v : unitary A}
    (hv : α = Unitary.conjStarAlgAut ℂ A v * β) (N : ℕ)
    (h : ∀ n, N ≤ n → ∃ Γ, q n ∉ Γ ∧ β (atSite ι (p n) sx) ∈ hι.regionAlgebra Γ) : False := by
  have := nontrivial hι
  obtain ⟨X, hX⟩ := exists_norm_conj_sub_le hι (star v) (ε := 1 / 2) (by norm_num)
  set n := max N (X.sup idx + 1)
  have hout : ∀ s, idx s = n → s ∉ X := fun s hs hX =>
    ((Nat.lt_succ_of_le (Finset.le_sup hX)).trans_le (le_max_right N _)).ne hs
  obtain ⟨Γ, hΓ, hb⟩ := h n (le_max_left _ _)
  have hsx : ∀ a, atSite ι a sx ∈ unitary A := fun a => Unitary.mem_iff.2 (by
    rw [star_atSite, sx_mul.2.1, atSite_mul, sx_mul.1, atSite_one]
    exact ⟨rfl, rfl⟩)
  have hsz : ∀ a, atSite ι a sz ∈ unitary A := fun a => Unitary.mem_iff.2 (by
    rw [star_atSite, sz_mul.2, atSite_mul, sz_mul.1, atSite_one]
    exact ⟨rfl, rfl⟩)
  set a := atSite ι (p n) sx * atSite ι (q n) sz with ha
  set y := atSite ι (q n) sx with hy
  set b := β (atSite ι (p n) sx) with hb'
  have hau : a ∈ unitary A := mul_mem (hsx _) (hsz _)
  have hba : b = Unitary.conjStarAlgAut ℂ A (star v) a := by
    rw [ha, ← hα, hv, ← Unitary.conjStarAlgAut_symm]
    exact ((Unitary.conjStarAlgAut ℂ A v).symm_apply_apply b).symm
  have hab : ‖a - b‖ ≤ 1 / 2 := by
    have h1 := hX a (mul_mem (atSite_mem hι (hout _ (hp n)) _) (atSite_mem hι (hout _ (hq n)) _))
    rwa [← hba, norm_sub_rev, CStarRing.norm_of_mem_unitary hau, mul_one] at h1
  have hby : b * y = y * b := (hι.commute_of_mem_regionAlgebra
    (Set.disjoint_singleton_right.2 hΓ) hb (atSite_mem hι (Set.mem_singleton _) _)).eq
  have hya : y * a = -(a * y) := by
    have hxz : sx * sz = -(sz * sx) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sx, sz]
    have hc : Commute y (atSite ι (p n) sx) := by
      rcases eq_or_ne (q n) (p n) with hpq | hpq
      · rw [hy, hpq]
      · exact hι.commute_apply (Finset.disjoint_singleton.2 hpq) _ _
    rw [ha, ← mul_assoc, hc.eq, mul_assoc, mul_assoc, hy, atSite_mul, atSite_mul, hxz,
      atSite_neg, mul_neg]
  have h2 : (2 : ℂ) • (a * y) = (a - b) * y - y * (a - b) := by
    rw [sub_mul, mul_sub, hya, hby, two_smul]
    abel
  have h3 : ‖(2 : ℂ) • (a * y)‖ = 2 := by
    rw [norm_smul, CStarRing.norm_of_mem_unitary (mul_mem hau (hsx _))]
    norm_num
  have hy1 : ‖y‖ = 1 := CStarRing.norm_of_mem_unitary (hsx _)
  have h4 : ‖(a - b) * y - y * (a - b)‖ ≤ 1 := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    rw [hy1]
    linarith
  rw [← h2, h3] at h4
  norm_num at h4

/-- A product of automorphisms of the sites acts on one site by its matrix there. -/
theorem apply_atSite {e : A ≃⋆ₐ[ℂ] A} {w : (Fin 2 → ℤ) → Matrix.unitaryGroup (Fin 2) ℂ}
    (he : ∀ (X : Finset (Fin 2 → ℤ)) (a : VolumeOp (fun _ => 2) X), e (ι X a) =
      ι X (productOp (fun x : X => (w x : Matrix (Fin 2) (Fin 2) ℂ)) * a *
        star (productOp (fun x : X => (w x : Matrix (Fin 2) (Fin 2) ℂ)))))
    (a : Fin 2 → ℤ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    e (atSite ι a M) = atSite ι a (w a * M * star (w a : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [atSite, he, star_productOp, productOp_mul, productOp_mul, atSite]
  refine congrArg (fun f => ι {a} (productOp f)) (funext fun x => ?_)
  rw [Finset.mem_singleton.1 x.2]

/-- The representation of a group of order two by the flip of a spin. -/
def spinFlip : ℤˣ →* Matrix.unitaryGroup (Fin 2) ℂ :=
  MonoidHom.mk' (fun s => if s = 1 then 1 else
    ⟨sx, Unitary.mem_iff.2 (by rw [sx_mul.2.1, sx_mul.1]; exact ⟨rfl, rfl⟩)⟩) fun s t => by
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        rcases Int.units_eq_one_or t with rfl | rfl <;> simp [Subtype.ext_iff, sx_mul.1]

/-- The flip of the spins of a region conjugates matrices inside with `σ^x` and keeps those
outside. -/
theorem apply_atSite_spinFlip {hι : IsQuasiLocalAlgebra (fun _ => 2) ι} {Γ : Set (Fin 2 → ℤ)}
    {β : ℤˣ → A ≃⋆ₐ[ℂ] A} (hβ : hι.IsOnSiteAction spinFlip Γ β) {a : Fin 2 → ℤ}
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (a ∈ Γ → β (-1) (atSite ι a M) = atSite ι a (sx * M * sx)) ∧
      (a ∉ Γ → β (-1) (atSite ι a M) = atSite ι a M) := by
  classical
  have he := apply_atSite (e := β (-1)) (w := Γ.piecewise (fun _ => spinFlip (-1)) 1) fun X a => by
    rw [hβ]
    simp [Set.piecewise, apply_ite (Subtype.val : Matrix.unitaryGroup (Fin 2) ℂ → _)]
  have hf : (spinFlip (-1) : Matrix (Fin 2) (Fin 2) ℂ) = sx := by simp [spinFlip]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [he]
    simp [h, hf, sx_mul.2.1]
  · rw [he]
    simp [h]

/-- An inner automorphism negates no sequence of unitaries that moves to infinity. -/
theorem conj_ne_neg (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (v : unitary A) {a : ℕ → A}
    (ha : ∀ n, a n ∈ unitary A) (ha' : ∀ n, a n ∈ hι.regionAlgebra {s | idx s = n}) :
    ∃ n, Unitary.conjStarAlgAut ℂ A v (a n) ≠ -a n := by
  by_contra! h
  have := nontrivial hι
  obtain ⟨X, hX⟩ := exists_norm_conj_sub_le hι v (ε := 1 / 2) (by norm_num)
  have h1 := hX (a (X.sup idx + 1)) (hι.regionAlgebra_mono (fun s hs hsX =>
    (Nat.lt_succ_of_le (Finset.le_sup hsX)).ne hs) (ha' _))
  rw [h, CStarRing.norm_of_mem_unitary (ha _), ← neg_add', ← two_smul ℂ, norm_neg, norm_smul,
    CStarRing.norm_of_mem_unitary (ha _)] at h1
  norm_num at h1

end Published.QuantumLattice
