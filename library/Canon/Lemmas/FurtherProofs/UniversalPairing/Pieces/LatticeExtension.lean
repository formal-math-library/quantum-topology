/-
Fibre classes of groups over a plane lattice.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.CyclicExtension
import Mathlib.GroupTheory.Schreier
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Power classes over a plane lattice

An automorphism of finite order of a lattice of rank two that keeps a line is an involution.  Let
every element of a torsion free group conjugate `t` to `t` or to its inverse, and let the quotient
by `t` have a lattice of rank two as a normal subgroup of finite index.  Then the squares in the
stabiliser of a power class, not that of `t` nor of the identity, act trivially on the lattice, and
their commutators commute.  So the class of `t` is the only possible fibre class.  This is the
fundamental group of a closed Seifert fibred manifold over a base without curvature.

## Main results

* `UniversalPairing.apply_apply_eq_of_iterate_eq`: automorphisms that keep a line.
* `UniversalPairing.commute_commutator_of_ker_le_center`: commutators in a central extension.
* `UniversalPairing.IsFibreClass.eq_mk_of_lattice`: fibre classes over a plane lattice.
-/

open Function Subgroup MulAction
open scoped commutatorElement IsMulCommutative

namespace UniversalPairing

variable {G H : Type*} [Group G] [Group H]

/-- A group whose centre has finite index has finitely many commutators. -/
theorem finite_commutatorSet [(center G).FiniteIndex] : Finite (commutatorSet G) := by
  refine ((Set.finite_range fun p : (G ⧸ center G) × (G ⧸ center G) => ⁅p.1.out, p.2.out⁆).subset
    ?_).to_subtype
  rintro _ ⟨a, b, rfl⟩
  obtain ⟨h, ha⟩ := QuotientGroup.mk_out_eq_mul (center G) a
  obtain ⟨k, hb⟩ := QuotientGroup.mk_out_eq_mul (center G) b
  have hh : ∀ (x : center G) (g : G), (x : G) * g * (x : G)⁻¹ = g := fun x g => by
    rw [← mem_center_iff.1 x.2 g, mul_inv_cancel_right]
  exact ⟨(a, b), calc
    ⁅(a : G ⧸ center G).out, (b : G ⧸ center G).out⁆
      = a * (h * (b * k) * (h : G)⁻¹) * a⁻¹ * (b * k : G)⁻¹ := by
        rw [ha, hb]
        group
    _ = a * b * (k * a⁻¹ * (k : G)⁻¹) * b⁻¹ := by
        rw [hh]
        group
    _ = ⁅a, b⁆ := by rw [hh]; rfl⟩

/-- **Commutators commute** in a torsion free group which maps with central kernel to a group whose
centre has finite index. -/
theorem commute_commutator_of_ker_le_center [(center H).FiniteIndex]
    (htf : ∀ g : G, IsOfFinOrder g → g = 1) (f : G →* H) (hf : f.ker ≤ center G) (a b c d : G) :
    Commute ⁅a, b⁆ ⁅c, d⁆ := by
  have := finite_commutatorSet (G := H)
  let D := commutator G
  let g : D →* commutator H := (f.comp D.subtype).codRestrict _ fun x =>
    commutator_mono le_top le_top (map_commutator_eq G f ▸ mem_map_of_mem f x.2)
  have : g.ker.FiniteIndex := inferInstance
  have : (center D).FiniteIndex := finiteIndex_of_le (H := g.ker) fun x hx =>
    mem_center_iff.2 fun y => Subtype.ext (mem_center_iff.1 (hf (congrArg Subtype.val hx)) y)
  exact congrArg Subtype.val (commute_of_finiteIndex_center (G := D)
    (fun x hx => Subtype.ext (htf x (Submonoid.isOfFinOrder_coe.2 hx)))
    ⟨_, commutator_mem_commutator (mem_top a) (mem_top b)⟩
    ⟨_, commutator_mem_commutator (mem_top c) (mem_top d)⟩).eq

/-- **An automorphism of finite order of a lattice of rank two that keeps a line** is an
involution. -/
theorem apply_apply_eq_of_iterate_eq {M : Type*} [AddCommGroup M] [Module.IsTorsionFree ℤ M]
    (φ : M →+ M) {r : ℕ} (hr : r ≠ 0) (hφ : ∀ x, φ^[r] x = x) {u : M} (hu : u ≠ 0) {m n : ℤ}
    (hm : m ≠ 0) (hmn : m • φ u = n • u)
    (hrank : ∀ x y : M, ∃ i j k : ℤ, (i ≠ 0 ∨ j ≠ 0) ∧ i • x = j • y + k • u) (x : M) :
    φ (φ x) = x := by
  have hpow : ∀ {a b : ℤ}, (a * m) ^ r = (b * m) ^ r → a * a = b * b := fun {a b} h =>
    mul_self_eq_mul_self_iff.2 (Int.natAbs_eq_natAbs_iff.1 <| Nat.eq_of_mul_eq_mul_right
      (Int.natAbs_pos.2 hm) (Nat.pow_left_injective hr (by
        simpa only [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs h)))
  -- modulo `w` the map is a multiplication
  have key : ∀ {w x : M} {a b c : ℤ}, m • φ w = n • w → a • φ x = b • x + c • w →
      ∃ c : ℤ, (a * m) ^ r • x = (b * m) ^ r • x + c • w := by
    intro w x a b c hw hc
    have h : ∀ k : ℕ, ∃ c : ℤ, (a * m) ^ k • φ^[k] x = (b * m) ^ k • x + c • w := fun k => by
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨d, hd⟩ := ih
        refine ⟨(b * m) ^ k * m * c + d * n * a, ?_⟩
        have h1 := congrArg φ hd
        rw [map_add, map_zsmul, map_zsmul, map_zsmul, ← iterate_succ_apply' (f := φ)] at h1
        linear_combination (norm := module) (a * m) • h1 + ((b * m) ^ k * m) • hc + (d * a) • hw
    obtain ⟨c, hc⟩ := h r
    exact ⟨c, by rwa [hφ] at hc⟩
  have hmn' : m * m = n * n := by
    obtain ⟨c, hc⟩ := key (w := 0) (x := u) (a := m) (b := n) (c := 0) (by simp)
      (by simpa using hmn)
    rw [smul_zero, add_zero] at hc
    exact hpow (smul_left_injective ℤ hu hc)
  have hfix : ∀ {d : ℤ} {y : M}, d ≠ 0 → φ (φ (d • y)) = d • y → φ (φ y) = y := fun {d y} hd h =>
    smul_right_injective M hd (by simpa using h)
  have hu2 : φ (φ u) = u := hfix (mul_ne_zero hm hm) (by
    have h1 := congrArg φ hmn
    simp only [map_zsmul] at h1 ⊢
    linear_combination (norm := module) m • h1 + n • hmn - hmn' • u)
  obtain ⟨i, j, k, hij, e⟩ := hrank x (φ x)
  have e1 : j • φ x = i • x + (-k) • u := by
    rw [e]
    module
  obtain ⟨c, hc⟩ := key hmn e1
  by_cases hd : (j * m) ^ r = (i * m) ^ r
  · have h2 := hpow hd
    have hj : j ≠ 0 := fun hj => hij.elim (fun hi => hi (by simpa [hj] using h2.symm)) fun h => h hj
    have h3 : (j * j) • (φ (φ x) - x) = (- i * k) • u - (j * k) • φ u := by
      have h1 := congrArg φ e1
      simp only [map_zsmul, map_add] at h1
      linear_combination (norm := module) j • h1 + i • e1 - h2 • x
    have h4 : φ (φ (φ (φ x) - x)) = φ (φ x) - x := hfix (mul_ne_zero hj hj) (by
      rw [h3]
      simp [hu2])
    have h5 : ∀ k : ℕ, (φ ∘ φ)^[k] x = x + k • (φ (φ x) - x) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [iterate_succ_apply', ih, comp_apply, map_add, map_add, map_nsmul, map_nsmul, h4]
        module
    have h6 := h5 r
    rw [(Function.Commute.refl φ).comp_iterate, comp_apply, hφ, hφ, left_eq_add,
      ← natCast_zsmul] at h6
    exact sub_eq_zero.1 ((smul_eq_zero.1 h6).resolve_left (Int.natCast_ne_zero.2 hr))
  · refine hfix (sub_ne_zero.2 hd) ?_
    rw [show ((j * m) ^ r - (i * m) ^ r) • x = c • u by rw [sub_smul, hc]; module]
    simp [hu2]

/-- **Fibre classes over a plane lattice**: the class of the fibre `t` is the only one. -/
theorem IsFibreClass.eq_mk_of_lattice (htf : ∀ g : G, IsOfFinOrder g → g = 1) (τ : G →* H) {t : G}
    (hker : ∀ g, τ g = 1 → g ∈ zpowers t) (hnorm : ∀ g, g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t⁻¹)
    {N : Subgroup H} [N.Normal] [N.FiniteIndex] [IsMulCommutative N] [IsMulTorsionFree N]
    (hrank : ∀ x y u : N, u ≠ 1 → ∃ i j k : ℤ, (i ≠ 0 ∨ j ≠ 0) ∧ x ^ i = y ^ j * u ^ k)
    {c : PowerClass G} (hc : IsFibreClass c) : c = .mk t := by
  by_contra hct
  obtain ⟨u, hu, rfl⟩ : ∃ u, τ u ∈ N ∧ .mk u = c := by
    obtain ⟨h, rfl⟩ := PowerClass.mk_surjective c
    exact ⟨h ^ N.index, by rw [map_pow]; exact N.pow_index_mem _, by
      simpa using PowerClass.mk_zpow h (Int.natCast_ne_zero.2 (FiniteIndex.index_ne_zero (H := N)))⟩
  have hu1 : (⟨τ u, hu⟩ : N) ≠ 1 := fun e => by
    obtain ⟨l, rfl⟩ := hker u (congrArg Subtype.val e)
    rcases eq_or_ne l 0 with rfl | hl0
    · exact hc.ne_one (congrArg PowerClass.mk (zpow_zero t))
    · exact hct (PowerClass.mk_zpow t hl0)
  have hcomm : ∀ x y : N, (x : H) * y = y * x := fun x y => congrArg Subtype.val (mul_comm x y)
  -- the squares act trivially on the lattice
  have key : ∀ a ∈ stabilizer G (PowerClass.mk u), τ (a * a) ∈ centralizer (N : Set H) := by
    intro a ha
    obtain ⟨m, n, hm, -, e⟩ := PowerClass.mem_stabilizer_mk.1 ha
    let φ : Additive N →+ Additive N := (MulAut.conjNormal (τ a)).toMonoidHom.toAdditive
    have hφ : ∀ (k : ℕ) (x : N), ((φ^[k] (Additive.ofMul x)).toMul : H) =
        τ a ^ k * x * (τ a ^ k)⁻¹ := fun k x => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [iterate_succ_apply']
        exact (congrArg (fun y => τ a * y * (τ a)⁻¹) ih).trans (by simp [pow_succ', mul_assoc])
    have hr : ∀ x, φ^[N.index] x = x := fun x => Subtype.ext ((hφ _ x.toMul).trans (by
      rw [hcomm ⟨τ a ^ N.index, N.pow_index_mem _⟩ x.toMul, mul_inv_cancel_right]
      rfl))
    have hmn : m • φ (Additive.ofMul ⟨τ u, hu⟩) = n • Additive.ofMul ⟨τ u, hu⟩ := Subtype.ext (by
      change (τ a * τ u * (τ a)⁻¹) ^ m = τ u ^ n
      rw [conj_zpow, ← map_zpow, ← map_zpow, ← e, map_mul, map_mul, map_inv])
    refine mem_centralizer_iff.2 fun x hx => ?_
    have h := apply_apply_eq_of_iterate_eq φ FiniteIndex.index_ne_zero hr hu1 hm hmn
      (fun x y => hrank x.toMul y.toMul _ hu1) (Additive.ofMul ⟨x, hx⟩)
    have h1 := (hφ 2 ⟨x, hx⟩).symm.trans (congrArg (fun y => (y.toMul : H)) h)
    rw [map_mul, ← pow_two]
    exact (mul_inv_eq_iff_eq_mul.1 h1).symm
  let P : Subgroup G := centralizer {t} ⊓ (centralizer (N : Set H)).comap τ
  have hP : ∀ {a : G}, a ∈ stabilizer G (PowerClass.mk u) → a ^ 2 ∈ P := fun {a} ha => by
    rw [pow_two]
    exact ⟨mem_centralizer_singleton_iff.2 (commute_sq_of_conj (hnorm a)).eq, key a ha⟩
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hnot⟩ := hc.isLarge
  let f : P →* centralizer (N : Set H) := (τ.comp P.subtype).codRestrict _ fun x => x.2.2
  have : (center (centralizer (N : Set H))).FiniteIndex :=
    finiteIndex_of_le (H := N.subgroupOf _) fun x hx => mem_center_iff.2 fun y =>
      Subtype.ext (mem_centralizer_iff.1 y.2 x hx).symm
  refine hnot (congrArg Subtype.val (commute_commutator_of_ker_le_center (G := P)
    (fun x hx => Subtype.ext (htf x (Submonoid.isOfFinOrder_coe.2 hx))) f (fun x hx =>
      mem_center_iff.2 fun y => Subtype.ext ?_) ⟨_, hP ha⟩ ⟨_, hP hb⟩ ⟨_, hP hc⟩ ⟨_, hP hd⟩).eq)
  obtain ⟨l, hl⟩ := hker x (congrArg Subtype.val hx)
  have h : Commute (y : G) t := mem_centralizer_singleton_iff.1 y.2.1
  rw [coe_mul, coe_mul, ← hl]
  exact (h.zpow_right l).eq

end UniversalPairing
