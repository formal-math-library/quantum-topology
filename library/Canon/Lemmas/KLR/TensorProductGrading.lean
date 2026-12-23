import Canon.Lemmas.KLR.TensorProductAlgebra
import Canon.QuantumGroup.CartanDatum
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Webster's tensor product algebras are graded

For a homogeneous matrix `Q` (`KLRAlgebra.IsHomogeneous c Q`) and integers `d i` with
`c i i = 2 * d i`, the submodules `KLR.StendhalAlgebra.grading c d Q lam ν n` make the algebra
`T̃^λ` of Stendhal diagrams a `ℤ`-graded algebra, and the submodules
`KLR.TensorProductAlgebra.grading c d Q lam ν n` do the same for Webster's tensor product
algebra `T^λ` (`KLR.StendhalAlgebra.gradedAlgebra`, `KLR.TensorProductAlgebra.gradedAlgebra`).

The decomposition map is obtained from the universal property, as for the
Khovanov–Lauda–Rouquier algebras: each generator is sent to itself placed in its degree, and
the defining relations are checked to be homogeneous. The check is made once, for any algebra
`B` with a family of submodules closed under products which receives the free algebra on the
generators, the generators going to elements of their degrees and the relations being
respected; it is then used for `T̃^λ` and for `T^λ`, in which the violated idempotents, of
degree `0`, are killed.
-/

universe u v w

open Finset DirectSum

namespace KLR

open KLRAlgebra (Seq lo hi evalTwo divDiff IsHomogeneous)

variable {I : Type u} {k : Type v} [CommRing k]

namespace StendhalAlgebra

section Generic

variable {B : Type w} [Ring B] [Algebra k B] (𝒜 : ℤ → Submodule k B) [SetLike.GradedMonoid 𝒜]

open Classical in
/-- `homPart 𝒜 n x` is `x` placed in degree `n` of the direct sum of the pieces `𝒜 n`, when `x`
lies in `𝒜 n` (and `0` otherwise). -/
noncomputable def homPart (n : ℤ) (x : B) : ⨁ n, 𝒜 n :=
  if h : x ∈ 𝒜 n then DirectSum.of (fun n => 𝒜 n) n ⟨x, h⟩ else 0

variable {𝒜}

/-- An element of `𝒜 n` placed in degree `n` is its image under the inclusion of the summand
of degree `n`. -/
theorem homPart_of_mem {n : ℤ} {x : B} (h : x ∈ 𝒜 n) :
    homPart 𝒜 n x = DirectSum.of (fun n => 𝒜 n) n ⟨x, h⟩ := dif_pos h

/-- Zero placed in any degree is zero. -/
theorem homPart_zero (n : ℤ) : homPart 𝒜 n (0 : B) = 0 := by
  rw [homPart_of_mem (Submodule.zero_mem _)]
  exact (DirectSum.of (fun n => 𝒜 n) n).map_zero

/-- The unit placed in degree `0` is the unit of the direct sum. -/
theorem homPart_one : homPart 𝒜 0 (1 : B) = 1 := by
  rw [homPart_of_mem SetLike.GradedOne.one_mem]
  rfl

/-- Placing in degree `n` is additive on `𝒜 n`. -/
theorem homPart_add {n : ℤ} {x y : B} (hx : x ∈ 𝒜 n) (hy : y ∈ 𝒜 n) :
    homPart 𝒜 n (x + y) = homPart 𝒜 n x + homPart 𝒜 n y := by
  rw [homPart_of_mem hx, homPart_of_mem hy, homPart_of_mem (Submodule.add_mem _ hx hy),
    ← map_add]
  rfl

/-- Placing in degree `n` commutes with the scalars on `𝒜 n`. -/
theorem homPart_smul {n : ℤ} (r : k) {x : B} (hx : x ∈ 𝒜 n) :
    homPart 𝒜 n (r • x) = r • homPart 𝒜 n x := by
  rw [homPart_of_mem hx, homPart_of_mem (Submodule.smul_mem _ r hx), ← DirectSum.of_smul]
  rfl

/-- The product of elements of degrees `m` and `n`, placed in degree `m + n`, is the product
of the two elements placed in their degrees. -/
theorem homPart_mul {m n : ℤ} {x y : B} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 n) :
    homPart 𝒜 (m + n) (x * y) = homPart 𝒜 m x * homPart 𝒜 n y := by
  rw [homPart_of_mem hx, homPart_of_mem hy, homPart_of_mem (SetLike.GradedMul.mul_mem hx hy),
    DirectSum.of_mul_of]
  rfl

/-- The sum of the components of an element of `𝒜 n` placed in degree `n` is the element. -/
theorem coe_homPart {n : ℤ} {x : B} (hx : x ∈ 𝒜 n) :
    DirectSum.coeAlgHom 𝒜 (homPart 𝒜 n x) = x := by
  rw [homPart_of_mem hx]
  simp

variable {l : ℕ} {ν : Multiset I} (c : I → I → ℤ) (d : I → ℤ) (lam : Fin l → I → ℕ) (𝒜)
  (π : FreeAlgebra k (Gen lam ν) →ₐ[k] B)

/-- The image of a generator in the direct sum of the pieces: its image under `π`, placed in
the degree of the generator. -/
noncomputable def genHom (g : Gen lam ν) : ⨁ n, 𝒜 n :=
  homPart 𝒜 (genDegree c d lam g) (π (FreeAlgebra.ι k g))

/-- `IsHom 𝒜 c d lam π n p`: the element `p` of the free algebra is homogeneous of degree `n`,
in the sense that its image under `π` lies in `𝒜 n` and the lift of `genHom` sends `p` to that
image placed in degree `n`. -/
def IsHom (n : ℤ) (p : FreeAlgebra k (Gen lam ν)) : Prop :=
  π p ∈ 𝒜 n ∧ FreeAlgebra.lift k (genHom 𝒜 c d lam π) p = homPart 𝒜 n (π p)

variable {c d lam 𝒜 π}

/-- The unit of the free algebra is homogeneous of degree `0`. -/
theorem isHom_one : IsHom 𝒜 c d lam π 0 1 :=
  ⟨by rw [map_one]; exact SetLike.GradedOne.one_mem, by rw [map_one, map_one, homPart_one]⟩

/-- Zero is homogeneous of every degree. -/
theorem isHom_zero (n : ℤ) : IsHom 𝒜 c d lam π n 0 :=
  ⟨by rw [map_zero]; exact Submodule.zero_mem _, by rw [map_zero, map_zero, homPart_zero]⟩

/-- A product of homogeneous elements is homogeneous of the sum of the degrees. -/
theorem IsHom.mul {m n : ℤ} {p q : FreeAlgebra k (Gen lam ν)} (hp : IsHom 𝒜 c d lam π m p)
    (hq : IsHom 𝒜 c d lam π n q) : IsHom 𝒜 c d lam π (m + n) (p * q) :=
  ⟨by rw [map_mul]; exact SetLike.GradedMul.mul_mem hp.1 hq.1,
    by rw [map_mul, map_mul, hp.2, hq.2, homPart_mul hp.1 hq.1]⟩

/-- A sum of two homogeneous elements of one degree is homogeneous of that degree. -/
theorem IsHom.add {n : ℤ} {p q : FreeAlgebra k (Gen lam ν)} (hp : IsHom 𝒜 c d lam π n p)
    (hq : IsHom 𝒜 c d lam π n q) : IsHom 𝒜 c d lam π n (p + q) :=
  ⟨by rw [map_add]; exact Submodule.add_mem _ hp.1 hq.1,
    by rw [map_add, map_add, hp.2, hq.2, homPart_add hp.1 hq.1]⟩

/-- A scalar multiple of a homogeneous element is homogeneous of the same degree. -/
theorem IsHom.smul {n : ℤ} (r : k) {p : FreeAlgebra k (Gen lam ν)} (hp : IsHom 𝒜 c d lam π n p) :
    IsHom 𝒜 c d lam π n (r • p) :=
  ⟨by rw [map_smul]; exact Submodule.smul_mem _ r hp.1,
    by rw [map_smul, map_smul, hp.2, homPart_smul r hp.1]⟩

/-- An element that is homogeneous of degree `m` is homogeneous of degree `n` when `m = n`. -/
theorem IsHom.congr {m n : ℤ} {p : FreeAlgebra k (Gen lam ν)} (hp : IsHom 𝒜 c d lam π m p)
    (h : m = n) : IsHom 𝒜 c d lam π n p := h ▸ hp

/-- The `j`-th power of a homogeneous element of degree `n` is homogeneous of degree `j * n`. -/
theorem IsHom.pow {n : ℤ} {p : FreeAlgebra k (Gen lam ν)} (hp : IsHom 𝒜 c d lam π n p) (j : ℕ) :
    IsHom 𝒜 c d lam π (j * n) (p ^ j) := by
  induction j with
  | zero => simpa using isHom_one
  | succ j ih =>
    rw [pow_succ]
    exact (ih.mul hp).congr (by push_cast; ring)

/-- A finite sum of homogeneous elements of one degree is homogeneous of that degree. -/
theorem IsHom.sum {ι : Type*} {n : ℤ} (s : Finset ι) {f : ι → FreeAlgebra k (Gen lam ν)}
    (h : ∀ x ∈ s, IsHom 𝒜 c d lam π n (f x)) : IsHom 𝒜 c d lam π n (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHom_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- Two homogeneous elements of the same degree with the same image under `π` have the same
image under the lift of `genHom`. -/
theorem IsHom.lift_eq {m n : ℤ} {p q : FreeAlgebra k (Gen lam ν)} (hp : IsHom 𝒜 c d lam π m p)
    (hq : IsHom 𝒜 c d lam π n q) (hmn : m = n) (h : π p = π q) :
    FreeAlgebra.lift k (genHom 𝒜 c d lam π) p = FreeAlgebra.lift k (genHom 𝒜 c d lam π) q := by
  rw [hp.2, hq.2, hmn, h]


/-! ### The generators and the relations are homogeneous -/

/-- In a step from `s` to `t` across the red strand `m`, the black strand that crosses it is
not the left one of two black strands that are neighbours in `t`. -/
theorem Step.strand_ne_lo {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t)
    {a : Fin (Multiset.card ν - 1)} (ht : t.Adjacent a) : h.strand ≠ lo a := by
  intro h'
  have h1 := congrArg Fin.val h'
  have h2 := ht m
  have h3 := h.kappa_eq
  simp only [StendhalTriple.Step.strand_val, KLRAlgebra.lo_val, KLRAlgebra.hi_val] at h1 h2
  omega

/-- In a step from `s` to `t` across the red strand `m`, the black strand that crosses it is
not the right one of two black strands that are neighbours in `s`. -/
theorem Step.strand_ne_hi {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t)
    {a : Fin (Multiset.card ν - 1)} (hs : s.Adjacent a) : h.strand ≠ hi a := by
  intro h'
  have h1 := congrArg Fin.val h'
  have h2 := hs m
  simp only [StendhalTriple.Step.strand_val, KLRAlgebra.hi_val] at h1 h2
  omega

/-- If two steps across the red strand `m` lead from `s` to `t` and from `t` to `u`, and the
black strand of the first step is the left one of the pair `a`, then the black strand of the
second step is the right one of that pair. -/
theorem Step.strand_eq_hi {s t u : StendhalTriple lam ν} {m : Fin l} (h1 : s.Step m t)
    (h2 : t.Step m u) {a : Fin (Multiset.card ν - 1)} (ha : h1.strand = lo a) :
    h2.strand = hi a := by
  apply Fin.ext
  rw [h1.strand_succ h2, ha]
  rfl

section Relations

variable (hπ : ∀ g, π (FreeAlgebra.ι k g) ∈ 𝒜 (genDegree c d lam g))

include hπ

/-- Each generator is homogeneous of its degree. -/
theorem isHom_ι (g : Gen lam ν) : IsHom 𝒜 c d lam π (genDegree c d lam g) (FreeAlgebra.ι k g) :=
  ⟨hπ g, by rw [FreeAlgebra.lift_ι_apply]; rfl⟩

/-- The idempotent `e(s)` is homogeneous of degree `0`. -/
theorem isHom_idemF (s : StendhalTriple lam ν) : IsHom 𝒜 c d lam π 0 (idemF s) :=
  isHom_ι hπ (Sum3.in₀ s)

/-- A dot on a black strand with label `i` is homogeneous of degree `2 d_i`. -/
theorem isHom_dotF (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    IsHom 𝒜 c d lam π (2 * d (s.seq a)) (dotF a s) :=
  isHom_ι hπ (Sum3.in₁ (a, s))

/-- A crossing of two black strands with labels `i` and `j` is homogeneous of degree
`-(i · j)`. -/
theorem isHom_crossF (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    IsHom 𝒜 c d lam π (-c (s.seq (lo a)) (s.seq (hi a))) (crossF a s h) :=
  isHom_ι hπ (Sum3.in₂ (Sum3.in₀ ⟨(a, s), h⟩))

/-- The generator `upF h` of a step across the red strand `m`, a crossing of that strand with
a black strand with label `i`, is homogeneous of degree `d_i λ_m^i`. -/
theorem isHom_upF {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    IsHom 𝒜 c d lam π (d (s.seq h.strand) * lam m (s.seq h.strand)) (upF h) :=
  isHom_ι hπ (Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), h⟩))

/-- The generator `downF h` of a step across the red strand `m`, the crossing opposite to
`upF h`, is homogeneous of degree `d_i λ_m^i`. -/
theorem isHom_downF {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    IsHom 𝒜 c d lam π (d (s.seq h.strand) * lam m (s.seq h.strand)) (downF h) :=
  isHom_ι hπ (Sum3.in₂ (Sum3.in₂ ⟨(m, s, t), h⟩))

variable {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsHomogeneous c Q)

omit hπ in
include hQ in
/-- For homogeneous `Q` and `i ≠ j`, the polynomial `Q i j` evaluated at homogeneous elements
of degrees `i · i` and `j · j`, on an idempotent of degree `0`, is homogeneous of degree
`-(i · j + j · i)`. -/
theorem isHom_evalTwo {i j : I} (hij : i ≠ j) {e x y : FreeAlgebra k (Gen lam ν)}
    (he : IsHom 𝒜 c d lam π 0 e) (hx : IsHom 𝒜 c d lam π (c i i) x)
    (hy : IsHom 𝒜 c d lam π (c j j) y) :
    IsHom 𝒜 c d lam π (-(c i j + c j i)) (evalTwo (Q i j) e x y) := by
  refine IsHom.sum _ fun m hm => IsHom.smul _ ?_
  exact ((he.mul (hx.pow (m 0))).mul (hy.pow (m 1))).congr (by rw [zero_add]; exact hQ i j hij m hm)

omit hπ in
include hQ in
/-- For homogeneous `Q` and `i ≠ j`, the divided difference of `Q i j` in its first variable,
evaluated at homogeneous elements of degrees `i · i`, `j · j` and `i · i`, is homogeneous of
degree `-(i · j + j · i) - i · i`. -/
theorem isHom_divDiff {i j : I} (hij : i ≠ j) {e x y z : FreeAlgebra k (Gen lam ν)}
    (he : IsHom 𝒜 c d lam π 0 e) (hx : IsHom 𝒜 c d lam π (c i i) x)
    (hy : IsHom 𝒜 c d lam π (c j j) y) (hz : IsHom 𝒜 c d lam π (c i i) z) :
    IsHom 𝒜 c d lam π (-(c i j + c j i) - c i i) (divDiff (Q i j) e x y z) := by
  refine IsHom.sum _ fun m hm => IsHom.smul _ (IsHom.sum _ fun r hr => ?_)
  refine (((he.mul (hx.pow r)).mul (hz.pow (m 0 - 1 - r))).mul (hy.pow (m 1))).congr ?_
  have h := hQ i j hij m hm
  have hr' : r < m 0 := Finset.mem_range.1 hr
  have : ((m 0 - 1 - r : ℕ) : ℤ) = (m 0 : ℤ) - 1 - r := by omega
  rw [this, ← h]
  ring

end Relations


section RelCheck

variable (hπ : ∀ g, π (FreeAlgebra.ι k g) ∈ 𝒜 (genDegree c d lam g))

include hπ in
/-- The lift of `genHom` respects the relations between the idempotents `e(s)` and the other
generators, if `π` does. -/
theorem lift_genHom_idemRel {p q : FreeAlgebra k (Gen lam ν)} (h : IdemRel p q)
    (hmk : π p = π q) :
    FreeAlgebra.lift k (genHom 𝒜 c d lam π) p = FreeAlgebra.lift k (genHom 𝒜 c d lam π) q := by
  rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, -, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, s, rfl, rfl⟩ |
    ⟨a, s, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩
  · exact ((isHom_idemF hπ s).mul (isHom_idemF hπ s)).lift_eq (isHom_idemF hπ s) (by simp) hmk
  · exact ((isHom_idemF hπ s).mul (isHom_idemF hπ t)).lift_eq (isHom_zero _) rfl hmk
  · rw [finsum_eq_sum_of_fintype] at hmk ⊢
    exact (IsHom.sum _ fun s _ => isHom_idemF hπ s).lift_eq isHom_one rfl hmk
  · exact (((isHom_idemF hπ s).mul (isHom_dotF hπ a s)).mul (isHom_idemF hπ s)).lift_eq
      (isHom_dotF hπ a s) (by simp) hmk
  · exact (((isHom_idemF hπ _).mul (isHom_crossF hπ a s h)).mul (isHom_idemF hπ s)).lift_eq
      (isHom_crossF hπ a s h) (by simp) hmk
  · exact (((isHom_idemF hπ t).mul (isHom_upF hπ h)).mul (isHom_idemF hπ s)).lift_eq
      (isHom_upF hπ h) (by simp) hmk
  · exact (((isHom_idemF hπ s).mul (isHom_downF hπ h)).mul (isHom_idemF hπ t)).lift_eq
      (isHom_downF hπ h) (by simp) hmk

include hπ in
/-- The lift of `genHom` respects the relations of isotopy, in which far apart pieces of a
diagram commute, if `π` does. -/
theorem lift_genHom_isotopyRel {p q : FreeAlgebra k (Gen lam ν)} (h : IsotopyRel p q)
    (hmk : π p = π q) :
    FreeAlgebra.lift k (genHom 𝒜 c d lam π) p = FreeAlgebra.lift k (genHom 𝒜 c d lam π) q := by
  rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, b, s, h, hb1, hb2, rfl, rfl⟩ |
    ⟨a, b, s, ha, hb, hab, h1, h2, rfl, rfl⟩ | ⟨b, m, s, t, h, rfl, rfl⟩ |
    ⟨b, m, s, t, h, rfl, rfl⟩ | ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ |
    ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, h1, h2, h1', h2', hmm, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, h1, h2, h1', h2', hmm, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, h1, h2, h1', h2', hmm, rfl, rfl⟩
  · exact ((isHom_dotF hπ a s).mul (isHom_dotF hπ b s)).lift_eq
      ((isHom_dotF hπ b s).mul (isHom_dotF hπ a s)) (add_comm _ _) hmk
  · exact ((isHom_crossF hπ a s h).mul (isHom_dotF hπ b s)).lift_eq
      ((isHom_dotF hπ b _).mul (isHom_crossF hπ a s h))
      (by rw [StendhalTriple.swap_seq, Seq.swap_apply_of_ne s.seq hb1 hb2]; ring) hmk
  · have e1 : lo a ≠ lo b := fun h => hab (Fin.ext (by simpa using congrArg Fin.val h))
    have e4 : hi a ≠ hi b := fun h => hab (Fin.ext (by simpa using congrArg Fin.val h))
    exact ((isHom_crossF hπ a (s.swap b) ha).mul (isHom_crossF hπ b s hb)).lift_eq
      ((isHom_crossF hπ b (s.swap a) hb).mul (isHom_crossF hπ a s ha))
      (by
        rw [StendhalTriple.swap_seq, StendhalTriple.swap_seq,
          Seq.swap_apply_of_ne s.seq e1 h2.symm, Seq.swap_apply_of_ne s.seq h1 e4,
          Seq.swap_apply_of_ne s.seq e1.symm h1.symm, Seq.swap_apply_of_ne s.seq h2 e4.symm]
        ring) hmk
  · exact ((isHom_upF hπ h).mul (isHom_dotF hπ b s)).lift_eq
      ((isHom_dotF hπ b t).mul (isHom_upF hπ h)) (by rw [h.seq_eq]; ring) hmk
  · exact ((isHom_downF hπ h).mul (isHom_dotF hπ b t)).lift_eq
      ((isHom_dotF hπ b s).mul (isHom_downF hπ h)) (by rw [h.seq_eq]; ring) hmk
  · exact ((isHom_crossF hπ a t ht).mul (isHom_upF hπ h)).lift_eq
      ((isHom_upF hπ h').mul (isHom_crossF hπ a s hs))
      (by
        rw [h.strand_swap a h', StendhalTriple.swap_seq,
          Seq.swap_apply_of_ne s.seq (Step.strand_ne_lo h ht) (Step.strand_ne_hi h hs), h.seq_eq]
        ring) hmk
  · exact ((isHom_crossF hπ a s hs).mul (isHom_downF hπ h)).lift_eq
      ((isHom_downF hπ h').mul (isHom_crossF hπ a t ht))
      (by
        rw [h.strand_swap a h', StendhalTriple.swap_seq,
          Seq.swap_apply_of_ne s.seq (Step.strand_ne_lo h ht) (Step.strand_ne_hi h hs), h.seq_eq]
        ring) hmk
  · have e1 : h2.strand = h1'.strand := Fin.ext (by
      simp only [StendhalTriple.Step.strand_val]; rw [h1.kappa_eq_of_ne hmm.symm])
    have e2 : h2'.strand = h1.strand := Fin.ext (by
      simp only [StendhalTriple.Step.strand_val]; rw [h1'.kappa_eq_of_ne hmm])
    exact ((isHom_upF hπ h2).mul (isHom_upF hπ h1)).lift_eq
      ((isHom_upF hπ h2').mul (isHom_upF hπ h1'))
      (by rw [e1, e2, h1.seq_eq, h1'.seq_eq]; ring) hmk
  · have e1 : h2.strand = h1'.strand := Fin.ext (by
      simp only [StendhalTriple.Step.strand_val]; rw [h1.kappa_eq_of_ne hmm.symm])
    have e2 : h2'.strand = h1.strand := Fin.ext (by
      simp only [StendhalTriple.Step.strand_val]; rw [h1'.kappa_eq_of_ne hmm])
    exact ((isHom_downF hπ h1).mul (isHom_downF hπ h2)).lift_eq
      ((isHom_downF hπ h1').mul (isHom_downF hπ h2'))
      (by rw [e1, e2, h1.seq_eq, h1'.seq_eq]; ring) hmk
  · have e1 : h1.strand = h2'.strand := Fin.ext (by
      simp only [StendhalTriple.Step.strand_val]; rw [h1'.kappa_eq_of_ne hmm])
    have e2 : h2.strand = h1'.strand := Fin.ext (by
      simp only [StendhalTriple.Step.strand_val]; rw [h2'.kappa_eq_of_ne hmm.symm])
    exact ((isHom_downF hπ h2).mul (isHom_upF hπ h1)).lift_eq
      ((isHom_upF hπ h2').mul (isHom_downF hπ h1'))
      (by rw [e1, e2, h2'.seq_eq, h1'.seq_eq]; ring) hmk

variable {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsHomogeneous c Q)
  (hd : ∀ i, c i i = 2 * d i)

include hπ hQ hd in
/-- The lift of `genHom` respects the relations of the Khovanov–Lauda–Rouquier algebra between
black strands, if `π` does, for homogeneous `Q` and `c i i = 2 * d i`. -/
theorem lift_genHom_blackRel {p q : FreeAlgebra k (Gen lam ν)} (h : BlackRel Q p q)
    (hmk : π p = π q) :
    FreeAlgebra.lift k (genHom 𝒜 c d lam π) p = FreeAlgebra.lift k (genHom 𝒜 c d lam π) q := by
  rcases h with ⟨a, s, h, hne, rfl, rfl⟩ | ⟨a, s, h, hne, rfl, rfl⟩ | ⟨a, s, h, heq, rfl, rfl⟩ |
    ⟨a, s, h, heq, rfl, rfl⟩ | ⟨a, s, h, heq, rfl, rfl⟩ | ⟨a, s, h, hne, rfl, rfl⟩ |
    ⟨a, b, s, ha, hb, hab, hnot, rfl, rfl⟩ | ⟨a, b, s, ha, hb, hab, h1, h2, rfl, rfl⟩
  · exact ((isHom_crossF hπ a s h).mul (isHom_dotF hπ _ s)).lift_eq
      ((isHom_dotF hπ _ _).mul (isHom_crossF hπ a s h))
      (by rw [StendhalTriple.swap_seq, Seq.swap_apply_hi]; ring) hmk
  · exact ((isHom_crossF hπ a s h).mul (isHom_dotF hπ _ s)).lift_eq
      ((isHom_dotF hπ _ _).mul (isHom_crossF hπ a s h))
      (by rw [StendhalTriple.swap_seq, Seq.swap_apply_lo]; ring) hmk
  · exact ((isHom_crossF hπ a s h).mul (isHom_dotF hπ _ s)).lift_eq
      ((((isHom_dotF hπ _ s).mul (isHom_crossF hπ a s h)).congr (by rw [heq]; ring)).add
        ((isHom_idemF hπ s).congr (by rw [heq, hd]; ring))) rfl hmk
  · exact ((((isHom_crossF hπ a s h).mul (isHom_dotF hπ _ s)).congr (by rw [heq]; ring)).add
      ((isHom_idemF hπ s).congr (by rw [heq, hd]; ring))).lift_eq
        ((isHom_dotF hπ _ s).mul (isHom_crossF hπ a s h)) rfl hmk
  · exact ((isHom_crossF hπ a (s.swap a) h).mul (isHom_crossF hπ a s h)).lift_eq
      (isHom_zero _) rfl hmk
  · exact ((isHom_crossF hπ a (s.swap a) h).mul (isHom_crossF hπ a s h)).lift_eq
      (isHom_evalTwo hQ hne (isHom_idemF hπ s) ((isHom_dotF hπ (lo a) s).congr (hd _).symm)
        ((isHom_dotF hπ (hi a) s).congr (hd _).symm))
      (by simp only [Seq.swap_apply_lo, Seq.swap_apply_hi]; ring) hmk
  · have e0 : lo b = hi a := hab.symm
    have hv : (b : ℕ) = a + 1 := by simpa using (congrArg Fin.val hab).symm
    have e1 : lo a ≠ hi b := fun h => by have := congrArg Fin.val h; simp at this; omega
    have e2 : hi a ≠ hi b := fun h => by have := congrArg Fin.val h; simp at this; omega
    have e3 : lo a ≠ hi a := KLRAlgebra.lo_ne_hi a
    exact (((isHom_crossF hπ a ((s.swap a).swap b) ha).mul
      (isHom_crossF hπ b (s.swap a) hb)).mul (isHom_crossF hπ a s ha)).lift_eq
      (((isHom_crossF hπ b ((s.swap b).swap a) hb).mul (isHom_crossF hπ a (s.swap b) ha)).mul
        (isHom_crossF hπ b s hb))
      (by
        rw [e0]
        simp only [Seq.swap_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right, e0, Equiv.swap_apply_of_ne_of_ne e1.symm e2.symm,
          Equiv.swap_apply_of_ne_of_ne e3 e1]
        ring) hmk
  · have e0 : lo b = hi a := hab.symm
    have hv : (b : ℕ) = a + 1 := by simpa using (congrArg Fin.val hab).symm
    have e1 : lo a ≠ hi b := fun h => by have := congrArg Fin.val h; simp at this; omega
    have e2 : hi a ≠ hi b := fun h => by have := congrArg Fin.val h; simp at this; omega
    have e3 : lo a ≠ hi a := KLRAlgebra.lo_ne_hi a
    exact (((isHom_crossF hπ a ((s.swap a).swap b) ha).mul
      (isHom_crossF hπ b (s.swap a) hb)).mul (isHom_crossF hπ a s ha)).lift_eq
      ((((isHom_crossF hπ b ((s.swap b).swap a) hb).mul (isHom_crossF hπ a (s.swap b) ha)).mul
        (isHom_crossF hπ b s hb)).add
        ((isHom_divDiff hQ h2 (isHom_idemF hπ s) ((isHom_dotF hπ (lo a) s).congr (hd _).symm)
          ((isHom_dotF hπ (hi a) s).congr (hd _).symm)
          ((isHom_dotF hπ (hi b) s).congr (by rw [hd, h1]))).congr (by
            rw [e0]
            simp only [Seq.swap_apply, Equiv.swap_apply_left,
              Equiv.swap_apply_right, e0, Equiv.swap_apply_of_ne_of_ne e1.symm e2.symm,
              Equiv.swap_apply_of_ne_of_ne e3 e1]
            rw [← h1]
            ring)))
      (by
        rw [e0]
        simp only [Seq.swap_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right, e0, Equiv.swap_apply_of_ne_of_ne e1.symm e2.symm,
          Equiv.swap_apply_of_ne_of_ne e3 e1]
        ring) hmk

include hπ hd in
/-- The lift of `genHom` respects the relations that involve a red strand, if `π` does, for
`c i i = 2 * d i`. -/
theorem lift_genHom_redRel {p q : FreeAlgebra k (Gen lam ν)} (h : RedRel lam p q)
    (hmk : π p = π q) :
    FreeAlgebra.lift k (genHom 𝒜 c d lam π) p = FreeAlgebra.lift k (genHom 𝒜 c d lam π) q := by
  rcases h with ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ |
    ⟨a, m, s, t, u, h1, h2, h1', h2', hs, hu, ha, rfl, rfl⟩ |
    ⟨a, m, s, t, u, h1, h2, h1', h2', hs, hu, ha, rfl, rfl⟩ |
    ⟨a, m, r, s, t, h1, h2, h1', h2', hr, ht, ha, hne, rfl, rfl⟩ |
    ⟨a, m, r, s, t, h1, h2, h1', h2', hr, ht, ha, heq, rfl, rfl⟩
  · exact ((isHom_downF hπ h).mul (isHom_upF hπ h)).lift_eq
      (((isHom_dotF hπ h.strand s).pow _).mul (isHom_idemF hπ s)) (by ring) hmk
  · exact ((isHom_upF hπ h).mul (isHom_downF hπ h)).lift_eq
      (((isHom_dotF hπ h.strand t).pow _).mul (isHom_idemF hπ t)) (by rw [h.seq_eq]; ring) hmk
  · have e2 : h2.strand = hi a := Step.strand_eq_hi h1 h2 ha
    exact (((isHom_upF hπ h2').mul (isHom_upF hπ h1')).mul (isHom_crossF hπ a s hs)).lift_eq
      (((isHom_crossF hπ a u hu).mul (isHom_upF hπ h2)).mul (isHom_upF hπ h1))
      (by
        rw [h2.strand_swap a h2', h1.strand_swap a h1', e2, ha, StendhalTriple.swap_seq,
          StendhalTriple.swap_seq, Seq.swap_apply_lo, Seq.swap_apply_hi, h2.seq_eq, h1.seq_eq]
        ring) hmk
  · have e2 : h2.strand = hi a := Step.strand_eq_hi h1 h2 ha
    exact (((isHom_downF hπ h1').mul (isHom_downF hπ h2')).mul (isHom_crossF hπ a u hu)).lift_eq
      (((isHom_crossF hπ a s hs).mul (isHom_downF hπ h1)).mul (isHom_downF hπ h2))
      (by
        rw [h2.strand_swap a h2', h1.strand_swap a h1', e2, ha, StendhalTriple.swap_seq,
          StendhalTriple.swap_seq, Seq.swap_apply_lo, Seq.swap_apply_hi, h2.seq_eq, h1.seq_eq]
        ring) hmk
  · have e2 : h2.strand = hi a := Step.strand_eq_hi h1 h2 ha
    exact (((isHom_upF hπ h1').mul (isHom_crossF hπ a r hr)).mul (isHom_downF hπ h1)).lift_eq
      (((isHom_downF hπ h2').mul (isHom_crossF hπ a t ht)).mul (isHom_upF hπ h2))
      (by
        rw [h2.strand_swap a h2', h1.strand_swap a h1', e2, ha, StendhalTriple.swap_seq,
          StendhalTriple.swap_seq, Seq.swap_apply_lo, Seq.swap_apply_hi, h2.seq_eq, h1.seq_eq]
        ring) hmk
  · have e2 : h2.strand = hi a := Step.strand_eq_hi h1 h2 ha
    have hdeg : d ((s.swap a).seq h2'.strand) * lam m ((s.swap a).seq h2'.strand) +
        -c (t.seq (lo a)) (t.seq (hi a)) + d (s.seq h2.strand) * lam m (s.seq h2.strand) =
        d ((r.swap a).seq h1'.strand) * lam m ((r.swap a).seq h1'.strand) +
        -c (r.seq (lo a)) (r.seq (hi a)) + d (r.seq h1.strand) * lam m (r.seq h1.strand) := by
      rw [h2.strand_swap a h2', h1.strand_swap a h1', e2, ha, StendhalTriple.swap_seq,
        StendhalTriple.swap_seq, Seq.swap_apply_lo, Seq.swap_apply_hi, h2.seq_eq, h1.seq_eq]
      ring
    refine (((isHom_upF hπ h1').mul (isHom_crossF hπ a r hr)).mul (isHom_downF hπ h1)).lift_eq
      (((((isHom_downF hπ h2').mul (isHom_crossF hπ a t ht)).mul (isHom_upF hπ h2)).congr
        hdeg).add (IsHom.sum _ fun j hj => ?_)) rfl hmk
    refine (((isHom_idemF hπ s).mul ((isHom_dotF hπ (lo a) s).pow j)).mul
      ((isHom_dotF hπ (hi a) s).pow (lam m (s.seq (lo a)) - 1 - j))).congr ?_
    have hj' : j < lam m (s.seq (lo a)) := Finset.mem_range.1 hj
    have hcast : ((lam m (s.seq (lo a)) - 1 - j : ℕ) : ℤ) = (lam m (s.seq (lo a)) : ℤ) - 1 - j := by
      omega
    rw [hcast, h1.strand_swap a h1', ha, StendhalTriple.swap_seq, Seq.swap_apply_lo,
      ← h1.seq_eq, ← heq, hd]
    ring

include hπ hQ hd in
/-- The lift of `genHom` respects the defining relations of `T̃^λ`, if `π` does. -/
theorem lift_genHom_rel {p q : FreeAlgebra k (Gen lam ν)} (h : Rel Q lam ν p q)
    (hmk : π p = π q) :
    FreeAlgebra.lift k (genHom 𝒜 c d lam π) p = FreeAlgebra.lift k (genHom 𝒜 c d lam π) q := by
  rcases h with h | h | h | h
  · exact lift_genHom_idemRel hπ h hmk
  · exact lift_genHom_isotopyRel hπ h hmk
  · exact lift_genHom_blackRel hπ hQ hd h hmk
  · exact lift_genHom_redRel hπ hd h hmk

end RelCheck

/-! ### The decomposition along a homomorphism from `T̃^λ` -/

section Decompose

variable {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsHomogeneous c Q)
  (hd : ∀ i, c i i = 2 * d i) (f : StendhalAlgebra Q lam ν →ₐ[k] B)
  (hf : ∀ g, f (mk Q lam (FreeAlgebra.ι k g)) ∈ 𝒜 (genDegree c d lam g))

/-- For a homomorphism `f` from `T̃^λ` to an algebra `B` with a family `𝒜` of submodules closed
under products, which sends each generator into the submodule of its degree: the homomorphism
from `T̃^λ` to the direct sum of the `𝒜 n` that sends a generator `g` to `f g`, placed in the
degree of `g`. -/
noncomputable def decomposeOf : StendhalAlgebra Q lam ν →ₐ[k] ⨁ n, 𝒜 n :=
  lift Q lam (genHom 𝒜 c d lam (f.comp (mk Q lam))) fun _ _ h =>
    lift_genHom_rel hf hQ hd h (congrArg f (RingQuot.mkAlgHom_rel k h))

/-- On the class of a homogeneous element of degree `n` of the free algebra, `decomposeOf … f`
is the image under `f` placed in degree `n`. -/
theorem decomposeOf_mk {n : ℤ} {p : FreeAlgebra k (Gen lam ν)}
    (hp : IsHom 𝒜 c d lam (f.comp (mk Q lam)) n p) :
    decomposeOf hQ hd f hf (mk Q lam p) = homPart 𝒜 n (f (mk Q lam p)) := by
  rw [decomposeOf, lift_mk, hp.2]
  rfl

include hf in
/-- A product of generators is homogeneous of the sum of their degrees. -/
theorem isHom_list (w : List (Gen lam ν)) :
    IsHom 𝒜 c d lam (f.comp (mk Q lam)) (w.map (genDegree c d lam)).sum
      (w.map (FreeAlgebra.ι k)).prod := by
  induction w with
  | nil => simpa using isHom_one
  | cons g w ih => simpa using (isHom_ι hf g).mul ih

/-- On an element of degree `n` of `T̃^λ`, the value of `f` lies in `𝒜 n`, and `decomposeOf … f`
is that value placed in degree `n`. -/
theorem decomposeOf_of_mem {n : ℤ} {y : StendhalAlgebra Q lam ν}
    (hy : y ∈ grading c d Q lam ν n) :
    f y ∈ 𝒜 n ∧ decomposeOf hQ hd f hf y = homPart 𝒜 n (f y) := by
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨w, rfl, rfl⟩ := h
    have h1 : (w.map fun g => mk Q lam (FreeAlgebra.ι k g)).prod =
        mk Q lam (w.map (FreeAlgebra.ι k)).prod := by
      rw [map_list_prod, List.map_map]; rfl
    rw [h1]
    exact ⟨(isHom_list f hf w).1, decomposeOf_mk hQ hd f hf (isHom_list f hf w)⟩
  | zero => exact ⟨by rw [map_zero]; exact Submodule.zero_mem _, by
      rw [map_zero, map_zero, homPart_zero]⟩
  | add x y hx hy ihx ihy =>
    exact ⟨by rw [map_add]; exact Submodule.add_mem _ ihx.1 ihy.1, by
      rw [map_add, map_add, ihx.2, ihy.2, homPart_add ihx.1 ihy.1]⟩
  | smul r x hx ih =>
    exact ⟨by rw [map_smul]; exact Submodule.smul_mem _ r ih.1, by
      rw [map_smul, map_smul, ih.2, homPart_smul r ih.1]⟩

/-- The sum of the components of `decomposeOf … f` on the class of a homogeneous element of the
free algebra is its image under `f`. -/
theorem coeAlgHom_decomposeOf_mk {n : ℤ} {p : FreeAlgebra k (Gen lam ν)}
    (hp : IsHom 𝒜 c d lam (f.comp (mk Q lam)) n p) :
    DirectSum.coeAlgHom 𝒜 (decomposeOf hQ hd f hf (mk Q lam p)) = f (mk Q lam p) := by
  rw [decomposeOf_mk hQ hd f hf hp]
  exact coe_homPart hp.1

/-- The sum of the components of `decomposeOf … f` is `f`. -/
theorem coeAlgHom_comp_decomposeOf :
    (DirectSum.coeAlgHom 𝒜).comp (decomposeOf hQ hd f hf) = f :=
  hom_ext Q lam (fun s => coeAlgHom_decomposeOf_mk hQ hd f hf (isHom_idemF hf s))
    (fun a s => coeAlgHom_decomposeOf_mk hQ hd f hf (isHom_dotF hf a s))
    (fun a s h => coeAlgHom_decomposeOf_mk hQ hd f hf (isHom_crossF hf a s h))
    (fun _ _ _ h => coeAlgHom_decomposeOf_mk hQ hd f hf (isHom_upF hf h))
    (fun _ _ _ h => coeAlgHom_decomposeOf_mk hQ hd f hf (isHom_downF hf h))

end Decompose

end Generic

/-! ### The algebra `T̃^λ` is graded -/

section Graded

variable {l : ℕ} {ν : Multiset I} (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin l → I → ℕ)

/-- The submodules `grading c d Q lam ν n` of `T̃^λ` contain the unit in degree `0` and are
closed under products, the degrees adding up. -/
instance gradedMonoid : SetLike.GradedMonoid (grading c d Q lam ν) where
  one_mem := one_mem_grading Q lam c d
  mul_mem _ _ _ _ hx hy := mul_mem_grading Q lam c d hx hy

/-- The submodules of `T̃^λ` are closed under negation. This instance is found by unification
for most algebras; here the additive group of `T̃^λ` has to be unfolded for that. -/
instance instAddSubgroupClass :
    AddSubgroupClass (Submodule k (StendhalAlgebra Q lam ν)) (StendhalAlgebra Q lam ν) where
  add_mem {S} _ _ ha hb := S.add_mem ha hb
  zero_mem S := S.zero_mem
  neg_mem {S} _ hx := S.neg_mem hx

variable {c d Q lam} (hQ : IsHomogeneous c Q) (hd : ∀ i, c i i = 2 * d i)

/-- The decomposition of `T̃^λ` into its graded pieces, as an algebra homomorphism to their
direct sum, for homogeneous `Q` and `c i i = 2 * d i`. -/
noncomputable def decomposeHom : StendhalAlgebra Q lam ν →ₐ[k] ⨁ n, grading c d Q lam ν n :=
  decomposeOf hQ hd (AlgHom.id k _) (gen_mem_grading Q lam c d)

/-- For homogeneous `Q` (every monomial `u^r v^s` of `Q i j`, `i ≠ j`, satisfies
`r (i · i) + s (j · j) = -(i · j + j · i)`) and integers `d i` with `i · i = 2 * d i`, the
submodules `grading c d Q lam ν n` make the algebra `T̃^λ` of Stendhal diagrams a `ℤ`-graded
algebra. -/
@[reducible]
noncomputable def gradedAlgebra : GradedAlgebra (grading c d Q lam ν) :=
  GradedAlgebra.ofAlgHom (grading c d Q lam ν) (decomposeHom hQ hd)
    (coeAlgHom_comp_decomposeOf hQ hd (AlgHom.id k _) (gen_mem_grading Q lam c d))
    (fun n x => by
      rw [decomposeHom, (decomposeOf_of_mem hQ hd (AlgHom.id k _) (gen_mem_grading Q lam c d)
        x.2).2]
      exact homPart_of_mem x.2)

include hQ hd in
/-- For homogeneous `Q` and integers `d i` with `i · i = 2 * d i`, the algebra `T̃^λ` is the
internal direct sum of the submodules `grading c d Q lam ν n`. -/
theorem isInternal_grading : DirectSum.IsInternal (grading c d Q lam ν) :=
  letI := gradedAlgebra (ν := ν) (lam := lam) hQ hd
  DirectSum.Decomposition.isInternal (grading c d Q lam ν)

end Graded

end StendhalAlgebra

/-! ### Webster's algebra `T^λ` is graded -/

namespace TensorProductAlgebra

variable {l : ℕ} {ν : Multiset I} (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin l → I → ℕ)

/-- The submodules `grading c d Q lam ν n` of `T^λ` contain the unit in degree `0` and are
closed under products, the degrees adding up. -/
instance gradedMonoid : SetLike.GradedMonoid (grading c d Q lam ν) where
  one_mem := one_mem_grading Q lam c d
  mul_mem _ _ _ _ hx hy := mul_mem_grading Q lam c d hx hy

/-- The submodules of `T^λ` are closed under negation. This instance is found by unification
for most algebras; here the additive group of `T^λ` has to be unfolded for that. -/
instance instAddSubgroupClass :
    AddSubgroupClass (Submodule k (TensorProductAlgebra Q lam ν))
      (TensorProductAlgebra Q lam ν) where
  add_mem {S} _ _ ha hb := S.add_mem ha hb
  zero_mem S := S.zero_mem
  neg_mem {S} _ hx := S.neg_mem hx

variable {c d Q lam} (hQ : IsHomogeneous c Q) (hd : ∀ i, c i i = 2 * d i)

/-- The image in `T^λ` of a generator of `T̃^λ` lies in the piece of the degree of the
generator. -/
theorem mk_gen_mem_grading (g : StendhalAlgebra.Gen lam ν) :
    mk Q lam (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)) ∈
      grading c d Q lam ν (StendhalAlgebra.genDegree c d lam g) :=
  mk_mem_grading Q lam c d (StendhalAlgebra.gen_mem_grading Q lam c d g)

/-- The decomposition of `T^λ` into its graded pieces, as an algebra homomorphism to their
direct sum, for homogeneous `Q` and `c i i = 2 * d i`: the decomposition of `T̃^λ` along the
quotient map kills the idempotents of the violated triples. -/
noncomputable def decomposeHom :
    TensorProductAlgebra Q lam ν →ₐ[k] ⨁ n, grading c d Q lam ν n :=
  lift Q lam (StendhalAlgebra.decomposeOf hQ hd (mk Q lam) mk_gen_mem_grading) fun s hs => by
    rw [(StendhalAlgebra.decomposeOf_of_mem hQ hd (mk Q lam) mk_gen_mem_grading
      (StendhalAlgebra.idem_mem_grading Q lam c d s)).2, mk_idem,
      idem_eq_zero_of_isViolated Q lam hs, StendhalAlgebra.homPart_zero]

/-- For homogeneous `Q` (every monomial `u^r v^s` of `Q i j`, `i ≠ j`, satisfies
`r (i · i) + s (j · j) = -(i · j + j · i)`) and integers `d i` with `i · i = 2 * d i`, the
submodules `grading c d Q lam ν n` make Webster's tensor product algebra `T^λ` a `ℤ`-graded
algebra. -/
@[reducible]
noncomputable def gradedAlgebra : GradedAlgebra (grading c d Q lam ν) :=
  GradedAlgebra.ofAlgHom (grading c d Q lam ν) (decomposeHom hQ hd)
    (by
      refine hom_ext Q lam ?_
      rw [AlgHom.comp_assoc, AlgHom.id_comp]
      have h : (decomposeHom (ν := ν) hQ hd).comp (mk Q lam) =
          StendhalAlgebra.decomposeOf hQ hd (mk Q lam) (mk_gen_mem_grading (c := c) (d := d)) :=
        AlgHom.ext fun x => lift_mk Q lam _ _ x
      rw [h, StendhalAlgebra.coeAlgHom_comp_decomposeOf])
    (fun n x => by
      obtain ⟨y, hy, hxy⟩ := x.2
      have h := (StendhalAlgebra.decomposeOf_of_mem hQ hd (mk Q lam) mk_gen_mem_grading hy).2
      have h' : decomposeHom hQ hd (x : TensorProductAlgebra Q lam ν) =
          StendhalAlgebra.homPart (grading c d Q lam ν) n (x : TensorProductAlgebra Q lam ν) := by
        rw [← hxy]
        exact (lift_mk Q lam _ _ y).trans h
      rw [h']
      exact StendhalAlgebra.homPart_of_mem x.2)

include hQ hd in
/-- For homogeneous `Q` and integers `d i` with `i · i = 2 * d i`, Webster's tensor product
algebra `T^λ` is the internal direct sum of the submodules `grading c d Q lam ν n`. -/
theorem isInternal_grading : DirectSum.IsInternal (grading c d Q lam ν) :=
  letI := gradedAlgebra (ν := ν) (lam := lam) hQ hd
  DirectSum.Decomposition.isInternal (grading c d Q lam ν)

end TensorProductAlgebra

namespace CartanPairing

variable (C : QuantumGroup.CartanDatum I)

/-- The pairing of a Cartan datum has `i · i = 2 d_i`. -/
theorem pairing_self (i : I) : C.pairing i i = 2 * (C.d i : ℤ) := by
  rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]

/-- A matrix `Q` whose entries `Q i j`, `i ≠ j`, are homogeneous of degree `-2 (i · j)` for the
weights `i · i` of the first variable and `j · j` of the second is homogeneous for the pairing
of the Cartan datum, in the sense asked for by the gradings of the Khovanov–Lauda–Rouquier
algebras and of Webster's tensor product algebras. -/
theorem isHomogeneous_pairing {Q : I → I → MvPolynomial (Fin 2) k}
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) :
    IsHomogeneous C.pairing Q := by
  intro i j hij m hm
  have h1 := hQ i j hij (MvPolynomial.mem_support_iff.1 hm)
  have h2 : Finsupp.weight ![C.pairing i i, C.pairing j j] m =
      (m 0 : ℤ) * C.pairing i i + (m 1 : ℤ) * C.pairing j j := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp [Fin.sum_univ_two]
    · intro l
      exact zero_smul _ _
  rw [← h2, h1]
  have h3 := C.symm i j
  simp only [QuantumGroup.CartanDatum.pairing]
  linarith

end CartanPairing

end KLR
