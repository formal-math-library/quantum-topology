import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.MonomialAutomorphism
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Automorphisms of the hyperfinite factor with any outer period and obstruction

A finite group `D` acts on `ℕ` so that no element but the identity has a fixed point. For a normal
subgroup `K` the permutations that agree with one of `K` off a finite set form a group, a union of
finite groups, with infinite conjugacy classes. Its von Neumann algebra is a hyperfinite factor of
type II₁. It has an automorphism for each element of `D` and each character of `K`; the elements
outside `K` give free ones. For a dihedral group `D` these realise every obstruction.

## Main results

* `FurtherTheorems.IndexFour.exists_isDihedralTwist`
* `FurtherTheorems.IndexFour.exists_isTwist`
-/

open GroupVonNeumann

namespace FurtherTheorems.IndexFour

section Extension

variable {D : Type} [Group D] (π : D →* Equiv.Perm ℕ) (K : Subgroup D)

/-- The pairs of an element `k` of `K` and a permutation that agrees with `π k` at every point
whose orbit lies above `n`. -/
def agreeAbove (n : ℕ) : Subgroup (Equiv.Perm ℕ × D) where
  carrier := {p | p.2 ∈ K ∧ ∀ x, (∀ d, n ≤ π d x) → p.1 x = π p.2 x}
  mul_mem' {p q} hp hq := ⟨K.mul_mem hp.1 hq.1, fun x hx => by
    rw [Prod.fst_mul, Equiv.Perm.mul_apply, hq.2 x hx, hp.2, Prod.snd_mul, map_mul,
      Equiv.Perm.mul_apply]
    intro d
    rw [← Equiv.Perm.mul_apply, ← map_mul]
    exact hx _⟩
  one_mem' := ⟨K.one_mem, fun x _ => by rw [Prod.snd_one, map_one]; rfl⟩
  inv_mem' {p} hp := ⟨K.inv_mem hp.1, fun x hx => by
    rw [Prod.fst_inv, Equiv.Perm.inv_eq_iff_eq, hp.2, ← Equiv.Perm.mul_apply, ← map_mul,
      Prod.snd_inv, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    intro d
    rw [← Equiv.Perm.mul_apply, ← map_mul]
    exact hx _⟩

/-- The groups `agreeAbove π K n` increase with `n`. -/
theorem agreeAbove_mono : Monotone (agreeAbove π K) :=
  fun _ _ h _ hp => ⟨hp.1, fun x hx => hp.2 x fun d => h.trans (hx d)⟩

/-- The pairs of an element `k` of `K` and a permutation that agrees with `π k` off a finite
set. -/
def almostEqual : Subgroup (Equiv.Perm ℕ × D) where
  carrier := {p | ∃ n, p ∈ agreeAbove π K n}
  mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨max m n, mul_mem
    (agreeAbove_mono π K (le_max_left m n) hm) (agreeAbove_mono π K (le_max_right m n) hn)⟩
  one_mem' := ⟨0, one_mem _⟩
  inv_mem' := fun ⟨n, hn⟩ => ⟨n, inv_mem hn⟩

variable {π K}

/-- Every point but finitely many has its orbit above `n`. -/
theorem finite_not_forall_le [Finite D] (n : ℕ) : {x | ¬ ∀ d, n ≤ π d x}.Finite := by
  have h : {x | ¬ ∀ d, n ≤ π d x} = ⋃ d, π d ⁻¹' Set.Iio n := by
    ext x
    simp
  rw [h]
  exact Set.finite_iUnion fun d => (Set.finite_Iio n).preimage (π d).injective.injOn

/-- The groups `agreeAbove π K n` are finite. -/
theorem finite_agreeAbove [Finite D] (n : ℕ) : Finite (agreeAbove π K n) := by
  obtain ⟨N, hN⟩ := (finite_not_forall_le (π := π) n).bddAbove
  have := finite_permBelow (N + 1)
  refine Finite.of_injective (β := D × permBelow (N + 1))
    (fun p => (p.1.2, ⟨(π p.1.2)⁻¹ * p.1.1, fun x hx => ?_⟩)) fun p q h => ?_
  · have hx' : ∀ d, n ≤ π d x := by
      by_contra h
      have := hN h
      omega
    rw [Equiv.Perm.mul_apply, p.2.2 x hx', ← Equiv.Perm.mul_apply, inv_mul_cancel,
      Equiv.Perm.one_apply]
  · have h₁ : p.1.2 = q.1.2 := congrArg Prod.fst h
    have h₂ : (π p.1.2)⁻¹ * p.1.1 = (π q.1.2)⁻¹ * q.1.1 := congrArg (fun t => t.2.1) h
    rw [h₁] at h₂
    exact Subtype.ext (Prod.ext (mul_left_cancel h₂) h₁)

/-- Finitary permutations belong to the identity. -/
theorem mk_one_mem_almostEqual {ρ : Equiv.Perm ℕ} (hρ : ρ ∈ finitaryPerm) :
    (ρ, 1) ∈ almostEqual π K := by
  obtain ⟨n, hn⟩ := hρ
  refine ⟨n, K.one_mem, fun x hx => ?_⟩
  have h := hx 1
  rw [map_one] at h ⊢
  exact hn x h

/-- If no element of `D` but the identity has a fixed point, every element but the identity has
infinitely many conjugates under the group of `K`. -/
theorem infinite_conj_almostEqual [Finite D] (hπ : ∀ d, d ≠ 1 → ∀ x, π d x ≠ x)
    {p : Equiv.Perm ℕ × D} (hp : p ∈ almostEqual π ⊤) (hp' : p ≠ 1) :
    {q | ∃ h ∈ almostEqual π K, q = h * p * h⁻¹}.Infinite := by
  have h₁ : p.1 ≠ 1 := fun h => hp' (Prod.ext h (by
    by_contra hne
    obtain ⟨n, -, hn⟩ := hp
    obtain ⟨x, hx⟩ := (finite_not_forall_le (π := π) n).infinite_compl.nonempty
    refine hπ _ hne x ?_
    rw [← hn x (not_not.1 hx), h]
    rfl))
  refine Set.Infinite.of_image Prod.fst ((finitaryPerm_conjClass_infinite p.1 h₁).mono ?_)
  rintro _ ⟨ρ, hρ, rfl⟩
  exact ⟨(ρ, 1) * p * (ρ, 1)⁻¹, ⟨_, mk_one_mem_almostEqual hρ, rfl⟩, rfl⟩

/-- The von Neumann algebra of the group is a factor of type II₁. -/
theorem isIIOneFactor_almostEqual [Finite D] (hπ : ∀ d, d ≠ 1 → ∀ x, π d x ≠ x) :
    (groupVN (⊤ : Subgroup (almostEqual π K))).IsIIOneFactor := by
  refine isIIOneFactor_groupVN ⊤ ⟨⟨_, mk_one_mem_almostEqual (swap_mem_finitaryPerm 0 1)⟩,
    Subgroup.mem_top _, fun h => ?_⟩ fun g _ hg => Set.Infinite.of_image Subtype.val
      ((infinite_conj_almostEqual (K := K) hπ (p := g.1) ?_ fun h => hg (Subtype.ext h)).mono ?_)
  · have := congrArg (fun t => t.1.1 0) h
    simp at this
  · obtain ⟨n, -, hn⟩ := g.2
    exact ⟨n, Subgroup.mem_top _, hn⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact ⟨⟨h, hh⟩ * g * ⟨h, hh⟩⁻¹, ⟨_, Subgroup.mem_top _, rfl⟩, rfl⟩

/-- The von Neumann algebra of the group is hyperfinite. -/
theorem isHyperfiniteB_almostEqual [Finite D] :
    (groupVN (⊤ : Subgroup (almostEqual π K))).IsHyperfiniteB := by
  let Λ (n : ℕ) := (agreeAbove π K n).subgroupOf (almostEqual π K)
  have hΛ : Monotone Λ := fun m n h _ hp => agreeAbove_mono π K h hp
  have hfin : ∀ n, Finite (Λ n) := fun n => by
    have := finite_agreeAbove (π := π) (K := K) n
    exact Finite.of_injective (fun p : Λ n => (⟨p.1.1, p.2⟩ : agreeAbove π K n))
      fun p q h => Subtype.ext (Subtype.ext (congrArg (fun t => t.1) h))
  refine ⟨fun n => groupSpan (Λ n), fun m n h => groupSpan_mono (hΛ h), fun n => ?_, ?_⟩
  · have := hfin n
    exact finiteDimensional_groupSpan _
  · rw [image_ofCLM_groupVN, coe_groupSpan_eq_iUnion ⊤ Λ hΛ]
    refine (Set.eq_univ_of_forall fun p => ?_).symm
    obtain ⟨n, hn⟩ := p.2
    exact Set.mem_iUnion.2 ⟨n, hn⟩

/-- An element of `D` acts on the group of a normal subgroup by conjugation. -/
def conjAlmostEqual [K.Normal] : D →* MulAut (almostEqual π K) :=
  (almostEqual π K).normalizerMonoidHom.comp <| (π.prod (MonoidHom.id D)).codRestrict _ fun d => by
    have h : ∀ (d : D) (p), p ∈ almostEqual π K → (π d, d) * p * (π d, d)⁻¹ ∈ almostEqual π K := by
      rintro d p ⟨n, hp, hn⟩
      refine ⟨n, ‹K.Normal›.conj_mem _ hp d, fun x hx => ?_⟩
      have h₁ : p.1 (π d⁻¹ x) = π p.2 (π d⁻¹ x) := hn _ fun e => by
        rw [← Equiv.Perm.mul_apply, ← map_mul]
        exact hx _
      change π d (p.1 ((π d)⁻¹ x)) = π (d * p.2 * d⁻¹) x
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← h₁, map_inv]
    refine fun p => ⟨h d p, fun hp => ?_⟩
    have h₂ : (π d⁻¹, d⁻¹) * ((π d, d) * p * (π d, d)⁻¹) * (π d⁻¹, d⁻¹)⁻¹ ∈ almostEqual π K :=
      h d⁻¹ _ hp
    have h₃ : (π d⁻¹, d⁻¹) = (π d, d)⁻¹ := Prod.ext (map_inv π d) rfl
    rwa [h₃, inv_inv, mul_assoc, inv_mul_cancel_right, inv_mul_cancel_left] at h₂

/-- The elements of `D` outside `K` give free automorphisms. -/
theorem isFree_conjAlmostEqual [Finite D] [K.Normal] (hπ : ∀ d, d ≠ 1 → ∀ x, π d x ≠ x) {d : D}
    (hd : d ∉ K) (χ : almostEqual π K →* Circle) :
    IsFree (monomialAut (conjAlmostEqual d) χ) := by
  have hdK : (π d, d) ∈ almostEqual π ⊤ := ⟨0, Subgroup.mem_top _, fun _ _ => rfl⟩
  refine isFree_monomialAut _ χ fun k => Set.Infinite.of_image (fun j => j.1 * (π d, d))
    ((infinite_conj_almostEqual (K := K) hπ (p := k.1 * (π d, d)) (mul_mem ?_ hdK) ?_).mono ?_)
  · obtain ⟨n, -, hn⟩ := k.2
    exact ⟨n, Subgroup.mem_top _, hn⟩
  · refine fun h => hd ?_
    obtain ⟨n, hk, -⟩ := k.2
    have h' : k.1.2 * d = 1 := congrArg Prod.snd h
    rw [eq_inv_of_mul_eq_one_right h']
    exact K.inv_mem hk
  · rintro _ ⟨h, hh, rfl⟩
    let g : almostEqual π K := ⟨h, hh⟩
    refine ⟨g * k * (conjAlmostEqual d g)⁻¹, ⟨g, rfl⟩, ?_⟩
    change h * k.1 * ((π d, d) * h * (π d, d)⁻¹)⁻¹ * (π d, d) = _
    group

end Extension

section Dihedral

/-- The rotations by multiples of `m` steps of the polygon with `m * m` corners. -/
def stepRotations (m : ℕ) : Subgroup (DihedralGroup (m * m)) where
  carrier := {g | ∃ j, g = .r (m * j)}
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨i + j, by rw [DihedralGroup.r_mul_r, mul_add]⟩
  one_mem' := ⟨0, by rw [mul_zero, DihedralGroup.r_zero]⟩
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨-i, by rw [DihedralGroup.inv_r, mul_neg]⟩

instance (m : ℕ) : (stepRotations m).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨i, rfl⟩ (j | j)
  · exact ⟨i, by simp⟩
  · exact ⟨-i, by simp⟩

/-- The number of steps of a rotation. -/
def steps {n : ℕ} : DihedralGroup n → ZMod n
  | .r i => i
  | .sr _ => 0

/-- A rotation by fewer than `m` steps is not a rotation by a multiple of `m` steps. -/
theorem r_notMem_stepRotations {m k : ℕ} (hk : 0 < k) (hkm : k < m) :
    (.r k : DihedralGroup (m * m)) ∉ stepRotations m := by
  rintro ⟨j, hj⟩
  have h := congrArg (ZMod.castHom (dvd_mul_right m m) (ZMod m)) (DihedralGroup.r.inj hj)
  rw [map_mul, map_natCast, map_natCast, ZMod.natCast_self, zero_mul, ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd hk h) (by omega)

/-- A reflection is not a rotation. -/
theorem sr_notMem_stepRotations {m : ℕ} (i : ZMod (m * m)) : .sr i ∉ stepRotations m :=
  fun ⟨_, hj⟩ => by injection hj

variable {m : ℕ} {π : DihedralGroup (m * m) × Multiplicative (ZMod 2) →* Equiv.Perm ℕ}

/-- The character of the group of the step rotations that is given by a character of the cyclic
group of all rotations. -/
noncomputable def stepCharacter (e : AddChar (ZMod (m * m)) Circle) :
    almostEqual π ((stepRotations m).prod ⊤) →* Circle where
  toFun g := e (steps g.1.2.1)
  map_one' := e.map_zero_eq_one
  map_mul' := by
    rintro ⟨⟨g, d, z⟩, n, ⟨⟨i, hi⟩, -⟩, hn⟩ ⟨⟨g', d', z'⟩, n', ⟨⟨i', hi'⟩, -⟩, hn'⟩
    obtain rfl : d = _ := hi
    obtain rfl : d' = _ := hi'
    exact e.map_add_eq_mul _ _

/-- The sign of the last coordinate. -/
noncomputable def signCharacter : almostEqual π ((stepRotations m).prod ⊤) →* Circle :=
  (AddChar.zmodChar 2 (show (-1 : Circle) ^ 2 = 1 by rw [neg_one_sq])).toMonoidHom.comp
    ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (Subgroup.subtype _)))

/-- The element of the group that belongs to an element of the subgroup. -/
def ofSubgroup : (stepRotations m).prod (⊤ : Subgroup (Multiplicative (ZMod 2))) →*
    almostEqual π ((stepRotations m).prod ⊤) where
  toFun d := ⟨(π d, d), 0, d.2, fun _ _ => rfl⟩
  map_one' := Subtype.ext (Prod.ext (map_one π) rfl)
  map_mul' d e := Subtype.ext (Prod.ext (map_mul π d.1 e.1) rfl)

/-- The action on the element of an element of the subgroup. -/
theorem conjAlmostEqual_ofSubgroup (d : DihedralGroup (m * m) × Multiplicative (ZMod 2))
    (k : (stepRotations m).prod (⊤ : Subgroup (Multiplicative (ZMod 2)))) :
    conjAlmostEqual (π := π) d (ofSubgroup k) =
      ofSubgroup ⟨d * k.1 * d⁻¹, Subgroup.Normal.conj_mem inferInstance _ k.2 d⟩ := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  change π d * π k.1 * (π d)⁻¹ = π (d * k.1 * d⁻¹)
  rw [map_mul, map_mul, map_inv]

/-- An element of the subgroup acts by conjugation with its element of the group. -/
theorem conjAlmostEqual_coe
    (k : (stepRotations m).prod (⊤ : Subgroup (Multiplicative (ZMod 2)))) :
    conjAlmostEqual (π := π) k.1 = MulAut.conj (ofSubgroup k) :=
  MulEquiv.ext fun _ => Subtype.ext rfl

/-- Rotations fix the characters of the step rotations. -/
theorem stepCharacter_r (e : AddChar (ZMod (m * m)) Circle) (i : ZMod (m * m))
    (g : almostEqual π ((stepRotations m).prod ⊤)) :
    stepCharacter e (conjAlmostEqual (.r i, 1) g) = stepCharacter e g := by
  obtain ⟨⟨g, d, z⟩, n, ⟨⟨j, hj⟩, -⟩, hn⟩ := g
  obtain rfl : d = _ := hj
  change e (steps (.r i * .r (m * j) * .r (-i))) = e (m * j)
  rw [DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_neg_cancel_comm]
  rfl

/-- Reflections invert the characters of the step rotations. -/
theorem stepCharacter_sr (e : AddChar (ZMod (m * m)) Circle) (i : ZMod (m * m))
    (g : almostEqual π ((stepRotations m).prod ⊤)) :
    stepCharacter e (conjAlmostEqual (.sr i, 1) g) = (stepCharacter e g)⁻¹ := by
  obtain ⟨⟨g, d, z⟩, n, ⟨⟨j, hj⟩, -⟩, hn⟩ := g
  obtain rfl : d = _ := hj
  change e (steps (.sr i * .r (m * j) * .sr i)) = (e (m * j))⁻¹
  rw [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, sub_add_cancel_left,
    ← AddChar.map_neg_eq_inv]
  rfl

/-- The sign is invariant. -/
theorem signCharacter_conj (d : DihedralGroup (m * m) × Multiplicative (ZMod 2))
    (g : almostEqual π ((stepRotations m).prod ⊤)) :
    signCharacter (conjAlmostEqual d g) = signCharacter g := by
  change (-1 : Circle) ^ (Multiplicative.toAdd (d.2 * g.1.2.2 * d.2⁻¹)).val = _
  rw [mul_inv_cancel_comm]
  rfl

/-- The sign is a sign. -/
theorem signCharacter_mul_self (g : almostEqual π ((stepRotations m).prod ⊤)) :
    signCharacter g * signCharacter g = 1 := by
  change (-1 : Circle) ^ _ * (-1 : Circle) ^ _ = 1
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- **Existence.** For `m ≥ 2` every `m`-th root of unity is the obstruction of the product of two
outer involutions of a hyperfinite factor of type II₁, implemented by unitaries. -/
theorem exists_isDihedralTwist {m : ℕ} (hm : 2 ≤ m) {γ : ℂ} (hγ : γ ^ m = 1) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (P : VonNeumannAlgebra H) (σ τ : P.toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra)
      (u w : P.toStarSubalgebra) (S T : H →L[ℂ] H), P.IsIIOneFactor ∧ P.IsHyperfiniteB ∧
        IsDihedralTwist σ τ m u w γ ∧ σ u * u = 1 ∧ IsImplementedBy σ S ∧ IsImplementedBy τ T ∧
          T * T = 1 := by
  have hm₀ : NeZero m := ⟨by omega⟩
  have hm₁ : NeZero (m * m) := ⟨mul_ne_zero hm₀.out hm₀.out⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Circle, ((ζ ^ m : Circle) : ℂ) = γ := by
    obtain ⟨t, ht⟩ := Circle.exp_surjective
      ⟨γ, mem_sphere_zero_iff_norm.2 (Complex.norm_eq_one_of_pow_eq_one hγ hm₀.out)⟩
    refine ⟨Circle.exp (t / m), ?_⟩
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm₀.out), ht]
  have hζ' : ζ ^ (m * m) = 1 := by
    rw [pow_mul]
    exact Circle.ext (by rw [Circle.coe_pow, hζ, hγ, Circle.coe_one])
  have hfin : Finite (DihedralGroup (m * m)) := inferInstance
  obtain ⟨π, hπ⟩ := exists_hom_perm_nat_ne (DihedralGroup (m * m) × Multiplicative (ZMod 2))
  have hγ' : (AddChar.zmodChar (m * m) hζ' m : ℂ) = γ := by rw [AddChar.zmodChar_apply', hζ]
  have key := exists_isDihedralTwist_groupVN
    (G := almostEqual π ((stepRotations m).prod ⊤))
    (ρ := conjAlmostEqual (.r 1, 1)) (s := conjAlmostEqual (.sr 0, 1))
    (χ := stepCharacter (AddChar.zmodChar (m * m) hζ')) (ψ := signCharacter)
    (h := ofSubgroup ⟨(.r m, 1), ⟨1, by rw [mul_one]⟩, Subgroup.mem_top _⟩)
    (c := ofSubgroup ⟨(1, .ofAdd 1), one_mem _, Subgroup.mem_top _⟩) hm
    ?_ ?_ ?_ (stepCharacter_r _ _) (stepCharacter_sr _ _) (signCharacter_conj _)
    (signCharacter_conj _) signCharacter_mul_self ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨σ, τ, u, w, S, T, h, h'⟩ := key
    exact ⟨_, inferInstance, inferInstance, inferInstance, _, σ, τ, u, w, S, T,
      isIIOneFactor_almostEqual hπ, isHyperfiniteB_almostEqual, hγ' ▸ h, h'⟩
  · rw [← map_mul, ← map_one conjAlmostEqual]
    exact congrArg _ (Prod.ext (by simp) (by simp))
  · rw [← map_mul, ← map_mul, ← map_one conjAlmostEqual]
    exact congrArg _ (Prod.ext (by simp) (by simp))
  · rw [← map_pow, ← conjAlmostEqual_coe]
    simp
  · rintro ⟨⟨g, d, z⟩, n, ⟨⟨j, hj⟩, -⟩, hn⟩
    obtain rfl : d = _ := hj
    change AddChar.zmodChar (m * m) hζ' (m * j) ^ m = 1
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, ZMod.natCast_self,
      zero_mul, AddChar.map_zero_eq_one]
  · rw [conjAlmostEqual_ofSubgroup]
    exact congrArg _ (Subtype.ext (Prod.ext (by simp) (by simp)))
  · rw [conjAlmostEqual_ofSubgroup, ← map_inv]
    exact congrArg _ (Subtype.ext (Prod.ext (by simp) (by simp)))
  · change (-1 : Circle) ^ (0 : ZMod 2).val = 1
    rw [ZMod.val_zero, pow_zero]
  · rw [conjAlmostEqual_ofSubgroup]
    exact congrArg _ (Subtype.ext (Prod.ext (by simp) (by simp)))
  · change (((-1 : Circle) ^ (1 : ZMod 2).val : Circle) : ℂ) = -1
    rw [ZMod.val_one, pow_one, Circle.coe_neg, Circle.coe_one]
  · intro k hk hkm η
    rw [← map_pow]
    refine isFree_conjAlmostEqual hπ (fun h => r_notMem_stepRotations hk hkm ?_) η
    simpa using h.1
  · have h : ((.sr 0, 1) : DihedralGroup (m * m) × Multiplicative (ZMod 2)) ∉
        (stepRotations m).prod ⊤ := fun h => sr_notMem_stepRotations _ h.1
    exact isFree_conjAlmostEqual hπ h
  · have h : ((.r 1, 1) * (.sr 0, 1) : DihedralGroup (m * m) × Multiplicative (ZMod 2)) ∉
        (stepRotations m).prod ⊤ := fun h => sr_notMem_stepRotations _ h.1
    rw [← map_mul conjAlmostEqual]
    exact isFree_conjAlmostEqual hπ h

/-- **Existence.** For `n ≥ 1` every `n`-th root of unity is the obstruction of an automorphism of
outer period `n` of a hyperfinite factor of type II₁, implemented by a unitary. -/
theorem exists_isTwist {n : ℕ} (hn : 0 < n) {γ : ℂ} (hγ : γ ^ n = 1) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (P : VonNeumannAlgebra H) (θ : P.toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra)
      (u : P.toStarSubalgebra) (U : H →L[ℂ] H), P.IsIIOneFactor ∧ P.IsHyperfiniteB ∧
        IsTwist θ n u γ ∧ IsImplementedBy θ U := by
  obtain rfl | hn' := Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn)
  · obtain ⟨H, _, _, _, P, -, -, -, -, -, -, hP, hP', -⟩ :=
      exists_isDihedralTwist (le_refl 2) (one_pow 2)
    rw [pow_one] at hγ
    refine ⟨H, inferInstance, inferInstance, inferInstance, P, 1, 1, 1, hP, hP',
      ⟨hn, ?_, ?_, ?_, ?_, ?_⟩, isImplementedBy_one⟩
    · simp
    · simp
    · simp
    · omega
    · simp [hγ]
  · obtain ⟨H, _, _, _, P, σ, τ, u, w, S, T, hP, hP', h, -, hS, hT, -⟩ :=
      exists_isDihedralTwist hn' hγ
    exact ⟨H, inferInstance, inferInstance, inferInstance, P, _, u, _, hP, hP', h.isTwist,
      hT.mul hS⟩

end Dihedral

end FurtherTheorems.IndexFour
