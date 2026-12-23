/-
Maps of complexes with involutions and the monotonicity of the correction terms.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.Cone

/-!
# Local maps and the correction terms

A chain map `f` of complexes over `F[U]` that commutes with the maps `ι` up to a homotopy `K`
gives the map `x + Q y ↦ f x + Q (f y + K x)` of the cones.  If `f` is bijective on homology up
to elements killed by powers of `U`, so is the map of cones, and so the three correction terms
can only increase along `f`, by the degree of `f`; with such maps in both directions they agree.

## Main results

* `HeegaardFloer.Involutive.LocalMap.coneMap_injective`,
  `HeegaardFloer.Involutive.LocalMap.coneMap_surjective`: the map of cones is bijective on homology
  up to torsion.
* `HeegaardFloer.Involutive.LocalMap.correctionTerm_le`,
  `HeegaardFloer.Involutive.LocalMap.lowerCorrectionTerm_le`,
  `HeegaardFloer.Involutive.LocalMap.upperCorrectionTerm_le`: monotonicity.
* `HeegaardFloer.Involutive.LocalMap.lowerCorrectionTerm_iff`,
  `HeegaardFloer.Involutive.LocalMap.upperCorrectionTerm_iff`: invariance under maps both ways.
-/

open scoped Polynomial
open Polynomial HeegaardFloer.PolynomialHomology
open KnotFloer (IsHomogeneous)

namespace HeegaardFloer.Involutive.LocalMap

open Cone

variable {B B' : Type*}

/-- The map `x + Q y ↦ f x + Q (f y + K x)` of cones. -/
noncomputable def coneMap (f K : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) :
    (B ⊕ B →₀ ZMod 2) →ₗ[ZMod 2] (B' ⊕ B' →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) (Sum.elim
    (fun b => inclFirst B' (f (Finsupp.single b 1)) + inclSecond B' (K (Finsupp.single b 1)))
    fun b => inclSecond B' (f (Finsupp.single b 1)))

variable {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)} {U' δ' ι' : Module.End (ZMod 2) (B' →₀ ZMod 2)}
  {gr : B → ℤ} {gr' : B' → ℤ} {s : ℤ} {f K : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}

/-- The map `f` is a *local map* of degree `s`, with the homotopy `K`: it is a chain map commuting
with `U`, it commutes with the maps `ι` up to `K`, and it is bijective on homology up to elements
killed by powers of `U`. -/
structure IsLocalMap (U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) (gr : B → ℤ)
    (U' δ' ι' : Module.End (ZMod 2) (B' →₀ ZMod 2)) (gr' : B' → ℤ) (s : ℤ)
    (f K : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) : Prop where
  /-- The map commutes with `U`. -/
  map_U : ∀ v, f (U v) = U' (f v)
  /-- The homotopy commutes with `U`. -/
  homotopy_U : ∀ v, K (U v) = U' (K v)
  /-- The map is a chain map. -/
  map_δ : ∀ v, f (δ v) = δ' (f v)
  /-- The map commutes with `ι` up to the homotopy. -/
  homotopy : ∀ v, f (ι v) + ι' (f v) = δ' (K v) + K (δ v)
  /-- The map has degree `s`. -/
  homogeneous : IsHomogeneous gr gr' s f
  /-- The homotopy has one degree more. -/
  homogeneous_homotopy : IsHomogeneous gr gr' (s + 1) K
  /-- A cycle sent to torsion is torsion. -/
  injective : ∀ x, δ x = 0 → ∀ n : ℕ, (U' ^ n) (f x) ∈ LinearMap.range δ' →
    ∃ m : ℕ, (U ^ m) x ∈ LinearMap.range δ
  /-- Every class comes from the source up to torsion. -/
  surjective : ∀ x', δ' x' = 0 → ∃ (m : ℕ) (x : B →₀ ZMod 2), δ x = 0 ∧
    (U' ^ m) x' - f x ∈ LinearMap.range δ'

/-- The map of cones on the first summand. -/
theorem coneMap_inclFirst (f K : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) (x : B →₀ ZMod 2) :
    coneMap f K (inclFirst B x) = inclFirst B' (f x) + inclSecond B' (K x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single b r =>
    rw [show Finsupp.single b r = r • Finsupp.single b (1 : ZMod 2) by simp]
    simp only [map_smul, ← smul_add]
    congr 1
    simp [coneMap, inclFirst, Finsupp.linearCombination_single]

/-- The map of cones on the second summand. -/
theorem coneMap_inclSecond (f K : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) (y : B →₀ ZMod 2) :
    coneMap f K (inclSecond B y) = inclSecond B' (f y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r =>
    rw [show Finsupp.single b r = r • Finsupp.single b (1 : ZMod 2) by simp]
    simp only [map_smul]
    congr 1
    simp [coneMap, inclSecond, Finsupp.linearCombination_single]

/-- The map of cones of `x + Q y`. -/
theorem coneMap_apply (x y : B →₀ ZMod 2) :
    coneMap f K (inclFirst B x + inclSecond B y) =
      inclFirst B' (f x) + inclSecond B' (f y + K x) := by
  rw [map_add, coneMap_inclFirst, coneMap_inclSecond, map_add (inclSecond B') (f y)]
  abel

/-- The map of cones commutes with `Q`. -/
theorem coneMap_coneQ (z : B ⊕ B →₀ ZMod 2) :
    coneMap f K (coneQ B z) = coneQ B' (coneMap f K z) := by
  obtain ⟨x, y, rfl⟩ := exists_eq_add z
  rw [coneMap_apply, map_add, map_add, map_add, coneQ_apply_inclFirst, coneQ_apply_inclFirst,
    coneQ_apply_inclSecond, coneQ_apply_inclSecond, coneMap_inclSecond, map_zero]

/-- The map of cones commutes with `U`. -/
theorem coneMap_coneU (hfU : ∀ v, f (U v) = U' (f v)) (hKU : ∀ v, K (U v) = U' (K v))
    (z : B ⊕ B →₀ ZMod 2) : coneMap f K (coneU U z) = coneU U' (coneMap f K z) := by
  obtain ⟨x, y, rfl⟩ := exists_eq_add z
  rw [map_add (coneU U), coneU_inclFirst, coneU_inclSecond, coneMap_apply, coneMap_apply,
    map_add (coneU U'), coneU_inclFirst, coneU_inclSecond, hfU, hfU, hKU, map_add U']

/-- The map of cones is a chain map. -/
theorem coneMap_differential (hfδ : ∀ v, f (δ v) = δ' (f v))
    (hK : ∀ v, f (ι v) + ι' (f v) = δ' (K v) + K (δ v)) (z : B ⊕ B →₀ ZMod 2) :
    coneMap f K (differential δ ι z) = differential δ' ι' (coneMap f K z) := by
  obtain ⟨x, y, rfl⟩ := exists_eq_add z
  rw [differential_apply, coneMap_apply, coneMap_apply, differential_apply, hfδ]
  congr 2
  have e : f (ι x) = δ' (K x) + K (δ x) + ι' (f x) := by
    rw [← hK, add_assoc, ZModModule.add_self, add_zero]
  rw [map_add f, map_add f, hfδ, e, map_add δ']
  suffices K (δ x) + K (δ x) = 0 by linear_combination (norm := abel) this
  exact ZModModule.add_self _

/-- The map of cones has the degree of `f`. -/
theorem isHomogeneous_coneMap (hf : IsHomogeneous gr gr' s f)
    (hK : IsHomogeneous gr gr' (s + 1) K) :
    IsHomogeneous (grading gr) (grading gr') s (coneMap f K) := by
  classical
  rintro (b | b) q hq
  · rw [show Finsupp.single (Sum.inl b) (1 : ZMod 2) = inclFirst B (Finsupp.single b 1) by
      simp [inclFirst], coneMap_inclFirst] at hq
    rcases Finset.mem_union.1 (Finsupp.support_add hq) with h | h <;>
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
    · simpa [grading] using hf b a ha
    · have := hK b a ha
      simp [grading]
      omega
  · rw [show Finsupp.single (Sum.inr b) (1 : ZMod 2) = inclSecond B (Finsupp.single b 1) by
      simp [inclSecond], coneMap_inclSecond] at hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
    have := hf b a ha
    simp [grading]
    omega

/-- A map commuting with `U` commutes with its powers. -/
theorem map_pow (hfU : ∀ v, f (U v) = U' (f v)) (n : ℕ) (v : B →₀ ZMod 2) :
    f ((U ^ n) v) = (U' ^ n) (f v) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hfU, ih]

/-- The boundaries are stable under powers of `U`. -/
theorem pow_apply_mem_range {C : Type*} [AddCommGroup C] [Module (ZMod 2) C]
    {V d : Module.End (ZMod 2) C} (h : Commute V d) (n : ℕ) {v : C}
    (hv : v ∈ LinearMap.range d) : (V ^ n) v ∈ LinearMap.range d := by
  obtain ⟨e, rfl⟩ := hv
  exact ⟨(V ^ n) e, (LinearMap.congr_fun (h.pow_left n).eq e).symm⟩

/-- A chain map carries boundaries to boundaries. -/
theorem map_mem_range {C C' : Type*} [AddCommGroup C] [Module (ZMod 2) C] [AddCommGroup C']
    [Module (ZMod 2) C'] {d : Module.End (ZMod 2) C} {d' : Module.End (ZMod 2) C'}
    {g : C →ₗ[ZMod 2] C'} (hg : ∀ v, g (d v) = d' (g v)) {v : C} (hv : v ∈ LinearMap.range d) :
    g v ∈ LinearMap.range d' := by
  obtain ⟨e, rfl⟩ := hv
  exact ⟨g e, (hg e).symm⟩

/-- `Q b` is a boundary of the cone exactly when `b` is `a + ι a` up to a boundary, with `a` a
cycle. -/
theorem inclSecond_mem_range (b : B →₀ ZMod 2) :
    inclSecond B b ∈ LinearMap.range (differential δ ι) ↔
      ∃ a, δ a = 0 ∧ b - (a + ι a) ∈ LinearMap.range δ := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨a, e, rfl⟩ := exists_eq_add w
    rw [differential_apply] at hw
    rw [← zero_add (inclSecond B b), ← map_zero (inclFirst B), add_inj] at hw
    exact ⟨a, hw.1, e, eq_sub_iff_add_eq.2 hw.2⟩
  · rintro ⟨a, ha, e, he⟩
    refine ⟨inclFirst B a + inclSecond B e, ?_⟩
    rw [differential_apply, ha, map_zero, zero_add, he, sub_add_cancel]

/-- `f` commutes with `1 + ι` up to boundaries on cycles. -/
theorem map_one_add_sub_mem_range (hK : ∀ v, f (ι v) + ι' (f v) = δ' (K v) + K (δ v))
    {a : B →₀ ZMod 2} (ha : δ a = 0) :
    f (a + ι a) - (f a + ι' (f a)) ∈ LinearMap.range δ' := by
  refine ⟨K a, ?_⟩
  rw [map_add f, add_sub_add_left_eq_sub, ZModModule.sub_eq_add, hK, ha, map_zero, add_zero]

/-- A chain map commuting with `U` carries `1 + ι` of a congruent cycle to that of the other. -/
theorem one_add_sub_mem_range (hιδ' : ι' * δ' = δ' * ι') {u v : B' →₀ ZMod 2}
    (h : u - v ∈ LinearMap.range δ') : u + ι' u - (v + ι' v) ∈ LinearMap.range δ' := by
  rw [add_sub_add_comm, ← map_sub]
  exact add_mem h (map_mem_range (fun w => LinearMap.congr_fun hιδ' w) h)

/-- A power of `U` commutes with a map that commutes with `U`. -/
theorem pow_comm {V : Module.End (ZMod 2) (B →₀ ZMod 2)} (h : Commute U V) (n : ℕ)
    (v : B →₀ ZMod 2) : (U ^ n) (V v) = V ((U ^ n) v) :=
  LinearMap.congr_fun (h.pow_left n).eq v

/-- If `f` is bijective on homology up to torsion, the map of cones is injective there up to
torsion. -/
theorem coneMap_injective (hU : Commute U δ) (hU' : Commute U' δ') (hιU : Commute U ι)
    (hιU' : Commute U' ι') (hιδ' : ι' * δ' = δ' * ι') (hfU : ∀ v, f (U v) = U' (f v))
    (hKU : ∀ v, K (U v) = U' (K v)) (hfδ : ∀ v, f (δ v) = δ' (f v))
    (hK : ∀ v, f (ι v) + ι' (f v) = δ' (K v) + K (δ v))
    (hinj : ∀ x, δ x = 0 → ∀ n : ℕ, (U' ^ n) (f x) ∈ LinearMap.range δ' →
      ∃ m : ℕ, (U ^ m) x ∈ LinearMap.range δ)
    (hsurj : ∀ x', δ' x' = 0 → ∃ (m : ℕ) (x : B →₀ ZMod 2), δ x = 0 ∧
      (U' ^ m) x' - f x ∈ LinearMap.range δ')
    (hιδ : ι * δ = δ * ι)
    {z : B ⊕ B →₀ ZMod 2} (hz : differential δ ι z = 0) {n : ℕ}
    (hn : (coneU U' ^ n) (coneMap f K z) ∈ LinearMap.range (differential δ' ι')) :
    ∃ m : ℕ, (coneU U ^ m) z ∈ LinearMap.range (differential δ ι) := by
  have hD : Commute (coneU U) (differential δ ι) := commute hU hιU
  have hD' : Commute (coneU U') (differential δ' ι') := commute hU' hιU'
  obtain ⟨x, y, rfl⟩ := exists_eq_add z
  obtain ⟨hx, hy⟩ := differential_eq_zero_iff.1 hz
  obtain ⟨w, hw⟩ := id hn
  obtain ⟨u', v', rfl⟩ := exists_eq_add w
  rw [coneMap_apply, coneU_pow_apply, differential_apply] at hw
  obtain ⟨hu', -⟩ := add_inj.1 hw
  obtain ⟨m, a, ha⟩ := hinj x hx n ⟨u', hu'⟩
  -- up to a boundary, `U ^ m z` is `Q b` for a cycle `b`
  obtain ⟨b, hb⟩ : ∃ b, b = (U ^ m) y + (a + ι a) := ⟨_, rfl⟩
  have hb' : δ b = 0 := by
    rw [hb, map_add, map_add, ← pow_comm hU m, ← Module.End.mul_apply δ ι, ← hιδ,
      Module.End.mul_apply, ha, ← pow_comm hιU m, ← map_add, ← map_add, hy, map_zero]
  have hzb : (coneU U ^ m) (inclFirst B x + inclSecond B y) =
      differential δ ι (inclFirst B a) + inclSecond B b := by
    rw [coneU_pow_apply, differential_inclFirst, ha, hb, map_add _ _ (a + ι a), add_assoc,
      add_comm (inclSecond B _) (inclSecond B (a + ι a)), ← add_assoc (inclSecond B (a + ι a)),
      ZModModule.add_self, zero_add]
  have hQ : inclSecond B' ((U' ^ n) (f b)) ∈ LinearMap.range (differential δ' ι') := by
    have h₀ := map_mem_range (g := coneU U' ^ n) (d' := differential δ' ι')
      (fun v => LinearMap.congr_fun (hD'.pow_left n).eq v)
      (map_mem_range (coneMap_differential hfδ hK) ⟨inclFirst B a, rfl⟩)
    have h₁ := pow_apply_mem_range hD' m hn
    rw [← Module.End.mul_apply, ← pow_add, add_comm m n, pow_add, Module.End.mul_apply,
      ← map_pow (coneMap_coneU hfU hKU) m, hzb, map_add, map_add,
      Submodule.add_mem_iff_right _ h₀, coneMap_inclSecond] at h₁
    rwa [coneU_pow_inclSecond] at h₁
  obtain ⟨a', ha', hfb⟩ := (inclSecond_mem_range _).1 hQ
  obtain ⟨i, c, hc, hca⟩ := hsurj a' ha'
  have hfc : f ((U ^ i) ((U ^ n) b) - (c + ι c)) ∈ LinearMap.range δ' := by
    have h₁ := pow_apply_mem_range hU' i hfb
    rw [map_sub, map_add, pow_comm hιU' i] at h₁
    have h₂ := add_mem (add_mem h₁ (one_add_sub_mem_range hιδ' hca))
      (neg_mem (map_one_add_sub_mem_range hK hc))
    rw [map_sub, map_pow hfU, map_pow hfU]
    convert h₂ using 1
    abel
  obtain ⟨k, hk⟩ := hinj ((U ^ i) ((U ^ n) b) - (c + ι c)) (by
    rw [map_sub, ← pow_comm hU i, ← pow_comm hU n, hb', map_zero, map_zero, map_add, hc,
      ← Module.End.mul_apply δ ι, ← hιδ, Module.End.mul_apply, hc, map_zero, add_zero, sub_zero])
    0 (by simpa using hfc)
  refine ⟨k + (i + (n + m)), ?_⟩
  rw [pow_add, pow_add, pow_add, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    hzb, map_add, map_add, map_add]
  refine add_mem (pow_apply_mem_range hD k <| pow_apply_mem_range hD i <|
    pow_apply_mem_range hD n ⟨_, rfl⟩) ?_
  rw [map_sub, map_add (U ^ k), pow_comm hιU k] at hk
  have h₃ : inclSecond B ((U ^ k) ((U ^ i) ((U ^ n) b))) ∈ LinearMap.range (differential δ ι) :=
    (inclSecond_mem_range _).2 ⟨(U ^ k) c, by rw [← pow_comm hU k, hc, map_zero], hk⟩
  rwa [coneU_pow_inclSecond, coneU_pow_inclSecond, coneU_pow_inclSecond]

/-- If `f` is bijective on homology up to torsion, the map of cones is surjective there up to
torsion. -/
theorem coneMap_surjective (hU : Commute U δ) (hU' : Commute U' δ') (hιU : Commute U ι)
    (hιU' : Commute U' ι') (hιδ : ι * δ = δ * ι) (hιδ' : ι' * δ' = δ' * ι')
    (hδ' : δ' * δ' = 0) (hfU : ∀ v, f (U v) = U' (f v)) (hKU : ∀ v, K (U v) = U' (K v))
    (hfδ : ∀ v, f (δ v) = δ' (f v))
    (hK : ∀ v, f (ι v) + ι' (f v) = δ' (K v) + K (δ v))
    (hinj : ∀ x, δ x = 0 → ∀ n : ℕ, (U' ^ n) (f x) ∈ LinearMap.range δ' →
      ∃ m : ℕ, (U ^ m) x ∈ LinearMap.range δ)
    (hsurj : ∀ x', δ' x' = 0 → ∃ (m : ℕ) (x : B →₀ ZMod 2), δ x = 0 ∧
      (U' ^ m) x' - f x ∈ LinearMap.range δ')
    {z' : B' ⊕ B' →₀ ZMod 2} (hz' : differential δ' ι' z' = 0) :
    ∃ (m : ℕ) (z : B ⊕ B →₀ ZMod 2), differential δ ι z = 0 ∧
      (coneU U' ^ m) z' - coneMap f K z ∈ LinearMap.range (differential δ' ι') := by
  have hD' : Commute (coneU U') (differential δ' ι') := commute hU' hιU'
  obtain ⟨x', y', rfl⟩ := exists_eq_add z'
  obtain ⟨hx', hy'⟩ := differential_eq_zero_iff.1 hz'
  obtain ⟨i, x, hx, e, he⟩ := hsurj x' hx'
  have hfx : f (x + ι x) ∈ LinearMap.range δ' := by
    have h₀ : (U' ^ i) x' + ι' ((U' ^ i) x') ∈ LinearMap.range δ' := by
      rw [← pow_comm hιU' i, ← map_add]
      exact pow_apply_mem_range hU' i ⟨-y', by rw [map_neg, neg_eq_iff_add_eq_zero, hy']⟩
    have h := add_mem (sub_mem h₀ (one_add_sub_mem_range hιδ' ⟨e, he⟩))
      (map_one_add_sub_mem_range hK hx)
    convert h using 1
    abel
  obtain ⟨j, y, hy⟩ := hinj (x + ι x) (by
    rw [map_add, hx, ← Module.End.mul_apply δ ι, ← hιδ, Module.End.mul_apply, hx, map_zero,
      add_zero]) 0 (by simpa using hfx)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ = inclFirst B ((U ^ j) x) + inclSecond B y := ⟨_, rfl⟩
  have hz₀' : differential δ ι z₀ = 0 := by
    rw [hz₀, differential_eq_zero_iff]
    refine ⟨by rw [← pow_comm hU j, hx, map_zero], ?_⟩
    rw [hy, map_add, pow_comm hιU j, ZModModule.add_self]
  obtain ⟨w₂, hw₂⟩ : ∃ w₂, w₂ = (U' ^ (j + i)) y' - (f y + K ((U ^ j) x)) -
      ((U' ^ j) e + ι' ((U' ^ j) e)) := ⟨_, rfl⟩
  have hw : (coneU U' ^ (j + i)) (inclFirst B' x' + inclSecond B' y') - coneMap f K z₀ -
      differential δ' ι' (inclFirst B' ((U' ^ j) e)) = inclSecond B' w₂ := by
    rw [hz₀, coneMap_apply, coneU_pow_apply, differential_inclFirst, hw₂, map_sub, map_sub,
      map_pow hfU, ← pow_comm hU' j, he, map_sub (U' ^ j), map_sub (inclFirst B'), pow_add,
      Module.End.mul_apply, Module.End.mul_apply]
    abel
  obtain ⟨l, c, hc, hcw⟩ := hsurj w₂ (by
    rw [← inclSecond_eq_zero_iff, ← differential_inclSecond δ' ι', ← hw, map_sub, map_sub,
      ← coneMap_differential hfδ hK, hz₀', map_zero, ← pow_comm hD', hz', map_zero, sub_zero,
      ← Module.End.mul_apply, differential_mul_self hδ' hιδ', LinearMap.zero_apply, sub_zero])
  refine ⟨l + (j + i), (coneU U ^ l) z₀ + inclSecond B c, ?_, ?_⟩
  · rw [map_add, ← pow_comm (commute hU hιU), hz₀', map_zero, differential_inclSecond, hc,
      map_zero, add_zero]
  · have h₁ : (coneU U' ^ l) (inclSecond B' w₂) - inclSecond B' (f c) ∈
        LinearMap.range (differential δ' ι') := by
      rw [coneU_pow_inclSecond, ← map_sub]
      exact (inclSecond_mem_range _).2 ⟨0, map_zero _, by simpa using hcw⟩
    have h₂ : (coneU U' ^ l) (differential δ' ι' (inclFirst B' ((U' ^ j) e))) ∈
        LinearMap.range (differential δ' ι') := pow_apply_mem_range hD' l ⟨_, rfl⟩
    have h₃ := add_mem h₁ h₂
    rw [← hw, map_sub, map_sub] at h₃
    rw [map_add (coneMap f K), map_pow (coneMap_coneU hfU hKU), coneMap_inclSecond, pow_add,
      Module.End.mul_apply]
    convert h₃ using 1
    abel

/-- A map that is injective on homology up to torsion carries classes killed by no power of `U`
to such classes. -/
theorem exists_correctionMap (hU : Commute U δ) (hU' : Commute U' δ')
    (hfU : ∀ v, f (U v) = U' (f v)) (hfδ : ∀ v, f (δ v) = δ' (f v))
    (hf : IsHomogeneous gr gr' s f)
    (hinj : ∀ x, δ x = 0 → ∀ n : ℕ, (U' ^ n) (f x) ∈ LinearMap.range δ' →
      ∃ m : ℕ, (U ^ m) x ∈ LinearMap.range δ) :
    ∃ Φ : polynomialHomology U δ →ₗ[(ZMod 2)[X]] polynomialHomology U' δ',
      (∀ k v, v ∈ homologyPiece U δ gr k → Φ v ∈ homologyPiece U' δ' gr' (k + s)) ∧
      ∀ v, (∀ n : ℕ, (X ^ n : (ZMod 2)[X]) • v ≠ 0) →
        ∀ n : ℕ, (X ^ n : (ZMod 2)[X]) • Φ v ≠ 0 := by
  obtain ⟨Φ, hΦ⟩ := FloerAnalysis.PolynomialHomology.exists_map hU hU' f
    (fun v hv => by rw [← hfδ, hv, map_zero]) (fun v => ⟨f v, (hfδ v).symm⟩)
    fun v _ => by rw [hfU, sub_self]; exact zero_mem _
  refine ⟨Φ, fun k v hv => ?_, fun v hv n hn => ?_⟩
  · obtain ⟨z, hz, hzs, rfl⟩ := exists_of_mem_piece hU hv
    rw [hΦ]
    exact cycleClass_mem_piece hU' (map_mem_supported hf hzs)
  · obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq hU v
    rw [hΦ, pow_smul_cycleClass, cycleClass_eq_zero] at hn
    obtain ⟨m, hm⟩ := hinj z hz n hn
    exact hv m (by rwa [pow_smul_cycleClass, cycleClass_eq_zero])

/-- A map that commutes with the maps `ι` up to homotopy and is bijective on homology up to
torsion gives a map of involutive homologies that keeps both towers apart. -/
theorem exists_homologyMap (hU : Commute U δ) (hU' : Commute U' δ') (hιU : Commute U ι)
    (hιU' : Commute U' ι') (hιδ : ι * δ = δ * ι) (hιδ' : ι' * δ' = δ' * ι')
    (hδ' : δ' * δ' = 0) (hf : IsLocalMap U δ ι gr U' δ' ι' gr' s f K) :
    ∃ Φ : homology U δ ι →ₗ[(ZMod 2)[X]] homology U' δ' ι',
      (∀ k v, v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k →
        Φ v ∈ homologyPiece (coneU U') (differential δ' ι') (grading gr') (k + s)) ∧
      (∀ v, toLocalized U' δ' ι' (Φ v) = 0 ↔ toLocalized U δ ι v = 0) ∧
      ∀ v, toLocalized U' δ' ι' (Φ v) ∈ qLocalized U' δ' ι' ↔
        toLocalized U δ ι v ∈ qLocalized U δ ι := by
  have h := commute hU hιU
  have h' := commute hU' hιU'
  have hF := coneMap_differential hf.map_δ hf.homotopy
  obtain ⟨Φ, hΦ⟩ := FloerAnalysis.PolynomialHomology.exists_map h h' (coneMap f K)
    (fun v hv => by rw [← hF, hv, map_zero]) (fun v => ⟨coneMap f K v, (hF v).symm⟩)
    fun v _ => by rw [coneMap_coneU hf.map_U hf.homotopy_U, sub_self]; exact zero_mem _
  have hQ : ∀ v, Φ (qMap U δ ι v) = qMap U' δ' ι' (Φ v) := fun v => by
    obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq h v
    rw [qMap_cycleClass, hΦ, hΦ, qMap_cycleClass]
    exact cycleClass_eq h' (by rw [coneMap_coneQ, sub_self]; exact zero_mem _)
  have hker : ∀ v, (∃ n : ℕ, (X ^ n : (ZMod 2)[X]) • Φ v = 0) →
      ∃ m : ℕ, (X ^ m : (ZMod 2)[X]) • v = 0 := by
    rintro v ⟨n, hn⟩
    obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq h v
    rw [hΦ, pow_smul_cycleClass, cycleClass_eq_zero] at hn
    obtain ⟨m, hm⟩ := coneMap_injective hU hU' hιU hιU' hιδ' hf.map_U hf.homotopy_U
      hf.map_δ hf.homotopy hf.injective hf.surjective hιδ hz hn
    exact ⟨m, by rwa [pow_smul_cycleClass, cycleClass_eq_zero]⟩
  refine ⟨Φ, fun k v hv => ?_, fun v => ?_, fun v => ?_⟩
  · obtain ⟨z, hz, hzs, rfl⟩ := exists_of_mem_piece h hv
    rw [hΦ]
    exact cycleClass_mem_piece h' (map_mem_supported (isHomogeneous_coneMap hf.homogeneous hf.homogeneous_homotopy) hzs)
  · rw [toLocalized_eq_zero, toLocalized_eq_zero]
    exact ⟨hker v, fun ⟨m, hm⟩ => ⟨m, by rw [← map_smul, hm, map_zero]⟩⟩
  · rw [mem_qLocalized, mem_qLocalized]
    refine ⟨fun ⟨m, w', hw'⟩ => ?_,
      fun ⟨m, w, hw⟩ => ⟨m, Φ w, by rw [← hQ, ← hw, map_smul]⟩⟩
    obtain ⟨z', hz', rfl⟩ := exists_cycleClass_eq h' w'
    obtain ⟨i, z, hz, hzz'⟩ := coneMap_surjective hU hU' hιU hιU' hιδ hιδ' hδ'
      hf.map_U hf.homotopy_U hf.map_δ hf.homotopy hf.injective hf.surjective hz'
    have e : (X ^ i : (ZMod 2)[X]) • cycleClass h' z' hz' = Φ (cycleClass h z hz) := by
      rw [hΦ, pow_smul_cycleClass]
      exact cycleClass_eq h' hzz'
    obtain ⟨j, hj⟩ := hker
      ((X ^ (i + m) : (ZMod 2)[X]) • v - qMap U δ ι (cycleClass h z hz)) ⟨0, by
        rw [pow_zero, one_smul, map_sub, hQ, ← e, map_smul, map_smul, ← hw', pow_add, mul_smul,
          sub_self]⟩
    refine ⟨j + (i + m), (X ^ j : (ZMod 2)[X]) • cycleClass h z hz, ?_⟩
    rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hj
    rw [hj, map_smul]

/-- The correction term can only increase along a map that is injective on homology up to
torsion, by the degree of the map. -/
theorem correctionTerm_le (hU : Commute U δ) (hU' : Commute U' δ')
    (hfU : ∀ v, f (U v) = U' (f v)) (hfδ : ∀ v, f (δ v) = δ' (f v))
    (hf : IsHomogeneous gr gr' s f)
    (hinj : ∀ x, δ x = 0 → ∀ n : ℕ, (U' ^ n) (f x) ∈ LinearMap.range δ' →
      ∃ m : ℕ, (U ^ m) x ∈ LinearMap.range δ)
    {c c' d d' : ℚ} (hd : IsCorrectionTerm U δ gr c d)
    (hd' : IsCorrectionTerm U' δ' gr' c' d') : d + (s + c' - c) ≤ d' := by
  obtain ⟨Φ, hP, hΦ⟩ := exists_correctionMap hU hU' hfU hfδ hf hinj
  obtain ⟨k, v, hv, hne, rfl⟩ := hd.1
  exact le_of_eq_of_le (by push_cast; ring)
    (hd'.2 ⟨k + s, Φ v, hP k v hv, hΦ v hne, rfl⟩)

/-- The lower correction term can only increase along a local map, by its degree. -/
theorem lowerCorrectionTerm_le (hU : Commute U δ) (hU' : Commute U' δ') (hιU : Commute U ι)
    (hιU' : Commute U' ι') (hιδ : ι * δ = δ * ι) (hιδ' : ι' * δ' = δ' * ι')
    (hδ' : δ' * δ' = 0) (hf : IsLocalMap U δ ι gr U' δ' ι' gr' s f K)
    {c c' d d' : ℚ} (hd : IsLowerCorrectionTerm U δ gr ι c d)
    (hd' : IsLowerCorrectionTerm U' δ' gr' ι' c' d') : d + (s + c' - c) ≤ d' := by
  obtain ⟨Φ, hP, -, hΦ⟩ := exists_homologyMap hU hU' hιU hιU' hιδ hιδ' hδ' hf
  obtain ⟨k, v, hv, hne, rfl⟩ := hd.1
  exact le_of_eq_of_le (by push_cast; ring)
    (hd'.2 ⟨k + s, Φ v, hP k v hv, (hΦ v).not.2 hne, rfl⟩)

/-- The upper correction term can only increase along a local map, by its degree. -/
theorem upperCorrectionTerm_le (hU : Commute U δ) (hU' : Commute U' δ') (hιU : Commute U ι)
    (hιU' : Commute U' ι') (hιδ : ι * δ = δ * ι) (hιδ' : ι' * δ' = δ' * ι')
    (hδ' : δ' * δ' = 0) (hf : IsLocalMap U δ ι gr U' δ' ι' gr' s f K)
    {c c' d d' : ℚ} (hd : IsUpperCorrectionTerm U δ gr ι c d)
    (hd' : IsUpperCorrectionTerm U' δ' gr' ι' c' d') : d + (s + c' - c) ≤ d' := by
  obtain ⟨Φ, hP, h0, hΦ⟩ := exists_homologyMap hU hU' hιU hιU' hιδ hιδ' hδ' hf
  obtain ⟨k, v, hv, hne, hq, rfl⟩ := hd.1
  exact le_of_eq_of_le (by push_cast; ring)
    (hd'.2 ⟨k + s, Φ v, hP k v hv, (h0 v).not.2 hne, (hΦ v).2 hq, rfl⟩)

/-- With local maps of opposite degrees in both directions the lower correction terms agree,
for shifts that differ by the degree. -/
theorem lowerCorrectionTerm_iff (hU : Commute U δ) (hU' : Commute U' δ') (hιU : Commute U ι)
    (hιU' : Commute U' ι') (hιδ : ι * δ = δ * ι) (hιδ' : ι' * δ' = δ' * ι')
    (hδ : δ * δ = 0) (hδ' : δ' * δ' = 0) (hf : IsLocalMap U δ ι gr U' δ' ι' gr' s f K)
    {g L : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)}
    (hg : IsLocalMap U' δ' ι' gr' U δ ι gr (-s) g L) {c c' d : ℚ} (hc : c = c' + s) :
    IsLowerCorrectionTerm U δ gr ι c d ↔ IsLowerCorrectionTerm U' δ' gr' ι' c' d := by
  obtain ⟨Φ, hP, -, hΦ⟩ := exists_homologyMap hU hU' hιU hιU' hιδ hιδ' hδ' hf
  obtain ⟨Ψ, hR, -, hΨ⟩ := exists_homologyMap hU' hU hιU' hιU hιδ' hιδ hδ hg
  unfold IsLowerCorrectionTerm
  refine iff_of_eq (congrArg (IsGreatest · d) (Set.ext fun q => ⟨?_, ?_⟩))
  · rintro ⟨k, v, hv, hne, rfl⟩
    exact ⟨k + s, Φ v, hP k v hv, (hΦ v).not.2 hne, by push_cast; rw [hc]; ring⟩
  · rintro ⟨k, v, hv, hne, rfl⟩
    exact ⟨k + -s, Ψ v, hR k v hv, (hΨ v).not.2 hne, by push_cast; rw [hc]; ring⟩

/-- With local maps of opposite degrees in both directions the upper correction terms agree,
for shifts that differ by the degree. -/
theorem upperCorrectionTerm_iff (hU : Commute U δ) (hU' : Commute U' δ') (hιU : Commute U ι)
    (hιU' : Commute U' ι') (hιδ : ι * δ = δ * ι) (hιδ' : ι' * δ' = δ' * ι')
    (hδ : δ * δ = 0) (hδ' : δ' * δ' = 0) (hf : IsLocalMap U δ ι gr U' δ' ι' gr' s f K)
    {g L : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)}
    (hg : IsLocalMap U' δ' ι' gr' U δ ι gr (-s) g L) {c c' d : ℚ} (hc : c = c' + s) :
    IsUpperCorrectionTerm U δ gr ι c d ↔ IsUpperCorrectionTerm U' δ' gr' ι' c' d := by
  obtain ⟨Φ, hP, h0, hΦ⟩ := exists_homologyMap hU hU' hιU hιU' hιδ hιδ' hδ' hf
  obtain ⟨Ψ, hR, h0', hΨ⟩ := exists_homologyMap hU' hU hιU' hιU hιδ' hιδ hδ hg
  unfold IsUpperCorrectionTerm
  refine iff_of_eq (congrArg (IsGreatest · d) (Set.ext fun q => ⟨?_, ?_⟩))
  · rintro ⟨k, v, hv, hne, hq, rfl⟩
    exact ⟨k + s, Φ v, hP k v hv, (h0 v).not.2 hne, (hΦ v).2 hq, by push_cast; rw [hc]; ring⟩
  · rintro ⟨k, v, hv, hne, hq, rfl⟩
    exact ⟨k + -s, Ψ v, hR k v hv, (h0' v).not.2 hne, (hΨ v).2 hq, by push_cast; rw [hc]; ring⟩

end HeegaardFloer.Involutive.LocalMap
