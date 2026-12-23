import Canon.Lemmas.GarsideBaxter.Artin.Affine.RootClasses
import Canon.Lemmas.GarsideBaxter.Artin.Euler
import Canon.Lemmas.GarsideBaxter.Artin.Interval
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Arcs of simple horizontal roots

A *horizontal system* of an affine Coxeter element `c` is a finite set `Σ` of horizontal roots,
stable under `c`, spanning all positive horizontal roots with nonnegative coefficients, with
Euler form `E f g = [g = f] - [g = c f]`, and such that a subset containing no orbit of `c`
vanishes at a common coordinate of a rotation. Such a subset is independent, and a horizontal
root vanishing there is the sum of an *arc* `e, c e, …, c^k e`.

* `GarsideBaxter.HorizontalSystem`: the data.
* `GarsideBaxter.HorizontalSystem.Proper`: subsets without a whole orbit.
* `GarsideBaxter.HorizontalSystem.eq_zero_of_sum_eq_smul`: they are independent modulo `δ`.
* `GarsideBaxter.HorizontalSystem.exists_arc`: horizontal roots vanishing at a common place are
  arcs.
-/

namespace GarsideBaxter

open Finset

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (l : List B)

/-- The coordinate at `s` of the rotation by `c ^ n` for the Coxeter element `c` of `l`. -/
noncomputable def coordAt (n : ℤ) (s : B) : (B → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj s ∘ₗ M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n)

/-- The simple horizontal roots of the Coxeter element of `l`, with the properties that make
their orbits oriented cycles. -/
structure HorizontalSystem where
  /-- The simple horizontal roots. -/
  simples : Finset (B → ℝ)
  isRoot : ∀ g ∈ simples, IsRoot M g
  nonneg : ∀ g ∈ simples, 0 ≤ g
  defect : ∀ g ∈ simples, eulerForm M l (nullVector M) g = 0
  map_mem : ∀ g ∈ simples, M.titsRepresentation (M.toCoxeterSystem.wordProd l) g ∈ simples
  exists_combination : ∀ a, IsRoot M a → 0 ≤ a → eulerForm M l (nullVector M) a = 0 →
    ∃ b : (B → ℝ) → ℝ, (∀ g, 0 ≤ b g) ∧ a = ∑ g ∈ simples, b g • g
  eulerForm_eq : ∀ f ∈ simples, ∀ g ∈ simples, eulerForm M l f g =
    (if g = f then 1 else 0) -
      if g = M.titsRepresentation (M.toCoxeterSystem.wordProd l) f then 1 else 0
  exists_coordAt : ∀ S ⊆ simples,
    (∀ g ∈ S, ∃ k : ℕ, (M.titsRepresentation (M.toCoxeterSystem.wordProd l))^[k] g ∉ S) →
    ∃ (n : ℤ) (s : B), ∀ g ∈ S, coordAt M l n s g = 0

namespace HorizontalSystem

variable {M l} (H : HorizontalSystem M l)

/-- The action of the Coxeter element. -/
noncomputable abbrev shift (_H : HorizontalSystem M l) : Module.End ℝ (B → ℝ) :=
  M.titsRepresentation (M.toCoxeterSystem.wordProd l)

/-- A set of simples without a whole orbit. -/
def Proper (S : Finset (B → ℝ)) : Prop :=
  S ⊆ H.simples ∧ ∀ g ∈ S, ∃ k : ℕ, H.shift^[k] g ∉ S

/-- A subset of a proper set is proper. -/
theorem Proper.mono {S T : Finset (B → ℝ)} (hT : H.Proper T) (h : S ⊆ T) : H.Proper S :=
  ⟨h.trans hT.1, fun g hg => (hT.2 g (h hg)).imp fun _ hk hk' => hk (h hk')⟩

/-- The simples vanishing at a coordinate of a rotation. -/
noncomputable def zeroSet (n : ℤ) (s : B) : Finset (B → ℝ) :=
  H.simples.filter fun g => coordAt M l n s g = 0

/-- The iterated shift of a simple is simple. -/
theorem iterate_mem {g : B → ℝ} (hg : g ∈ H.simples) (k : ℕ) : H.shift^[k] g ∈ H.simples := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact H.map_mem _ ih

/-- The shift is injective. -/
theorem shift_injective : Function.Injective H.shift := fun x y h => by
  rw [← M.titsRepresentation.inv_self_apply (M.toCoxeterSystem.wordProd l) x, h,
    Representation.inv_self_apply]

/-- A simple pairs from the left with a combination of simples by two coefficients. -/
theorem eulerForm_sum_right {T : Finset (B → ℝ)} (hT : T ⊆ H.simples) (b : (B → ℝ) → ℝ)
    {f : B → ℝ} (hf : f ∈ H.simples) :
    eulerForm M l f (∑ g ∈ T, b g • g) =
      (if f ∈ T then b f else 0) - if H.shift f ∈ T then b (H.shift f) else 0 := by
  rw [map_sum, ← Finset.sum_ite_eq' T f b, ← Finset.sum_ite_eq' T (H.shift f) b,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [map_smul, smul_eq_mul, H.eulerForm_eq f hf g (hT hg)]
  split_ifs <;> simp

/-- A simple pairs from the right with a combination of simples by two coefficients. -/
theorem eulerForm_sum_left {T : Finset (B → ℝ)} (hT : T ⊆ H.simples) (b : (B → ℝ) → ℝ)
    {f g : B → ℝ} (hf : f ∈ H.simples) (hgf : H.shift g = f) :
    eulerForm M l (∑ h ∈ T, b h • h) f =
      (if f ∈ T then b f else 0) - if g ∈ T then b g else 0 := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← Finset.sum_ite_eq' T f b, ← Finset.sum_ite_eq' T g b, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [H.eulerForm_eq h (hT hh) f hf]
  have e1 : (f = H.shift h) ↔ h = g := ⟨fun e => H.shift_injective (e.symm.trans hgf.symm),
    fun e => e ▸ hgf.symm⟩
  simp only [e1, eq_comm (a := f) (b := h)]
  split_ifs <;> simp

/-- Every simple is the shift of one. -/
theorem exists_shift_eq {f : B → ℝ} (hf : f ∈ H.simples) : ∃ g ∈ H.simples, H.shift g = f := by
  have := Finset.surj_on_of_inj_on_of_card_le (s := H.simples) (t := H.simples)
    (fun g _ => H.shift g) H.map_mem (fun _ _ _ _ h => H.shift_injective h) le_rfl f hf
  obtain ⟨g, hg, h⟩ := this
  exact ⟨g, hg, h.symm⟩

/-- A power of the Coxeter element carries simples to simples. -/
theorem zpow_mem {g : B → ℝ} (hg : g ∈ H.simples) (n : ℤ) :
    M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n) g ∈ H.simples := by
  induction n using Int.induction_on with
  | zero => simpa using hg
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, map_mul]
    exact H.map_mem _ ih
  | pred i ih =>
    obtain ⟨h, hh, he⟩ := H.exists_shift_eq ih
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, map_mul, Module.End.mul_apply, ← he,
      Representation.inv_self_apply]
    exact hh

/-- The simples have nonnegative coordinates in every rotation. -/
theorem coordAt_nonneg {g : B → ℝ} (hg : g ∈ H.simples) (n : ℤ) (s : B) :
    0 ≤ coordAt M l n s g :=
  H.nonneg _ (H.zpow_mem hg n) s

variable (hmem : ∀ b, b ∈ l)

include hmem in
/-- The radical vector pairs from both sides with a simple to zero. -/
theorem eulerForm_simple_nullVector {g : B → ℝ} (hg : g ∈ H.simples) :
    eulerForm M l g (nullVector M) = 0 := by
  have := eulerForm_add_flip M hmem g (nullVector M)
  rw [H.defect g hg, cartanForm_nullVector_right] at this
  linarith

include hmem in
/-- A proper set is linearly independent modulo the radical. -/
theorem eq_zero_of_sum_eq_smul {T : Finset (B → ℝ)} (hT : H.Proper T) {b : (B → ℝ) → ℝ} {t : ℝ}
    (h : ∑ g ∈ T, b g • g = t • nullVector M) : ∀ g ∈ T, b g = 0 := by
  have step : ∀ f ∈ H.simples, (if f ∈ T then b f else 0) =
      if H.shift f ∈ T then b (H.shift f) else 0 := fun f hf => by
    have := H.eulerForm_sum_right hT.1 b hf
    rw [h, map_smul, H.eulerForm_simple_nullVector hmem hf, smul_zero] at this
    linarith
  intro g hg
  obtain ⟨k, hk⟩ := hT.2 g hg
  have iter : ∀ j : ℕ, (if g ∈ T then b g else 0) =
      if H.shift^[j] g ∈ T then b (H.shift^[j] g) else 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [ih, step _ (H.iterate_mem (hT.1 hg) j), Function.iterate_succ_apply']
  simpa [hg, hk] using iter k

include hmem in
/-- In a proper set the coefficients of a combination are unique. -/
theorem eq_of_sum_eq {T : Finset (B → ℝ)} (hT : H.Proper T) {b b' : (B → ℝ) → ℝ}
    (h : ∑ g ∈ T, b g • g = ∑ g ∈ T, b' g • g) : ∀ g ∈ T, b g = b' g := fun g hg => by
  have := H.eq_zero_of_sum_eq_smul hmem hT (b := b - b') (t := 0)
    (by simp [sub_smul, Finset.sum_sub_distrib, h]) g hg
  exact sub_eq_zero.1 this

variable (hM : M.IsIrreducibleAffine) (hl : l.Nodup)

include hM hl hmem in
/-- A vector fixed by the Coxeter element is a multiple of the radical vector. -/
theorem eq_smul_nullVector_of_shift_eq {x : B → ℝ} (hx : H.shift x = x) :
    ∃ t : ℝ, x = t • nullVector M := by
  refine (cartanForm_self_eq_zero_iff hM).1 ?_
  rw [← eulerForm_sub_coxeter hl hmem x x, show M.titsRepresentation _ x = x from hx, sub_self,
    map_zero]

include hM hl hmem in
/-- The simples vanishing at a coordinate of a rotation form a proper set. -/
theorem proper_zeroSet (n : ℤ) (s : B) : H.Proper (H.zeroSet n s) := by
  refine ⟨Finset.filter_subset _ _, fun g hg => ?_⟩
  by_contra hall
  push Not at hall
  have hgS := (Finset.mem_filter.1 hg).1
  have hfin : (Set.range fun k : ℕ => H.shift^[k] g).Finite :=
    H.simples.finite_toSet.subset (Set.range_subset_iff.2 (H.iterate_mem hgS))
  let O := hfin.toFinset
  have hmap : O.image H.shift = O := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun x hx => ?_)
      (Finset.card_image_of_injective O H.shift_injective).ge
    obtain ⟨k, rfl⟩ := hfin.mem_toFinset.1 hx
    exact hfin.mem_toFinset.2 ⟨k + 1, Function.iterate_succ_apply' _ _ _⟩
  have hOz : ∀ x ∈ O, x ∈ H.zeroSet n s := fun x hx => by
    obtain ⟨k, rfl⟩ := hfin.mem_toFinset.1 hx
    exact hall k
  have hfix : H.shift (∑ x ∈ O, x) = ∑ x ∈ O, x := by
    rw [map_sum]
    conv_rhs => rw [← hmap]
    rw [Finset.sum_image (fun _ _ _ _ h => H.shift_injective h)]
  obtain ⟨t, ht⟩ := H.eq_smul_nullVector_of_shift_eq hmem hM hl hfix
  have hzero : coordAt M l n s (∑ x ∈ O, x) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun x hx => (Finset.mem_filter.1 (hOz x hx)).2
  rw [ht, map_smul] at hzero
  simp only [coordAt, LinearMap.coe_comp, Function.comp_apply, titsRepresentation_nullVector,
    LinearMap.proj_apply, smul_eq_mul, mul_eq_zero, (nullVector_pos hM s).ne', or_false] at hzero
  have hgO : g ∈ O := hfin.mem_toFinset.2 ⟨0, rfl⟩
  have hpos : 0 < (∑ r, g r) := by
    refine Finset.sum_pos' (fun r _ => H.nonneg g hgS r) ?_
    by_contra! hle
    exact (H.isRoot g hgS).not_nonpos (H.nonneg g hgS) fun r => hle r (Finset.mem_univ r)
  have hsum : (∑ r, g r) ≤ ∑ r, (∑ x ∈ O, x) r := by
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.sum_apply]
    exact Finset.single_le_sum (f := fun x => x r)
      (fun x hx => H.nonneg x ((Finset.mem_filter.1 (hOz x hx)).1) r) hgO
  rw [ht, hzero] at hsum
  simp at hsum
  linarith

include hM in
/-- Finitely many roots vanish at a coordinate of a rotation. -/
theorem finite_roots_coordAt (n : ℤ) (s : B) :
    {a | IsRoot M a ∧ coordAt M l n s a = 0}.Finite := by
  refine Set.Finite.of_finite_image (f := M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n))
    ((finite_setOf_isRoot_supported hM (T := {s}ᶜ)
      (fun h => Set.eq_univ_iff_forall.1 h s rfl)).subset ?_) fun x _ y _ h => ?_
  · rintro _ ⟨a, ⟨ha, h0⟩, rfl⟩
    refine ⟨ha.apply _, fun r hr => ?_⟩
    rw [Set.mem_compl_iff, not_not, Set.mem_singleton_iff] at hr
    exact hr ▸ h0
  · rw [← M.titsRepresentation.inv_self_apply (M.toCoxeterSystem.wordProd l ^ n) x, h,
      Representation.inv_self_apply]

/-- A positive horizontal root vanishing at a coordinate of a rotation is a nonnegative
combination of the simples vanishing there. -/
theorem exists_combination_zeroSet {n : ℤ} {s : B} {a : B → ℝ} (ha : IsRoot M a) (ha0 : 0 ≤ a)
    (had : eulerForm M l (nullVector M) a = 0)
    (hz : coordAt M l n s a = 0) :
    ∃ b : (B → ℝ) → ℝ, (∀ g, 0 ≤ b g) ∧ a = ∑ g ∈ H.zeroSet n s, b g • g := by
  obtain ⟨b, hb, hab⟩ := H.exists_combination a ha ha0 had
  refine ⟨b, hb, hab.trans (Finset.sum_filter_of_ne fun g hg hne => ?_).symm⟩
  rw [hab, map_sum] at hz
  have := (Finset.sum_eq_zero_iff_of_nonneg fun g hg => ?_).1 hz g hg
  · rw [map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left fun h => hne (by rw [h, zero_smul])
  · rw [map_smul]
    exact mul_nonneg (hb g) (H.coordAt_nonneg hg n s)

/-- The arc of `k + 1` simples starting at `e`. -/
noncomputable def arc (e : B → ℝ) (k : ℕ) : Finset (B → ℝ) :=
  (Finset.range (k + 1)).image fun i => H.shift^[i] e

/-- An arc starts at its first simple. -/
theorem self_mem_arc (e : B → ℝ) (k : ℕ) : e ∈ H.arc e k :=
  Finset.mem_image.2 ⟨0, by simp, rfl⟩

/-- An arc of one simple. -/
theorem arc_zero (e : B → ℝ) : H.arc e 0 = {e} := by simp [arc]

/-- An arc prolonged at its end. -/
theorem arc_succ (e : B → ℝ) (k : ℕ) :
    H.arc e (k + 1) = insert (H.shift^[k + 1] e) (H.arc e k) := by
  rw [arc, Finset.range_add_one, Finset.image_insert]
  rfl

/-- An arc prolonged at its start. -/
theorem arc_succ' (e : B → ℝ) (k : ℕ) :
    H.arc e (k + 1) = insert e (H.arc (H.shift e) k) := by
  ext x
  simp only [arc, Finset.mem_image, Finset.mem_insert, Finset.mem_range]
  constructor
  · rintro ⟨_ | i, hi, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, by omega, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨i + 1, by omega, rfl⟩

/-- An arc whose end shifts to its start contains the orbit of its start. -/
theorem iterate_mem_arc {e : B → ℝ} {k : ℕ} (hwrap : H.shift^[k + 1] e = e) (j : ℕ) :
    H.shift^[j] e ∈ H.arc e k := by
  induction j with
  | zero => exact H.self_mem_arc e k
  | succ j ih =>
    obtain ⟨i, hi, h⟩ := Finset.mem_image.1 ih
    rw [Function.iterate_succ_apply', ← h, ← Function.iterate_succ_apply' (f := H.shift)]
    rcases (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).lt_or_eq with h' | h'
    · exact Finset.mem_image.2 ⟨i + 1, by simpa using h', rfl⟩
    · rw [h', hwrap]
      exact H.self_mem_arc e k

/-- The sum of the simples of an arc. -/
noncomputable def arcSum (e : B → ℝ) (k : ℕ) : B → ℝ := ∑ x ∈ H.arc e k, x

include hM hl hmem in
/-- A positive horizontal root vanishing at a coordinate of a rotation is the sum of an arc of
simples vanishing there. -/
theorem exists_arc {n : ℤ} {s : B} {a : B → ℝ} (ha : IsRoot M a) (ha0 : 0 ≤ a)
    (had : eulerForm M l (nullVector M) a = 0)
    (hz : coordAt M l n s a = 0) :
    ∃ e k, H.arc e k ⊆ H.zeroSet n s ∧ a = H.arcSum e k := by
  set T := H.zeroSet n s with hTdef
  have hT := H.proper_zeroSet hmem hM hl n s
  set R := {x | IsRoot M x ∧ 0 ≤ x ∧ eulerForm M l (nullVector M) x = 0 ∧
    coordAt M l n s x = 0} with hR
  have hRfin : R.Finite := (finite_roots_coordAt hM n s).subset fun x hx => ⟨hx.1, hx.2.2.2⟩
  suffices key : ∀ (m : ℕ) (a : B → ℝ), a ∈ R → (hRfin.toFinset.filter
      fun y => ∑ r, y r < ∑ r, a r).card = m → ∃ e k, H.arc e k ⊆ T ∧ a = H.arcSum e k from
    key _ a ⟨ha, ha0, had, hz⟩ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
  rintro a ⟨ha, ha0, had, hz⟩ rfl
  obtain ⟨b, hb, hab⟩ := H.exists_combination_zeroSet ha ha0 had hz
  obtain ⟨g, hg, hgpos⟩ : ∃ g ∈ T, 0 < cartanForm M a g := by
    by_contra! h
    have h2 := ha.cartanForm_self
    rw [← hTdef] at hab
    have : cartanForm M a a = ∑ g ∈ T, b g * cartanForm M a g := by
      conv_lhs => arg 2; rw [hab]
      simp [map_sum, smul_eq_mul]
    linarith [Finset.sum_nonpos fun g hg => mul_nonpos_of_nonneg_of_nonpos (hb g) (h g hg)]
  obtain ⟨hgS, hgz⟩ := Finset.mem_filter.1 hg
  have hgroot := H.isRoot g hgS
  set a' := a - cartanForm M a g • g with ha'
  have ha'root : IsRoot M a' := by
    have h := ha.apply (reflectionOf M g)
    rwa [titsRepresentation_reflectionOf hgroot, rootReflection_apply, cartanForm_comm] at h
  have had' : eulerForm M l (nullVector M) a' = 0 := by simp [ha', had, H.defect g hgS]
  have hz' : coordAt M l n s a' = 0 := by simp [ha', hz, hgz]
  rcases ha'root.nonneg_or_nonpos with hp | hn
  · -- a shorter root: prolong its arc by `g`
    have hlt : ∑ r, a' r < ∑ r, a r := by
      simp only [ha', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      have : 0 < ∑ r, g r := Finset.sum_pos' (fun r _ => H.nonneg g hgS r) (by
        by_contra! hle
        exact hgroot.not_nonpos (H.nonneg g hgS) fun r => hle r (Finset.mem_univ r))
      linarith [mul_pos hgpos this]
    have hsubset : (hRfin.toFinset.filter fun y => ∑ r, y r < ∑ r, a' r) ⊆
        hRfin.toFinset.filter fun y => ∑ r, y r < ∑ r, a r := fun y hy => Finset.mem_filter.2
      ⟨(Finset.mem_filter.1 hy).1, (Finset.mem_filter.1 hy).2.trans hlt⟩
    obtain ⟨e, k, hsub, hsum⟩ := ih _ (Finset.card_lt_card ((Finset.ssubset_iff_of_subset
      hsubset).2
      ⟨a', Finset.mem_filter.2 ⟨hRfin.mem_toFinset.2 ⟨ha'root, hp, had', hz'⟩, hlt⟩,
        fun h => lt_irrefl _ (Finset.mem_filter.1 h).2⟩)) a'
      ⟨ha'root, hp, had', hz'⟩ rfl
    -- the coefficient of `g`
    have hA : cartanForm M a' g = -cartanForm M a g := by
      simp [ha', hgroot.cartanForm_self]; ring
    obtain ⟨p, hp', hpg⟩ := H.exists_shift_eq hgS
    have hE : cartanForm M a' g = 2 * (if g ∈ H.arc e k then 1 else 0) -
        (if p ∈ H.arc e k then 1 else 0) - if H.shift g ∈ H.arc e k then 1 else 0 := by
      have h1 := eulerForm_add_flip M hmem a' g
      have h2 := H.eulerForm_sum_right (hsub.trans hT.1) (fun _ => (1 : ℝ)) hgS
      have h3 := H.eulerForm_sum_left (hsub.trans hT.1) (fun _ => (1 : ℝ)) hgS hpg
      simp only [one_smul] at h2 h3
      rw [← arcSum, ← hsum] at h2 h3
      linarith
    have hgA : g ∉ H.arc e k := fun hin => by
      rw [hA, if_pos hin] at hE
      split_ifs at hE <;> linarith
    have hinsert : insert g (H.arc e k) ⊆ T := Finset.insert_subset hg hsub
    have hnotboth : ¬(p ∈ H.arc e k ∧ H.shift g ∈ H.arc e k) := by
      rintro ⟨hpA, hsA⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hpA
      obtain ⟨j, hj, hjs⟩ := Finset.mem_image.1 hsA
      have hik : i = k := by
        by_contra hne
        exact hgA (Finset.mem_image.2 ⟨i + 1, by simp only [Finset.mem_range] at *; omega,
          by rw [Function.iterate_succ_apply', hpg]⟩)
      have hj0 : j = 0 := by
        by_contra hne
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        rw [Function.iterate_succ_apply'] at hjs
        exact hgA (Finset.mem_image.2 ⟨j, by simp only [Finset.mem_range] at *; omega,
          H.shift_injective hjs⟩)
      subst hik hj0
      have hwrap : H.shift^[i + 1 + 1] e = e := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hpg]
        exact hjs.symm
      obtain ⟨q, hq⟩ := hT.2 e (hsub (H.self_mem_arc e i))
      refine hq (hinsert ?_)
      have := H.iterate_mem_arc hwrap q
      rwa [H.arc_succ, Function.iterate_succ_apply', hpg] at this
    have hone : cartanForm M a g = 1 ∧ (p ∈ H.arc e k ∨ H.shift g ∈ H.arc e k) := by
      rw [hA, if_neg hgA] at hE
      split_ifs at hE with h1 h2 h3
      · exact absurd ⟨h1, h2⟩ hnotboth
      · exact ⟨by linarith, Or.inl h1⟩
      · exact ⟨by linarith, Or.inr h3⟩
      · linarith
    have haeq : a = g + H.arcSum e k := by
      rw [← hsum, ha', hone.1, one_smul, add_sub_cancel]
    rcases hone.2 with hpA | hsA
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hpA
      have hik : i = k := by
        by_contra hne
        exact hgA (Finset.mem_image.2 ⟨i + 1, by simp only [Finset.mem_range] at *; omega,
          by rw [Function.iterate_succ_apply', hpg]⟩)
      subst hik
      have harc : H.arc e (i + 1) = insert g (H.arc e i) := by
        rw [H.arc_succ, Function.iterate_succ_apply', hpg]
      exact ⟨e, i + 1, harc ▸ hinsert, by
        rw [haeq, arcSum, arcSum, harc, Finset.sum_insert hgA]⟩
    · obtain ⟨j, hj, hjs⟩ := Finset.mem_image.1 hsA
      have hj0 : j = 0 := by
        by_contra hne
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        rw [Function.iterate_succ_apply'] at hjs
        exact hgA (Finset.mem_image.2 ⟨j, by simp only [Finset.mem_range] at *; omega,
          H.shift_injective hjs⟩)
      subst hj0
      have he : H.shift g = e := hjs.symm
      have harc : H.arc g (k + 1) = insert g (H.arc e k) := by rw [H.arc_succ', he]
      exact ⟨g, k + 1, harc ▸ hinsert, by
        rw [haeq, arcSum, arcSum, harc, Finset.sum_insert hgA]⟩
  · -- the root is `g` itself
    refine ⟨g, 0, by simpa [arc_zero] using hg, ?_⟩
    obtain ⟨b', hb', hab'⟩ := H.exists_combination_zeroSet (n := n) (s := s) ha'root.neg
      (neg_nonneg.2 hn) (by simp [had']) (by simp [hz'])
    have key : ∀ f ∈ T, b f + b' f = if f = g then cartanForm M a g else 0 := by
      refine H.eq_of_sum_eq hmem hT ?_
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq']
      rw [if_pos hg, ← hTdef, ← hab, ← hab', ha']
      abel
    have hag : a = b g • g := by
      refine hab.trans (Finset.sum_eq_single_of_mem g hg fun f hf hfg => ?_)
      have := key f hf
      rw [if_neg hfg] at this
      have := hb f
      have := hb' f
      rw [show b f = 0 by linarith, zero_smul]
    rcases hgroot.eq_or_eq_neg_of_smul ha (c := b g) hag with h | h
    · simpa [arcSum, arc_zero] using h
    · exact absurd (h ▸ ha0) fun hneg => hgroot.not_nonpos (H.nonneg g hgS) (neg_nonneg.1 hneg)

end HorizontalSystem

end GarsideBaxter
