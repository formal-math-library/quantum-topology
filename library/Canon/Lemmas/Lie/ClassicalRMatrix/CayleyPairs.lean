import Canon.Lemmas.Lie.ClassicalRMatrix.Operator
import Canon.Lemmas.Lie.ClassicalRMatrix.StandardPosition
import Canon.Lemmas.Lie.ClassicalRMatrix.Transport

/-!
# The Cayley transform of an operator on root vectors

An operator `f` gives the pairs `(f y, f y - y)`. For the Cayley equations they form a subalgebra
of `L × L` isotropic for the difference of the Killing forms. On a sum of root spaces where `f` is
unipotent they are the graph of a nilpotent Lie homomorphism, and this homomorphism sends a root
vector to zero or to a root vector of a root of the same length, in an injective way.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsUnipotentOn.exists_root`: root vectors go to root vectors.
-/

noncomputable section

open Module Module.End LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {K g : Type*} [Field K] [LieRing g] [LieAlgebra K g]

/-- The pairs `(f y, f y - y)`. -/
def IsPair (f : Module.End K g) (u v : g) : Prop :=
  ∃ y, f y = u ∧ f y - y = v

namespace IsPair

variable {f : Module.End K g} {u v u' v' : g}

theorem zero (f : Module.End K g) : IsPair f 0 0 := ⟨0, by simp, by simp⟩

theorem add (h : IsPair f u v) (h' : IsPair f u' v') : IsPair f (u + u') (v + v') := by
  obtain ⟨y, rfl, rfl⟩ := h
  obtain ⟨y', rfl, rfl⟩ := h'
  exact ⟨y + y', map_add f y y', by rw [map_add]; abel⟩

theorem smul (c : K) (h : IsPair f u v) : IsPair f (c • u) (c • v) := by
  obtain ⟨y, rfl, rfl⟩ := h
  exact ⟨c • y, map_smul f c y, by rw [map_smul, smul_sub]⟩

theorem neg (h : IsPair f u v) : IsPair f (-u) (-v) := by
  simpa using h.smul (-1 : K)

/-- The pairs of the opposite operator are the reversed pairs. -/
theorem one_sub_iff : IsPair (1 - f) u v ↔ IsPair f v u := by
  constructor
  · rintro ⟨y, hy, hy'⟩
    refine ⟨-y, ?_, ?_⟩
    · rw [map_neg, ← hy', LinearMap.sub_apply, Module.End.one_apply]; abel
    · rw [map_neg, ← hy, LinearMap.sub_apply, Module.End.one_apply]; abel
  · rintro ⟨y, hy, hy'⟩
    refine ⟨-y, ?_, ?_⟩
    · rw [LinearMap.sub_apply, Module.End.one_apply, map_neg, ← hy']; abel
    · rw [LinearMap.sub_apply, Module.End.one_apply, map_neg, ← hy]; abel

variable {B : LinearMap.BilinForm K g}

/-- The pairs form a subalgebra. -/
theorem lie (hf : IsCayley B f) (h : IsPair f u v) (h' : IsPair f u' v') :
    IsPair f ⁅u, u'⁆ ⁅v, v'⁆ := by
  obtain ⟨y, rfl, rfl⟩ := h
  obtain ⟨y', rfl, rfl⟩ := h'
  refine ⟨⁅f y, y'⁆ + ⁅y, f y'⁆ - ⁅y, y'⁆, (hf.lie_map y y').symm, ?_⟩
  rw [← hf.lie_map, sub_lie, lie_sub, lie_sub]
  abel

/-- The pairs are isotropic for the difference of the forms. -/
theorem form (hf : IsCayley B f) (h : IsPair f u v) (h' : IsPair f u' v') : B u u' = B v v' := by
  obtain ⟨y, rfl, rfl⟩ := h
  obtain ⟨y', rfl, rfl⟩ := h'
  simp only [map_sub, LinearMap.sub_apply]
  linear_combination hf.form_map y y'

end IsPair

variable [CharZero K] [FiniteDimensional K g] [IsKilling K g] {H : LieSubalgebra K g}
  [H.IsCartanSubalgebra] [IsTriangularizable K H g]

omit [CharZero K] [IsTriangularizable K H g] in
/-- The Killing form with the element of a form in the Cartan subalgebra evaluates the form. -/
theorem killingForm_cartanEquivDual_symm (μ : Dual K H) (t : H) :
    killingForm K g ((cartanEquivDual H).symm μ : g) t = μ t :=
  LinearMap.congr_fun ((cartanEquivDual H).apply_symm_apply μ) t

/-- Two roots of equal length with product half twice it are equal. -/
theorem root_eq_of_inner_eq {α β : H.root}
    (h₁ : (rootSystem H).root β ((cartanEquivDual H).symm ((rootSystem H).root α)) =
      (rootSystem H).root α ((cartanEquivDual H).symm ((rootSystem H).root α)))
    (h₂ : (rootSystem H).root α ((cartanEquivDual H).symm ((rootSystem H).root β)) =
      (rootSystem H).root β ((cartanEquivDual H).symm ((rootSystem H).root β))) : α = β := by
  have key : ∀ a b : H.root,
      (rootSystem H).root b ((cartanEquivDual H).symm ((rootSystem H).root a)) =
        (rootSystem H).root a ((cartanEquivDual H).symm ((rootSystem H).root a)) →
      (rootSystem H).pairing b a = 2 := by
    intro a b h
    have h2 : (rootSystem H).pairing b a = (rootSystem H).root b (coroot a.1) := rfl
    have h0 : (rootSystem H).root a ((cartanEquivDual H).symm ((rootSystem H).root a)) ≠ 0 :=
      root_apply_cartanEquivDual_symm_ne_zero (H.isNonZero_coe_root a)
    rw [h2, coroot, ← Nat.cast_smul_eq_nsmul K, smul_smul, map_smul, smul_eq_mul]
    change ((2 : ℕ) : K) *
      ((rootSystem H).root a ((cartanEquivDual H).symm ((rootSystem H).root a)))⁻¹ *
      (rootSystem H).root b ((cartanEquivDual H).symm ((rootSystem H).root a)) = 2
    rw [h]
    push_cast
    field_simp
  exact ((rootSystem H).pairing_two_two_iff α β).mp ⟨key β α h₂, key α β h₁⟩

/-- The sum of the root spaces of a set of roots. -/
def rootsSpan (P : Set H.root) : Submodule K g :=
  ⨆ β : P, (rootSpace H β.1.1).toSubmodule

omit [CharZero K] [IsKilling K g] [IsTriangularizable K H g] in
theorem rootSpace_le_rootsSpan {P : Set H.root} {β : H.root} (h : β ∈ P) :
    (rootSpace H β.1).toSubmodule ≤ rootsSpan P :=
  le_iSup (fun β : P ↦ (rootSpace H β.1.1).toSubmodule) ⟨β, h⟩

/-- A set of roots closed under sums and without opposite roots, with `f` unipotent on the sum of
the root spaces. -/
structure IsUnipotentOn (f : Module.End K g) (P : Set H.root) : Prop where
  map_mem : ∀ x ∈ rootsSpan P, f x ∈ rootsSpan P
  map_cartan : ∀ x ∈ H, f x ∈ H
  le : rootsSpan P ≤ f.maxGenEigenspace 1
  root_add_mem : ∀ {i j k : H.root}, i ∈ P → j ∈ P → (k.1 : H → K) = i.1 + j.1 → k ∈ P
  root_add_ne_zero : ∀ {i j : H.root}, i ∈ P → j ∈ P → (i.1 : H → K) + j.1 ≠ 0

namespace IsUnipotentOn

variable {f : Module.End K g} {P : Set H.root} (hu : IsUnipotentOn f P)
include hu

omit [CharZero K] [IsKilling K g] [IsTriangularizable K H g] in
theorem eq_zero_of_map_eq_zero {x : g} (hx : x ∈ rootsSpan P) (h : f x = 0) : x = 0 := by
  have h1 := hu.le hx
  have h0 : x ∈ f.maxGenEigenspace 0 :=
    eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr (by simp [h]))
  exact Submodule.disjoint_def.mp
    (f.disjoint_genEigenspace (one_ne_zero : (1 : K) ≠ 0) ⊤ ⊤) x h1 h0

omit [CharZero K] [IsKilling K g] [IsTriangularizable K H g] in
theorem exists_preimage {x : g} (hx : x ∈ rootsSpan P) : ∃ y ∈ rootsSpan P, f y = x := by
  have hinj : Function.Injective (f.restrict hu.map_mem) := (injective_iff_map_eq_zero _).mpr
    fun z hz ↦ Subtype.ext (hu.eq_zero_of_map_eq_zero z.2 (congrArg Subtype.val hz))
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hinj ⟨x, hx⟩
  exact ⟨y, y.2, congrArg Subtype.val hy⟩

omit [CharZero K] [IsKilling K g] [IsTriangularizable K H g] in
theorem exists_pair {u : g} (h : u ∈ rootsSpan P) : ∃ v ∈ rootsSpan P, IsPair f u v := by
  obtain ⟨y, hy, rfl⟩ := hu.exists_preimage h
  exact ⟨f y - y, sub_mem (hu.map_mem y hy) hy, y, rfl, rfl⟩

omit [CharZero K] [IsKilling K g] [IsTriangularizable K H g] in
theorem pair_unique {u v v' : g} (hv : v ∈ rootsSpan P) (hv' : v' ∈ rootsSpan P)
    (h : IsPair f u v) (h' : IsPair f u v') : v = v' := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨y', hy', rfl⟩ := h'
  have hmem : y - y' ∈ rootsSpan P := by
    have := sub_mem hv' hv
    rwa [hy, hy', sub_sub_sub_cancel_left] at this
  have h0 := hu.eq_zero_of_map_eq_zero hmem (by rw [map_sub, hy, hy', sub_self])
  rw [sub_eq_zero.mp h0]

omit [CharZero K] [IsKilling K g] [IsTriangularizable K H g] in
/-- The span is closed under brackets. -/
theorem lie_mem {x y : g} (hx : x ∈ rootsSpan P) (hy : y ∈ rootsSpan P) :
    ⁅x, y⁆ ∈ rootsSpan P := by
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb => rw [add_lie]; exact add_mem ha hb
  | mem i a ha =>
    induction hy using Submodule.iSup_induction' with
    | zero => simp
    | add c d _ _ hc hd => rw [lie_add]; exact add_mem hc hd
    | mem j c hc =>
      have hmem := lie_mem_genWeightSpace_of_mem_genWeightSpace ha hc
      by_cases hbot : LieModule.genWeightSpace g ((i.1.1 : H → K) + (j.1.1 : H → K)) = ⊥
      · rw [show ⁅a, c⁆ = 0 by
          have := hmem
          rw [hbot] at this
          simpa using this]
        exact zero_mem _
      · let χ : Weight K H g := ⟨_, hbot⟩
        have hχ : χ.IsNonZero := hu.root_add_ne_zero i.2 j.2
        let k : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
        exact rootSpace_le_rootsSpan (hu.root_add_mem (k := k) i.2 j.2 rfl) hmem

omit hu in
theorem lie_cartan_mem {x : g} {t : H} (hx : x ∈ rootsSpan P) :
    ⁅(t : g), x⁆ ∈ rootsSpan P := by
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
  | mem i a ha =>
    rw [show ⁅(t : g), a⁆ = i.1.1 t • a from lie_eq_smul_of_mem_rootSpace ha t]
    exact Submodule.smul_mem _ _ (rootSpace_le_rootsSpan i.2 ha)

/-- A root vector goes to zero or to a root vector, and the elements of the two roots in the Cartan
subalgebra form a pair. -/
theorem exists_root (hf : IsCayley (killingForm K g) f) {α : H.root} {u v : g}
    (hu' : u ∈ rootSpace H α.1) (hv : v ∈ rootsSpan P) (h : IsPair f u v)
    (hv0 : v ≠ 0) :
    ∃ β ∈ P, v ∈ rootSpace H β.1 ∧
      IsPair f ((cartanEquivDual H).symm ((rootSystem H).root α) : g)
        ((cartanEquivDual H).symm ((rootSystem H).root β) : g) := by
  classical
  -- the pairs of the Cartan subalgebra act on the two components by the same value
  let s : H → H := fun t ↦ ⟨f (t : g) - t, sub_mem (hu.map_cartan t t.2) t.2⟩
  have hact : ∀ t : H, ⁅(s t : g), v⁆ = α.1 ⟨f (t : g), hu.map_cartan t t.2⟩ • v := by
    intro t
    have h1 : IsPair f ⁅f (t : g), u⁆ ⁅(s t : g), v⁆ := IsPair.lie hf ⟨t, rfl, rfl⟩ h
    rw [show ⁅f (t : g), u⁆ = α.1 ⟨f (t : g), hu.map_cartan t t.2⟩ • u from
      lie_eq_smul_of_mem_rootSpace hu' ⟨f (t : g), hu.map_cartan t t.2⟩] at h1
    exact hu.pair_unique (lie_cartan_mem hv) (Submodule.smul_mem _ _ hv) h1 (h.smul _)
  -- split `v` into root vectors
  obtain ⟨w, hw, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hv
  have hind : iSupIndep fun β : P ↦ (rootSpace H β.1.1).toSubmodule :=
    (LieSubmodule.iSupIndep_toSubmodule.mpr (LieModule.iSupIndep_genWeightSpace' K H g)).comp
      (f := fun β : P ↦ β.1.1) (fun β γ e ↦ Subtype.ext (Subtype.ext e))
  have hweight : ∀ β ∈ w.support, ∀ t : H,
      β.1.1 (s t) = α.1 ⟨f (t : g), hu.map_cartan t t.2⟩ := by
    intro β hβ t
    have h1 := hact t
    rw [← hsum, Finsupp.sum, lie_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl (fun γ _ ↦ by
        rw [show ⁅(s t : g), w γ⁆ = γ.1.1 (s t) • w γ from
          lie_eq_smul_of_mem_rootSpace (hw γ) (s t), ← sub_smul])] at h1
    have h2 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind w.support _
      (fun γ _ ↦ Submodule.smul_mem _ _ (hw γ)) h1 β hβ
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (Finsupp.mem_support_iff.mp hβ))
  -- each of these roots gives a pair in the Cartan subalgebra
  set a := (cartanEquivDual H).symm ((rootSystem H).root α)
  have hpair : ∀ β ∈ w.support,
      IsPair f (a : g) ((cartanEquivDual H).symm ((rootSystem H).root β.1) : g) := by
    intro β hβ
    set b := (cartanEquivDual H).symm ((rootSystem H).root β.1)
    let d : H := a - b
    have hd : (⟨f (d : g), hu.map_cartan d d.2⟩ : H) = a := by
      refine (cartanEquivDual H).injective (LinearMap.ext fun t ↦ ?_)
      change killingForm K g (f ((a : g) - b)) t = killingForm K g (a : g) t
      have h1 : killingForm K g (b : g) (f (t : g) - t) = killingForm K g (a : g) (f (t : g)) := by
        rw [killingForm_cartanEquivDual_symm _ (s t),
          killingForm_cartanEquivDual_symm _ ⟨f (t : g), hu.map_cartan t t.2⟩]
        exact hweight β hβ t
      rw [map_sub] at h1
      rw [map_sub, map_sub, LinearMap.sub_apply]
      linear_combination h1 + hf.form_map (a : g) t - hf.form_map (b : g) t
    refine ⟨(d : g), congrArg Subtype.val hd, ?_⟩
    rw [show f (d : g) = a from congrArg Subtype.val hd]
    exact sub_sub_cancel (a : g) b
  -- one root only
  have hsub : ∀ β ∈ w.support, ∀ γ ∈ w.support, β = γ := by
    intro β hβ γ hγ
    have e1 := IsPair.form hf (hpair β hβ) (hpair β hβ)
    have e2 := IsPair.form hf (hpair β hβ) (hpair γ hγ)
    have e3 := IsPair.form hf (hpair γ hγ) (hpair γ hγ)
    have e4 := IsPair.form hf (hpair γ hγ) (hpair β hβ)
    simp only [killingForm_cartanEquivDual_symm] at e1 e2 e3 e4
    exact Subtype.ext (root_eq_of_inner_eq (e4.symm.trans e1) (e2.symm.trans e3))
  obtain ⟨β, hβ⟩ : w.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
    rintro rfl
    exact hv0 (by rw [← hsum, Finsupp.sum_zero_index])
  have hv' : v = w β := by
    rw [← hsum, Finsupp.sum, Finset.sum_eq_single β
      (fun γ hγ hne ↦ absurd (hsub γ hγ β hβ) hne) (fun h ↦ absurd hβ h)]
  exact ⟨β.1, β.2, hv' ▸ hw β, hpair β hβ⟩

omit hu in
/-- Two roots with a common partner are equal. -/
theorem left_unique (hf : IsCayley (killingForm K g) f) {α α' β : H.root}
    (h : IsPair f ((cartanEquivDual H).symm ((rootSystem H).root α) : g)
      ((cartanEquivDual H).symm ((rootSystem H).root β) : g))
    (h' : IsPair f ((cartanEquivDual H).symm ((rootSystem H).root α') : g)
      ((cartanEquivDual H).symm ((rootSystem H).root β) : g)) : α = α' := by
  have e1 := IsPair.form hf h h
  have e2 := IsPair.form hf h h'
  have e3 := IsPair.form hf h' h'
  have e4 := IsPair.form hf h' h
  simp only [killingForm_cartanEquivDual_symm] at e1 e2 e3 e4
  exact root_eq_of_inner_eq (e4.trans e1.symm) (e2.trans e3.symm)

omit [CharZero K] [IsKilling K g] [IsTriangularizable K H g] in
/-- Chains of pairs in the span end in zero. -/
theorem exists_chain_bound : ∃ N : ℕ, ∀ c : ℕ → g, (∀ i, c i ∈ rootsSpan P) →
    (∀ i, IsPair f (c i) (c (i + 1))) → c N = 0 := by
  refine ⟨finrank K g, fun c hc hp ↦ ?_⟩
  have key : ∀ i, ∃ z ∈ rootsSpan P, ((f - 1) ^ i) z = c i := by
    intro i
    induction i with
    | zero => exact ⟨c 0, hc 0, rfl⟩
    | succ i ih =>
      obtain ⟨z, hz, hzi⟩ := ih
      obtain ⟨z', hz', rfl⟩ := hu.exists_preimage hz
      have hpow : ∀ j, (((f - 1) ^ j : Module.End K g)) z' ∈ rootsSpan P := by
        intro j
        induction j with
        | zero => exact hz'
        | succ j ihj =>
          rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply]
          exact sub_mem (hu.map_mem _ ihj) ihj
      refine ⟨z', hz', hu.pair_unique (hpow _) (hc _) ⟨((f - 1) ^ i) z', ?_, ?_⟩ (hp i)⟩
      · have hc' : Commute f ((f - 1) ^ i) :=
          ((Commute.refl f).sub_right (Commute.one_right f)).pow_right i
        rw [← Module.End.mul_apply, hc'.eq, Module.End.mul_apply]
        exact hzi
      · rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply]
  obtain ⟨z, hz, hzN⟩ := key (finrank K g)
  have h1 := hu.le hz
  rw [maxGenEigenspace_eq_genEigenspace_finrank, mem_genEigenspace_nat, LinearMap.mem_ker,
    one_smul] at h1
  rw [← hzN, h1]

end IsUnipotentOn

end LieAlgebra.BelavinDrinfeld
