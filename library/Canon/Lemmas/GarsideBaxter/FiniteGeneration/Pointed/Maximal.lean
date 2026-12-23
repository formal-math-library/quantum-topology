/-
Maximal skew primitive families.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Separation
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Maximal skew primitive families

Over an algebraically closed field of characteristic zero a finite abelian group of group-like
elements acts semisimply by conjugation on the skew primitive elements of each degree.  Hence a
skew primitive family in a finite-dimensional bialgebra extends to one that is maximal: every
skew primitive element of a degree in the group is a combination of members of that degree and a
multiple of `1 - g`.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.mem_of_forall_eigen`: eigen decomposition.
* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.IsMaximal`: maximal families.
* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.exists_maximal`: their existence.
* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.IsMaximal.exists_eq`: an eigen element in
  terms of the members with its degree and character.
-/

noncomputable section

open TensorProduct WithConv Coalgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k A Γ : Type*} [Field k] [Ring A] [Bialgebra k A] [CommGroup Γ]

/-- The projection of an element to the elements on which the group acts by `χ`. -/
def eigenPart (group : Γ →* A) [Fintype Γ] (χ : Γ →* kˣ) : A →ₗ[k] A :=
  (Nat.card Γ : k)⁻¹ • ∑ a : Γ, ((χ a)⁻¹ : kˣ).val •
    (LinearMap.mulLeft k (group a) ∘ₗ LinearMap.mulRight k (group a⁻¹))

/-- The eigenpart is the average of the conjugates weighted by the inverse character. -/
theorem eigenPart_apply (group : Γ →* A) [Fintype Γ] (χ : Γ →* kˣ) (y : A) :
    eigenPart group χ y =
      (Nat.card Γ : k)⁻¹ • ∑ a : Γ, ((χ a)⁻¹ : kˣ).val • (group a * y * group a⁻¹) := by
  simp [eigenPart, mul_assoc]

/-- The group acts on an eigenpart by the character. -/
theorem group_mul_eigenPart (group : Γ →* A) [Fintype Γ] (χ : Γ →* kˣ) (b : Γ) (y : A) :
    group b * eigenPart group χ y = (χ b : k) • (eigenPart group χ y * group b) := by
  simp only [eigenPart_apply, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, mul_smul_comm,
    smul_mul_assoc, smul_smul]
  refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun a => ?_
  have e : group b * (group a * y * group a⁻¹) = group (b * a) * y * group (b * a)⁻¹ * group b := by
    rw [map_mul group b a, mul_inv_rev, map_mul group a⁻¹ b⁻¹]
    simp only [mul_assoc]
    rw [← map_mul group b⁻¹ b, inv_mul_cancel, map_one group, mul_one]
  rw [e, Equiv.coe_mulLeft]
  congr 1
  rw [map_mul, mul_inv_rev, Units.val_mul, mul_left_comm (χ b : k),
    mul_comm (((χ a)⁻¹ : kˣ) : k), ← mul_assoc (χ b : k), Units.mul_inv, one_mul]

/-- An eigenpart of a skew primitive element is skew primitive of the same degree. -/
theorem comul_eigenPart {group : Γ →* A} [Fintype Γ] (hgl : ∀ a, IsGroupLikeElem k (group a))
    (χ : Γ →* kˣ) {g : Γ} {y : A} (hy : comul (R := k) y = y ⊗ₜ 1 + group g ⊗ₜ y) :
    comul (R := k) (eigenPart group χ y) =
      eigenPart group χ y ⊗ₜ 1 + group g ⊗ₜ eigenPart group χ y := by
  have e : ∀ a, comul (R := k) (group a * y * group a⁻¹) =
      (group a * y * group a⁻¹) ⊗ₜ 1 + group g ⊗ₜ (group a * y * group a⁻¹) := by
    intro a
    rw [Bialgebra.comul_mul, comul_group_mul hgl hy, (hgl a⁻¹).comul_eq_tmul_self, add_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul group,
      mul_inv_cancel, map_one group, ← map_mul group, mul_right_comm, mul_inv_cancel, one_mul]
  simp only [eigenPart_apply, map_smul, map_sum, e, smul_add, Finset.sum_add_distrib,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, Finset.smul_sum]

variable {ι : Type*}

/-- The group of a skew family embeds in the algebra. -/
theorem SkewFamily.injective_group (F : SkewFamily k A Γ ι) : Function.Injective F.group :=
  (F.linearIndependent.comp Sum.inl Sum.inl_injective).injective

/-- No combination of the members lies in the span of the group. -/
theorem SkewFamily.eq_zero_of_sum_mem [Fintype ι] (F : SkewFamily k A Γ ι) {c : ι → k}
    (h : ∑ i, c i • F.x i ∈ Submodule.span k (Set.range F.group)) : c = 0 := by
  obtain ⟨-, hli, hdis⟩ := linearIndependent_sum.1 F.linearIndependent
  have hx : ∀ i, F.x i = F.group 1 * F.x i := fun i => by rw [map_one, one_mul]
  have h0 : ∑ i, c i • F.x i = 0 := Submodule.disjoint_def.1 hdis _ h
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨((1 : Γ), i), (hx i).symm⟩))
  have hli' := Fintype.linearIndependent_iff.1
    (hli.comp (fun i : ι => ((1 : Γ), i)) fun i j hij => congrArg Prod.snd hij) c
  refine funext (hli' ?_)
  simpa [← hx] using h0

/-- A family is **maximal** when every skew primitive element of a degree in the group is a
combination of the group and of the members of that degree. -/
def SkewFamily.IsMaximal (F : SkewFamily k A Γ ι) : Prop :=
  ∀ (g : Γ) (y : A), comul (R := k) y = y ⊗ₜ 1 + F.group g ⊗ₜ y →
    y ∈ Submodule.span k (Set.range F.group) ⊔ Submodule.span k (F.x '' {i | F.g i = g})

/-- An eigen skew primitive element outside the span of the group and of the members of its
degree extends a family. -/
theorem SkewFamily.exists_cons {n : ℕ} (F : SkewFamily k A Γ (Fin n)) {g : Γ} {χ : Γ →* kˣ}
    {y : A} (hy : comul (R := k) y = y ⊗ₜ 1 + F.group g ⊗ₜ y)
    (hχ : ∀ a, F.group a * y = (χ a : k) • (y * F.group a))
    (hnot : y ∉ Submodule.span k (Set.range F.group) ⊔ Submodule.span k (F.x '' {i | F.g i = g})) :
    ∃ F' : SkewFamily k A Γ (Fin (n + 1)), F'.group = F.group ∧
      ∀ i, F'.x i.succ = F.x i ∧ F'.g i.succ = F.g i ∧ F'.χ i.succ = F.χ i := by
  classical
  have hx : ∀ i, comul (R := k) (Fin.cons (α := fun _ => A) y F.x i) =
      Fin.cons (α := fun _ => A) y F.x i ⊗ₜ 1 +
        F.group (Fin.cons (α := fun _ => Γ) g F.g i) ⊗ₜ Fin.cons (α := fun _ => A) y F.x i :=
    fun i => by cases i using Fin.cases <;> simp [hy, F.comul_x]
  have hli : ∀ (g' : Γ) (c : Fin (n + 1) → k),
      (∀ i, Fin.cons (α := fun _ => Γ) g F.g i ≠ g' → c i = 0) →
      ∑ i, c i • Fin.cons (α := fun _ => A) y F.x i ∈ Submodule.span k (Set.range F.group) →
      c = 0 := by
    intro g' c hc hmem
    rw [Fin.sum_univ_succ] at hmem
    simp only [Fin.cons_zero, Fin.cons_succ] at hmem
    have h0 : c 0 = 0 := by
      by_contra h0
      have hg' : g = g' := by
        by_contra hne
        exact h0 (hc 0 (by simpa using hne))
      subst hg'
      refine hnot ?_
      have hrest : ∑ i : Fin n, c i.succ • F.x i ∈ Submodule.span k (F.x '' {i | F.g i = g}) :=
        Submodule.sum_mem _ fun i _ => by
          by_cases hi : F.g i = g
          · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
          · rw [hc i.succ (by simpa using hi), zero_smul]
            exact Submodule.zero_mem _
      have key := Submodule.sub_mem _ (Submodule.mem_sup_left hmem)
        (Submodule.mem_sup_right (S := Submodule.span k (Set.range F.group)) hrest)
      rw [add_sub_cancel_right] at key
      simpa [smul_smul, inv_mul_cancel₀ h0] using Submodule.smul_mem _ (c 0)⁻¹ key
    rw [h0, zero_smul, zero_add] at hmem
    have hsucc := congrFun (F.eq_zero_of_sum_mem hmem)
    funext i
    cases i using Fin.cases
    · exact h0
    · exact hsucc _
  exact ⟨
    { g := Fin.cons g F.g
      χ := Fin.cons χ F.χ
      group := F.group
      isGroupLikeElem := F.isGroupLikeElem
      x := Fin.cons y F.x
      comul_x := hx
      group_mul_x := fun a i => by cases i using Fin.cases <;> simp [hχ, F.group_mul_x]
      linearIndependent :=
        linearIndependent_sumElim F.isGroupLikeElem F.injective_group hx hli },
    rfl, fun i => ⟨rfl, rfl, rfl⟩⟩

/-- An eigen element of a maximal family's bialgebra is a multiple of `1 - g` plus a combination
of the members with its degree and character. -/
theorem SkewFamily.IsMaximal.exists_eq [Fintype ι] {F : SkewFamily k A Γ ι} (hF : F.IsMaximal)
    {g : Γ} {χ : Γ →* kˣ} {y : A} (hy : comul (R := k) y = y ⊗ₜ 1 + F.group g ⊗ₜ y)
    (hχ : ∀ a, F.group a * y = (χ a : k) • (y * F.group a)) :
    ∃ (c₀ : k) (c : ι → k), y = c₀ • (1 - F.group g) + ∑ i, c i • F.x i ∧
      (∀ i, c i ≠ 0 → F.g i = g ∧ F.χ i = χ) ∧ (χ ≠ 1 → c₀ • (1 - F.group g) = 0) := by
  classical
  obtain ⟨v, hv, z, hz, hvz⟩ := Submodule.mem_sup.1 (hF g y hy)
  obtain ⟨d, hd⟩ : ∃ d : ι → k, (∀ i, F.g i ≠ g → d i = 0) ∧ z = ∑ i, d i • F.x i := by
    refine Submodule.span_induction (p := fun z _ => ∃ d : ι → k, (∀ i, F.g i ≠ g → d i = 0) ∧
      z = ∑ i, d i • F.x i) ?_ ⟨0, fun _ _ => rfl, by simp⟩ ?_ ?_ hz
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨Pi.single i 1, fun j hj => Pi.single_eq_of_ne (fun e : j = i => hj (e ▸ hi)) _, by
        simp [Pi.single_apply]⟩
    · rintro _ _ _ _ ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩
      exact ⟨d + d', fun i hi => by simp [hd i hi, hd' i hi],
        by simp [add_smul, Finset.sum_add_distrib]⟩
    · rintro r _ _ ⟨d, hd, rfl⟩
      exact ⟨r • d, fun i hi => by simp [hd i hi], by simp [smul_smul, Finset.smul_sum]⟩
  have hinj := F.injective_group
  -- the part in the span of the group is skew primitive
  have hv' : comul (R := k) v = v ⊗ₜ 1 + F.group g ⊗ₜ v := by
    have e : v = y - ∑ i, d i • F.x i := by rw [← hd.2, ← hvz, add_sub_cancel_right]
    have hs : comul (R := k) (∑ i, d i • F.x i) =
        (∑ i, d i • F.x i) ⊗ₜ 1 + F.group g ⊗ₜ ∑ i, d i • F.x i := by
      rw [map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : F.g i = g
      · rw [map_smul, F.comul_x, hi, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      · simp [hd.1 i hi]
    rw [e, map_sub, hy, hs, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  obtain ⟨c₀, hc₀⟩ := eq_smul_one_sub_of_mem_span F.isGroupLikeElem hinj hv' hv
  -- compare the eigenvalues by independence
  have key : ∀ a, ∀ i, d i * (F.χ i a : k) = (χ a : k) * d i := by
    intro a
    have h1 := hχ a
    rw [← hvz, hd.2, hc₀] at h1
    have hcomm : F.group a * (1 - F.group g) = (1 - F.group g) * F.group a := by
      rw [mul_sub, sub_mul, mul_one, one_mul, ← map_mul F.group, ← map_mul F.group, mul_comm a g]
    have h2 : (c₀ - (χ a : k) * c₀) • ((1 - F.group g) * F.group a) +
        ∑ i, (d i * (F.χ i a : k) - (χ a : k) * d i) • (F.x i * F.group a) = 0 := by
      rw [mul_add, mul_smul_comm, hcomm, Finset.mul_sum, add_mul, smul_mul_assoc, smul_add,
        smul_smul, Finset.sum_mul, Finset.smul_sum] at h1
      simp only [mul_smul_comm, F.group_mul_x, smul_smul, smul_mul_assoc] at h1
      simp only [sub_smul, Finset.sum_sub_distrib]
      linear_combination (norm := abel_nf) h1
    have h3 : ∑ i, (d i * (F.χ i a : k) - (χ a : k) * d i) • F.x i ∈
        Submodule.span k (Set.range F.group) := by
      have h4 := congrArg (· * F.group a⁻¹) h2
      simp only [add_mul, zero_mul, smul_mul_assoc, Finset.sum_mul, mul_assoc,
        ← map_mul F.group, mul_inv_cancel, map_one F.group, mul_one] at h4
      rw [eq_neg_of_add_eq_zero_right h4]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span ⟨1, map_one _⟩) (Submodule.subset_span ⟨g, rfl⟩)))
    exact fun i => sub_eq_zero.1 (congrFun (F.eq_zero_of_sum_mem h3) i)
  refine ⟨c₀, d, by rw [← hvz, hd.2, hc₀], fun i hi => ⟨?_, ?_⟩, fun hne => ?_⟩
  · by_contra h
    exact hi (hd.1 i h)
  · ext a
    exact (mul_left_cancel₀ hi ((key a i).trans (mul_comm _ _)))
  · obtain ⟨a, ha⟩ : ∃ a, χ a ≠ 1 := by
      by_contra h
      push Not at h
      exact hne (MonoidHom.ext h)
    have h1 := hχ a
    rw [← hvz, hd.2, hc₀, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
      Finset.sum_mul, smul_add, Finset.smul_sum] at h1
    simp only [mul_smul_comm, F.group_mul_x, smul_smul, smul_mul_assoc] at h1
    rw [Finset.sum_congr rfl fun i _ => by rw [key a i]] at h1
    have hcomm : F.group a * (1 - F.group g) = (1 - F.group g) * F.group a := by
      rw [mul_sub, sub_mul, mul_one, one_mul, ← map_mul F.group, ← map_mul F.group, mul_comm a g]
    rw [add_left_inj, hcomm] at h1
    have h2 : (((1 : k) - χ a) * c₀) • ((1 - F.group g) * F.group a) = 0 := by
      rw [sub_mul, one_mul, sub_smul, ← h1, sub_self]
    have h3 := congrArg (· * F.group a⁻¹) h2
    simp only [zero_mul, smul_mul_assoc, mul_assoc, ← map_mul F.group, mul_inv_cancel,
      map_one F.group, mul_one] at h3
    rcases smul_eq_zero.1 h3 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd (Units.ext (sub_eq_zero.1 h).symm) ha
      · rw [h, zero_smul]
    · rw [h, smul_zero]

section eigen

variable [Finite Γ] [IsAlgClosed k] [CharZero k]

/-- The sum of the values at `a` of all characters vanishes unless `a = 1`. -/
theorem sum_character [Fintype (Γ →* kˣ)] [DecidableEq Γ] (a : Γ) :
    ∑ χ : Γ →* kˣ, (χ a : k) = if a = 1 then (Nat.card Γ : k) else 0 := by
  have : NeZero (Monoid.exponent Γ : k) := ⟨Nat.cast_ne_zero.2 (Monoid.exponent_ne_zero_of_finite)⟩
  split_ifs with ha
  · subst ha
    rw [Finset.sum_congr rfl fun χ _ => by rw [map_one, Units.val_one], Finset.sum_const,
      Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card,
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  · obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Γ k ha
    refine eq_zero_of_mul_eq_self_left (b := (ψ a : k))
      (fun h => hψ (Units.ext h)) ?_
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ψ) _ _ fun χ => by simp

/-- An element is the sum of its eigenparts. -/
theorem sum_eigenPart (group : Γ →* A) [Fintype Γ] [Fintype (Γ →* kˣ)] (y : A) :
    ∑ χ : Γ →* kˣ, eigenPart group χ y = y := by
  classical
  simp only [eigenPart_apply, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h : ∀ a : Γ, (∑ χ : Γ →* kˣ, ((χ a)⁻¹ : kˣ).val) = if a = 1 then (Nat.card Γ : k) else 0 :=
    fun a => by
      rw [← if_congr (inv_eq_one (a := a)) rfl rfl, ← sum_character]
      simp only [map_inv]
  simp only [h, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_one,
    one_mul, inv_one, mul_one, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), one_smul]

/-- **Eigen decomposition.**  A subspace containing every eigen skew primitive element of degree
`g` contains every skew primitive element of degree `g`. -/
theorem mem_of_forall_eigen {group : Γ →* A} (hgl : ∀ a, IsGroupLikeElem k (group a)) {g : Γ}
    {W : Submodule k A}
    (hW : ∀ (χ : Γ →* kˣ) (y : A), comul (R := k) y = y ⊗ₜ 1 + group g ⊗ₜ y →
      (∀ a, group a * y = (χ a : k) • (y * group a)) → y ∈ W)
    {y : A} (hy : comul (R := k) y = y ⊗ₜ 1 + group g ⊗ₜ y) : y ∈ W := by
  have : NeZero (Monoid.exponent Γ : k) := ⟨Nat.cast_ne_zero.2 (Monoid.exponent_ne_zero_of_finite)⟩
  have := Fintype.ofFinite Γ
  have := Fintype.ofFinite (Γ →* kˣ)
  rw [← sum_eigenPart (k := k) group y]
  exact Submodule.sum_mem _ fun χ _ =>
    hW χ _ (comul_eigenPart hgl χ hy) fun a => group_mul_eigenPart group χ a y

/-- **Maximal families exist.**  Every family extends to a maximal one. -/
theorem SkewFamily.exists_maximal [FiniteDimensional k A] {n : ℕ}
    (F : SkewFamily k A Γ (Fin n)) :
    ∃ (m : ℕ) (F' : SkewFamily k A Γ (Fin m)) (e : Fin n ↪ Fin m), F'.group = F.group ∧
      F'.IsMaximal ∧ ∀ i, F'.x (e i) = F.x i ∧ F'.g (e i) = F.g i ∧ F'.χ (e i) = F.χ i := by
  suffices ∀ N n (F : SkewFamily k A Γ (Fin n)), Module.finrank k A + 1 ≤ n + N →
      ∃ (m : ℕ) (F' : SkewFamily k A Γ (Fin m)) (e : Fin n ↪ Fin m), F'.group = F.group ∧
        F'.IsMaximal ∧ ∀ i, F'.x (e i) = F.x i ∧ F'.g (e i) = F.g i ∧ F'.χ (e i) = F.χ i from
    this _ n F le_add_self
  intro N
  induction N with
  | zero =>
    intro n F hn
    have := (F.linearIndependent.comp (fun i : Fin n => Sum.inr ((1 : Γ), i))
      fun i j hij => by simpa using hij).fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  | succ N ih =>
    intro n F hn
    by_cases hF : F.IsMaximal
    · exact ⟨n, F, Function.Embedding.refl _, rfl, hF, fun i => ⟨rfl, rfl, rfl⟩⟩
    simp only [SkewFamily.IsMaximal, not_forall] at hF
    obtain ⟨g, y, hy, hnot⟩ := hF
    obtain ⟨χ, z, hz, hzχ, hznot⟩ : ∃ (χ : Γ →* kˣ) (z : A),
        comul (R := k) z = z ⊗ₜ 1 + F.group g ⊗ₜ z ∧
        (∀ a, F.group a * z = (χ a : k) • (z * F.group a)) ∧
        z ∉ Submodule.span k (Set.range F.group) ⊔
          Submodule.span k (F.x '' {i | F.g i = g}) := by
      by_contra h
      push Not at h
      exact hnot (mem_of_forall_eigen F.isGroupLikeElem h hy)
    obtain ⟨F₁, hF₁, hF₁x⟩ := F.exists_cons hz hzχ hznot
    obtain ⟨m, F', e, he, hmax, hx⟩ := ih (n + 1) F₁ (by omega)
    refine ⟨m, F', (Fin.succEmb n).trans e, he.trans hF₁, hmax, fun i => ?_⟩
    simpa [hF₁x] using hx i.succ

end eigen

end GarsideBaxter.FiniteGeneration.Pointed
