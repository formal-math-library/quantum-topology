/-
The parts of fixed degree of maps that lower the Alexander multi-grading.
-/
import Canon.Lemmas.Grid.FilteredMonomial
import Canon.Lemmas.Grid.HomologyGauge
import Canon.Lemmas.Grid.Torsion.Collapse

/-!
# Parts of fixed degree

A map of free modules on generators with multi-degrees, which does not raise the degrees, has for
every `δ` a part lowering the degrees by exactly `δ`.  The part of degree `0` of a composite is
the composite of those parts, and so is, by the product rule, the part of an indivisible degree.
For the count of all empty rectangles of a grid diagram the part of degree `0` is the count of
the rectangles without `X` and the part of the degree of one component is the count of those
with one `X`, on that component.

## Main definitions

* `Grid.partMap`: the part of degree `δ`.

## Main results

* `Grid.partMap_zero_comp`, `Grid.partMap_comp`: the parts of a composite.
* `Grid.Diagram.partMap_zero_rectOp`, `Grid.Diagram.partMap_single_rectOp`: the parts of the
  count of all empty rectangles.
-/

open MonomialGenerators

namespace Grid

section Generic

variable {B B' B'' ι : Type*}

open Classical in
/-- The generators with a property, kept. -/
noncomputable def keepMap (P : B → Prop) : (B →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun g => if P g then Finsupp.single g 1 else 0

open Classical in
theorem keepMap_single (P : B → Prop) (g : B) :
    keepMap P (Finsupp.single g 1) = if P g then Finsupp.single g 1 else 0 := by
  rw [keepMap, Finsupp.linearCombination_single, one_smul]

open Classical in
theorem keepMap_apply (P : B → Prop) (v : B →₀ ZMod 2) (g : B) :
    keepMap P v g = if P g then v g else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb, Finsupp.add_apply]; split_ifs <;> simp
  | single b c =>
    rw [keepMap, Finsupp.linearCombination_single]
    by_cases hg : b = g
    · subst hg
      split_ifs <;> simp
    · split_ifs <;> simp [Ne.symm hg]

theorem keepMap_congr {P Q : B → Prop} {v : B →₀ ZMod 2} (h : ∀ g, v g ≠ 0 → (P g ↔ Q g)) :
    keepMap P v = keepMap Q v := by
  classical
  ext g
  rw [keepMap_apply, keepMap_apply]
  by_cases hv : v g = 0
  · simp [hv]
  · exact if_congr (h g hv) rfl rfl

theorem keepMap_eq_zero {P : B → Prop} {v : B →₀ ZMod 2} (h : ∀ g, v g ≠ 0 → ¬ P g) :
    keepMap P v = 0 := by
  classical
  ext g
  rw [keepMap_apply, Finsupp.zero_apply, ite_eq_right_iff]
  exact fun hP => by_contra fun hv => h g hv hP

theorem keepMap_eq_self {P : B → Prop} {v : B →₀ ZMod 2} (h : ∀ g, v g ≠ 0 → P g) :
    keepMap P v = v := by
  classical
  ext g
  rw [keepMap_apply, ite_eq_left_iff]
  exact fun hP => (by_contra fun hv => hP (h g (Ne.symm hv)))

/-- Two maps that agree on the generators of a chain agree on it. -/
private theorem map_eq_of_forall (L₁ L₂ : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2))
    (v : B →₀ ZMod 2) (h : ∀ g, v g ≠ 0 → L₁ (Finsupp.single g 1) = L₂ (Finsupp.single g 1)) :
    L₁ v = L₂ v := by
  conv_lhs => rw [← Finsupp.sum_single v]
  conv_rhs => rw [← Finsupp.sum_single v]
  rw [map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hs : Finsupp.single g (v g) = v g • Finsupp.single g (1 : ZMod 2) := by simp
  simp only [hs, map_smul, h g (Finsupp.mem_support_iff.1 hg)]

variable (A : B → ι → ℚ) (A' : B' → ι → ℚ) (A'' : B'' → ι → ℚ)

/-- The part of a map that lowers the multi-degree by exactly `δ`. -/
noncomputable def partMap (δ : ι → ℚ) (φ : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) :
    (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun g =>
    keepMap (fun g' => A' g' + δ = A g) (φ (Finsupp.single g 1))

theorem partMap_single (δ : ι → ℚ) (φ : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) (g : B) :
    partMap A A' δ φ (Finsupp.single g 1) =
      keepMap (fun g' => A' g' + δ = A g) (φ (Finsupp.single g 1)) := by
  rw [partMap, Finsupp.linearCombination_single, one_smul]

/-- A map raises no degree. -/
def Lowers (φ : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) : Prop :=
  ∀ g g', φ (Finsupp.single g 1) g' ≠ 0 → A' g' ≤ A g

/-- A map lowers the degrees by integers. -/
def IntLowers (φ : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) : Prop :=
  ∀ g g', φ (Finsupp.single g 1) g' ≠ 0 → ∃ z : ι → ℕ, ∀ i, A g i = A' g' i + z i

variable {A A' A''}

theorem IntLowers.lowers {φ : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)} (h : IntLowers A A' φ) :
    Lowers A A' φ := fun g g' hg i => by
  obtain ⟨z, hz⟩ := h g g' hg
  rw [hz i]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- A map that keeps the degrees is its part of degree zero. -/
theorem partMap_zero_of_degree_eq {φ : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    (h : ∀ g g', φ (Finsupp.single g 1) g' ≠ 0 → A' g' = A g) : partMap A A' 0 φ = φ := by
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, partMap_single, add_zero]
  exact keepMap_eq_self (h g)

/-- The identity has no part of degree other than zero. -/
theorem partMap_zero_id : partMap A A 0 LinearMap.id = LinearMap.id :=
  partMap_zero_of_degree_eq fun g g' h => by
    classical
    rw [LinearMap.id_apply, Finsupp.single_apply] at h
    split_ifs at h with he
    · rw [he]
    · exact absurd rfl h

/-- The part of degree zero of a sum of a map keeping the degrees and one lowering them. -/
theorem partMap_zero_eq {φ φ₀ : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    (h₀ : ∀ g g', φ₀ (Finsupp.single g 1) g' ≠ 0 → A' g' = A g)
    (h : ∀ g g', (φ - φ₀) (Finsupp.single g 1) g' ≠ 0 → A' g' < A g) :
    partMap A A' 0 φ = φ₀ := by
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, partMap_single, add_zero]
  rw [← sub_add_cancel (φ (Finsupp.single g 1)) (φ₀ (Finsupp.single g 1)), map_add,
    keepMap_eq_self (h₀ g), keepMap_eq_zero (fun g' hg' => (h g g' ?_).ne), zero_add]
  rwa [LinearMap.sub_apply]

/-- The part of degree zero of a composite. -/
theorem partMap_zero_comp {φ : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    {ψ : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B'' →₀ ZMod 2)} (hφ : Lowers A A' φ) (hψ : Lowers A' A'' ψ) :
    partMap A A'' 0 (ψ ∘ₗ φ) = partMap A' A'' 0 ψ ∘ₗ partMap A A' 0 φ := by
  classical
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, partMap_single, add_zero]
  refine map_eq_of_forall (keepMap (fun g' => A'' g' = A g) ∘ₗ ψ)
    (partMap A' A'' 0 ψ ∘ₗ keepMap fun g' => A' g' = A g) _ fun g₁ hg₁ => ?_
  simp only [LinearMap.comp_apply, keepMap_single]
  split_ifs with h
  · rw [partMap_single]
    simp only [add_zero, h]
  · rw [map_zero]
    exact keepMap_eq_zero fun g₂ hg₂ h₂ => h (le_antisymm (hφ g g₁ hg₁) (h₂ ▸ hψ g₁ g₂ hg₂))

/-- The part of a composite of a degree that splits in the trivial ways only. -/
theorem partMap_comp_of_split {φ : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    {ψ : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B'' →₀ ZMod 2)} {δ : ι → ℚ} (hδ : δ ≠ 0)
    (h : ∀ g g₁ g₂, φ (Finsupp.single g 1) g₁ ≠ 0 → ψ (Finsupp.single g₁ 1) g₂ ≠ 0 →
      A'' g₂ + δ = A g → A' g₁ = A g ∨ A' g₁ + δ = A g) :
    partMap A A'' δ (ψ ∘ₗ φ) = partMap A' A'' δ ψ ∘ₗ partMap A A' 0 φ +
      partMap A' A'' 0 ψ ∘ₗ partMap A A' δ φ := by
  classical
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, Finsupp.lsingle_apply, partMap_single,
    add_zero]
  refine map_eq_of_forall (keepMap (fun g' => A'' g' + δ = A g) ∘ₗ ψ)
    (partMap A' A'' δ ψ ∘ₗ (keepMap fun g' => A' g' = A g) +
      partMap A' A'' 0 ψ ∘ₗ keepMap fun g' => A' g' + δ = A g) _ fun g₁ hg₁ => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, keepMap_single]
  by_cases h₀ : A' g₁ = A g
  · rw [if_pos h₀, if_neg (fun h' => hδ (add_eq_left.1 (h'.trans h₀.symm))), map_zero, add_zero,
      partMap_single, h₀]
  by_cases h₁ : A' g₁ + δ = A g
  · rw [if_neg h₀, if_pos h₁, map_zero, zero_add, partMap_single]
    refine keepMap_congr fun g₂ _ => ?_
    rw [add_zero, ← h₁, add_left_inj]
  rw [if_neg h₀, if_neg h₁, map_zero, map_zero, add_zero]
  exact keepMap_eq_zero fun g₂ hg₂ h₂ => (h g g₁ g₂ hg₁ hg₂ h₂).elim h₀ h₁

/-- **The product rule** for the degree of one direction: one of two maps that raise no degree
lowers the degrees by integers. -/
theorem partMap_comp [DecidableEq ι] {φ : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    {ψ : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B'' →₀ ZMod 2)} (hφ : Lowers A A' φ) (hψ : Lowers A' A'' ψ)
    (hint : IntLowers A A' φ ∨ IntLowers A' A'' ψ) (a : ι) :
    partMap A A'' (Pi.single a 1) (ψ ∘ₗ φ) =
      partMap A' A'' (Pi.single a 1) ψ ∘ₗ partMap A A' 0 φ +
        partMap A' A'' 0 ψ ∘ₗ partMap A A' (Pi.single a 1) φ := by
  refine partMap_comp_of_split (fun h => by simpa using congrFun h a) fun g g₁ g₂ h₁ h₂ h => ?_
  have hle : ∀ i, A'' g₂ i ≤ A' g₁ i ∧ A' g₁ i ≤ A g i := fun i => ⟨hψ _ _ h₂ i, hφ _ _ h₁ i⟩
  have hoff : ∀ i, i ≠ a → A' g₁ i = A g i := fun i hi => by
    have h' := congrFun h i
    rw [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero] at h'
    exact le_antisymm (hle i).2 (h' ▸ (hle i).1)
  have ha : A' g₁ a = A g a ∨ A' g₁ a + 1 = A g a := by
    have h' := congrFun h a
    rw [Pi.add_apply, Pi.single_eq_same] at h'
    rcases hint with hi | hi
    · obtain ⟨z, hz⟩ := hi g g₁ h₁
      have hz1 : (z a : ℚ) ≤ 1 := by linarith [hz a, (hle a).1]
      have hz' : z a = 0 ∨ z a = 1 := by
        have : z a ≤ 1 := by exact_mod_cast hz1
        omega
      rcases hz' with e | e <;> have hza := hz a <;> rw [e] at hza <;> push_cast at hza
      · exact Or.inl (by linarith)
      · exact Or.inr hza.symm
    · obtain ⟨z, hz⟩ := hi g₁ g₂ h₂
      have hz1 : (z a : ℚ) ≤ 1 := by linarith [hz a, (hle a).2]
      have hz' : z a = 0 ∨ z a = 1 := by
        have : z a ≤ 1 := by exact_mod_cast hz1
        omega
      rcases hz' with e | e <;> have hza := hz a <;> rw [e] at hza <;> push_cast at hza
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  rcases ha with ha | ha
  · refine Or.inl (funext fun i => ?_)
    by_cases hi : i = a
    · rw [hi, ha]
    · exact hoff i hi
  · refine Or.inr (funext fun i => ?_)
    by_cases hi : i = a
    · rw [hi, Pi.add_apply, Pi.single_eq_same, ha]
    · rw [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, hoff i hi]

/-- The parts commute with relabellings that shift the degrees by one constant. -/
theorem partMap_comp_lmapDomain {φ : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)} {s : B → B}
    {s' : B' → B'} {c : ι → ℚ} (hs : ∀ g, A (s g) = A g + c) (hs' : ∀ g, A' (s' g) = A' g + c)
    (h : φ ∘ₗ Finsupp.lmapDomain (ZMod 2) (ZMod 2) s =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) s' ∘ₗ φ) (δ : ι → ℚ) :
    partMap A A' δ φ ∘ₗ Finsupp.lmapDomain (ZMod 2) (ZMod 2) s =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) s' ∘ₗ partMap A A' δ φ := by
  classical
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
  have h' := LinearMap.congr_fun h (Finsupp.single g 1)
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at h'
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, partMap_single, h']
  refine map_eq_of_forall (keepMap (fun g' => A' g' + δ = A (s g)) ∘ₗ
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) s')
    (Finsupp.lmapDomain (ZMod 2) (ZMod 2) s' ∘ₗ keepMap fun g' => A' g' + δ = A g) _ fun g₁ _ => ?_
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    keepMap_single, hs, hs']
  rw [show A' g₁ + c + δ = A' g₁ + δ + c by abel]
  simp only [add_left_inj]
  split_ifs <;> simp

end Generic

namespace Diagram

variable {n l : ℕ} (G : Diagram n) (e : G.Component ≃ Fin l)

/-- The Alexander multi-degree of a generator, by the numbers of the components. -/
abbrev multiDegree (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) : Fin l → ℚ :=
  (G.labelledDegree e g).2

/-- The count of all empty rectangles on a generator. -/
private theorem rectOp_single (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    G.rectOp (ZMod 2) (fun _ => 1) ∅ (Finsupp.single g 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = g.1),
        Finsupp.single (r.tgt, g.2 + G.chainExponent r.rect.chain) 1 := by
  rw [G.rectOp_empty_single]
  simp

/-- The degree lost along a rectangle. -/
private theorem multiDegree_tgt (r : EmptyRectB n) {g : Equiv.Perm (Fin n) × (Fin n → ℕ)}
    (h : r.src = g.1) (i : Fin l) :
    G.multiDegree e g i = G.multiDegree e (r.tgt, g.2 + G.chainExponent r.rect.chain) i +
      ((∑ c ∈ G.columns (e.symm i), r.rect.chain (c, G.X c) : ℤ) : ℚ) := by
  obtain ⟨x, m⟩ := g
  subst h
  simp only [multiDegree, labelledDegree, G.generatorDegree_tgt_sub]
  push_cast
  ring

/-- The count of all empty rectangles lowers the multi-degree by integers. -/
theorem intLowers_rectOp :
    IntLowers (G.multiDegree e) (G.multiDegree e) (G.rectOp (ZMod 2) (fun _ => 1) ∅) := by
  intro g g' hg
  rw [G.rectOp_single, Finsupp.finsetSum_apply] at hg
  obtain ⟨r, hr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  rw [Finsupp.single_apply] at hne
  split_ifs at hne with he
  swap
  · exact absurd rfl hne
  subst he
  refine ⟨fun i => (∑ c ∈ G.columns (e.symm i), r.rect.chain (c, G.X c)).toNat, fun i => ?_⟩
  rw [G.multiDegree_tgt e r (Finset.mem_filter.1 hr).2 i, ← Int.cast_natCast,
    Int.toNat_of_nonneg (Finset.sum_nonneg fun c _ => r.rect.chain_nonneg _)]

/-- **The part of degree zero of the count of all empty rectangles.** -/
theorem partMap_zero_rectOp :
    partMap (G.multiDegree e) (G.multiDegree e) 0 (G.rectOp (ZMod 2) (fun _ => 1) ∅) =
      G.countOp (ZMod 2) ∅ 0 := by
  classical
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, partMap_single, add_zero, G.rectOp_single,
    map_sum, keepMap_single, countOp_single, one_smul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hd := G.multiDegree_tgt e r (Finset.mem_filter.1 hr).2
  suffices hiff : G.multiDegree e (r.tgt, g.2 + G.chainExponent r.rect.chain) =
      G.multiDegree e g ↔ G.ChainCond ∅ 0 r.rect.chain by
    by_cases hc : G.ChainCond ∅ 0 r.rect.chain
    · rw [if_pos hc, if_pos (hiff.2 hc)]
    · rw [if_neg hc, if_neg (hiff.not.2 hc)]
  constructor
  · intro h
    refine ⟨funext fun c => ?_, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    have h1 := hd (e (G.comp c))
    rw [h, left_eq_add, Int.cast_eq_zero, Equiv.symm_apply_apply,
      Finset.sum_eq_zero_iff_of_nonneg fun x _ => r.rect.chain_nonneg _] at h1
    exact h1 c (G.mem_columns.2 rfl)
  · rintro ⟨h, -⟩
    refine funext fun i => ?_
    rw [hd i, Finset.sum_eq_zero fun c _ => congrFun h c, Int.cast_zero, add_zero]

/-- **The part of the degree of one component of the count of all empty rectangles.** -/
theorem partMap_single_rectOp (a : Fin l) :
    partMap (G.multiDegree e) (G.multiDegree e) (Pi.single a 1)
        (G.rectOp (ZMod 2) (fun _ => 1) ∅) = G.oneXOp (G.columns (e.symm a)) := by
  classical
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, partMap_single, G.rectOp_single,
    map_sum, keepMap_single, oneXOp, LinearMap.sum_apply, countOp_single, one_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hd := G.multiDegree_tgt e r (Finset.mem_filter.1 hr).2
  have hiff : G.multiDegree e (r.tgt, g.2 + G.chainExponent r.rect.chain) + Pi.single a 1 =
      G.multiDegree e g ↔ ∀ i, ∑ c ∈ G.columns (e.symm i), r.rect.chain (c, G.X c) =
        if i = a then (1 : ℤ) else 0 := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [Pi.add_apply, hd i, add_right_inj, Pi.single_apply, ← @Int.cast_inj ℚ, Int.cast_ite,
      Int.cast_one, Int.cast_zero, eq_comm]
  by_cases hex : ∃ c ∈ G.columns (e.symm a), G.ChainCond ∅ (Pi.single c 1) r.rect.chain
  · obtain ⟨c, hc, hcc⟩ := hex
    have hX : ∀ x, r.rect.chain (x, G.X x) = (Pi.single c 1 : Fin n → ℤ) x := congrFun hcc.1
    rw [Finset.sum_eq_single c (fun d _ hdc => if_neg fun hdd => ?_) (fun h => absurd hc h),
      if_pos hcc, if_pos (hiff.2 fun i => ?_)]
    · simp only [hX, Finset.sum_pi_single']
      refine if_congr ⟨fun h => ?_, fun h => h ▸ hc⟩ rfl rfl
      exact e.symm.injective ((G.mem_columns.1 h).symm.trans (G.mem_columns.1 hc))
    · have h1 := congrFun hdd.1 c
      rw [hX, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hdc)] at h1
      exact one_ne_zero h1
  · rw [Finset.sum_eq_zero fun c hc => if_neg fun h => hex ⟨c, hc, h⟩, if_neg]
    intro h
    have hs := hiff.1 h
    have ha := hs a
    rw [if_pos rfl] at ha
    obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [ha]; exact one_ne_zero)
    have hc1 := (r.rect.chain_eq_zero_or_eq_one (c, G.X c)).resolve_left hne
    rw [← Finset.add_sum_erase _ _ hc, hc1, add_eq_left,
      Finset.sum_eq_zero_iff_of_nonneg fun x _ => r.rect.chain_nonneg _] at ha
    refine hex ⟨c, hc, funext fun x => ?_, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    by_cases hx : x = c
    · rw [hx, Pi.single_eq_same]
      exact hc1
    rw [Pi.single_eq_of_ne hx]
    by_cases hxa : x ∈ G.columns (e.symm a)
    · exact ha x (Finset.mem_erase.2 ⟨hx, hxa⟩)
    · have h1 := hs (e (G.comp x))
      rw [if_neg fun h' => hxa (G.mem_columns.2 (e.eq_symm_apply.2 h')),
        Finset.sum_eq_zero_iff_of_nonneg fun y _ => r.rect.chain_nonneg _] at h1
      exact h1 x (G.mem_columns.2 (e.symm_apply_apply _).symm)

/-- Multiplying by a variable shifts the multi-degree. -/
theorem multiDegree_add_single (j : Fin n) (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    G.multiDegree e (g.1, g.2 + Pi.single j 1) =
      G.multiDegree e g + -Pi.single (e (G.comp j)) 1 := by
  refine funext fun i => ?_
  simp only [multiDegree, labelledDegree, G.generatorDegree_add_single, Prod.snd_add, Pi.add_apply,
    Pi.neg_apply, Pi.single_apply, e.symm_apply_eq]

end Diagram

end Grid
