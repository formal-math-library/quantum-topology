import Canon.Lemmas.GarsideBaxter.Artin.PositiveRoot
import Canon.Lemmas.GarsideBaxter.Artin.Shelling
import Canon.Lemmas.GarsideBaxter.NonCrossing.FiniteOrder
import Canon.Lemmas.GarsideBaxter.NonCrossing.FiniteType
import Canon.Lemmas.GarsideBaxter.Artin.TriangularBasis

/-!
# Shellability and simple systems of finite noncrossing partitions

For a Coxeter element of a finite Coxeter group the keys of the positive roots shell the interval
of noncrossing partitions. The roots of the increasing factorisation of an element are the simple
roots of its subspace: every positive root there is a nonnegative combination of them.

* `GarsideBaxter.reflectionKey`: the key of a reflection.
* `GarsideBaxter.isAxialOrder_reflectionKey`, `GarsideBaxter.hasLeastFirst_reflectionKey`:
  shellability.
* `GarsideBaxter.exists_nonneg_sum_of_mem_intervalSpace`: the simple system.
-/

namespace GarsideBaxter

open Module

variable {B : Type*} (M : CoxeterMatrix B) [Fintype B] [DecidableEq B] (l : List B)

/-- The key of a reflection: that of its positive root. -/
noncomputable def reflectionKey (t : M.Group) : ℕ ×ₗ ℕ :=
  rootKey M l (positiveRoot M t)

variable {M l}

variable [Finite M.Group]

/-- The keys of the positive roots order the interval of a finite Coxeter element axially. -/
theorem isAxialOrder_reflectionKey (hl : l.Nodup) (hmem : ∀ b, b ∈ l) :
    IsAxialOrder M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) (eulerForm M l) 0 0
      (positiveRoot M) (fun _ ↦ 1) (reflectionKey M l) := by
  have hfix : ∀ x, M.titsRepresentation (M.toCoxeterSystem.wordProd l) x = x → x = 0 :=
    fun x ↦ eq_zero_of_coxeter_eq_self M hl hmem
  have hP : ∀ {s t : M.Group}, M.toCoxeterSystem.IsReflection s →
      M.toCoxeterSystem.IsReflection t → reflectionKey M l s < reflectionKey M l t →
      eulerForm M l (positiveRoot M s) (positiveRoot M t) ≤ 0 ∧
        0 ≤ eulerForm M l (positiveRoot M t) (positiveRoot M s) := fun hs ht h ↦
    eulerForm_sign_of_rootKey_lt hl hmem hfix (positiveRoot_spec hs).1
      (positiveRoot_spec hs).2.1 (positiveRoot_spec ht).1 (positiveRoot_spec ht).2.1 h
  refine
    { injOn := fun s hs t ht h ↦ ?_
      apply_self := fun t ht ↦ (positiveRoot_spec ht.isReflection).1.eulerForm_self M hmem
      apply_delta := fun v ↦ by simp
      sgn_eq := fun _ _ ↦ .inl rfl
      root_inj := fun s t hs ht h ↦ ?_
      sign_mono := fun s t _ _ _ ↦ by simp
      vertical := fun s t hs ht h _ ↦ hP hs.isReflection ht.isReflection h
      horizontal := fun s t hs ht h _ _ ↦ .inl (by simpa using hP hs.isReflection ht.isReflection h)
      triangular := fun u hu ts hts ↦ ?_
      mem_span := fun u hu ts hts s hs ↦ ?_ }
  · obtain ⟨h1, h2, h3⟩ := positiveRoot_spec hs.isReflection
    obtain ⟨h4, h5, h6⟩ := positiveRoot_spec ht.isReflection
    rw [← h3, ← h6, rootKey_injOn hl hmem hfix ⟨h1, h2⟩ ⟨h4, h5⟩ h]
  · obtain ⟨h1, -, h3⟩ := positiveRoot_spec hs.isReflection
    obtain ⟨h4, -, h6⟩ := positiveRoot_spec ht.isReflection
    rw [← h3, ← h6]
    exact (reflectionOf_eq_iff h1 h4).2 h
  · exact hts.pairwise_positiveRoot hl hmem finrank_ker_cartanForm_le_one hu
  · rw [← hts.intervalSpace_eq hl hmem finrank_ker_cartanForm_le_one hu]
    exact hs.positiveRoot_mem_intervalSpace

/-- **The noncrossing partitions of a finite Coxeter group are shellable**: every element has
exactly one increasing factorisation and it starts with the least reflection below it. -/
theorem hasLeastFirst_reflectionKey (hl : l.Nodup) (hmem : ∀ b, b ∈ l) :
    HasLeastFirst M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) (reflectionKey M l) :=
  (isAxialOrder_reflectionKey hl hmem).hasLeastFirst (fun _ _ _ ↦ Set.toFinite _) (Set.toFinite _)
    fun _ _ _ ↦ Set.toFinite _

/-- **The simple system of an element**: every positive root of its subspace is a nonnegative
combination of the roots of its increasing factorisation. -/
theorem exists_nonneg_sum_of_mem_intervalSpace (hl : l.Nodup) (hmem : ∀ b, b ∈ l) {u : M.Group}
    (hu : u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))
    {ts : List M.Group} (hts : IsReducedFactorization M.toCoxeterSystem u ts)
    (hinc : (ts.map (reflectionKey M l)).Pairwise (· < ·)) {α : B → ℝ} (hα : IsRoot M α)
    (hp : 0 ≤ α) (hαu : α ∈ intervalSpace M u) :
    ∃ c : Fin ts.length → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • positiveRoot M (ts.get i) = α := by
  have hspan := hts.intervalSpace_eq hl hmem finrank_ker_cartanForm_le_one hu
  have htri := hts.pairwise_positiveRoot hl hmem finrank_ker_cartanForm_le_one hu
  have hfix : ∀ x, M.titsRepresentation (M.toCoxeterSystem.wordProd l) x = x → x = 0 :=
    fun x ↦ eq_zero_of_coxeter_eq_self M hl hmem
  rw [hspan] at hαu
  have hrange : positiveRoot M '' {t | t ∈ ts} = Set.range (positiveRoot M ∘ ts.get) := by
    rw [Set.range_comp, Set.range_list_get]
  rw [hrange] at hαu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hαu
  refine ⟨c, fun j ↦ TriangularBasis.coeff_nonneg_of_key (E := eulerForm M l)
    (key := rootKey M l) (P := {a | IsRoot M a ∧ 0 ≤ a})
    (fun x hx y hy h ↦ eulerForm_sign_of_rootKey_lt hl hmem hfix hx.1 hx.2 hy.1 hy.2 h)
    (rootKey_injOn hl hmem hfix)
    (fun x hx ↦ eulerForm_self_pos M hmem hx.1.ne_zero)
    (g := positiveRoot M ∘ ts.get)
    (fun i ↦ ⟨(positiveRoot_spec (hts.isReflection _ (ts.get_mem i))).1,
      (positiveRoot_spec (hts.isReflection _ (ts.get_mem i))).2.1⟩)
    (fun i k hik ↦ List.pairwise_iff_get.1 (List.pairwise_map.1 hinc) i k hik)
    (List.pairwise_iff_get.1 htri)
    (by rw [hc]; exact ⟨hα, hp⟩) j, hc⟩

end GarsideBaxter
