/-
Filtered complexes split by a subcomplex and a space with its boundary.
-/
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel

/-!
# Splittings of filtered complexes

A map of filtered complexes `ι : C' → C` splits `C` when, in every degree and filtration, `C` is
the image of `C'`, a space `S` and the boundary of `S`, independently.  Splittings compose, and
what the pages of the spectral sequence of `C` are is read off from `C'`.

* `KhovanovB.ColourScan.IsSplit`: the notion; `KhovanovB.ColourScan.IsSplit.comp`: composites.
* `KhovanovB.ColourScan.IsSplit.of_defect`: a split by a map that commutes with the differentials
  up to the space; `KhovanovB.ColourScan.IsSplit.diff_diff`: the square of the new differential.
* `KhovanovB.ColourScan.IsSplit.exists_boundary`: a graded piece without homology.
* `KhovanovB.ColourScan.IsSplit.not_mem_boundary`: a graded piece with homology.
* `KhovanovB.ColourScan.IsSplit.not_mem_boundary_of_shift`: a long differential.
-/

namespace KhovanovB

namespace ColourScan

variable {K M M' M'' : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup M']
  [Module K M'] [AddCommGroup M''] [Module K M'']

/-- A differential on a doubly indexed family of submodules. -/
structure IsFiltered (d : M →ₗ[K] M) (F : ℤ → ℤ → Submodule K M) : Prop where
  /-- The filtration decreases. -/
  anti : ∀ h p q, p ≤ q → F h q ≤ F h p
  /-- The differential raises the degree and keeps the filtration. -/
  map_mem : ∀ h p v, v ∈ F h p → d v ∈ F (h + 1) p

/-- The map `ι` splits `C` as the image of `C'` plus a space and its boundary. -/
structure IsSplit (d : M →ₗ[K] M) (F : ℤ → ℤ → Submodule K M) (d' : M' →ₗ[K] M')
    (F' : ℤ → ℤ → Submodule K M') (ι : M' →ₗ[K] M) : Prop where
  /-- The map commutes with the differentials. -/
  chain : ∀ h p v, v ∈ F' h p → d (ι v) = ι (d' v)
  /-- The map keeps degree and filtration. -/
  map_mem : ∀ h p v, v ∈ F' h p → ι v ∈ F h p
  /-- The space that splits off with its boundary. -/
  exists_space : ∃ S : ℤ → ℤ → Submodule K M, (∀ h p, S h p ≤ F h p) ∧
    (∀ h p q, p ≤ q → S h q ≤ S h p) ∧
    (∀ h p u, u ∈ F h p → ∃ v ∈ F' h p, ∃ a ∈ S h p, ∃ b ∈ S (h - 1) p, u = ι v + a + d b) ∧
    ∀ h p v a b, v ∈ F' h p → a ∈ S h p → b ∈ S (h - 1) p → ι v + a + d b = 0 →
      v = 0 ∧ a = 0 ∧ b = 0

variable {d : M →ₗ[K] M} {F : ℤ → ℤ → Submodule K M} {d' : M' →ₗ[K] M'}
  {F' : ℤ → ℤ → Submodule K M'} {d'' : M'' →ₗ[K] M''} {F'' : ℤ → ℤ → Submodule K M''}
  {ι : M' →ₗ[K] M} {ι' : M'' →ₗ[K] M'}

/-- **Splittings compose.** -/
theorem IsSplit.comp (hd' : IsFiltered d' F') (h₁ : IsSplit d F d' F' ι)
    (h₂ : IsSplit d' F' d'' F'' ι') : IsSplit d F d'' F'' (ι ∘ₗ ι') where
  chain h p v hv := by
    rw [LinearMap.comp_apply, h₁.chain h p _ (h₂.map_mem h p v hv), h₂.chain h p v hv]
    rfl
  map_mem h p v hv := h₁.map_mem h p _ (h₂.map_mem h p v hv)
  exists_space := by
    obtain ⟨S, hS, hSa, hsurj, hinj⟩ := h₁.exists_space
    obtain ⟨T, hT, hTa, hsurj', hinj'⟩ := h₂.exists_space
    refine ⟨fun h p => S h p ⊔ (T h p).map ι, fun h p => sup_le (hS h p) ?_,
      fun h p q hpq => sup_le_sup (hSa h p q hpq) (Submodule.map_mono (hTa h p q hpq)),
      fun h p u hu => ?_, fun h p v a b hv ha hb hsum => ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact h₁.map_mem h p t (hT h p ht)
    · obtain ⟨v, hv, a, ha, b, hb, rfl⟩ := hsurj h p u hu
      obtain ⟨w, hw, a', ha', b', hb', rfl⟩ := hsurj' h p v hv
      refine ⟨w, hw, a + ι a', Submodule.add_mem_sup ha (Submodule.mem_map_of_mem ha'),
        b + ι b', Submodule.add_mem_sup hb (Submodule.mem_map_of_mem hb'), ?_⟩
      rw [map_add, map_add, map_add, LinearMap.comp_apply, h₁.chain (h - 1) p b' (hT _ _ hb')]
      abel
    · obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Submodule.mem_sup.1 hb
      obtain ⟨a', ha', rfl⟩ := Submodule.mem_map.1 ha₂
      obtain ⟨b', hb', rfl⟩ := Submodule.mem_map.1 hb₂
      have hmem : ι' v + a' + d' b' ∈ F' h p := Submodule.add_mem _
        (Submodule.add_mem _ (h₂.map_mem h p v hv) (hT h p ha'))
        (by simpa using hd'.map_mem (h - 1) p b' (hT _ _ hb'))
      obtain ⟨h0, hA, hB⟩ := hinj h p _ a₁ b₁ hmem ha₁ hb₁ (by
        rw [← hsum, map_add, map_add, map_add, LinearMap.comp_apply,
          h₁.chain (h - 1) p b' (hT _ _ hb')]
        abel)
      obtain ⟨rfl, rfl, rfl⟩ := hinj' h p v a' b' hv ha' hb' h0
      simp [hA, hB]

/-- **A map that commutes with the differentials up to the space splits.**  The differential
squares to zero, so the defect is zero as the space and its boundary are independent. -/
theorem IsSplit.of_defect (hd' : IsFiltered d' F') (hdd : ∀ h p v, v ∈ F h p → d (d v) = 0)
    (hmem : ∀ h p v, v ∈ F' h p → ι v ∈ F h p) (S : ℤ → ℤ → Submodule K M)
    (hS : ∀ h p, S h p ≤ F h p) (hSa : ∀ h p q, p ≤ q → S h q ≤ S h p)
    (hsurj : ∀ h p u, u ∈ F h p → ∃ v ∈ F' h p, ∃ a ∈ S h p, ∃ b ∈ S (h - 1) p,
      u = ι v + a + d b)
    (hinj : ∀ h p v a b, v ∈ F' h p → a ∈ S h p → b ∈ S (h - 1) p → ι v + a + d b = 0 →
      v = 0 ∧ a = 0 ∧ b = 0)
    (hdef : ∀ h p v, v ∈ F' h p → d (ι v) - ι (d' v) ∈ S (h + 1) p) :
    IsSplit d F d' F' ι where
  chain h p v hv := by
    have hv' := hd'.map_mem h p v hv
    obtain ⟨-, -, h0⟩ := hinj (h + 1 + 1) p (d' (d' v)) _ (d (ι v) - ι (d' v))
      (hd'.map_mem _ _ _ hv') (hdef (h + 1) p _ hv') (by simpa using hdef h p v hv) (by
        rw [map_sub, hdd _ _ _ (hmem h p v hv)]
        abel)
    exact sub_eq_zero.1 h0
  map_mem := hmem
  exists_space := ⟨S, hS, hSa, hsurj, hinj⟩

/-- **The new differential squares to zero where the old one does.** -/
theorem IsSplit.diff_diff (hd' : IsFiltered d' F') (hι : IsSplit d F d' F' ι)
    (hdd : ∀ h p v, v ∈ F h p → d (d v) = 0) : ∀ h p v, v ∈ F' h p → d' (d' v) = 0 := by
  intro h p v hv
  obtain ⟨S, -, -, -, hinj⟩ := hι.exists_space
  have hv' := hd'.map_mem h p v hv
  refine (hinj (h + 1 + 1) p (d' (d' v)) 0 0 (hd'.map_mem _ _ _ hv') (Submodule.zero_mem _)
    (Submodule.zero_mem _) ?_).1
  rw [← hι.chain _ _ _ hv', ← hι.chain _ _ _ hv, hdd _ _ _ (hι.map_mem h p v hv)]
  simp

/-- **A graded piece without homology.** -/
theorem IsSplit.exists_boundary (hd' : IsFiltered d' F')
    (hι : IsSplit d F d' F' ι) (hdd : ∀ h p v, v ∈ F h p → d (d v) = 0) {h p : ℤ}
    (hzero : F' h p ≤ F' h (p + 1)) {z : M} (hz : z ∈ F h p) (hdz : d z ∈ F (h + 1) (p + 1)) :
    ∃ b ∈ F (h - 1) p, z - d b ∈ F h (p + 1) := by
  obtain ⟨S, hS, hSa, hsurj, hinj⟩ := hι.exists_space
  obtain ⟨v, hv, a, ha, b, hb, rfl⟩ := hsurj h p z hz
  obtain ⟨w, hw, a', ha', b', hb', hdec⟩ := hsurj (h + 1) (p + 1) _ hdz
  rw [map_add, map_add, hι.chain h p v hv, hdd _ _ b (hS _ _ hb), add_zero] at hdec
  rw [add_sub_cancel_right] at hb'
  have hle : p ≤ p + 1 := by omega
  obtain ⟨-, -, hab⟩ := hinj (h + 1) p (d' v - w) (0 - a') (a - b')
    (Submodule.sub_mem _ (hd'.map_mem h p v hv) (hd'.anti _ _ _ hle hw))
    (Submodule.sub_mem _ (Submodule.zero_mem _) (hSa _ _ _ hle ha'))
    (by rw [add_sub_cancel_right]; exact Submodule.sub_mem _ ha (hSa _ _ _ hle hb'))
    (by
      refine Eq.trans ?_ (sub_eq_zero.2 hdec)
      simp only [map_sub, zero_sub]
      abel)
  refine ⟨b, hS _ _ hb, ?_⟩
  rw [add_sub_cancel_right, sub_eq_zero.1 hab]
  exact Submodule.add_mem _ (hι.map_mem _ _ v (hzero hv)) (hS _ _ hb')

/-- **A graded piece with homology.** -/
theorem IsSplit.not_mem_boundary (hd' : IsFiltered d' F')
    (hι : IsSplit d F d' F' ι) (hdd : ∀ h p v, v ∈ F h p → d (d v) = 0) {h p q : ℤ} (hpq : p ≤ q)
    {v : M'} (hv : v ∈ F' h p) (hnot : ∀ w ∈ F' (h - 1) p, v - d' w ∉ F' h q)
    {b : M} (hb : b ∈ F (h - 1) p) : ι v - d b ∉ F h q := by
  intro hmem
  obtain ⟨S, hS, hSa, hsurj, hinj⟩ := hι.exists_space
  obtain ⟨w, hw, a, ha, c, hc, rfl⟩ := hsurj (h - 1) p b hb
  obtain ⟨w', hw', a', ha', b', hb', hdec⟩ := hsurj h q _ hmem
  rw [map_add, map_add, hι.chain _ p w hw, hdd _ _ c (hS _ _ hc), add_zero] at hdec
  have hdw : d' w ∈ F' h p := by simpa using hd'.map_mem (h - 1) p w hw
  obtain ⟨h0, -, -⟩ := hinj h p (v - d' w - w') (0 - a') (0 - a - b')
    (Submodule.sub_mem _ (Submodule.sub_mem _ hv hdw) (hd'.anti _ _ _ hpq hw'))
    (Submodule.sub_mem _ (Submodule.zero_mem _) (hSa _ _ _ hpq ha'))
    (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.zero_mem _) ha) (hSa _ _ _ hpq hb'))
    (by
      refine Eq.trans ?_ (sub_eq_zero.2 hdec)
      simp only [map_sub, map_neg, zero_sub]
      abel)
  exact hnot w hw (sub_eq_zero.1 h0 ▸ hw')

/-- **A long differential**: the boundary of a chain of the filtration `p` is not the boundary of
one of a later filtration modulo the filtration `r`. -/
theorem IsSplit.not_mem_boundary_of_shift (hd' : IsFiltered d' F')
    (hι : IsSplit d F d' F' ι) (hdd : ∀ h p v, v ∈ F h p → d (d v) = 0) {h p q r : ℤ}
    (hqr : q ≤ r) {v : M'} (hv : v ∈ F' h p) (hdv : d' v ∈ F' (h + 1) q)
    (hnot : ∀ w ∈ F' h q, d' v - d' w ∉ F' (h + 1) r) {b : M} (hb : b ∈ F h q) :
    d (ι v) - d b ∉ F (h + 1) r := by
  rw [hι.chain h p v hv]
  exact hι.not_mem_boundary hd' hdd hqr hdv
    (fun w hw => hnot w (by simpa using hw)) (by simpa using hb)

end ColourScan

end KhovanovB
