/-
Filtered complexes: consequences of the law that the levels are graded submodules.
-/
import Canon.Grid.Filtered
import Canon.Lemmas.Grid.FilteredQuasiIso
import Canon.Lemmas.GradedModule.Internal
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Filtered complexes: the levels are graded

Consequences of the law `Grid.IsFilteredComplex.level_le_iSup_inf_grade`: in a filtered complex
the part of a given degree of a cycle of a level is again a cycle of the level.  Hence the
vanishing of the homology of a level in a given degree is invariant under quasi-isomorphism of
filtered complexes (`Grid.FilteredQuasiIsomorphic.forall_exists_boundary_iff`).  A complex with
two generators is a filtered complex (`Grid.isFilteredComplex_two_term`) that is not
quasi-isomorphic to its degree shift, although its homology dies in the top level, and the sum of
the two with a level spanned by a sum of two elements of different degrees is no filtered
complex.
-/

universe u v w w'

namespace Grid

section Graded

variable {k : Type u} [CommRing k] {σ : Type w} {ι : Type w'} {M : Type v} [AddCommGroup M]
  [Module (MvPolynomial σ k) M] {g : σ → ι → ℚ} {grade : ℤ → AddSubgroup M}
  {level : (ι → ℚ) → Submodule (MvPolynomial σ k) M} {d : M →ₗ[MvPolynomial σ k] M}

/-- In a filtered complex every element of a level is the sum of an element of the level of
degree `e` and of an element of the level that is a sum of elements of the other degrees. -/
theorem IsFilteredComplex.exists_add_of_mem_level (h : IsFilteredComplex g grade level d)
    {s : ι → ℚ} {c : M} (hc : c ∈ level s) (e : ℤ) :
    ∃ c₀ ∈ level s, c₀ ∈ grade e ∧
      ∃ r ∈ level s, r ∈ ⨆ j, ⨆ (_ : j ≠ e), grade j ∧ c₀ + r = c := by
  have h1 : (⨆ j : ℤ, (level s).toAddSubgroup ⊓ grade j) ≤
      ((level s).toAddSubgroup ⊓ grade e) ⊔
        ((level s).toAddSubgroup ⊓ ⨆ j, ⨆ (_ : j ≠ e), grade j) := by
    refine iSup_le fun j => ?_
    by_cases hj : j = e
    · subst hj
      exact le_sup_left
    · exact le_sup_of_le_right
        (inf_le_inf_left _ (le_iSup₂ (f := fun j (_ : j ≠ e) => grade j) j hj))
  obtain ⟨c₀, hc₀, r, hr, hcr⟩ := AddSubgroup.mem_sup.1 (h1 (h.level_le_iSup_inf_grade s hc))
  exact ⟨c₀, hc₀.1, hc₀.2, r, hr.1, hr.2, hcr⟩

/-- The differential of a filtered complex carries a sum of elements of degrees other than `e`
to a sum of elements of degrees other than `e - 1`. -/
theorem IsFilteredComplex.d_mem_iSup_ne (h : IsFilteredComplex g grade level d) {e : ℤ} {r : M}
    (hr : r ∈ ⨆ j, ⨆ (_ : j ≠ e), grade j) : d r ∈ ⨆ j, ⨆ (_ : j ≠ e - 1), grade j := by
  have h1 : (⨆ j, ⨆ (_ : j ≠ e), grade j) ≤
      (⨆ j, ⨆ (_ : j ≠ e - 1), grade j).comap d.toAddMonoidHom := by
    refine iSup₂_le fun j hj x hx => ?_
    exact (le_iSup₂ (f := fun j (_ : j ≠ e - 1) => grade j) (j - 1) (by omega))
      (h.d_mem_grade j x hx)
  exact h1 hr

/-- In a filtered complex the part of degree `e` of a cycle of a level is a cycle of the
level. -/
theorem IsFilteredComplex.exists_cycle_of_mem_level (h : IsFilteredComplex g grade level d)
    {s : ι → ℚ} {c : M} (hc : c ∈ level s) (hdc : d c = 0) (e : ℤ) :
    ∃ c₀ ∈ level s, c₀ ∈ grade e ∧ d c₀ = 0 ∧
      ∃ r ∈ level s, r ∈ ⨆ j, ⨆ (_ : j ≠ e), grade j ∧ c₀ + r = c := by
  obtain ⟨c₀, hc₀, hc₀e, r, hr, hre, hcr⟩ := h.exists_add_of_mem_level hc e
  refine ⟨c₀, hc₀, hc₀e, ?_, r, hr, hre, hcr⟩
  have hind := ((GradedModule.isInternal_addSubgroup_iff grade).1 h.grade_isInternal).1 (e - 1)
  have h1 : d c₀ ∈ grade (e - 1) := h.d_mem_grade e c₀ hc₀e
  have h2 : d c₀ ∈ ⨆ j, ⨆ (_ : j ≠ e - 1), grade j := by
    have h3 : d c₀ = -d r := by
      rw [← hcr, map_add] at hdc
      exact eq_neg_of_add_eq_zero_left hdc
    rw [h3]
    exact neg_mem (h.d_mem_iSup_ne hre)
  have h4 := hind.le_bot
    (show d c₀ ∈ grade (e - 1) ⊓ ⨆ j, ⨆ (_ : j ≠ e - 1), grade j from ⟨h1, h2⟩)
  simpa using h4

end Graded

section Invariance

variable {R R' : Type u} [CommRing R] [CommRing R'] {ρ : R →+* R'} {ι : Type w'} {C B : Type v}
  [AddCommGroup C] [Module R C] [AddCommGroup B] [Module R' B] {gradeC : ℤ → AddSubgroup C}
  {levelC : (ι → ℚ) → Submodule R C} {dC : C →ₗ[R] C} {gradeB : ℤ → AddSubgroup B}
  {levelB : (ι → ℚ) → Submodule R' B} {dB : B →ₗ[R'] B} {φ : C →ₛₗ[ρ] B}

/-- Along a filtered quasi-isomorphism, if the cycles of degree `e` of the level `s` of the
target bound in that level, then so do those of the source. -/
theorem IsFilteredQuasiIso.exists_boundary_of_target
    (hφ : IsFilteredQuasiIso gradeC levelC dC gradeB levelB dB φ) {s : ι → ℚ} {e : ℤ}
    (hB : ∀ b ∈ levelB s, b ∈ gradeB e → dB b = 0 → ∃ b' ∈ levelB s, dB b' = b) :
    ∀ c ∈ levelC s, c ∈ gradeC e → dC c = 0 → ∃ c' ∈ levelC s, dC c' = c := by
  obtain ⟨hg, hl, hd, hq⟩ := hφ
  intro c hc hce hdc
  exact (hq s).1 c hc hdc
    (hB (φ c) (hl s c hc) (hg e c hce) (by rw [← hd, hdc, map_zero]))

end Invariance

section InvarianceComplex

variable {k : Type u} [CommRing k] {σ τ : Type w} {ι : Type w'} {C B : Type v}
  [AddCommGroup C] [Module (MvPolynomial σ k) C] [AddCommGroup B] [Module (MvPolynomial τ k) B]
  {g : σ → ι → ℚ} {gB : τ → ι → ℚ} {gradeC : ℤ → AddSubgroup C}
  {levelC : (ι → ℚ) → Submodule (MvPolynomial σ k) C} {dC : C →ₗ[MvPolynomial σ k] C}
  {gradeB : ℤ → AddSubgroup B} {levelB : (ι → ℚ) → Submodule (MvPolynomial τ k) B}
  {dB : B →ₗ[MvPolynomial τ k] B} {ρ : MvPolynomial σ k →+* MvPolynomial τ k}
  {ψ : C →ₛₗ[ρ] B}

/-- Along a filtered quasi-isomorphism of filtered complexes, if the cycles of degree `e` of the
level `s` of the source bound in that level, then so do those of the target: a cycle of degree
`e` of the target is homologous to the image of a cycle of the source, whose part of degree `e`
is a cycle of the level, and the parts of the other degrees cancel. -/
theorem IsFilteredQuasiIso.exists_boundary_of_source
    (hC : IsFilteredComplex g gradeC levelC dC) (hB : IsFilteredComplex gB gradeB levelB dB)
    (hψ : IsFilteredQuasiIso gradeC levelC dC gradeB levelB dB ψ) {s : ι → ℚ} {e : ℤ}
    (hCe : ∀ c ∈ levelC s, c ∈ gradeC e → dC c = 0 → ∃ c' ∈ levelC s, dC c' = c) :
    ∀ b ∈ levelB s, b ∈ gradeB e → dB b = 0 → ∃ b' ∈ levelB s, dB b' = b := by
  obtain ⟨hg, hl, hd, hq⟩ := hψ
  intro b hb hbe hdb
  obtain ⟨c, hc, hdc, b₁, hb₁, hdb₁⟩ := (hq s).2 b hb hdb
  obtain ⟨c₀, hc₀, hc₀e, hdc₀, r, -, hre, hcr⟩ := hC.exists_cycle_of_mem_level hc hdc e
  obtain ⟨c', hc', hdc'⟩ := hCe c₀ hc₀ hc₀e hdc₀
  obtain ⟨b₂, hb₂, hb₂e, r', -, hr'e, hbr⟩ := hB.exists_add_of_mem_level hb₁ (e + 1)
  have hdb₂ : dB b₂ ∈ gradeB e := by
    have := hB.d_mem_grade (e + 1) b₂ hb₂e
    rwa [add_sub_cancel_right] at this
  have hdr' : dB r' ∈ ⨆ j, ⨆ (_ : j ≠ e), gradeB j := by
    have := hB.d_mem_iSup_ne hr'e
    rwa [add_sub_cancel_right] at this
  have hψr : ψ r ∈ ⨆ j, ⨆ (_ : j ≠ e), gradeB j := by
    have hle : (⨆ j, ⨆ (_ : j ≠ e), gradeC j) ≤
        (⨆ j, ⨆ (_ : j ≠ e), gradeB j).comap ψ.toAddMonoidHom := by
      refine iSup₂_le fun j hj x hx => ?_
      exact (le_iSup₂ (f := fun j (_ : j ≠ e) => gradeB j) j hj) (hg j x hx)
    exact hle hre
  -- the part of degree `e` of the relation `dB b₁ = ψ c - b`
  have hkey : b - ψ c₀ + dB b₂ = ψ r - dB r' := by
    have h1 : dB b₂ + dB r' = ψ c₀ + ψ r - b := by
      rw [← map_add, hbr, hdb₁, ← hcr, map_add]
    have h2 : dB b₂ = ψ c₀ + ψ r - b - dB r' := eq_sub_of_add_eq h1
    rw [h2]
    abel
  have hind := ((GradedModule.isInternal_addSubgroup_iff gradeB).1 hB.grade_isInternal).1 e
  have hzero : b - ψ c₀ + dB b₂ = 0 := by
    have h5 : b - ψ c₀ + dB b₂ ∈ gradeB e := add_mem (sub_mem hbe (hg e c₀ hc₀e)) hdb₂
    have h6 : b - ψ c₀ + dB b₂ ∈ ⨆ j, ⨆ (_ : j ≠ e), gradeB j := by
      rw [hkey]
      exact sub_mem hψr hdr'
    have h3 := hind.le_bot
      (show b - ψ c₀ + dB b₂ ∈ gradeB e ⊓ ⨆ j, ⨆ (_ : j ≠ e), gradeB j from ⟨h5, h6⟩)
    simpa using h3
  refine ⟨ψ c' - b₂, sub_mem (hl s c' hc') hb₂, ?_⟩
  rw [map_sub, ← hd, hdc']
  have h4 : b = ψ c₀ - dB b₂ := by
    have := eq_neg_of_add_eq_zero_left hzero
    rw [sub_eq_iff_eq_add] at this
    rw [this]
    abel
  exact h4.symm

end InvarianceComplex

section InvarianceRelation

variable {k : Type u} [CommRing k] {σ τ τ' : Type w} {ι : Type w'} {A B : Type v}
  [AddCommGroup A] [Module (MvPolynomial τ k) A] [AddCommGroup B] [Module (MvPolynomial τ' k) B]
  {g : σ → ι → ℚ} {gA : τ → ι → ℚ} {gB : τ' → ι → ℚ} {u : σ → τ} {u' : σ → τ'}
  {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial τ k) A}
  {dA : A →ₗ[MvPolynomial τ k] A} {gradeB : ℤ → AddSubgroup B}
  {levelB : (ι → ℚ) → Submodule (MvPolynomial τ' k) B} {dB : B →ₗ[MvPolynomial τ' k] B}

/-- **The vanishing of the homology of a level in a degree is invariant.**  If two complexes are
quasi-isomorphic and the second is a filtered complex, and every cycle of degree `e` of the level
`s` of the first bounds in that level, then the same holds for the second. -/
theorem FilteredQuasiIsomorphicAlong.exists_boundary_of_grade
    (hB : IsFilteredComplex gB gradeB levelB dB)
    (h : FilteredQuasiIsomorphicAlong g u u' gradeA levelA dA gradeB levelB dB) (s : ι → ℚ) (e : ℤ)
    (hA : ∀ a ∈ levelA s, a ∈ gradeA e → dA a = 0 → ∃ a' ∈ levelA s, dA a' = a) :
    ∀ b ∈ levelB s, b ∈ gradeB e → dB b = 0 → ∃ b' ∈ levelB s, dB b' = b := by
  obtain ⟨C, _, _, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩ := h
  exact hψ.exists_boundary_of_source hC hB (hφ.exists_boundary_of_target hA)

/-- For two quasi-isomorphic filtered complexes, the cycles of degree `e` of the level `s` of one
all bound in that level exactly when those of the other do. -/
theorem FilteredQuasiIsomorphicAlong.forall_exists_boundary_iff
    (hA : IsFilteredComplex gA gradeA levelA dA) (hB : IsFilteredComplex gB gradeB levelB dB)
    (h : FilteredQuasiIsomorphicAlong g u u' gradeA levelA dA gradeB levelB dB) (s : ι → ℚ)
    (e : ℤ) :
    (∀ a ∈ levelA s, a ∈ gradeA e → dA a = 0 → ∃ a' ∈ levelA s, dA a' = a) ↔
      ∀ b ∈ levelB s, b ∈ gradeB e → dB b = 0 → ∃ b' ∈ levelB s, dB b' = b := by
  refine ⟨h.exists_boundary_of_grade hB s e, ?_⟩
  obtain ⟨C, i₁, i₂, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩ := h
  exact FilteredQuasiIsomorphicAlong.exists_boundary_of_grade hA
    ⟨C, i₁, i₂, gradeC, levelC, dC, hC, ⟨ψ, hψ⟩, φ, hφ⟩ s e

end InvarianceRelation

section DegreeShift

/-- The grading of an abelian group concentrated in one degree is an internal direct sum. -/
theorem isInternal_ite_top (M : Type u) [AddCommGroup M] (n : ℤ) :
    DirectSum.IsInternal (fun e : ℤ => if e = n then (⊤ : AddSubgroup M) else ⊥) := by
  rw [GradedModule.isInternal_addSubgroup_iff]
  constructor
  · intro i
    by_cases hi : i = n
    · subst hi
      have : (⨆ j, ⨆ (_ : j ≠ i), (if j = i then (⊤ : AddSubgroup M) else ⊥)) = ⊥ := by
        refine le_bot_iff.1 (iSup₂_le fun j hj => ?_)
        simp [hj]
      rw [this]
      exact disjoint_bot_right
    · simp [hi]
  · refine eq_top_iff.2 (le_trans ?_ (le_iSup _ n))
    simp

variable {k : Type u} [CommRing k]

/-- **A filtered complex with two generators.**  Over the polynomial ring in no variables, the
module with the basis `a0` of degree `m` and `a1` of degree `m + 1`, with `d a1 = a0` and
`d a0 = 0`, whose level `s` is spanned by `a0` for `s < 1` and is everything for `s ≥ 1`, is a
filtered complex. -/
theorem isFilteredComplex_two_term (g : Empty → Unit → ℚ) (m : ℤ) :
    IsFilteredComplex (k := k) g
      (fun e : ℤ => (AddSubgroup.prod (if e = m then ⊤ else ⊥) (if e = m + 1 then ⊤ else ⊥) :
        AddSubgroup (MvPolynomial Empty k × MvPolynomial Empty k)))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else Submodule.prod ⊤ ⊥)
      ((LinearMap.inl (MvPolynomial Empty k) (MvPolynomial Empty k) (MvPolynomial Empty k)).comp
        (LinearMap.snd (MvPolynomial Empty k) (MvPolynomial Empty k)
          (MvPolynomial Empty k))) where
  weight_nonneg i := i.elim
  grade_isInternal :=
    GradedModule.isInternal_prod (isInternal_ite_top _ m) (isInternal_ite_top _ (m + 1))
  C_smul_mem_grade a e b hb := by
    by_cases h1 : e = m <;> by_cases h2 : e = m + 1 <;>
      simp_all [AddSubgroup.mem_prod]
  X_smul_mem_grade i := i.elim
  level_mono s t hst := by
    by_cases ht : 1 ≤ t ()
    · simp [ht]
    · have hs : ¬ 1 ≤ s () := fun h => ht (h.trans (hst ()))
      simp [ht, hs]
  X_smul_mem_level i := i.elim
  exists_level_eq_top := ⟨fun _ => 1, fun s hs => by simp [hs ()]⟩
  level_le_iSup_inf_grade s b hb := by
    have h1 : ((b.1, 0) : MvPolynomial Empty k × MvPolynomial Empty k) ∈
        ⨆ e : ℤ, (if 1 ≤ s () then (⊤ : Submodule (MvPolynomial Empty k)
          (MvPolynomial Empty k × MvPolynomial Empty k)) else Submodule.prod ⊤ ⊥).toAddSubgroup ⊓
          (AddSubgroup.prod (if e = m then ⊤ else ⊥) (if e = m + 1 then ⊤ else ⊥) :
            AddSubgroup (MvPolynomial Empty k × MvPolynomial Empty k)) := by
      refine AddSubgroup.mem_iSup_of_mem m ⟨?_, ?_⟩
      · by_cases hs : 1 ≤ s () <;> simp [hs]
      · simp [AddSubgroup.mem_prod]
    by_cases hs : 1 ≤ s ()
    · have h2 : ((0, b.2) : MvPolynomial Empty k × MvPolynomial Empty k) ∈
          ⨆ e : ℤ, (if 1 ≤ s () then (⊤ : Submodule (MvPolynomial Empty k)
            (MvPolynomial Empty k × MvPolynomial Empty k)) else
              Submodule.prod ⊤ ⊥).toAddSubgroup ⊓
            (AddSubgroup.prod (if e = m then ⊤ else ⊥) (if e = m + 1 then ⊤ else ⊥) :
              AddSubgroup (MvPolynomial Empty k × MvPolynomial Empty k)) := by
        refine AddSubgroup.mem_iSup_of_mem (m + 1) ⟨?_, ?_⟩
        · simp [hs]
        · simp [AddSubgroup.mem_prod]
      have h3 := add_mem h1 h2
      rwa [Prod.mk_add_mk, add_zero, zero_add] at h3
    · have hb2 : b.2 = 0 := by simpa [hs, Submodule.mem_prod] using hb
      have hb' : b = (b.1, 0) := Prod.ext rfl hb2
      rw [hb']
      exact h1
  d_mem_level s b hb := by
    by_cases hs : 1 ≤ s () <;> simp [hs, Submodule.mem_prod]
  d_mem_grade e b hb := by
    by_cases h2 : e = m + 1
    · simp [AddSubgroup.mem_prod, h2]
    · have hb2 : b.2 = 0 := by simpa [AddSubgroup.mem_prod, h2] using hb.2
      simp [AddSubgroup.mem_prod, hb2]
  d_comp_d := by
    ext <;> simp

/-- Membership in the level `0` of the complex `k a0 + k a1` whose level `s` is spanned by `a0`
for `s < 1`. -/
theorem mem_ite_prod_top_bot {b : MvPolynomial Empty k × MvPolynomial Empty k} :
    b ∈ (if 1 ≤ (0 : Unit → ℚ) () then
        (⊤ : Submodule (MvPolynomial Empty k) (MvPolynomial Empty k × MvPolynomial Empty k))
      else Submodule.prod ⊤ ⊥) ↔ b.2 = 0 := by
  have h10 : ¬ (1 : ℚ) ≤ 0 := by norm_num
  simp [h10, Submodule.mem_prod]

/-- **A filtered complex is not quasi-isomorphic to its degree shift.**  Let `A` have the basis
`a0` of degree `0` and `a1` of degree `1` over the polynomial ring in no variables, with
`d a1 = a0`, the level `s` being spanned by `a0` for `s < 1` and all of `A` for `s ≥ 1`; so the
only homology of its levels is the class of `a0`, of degree `0`, in the levels `s < 1`.  Then `A`
is not quasi-isomorphic to the same complex with `a0` in degree `1` and `a1` in degree `2`. -/
theorem not_filteredQuasiIsomorphic_degree_shift [Nontrivial k] (g : Empty → Unit → ℚ) :
    ¬ FilteredQuasiIsomorphic (k := k) g
      (fun e : ℤ => (AddSubgroup.prod (if e = 0 then ⊤ else ⊥) (if e = 1 then ⊤ else ⊥) :
        AddSubgroup (MvPolynomial Empty k × MvPolynomial Empty k)))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else Submodule.prod ⊤ ⊥)
      ((LinearMap.inl (MvPolynomial Empty k) (MvPolynomial Empty k) (MvPolynomial Empty k)).comp
        (LinearMap.snd (MvPolynomial Empty k) (MvPolynomial Empty k) (MvPolynomial Empty k)))
      (fun e : ℤ => (AddSubgroup.prod (if e = 1 then ⊤ else ⊥) (if e = 2 then ⊤ else ⊥) :
        AddSubgroup (MvPolynomial Empty k × MvPolynomial Empty k)))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else Submodule.prod ⊤ ⊥)
      ((LinearMap.inl (MvPolynomial Empty k) (MvPolynomial Empty k) (MvPolynomial Empty k)).comp
        (LinearMap.snd (MvPolynomial Empty k) (MvPolynomial Empty k)
          (MvPolynomial Empty k))) := by
  rintro ⟨C, _, _, gradeC, levelC, dC, hC, ⟨φ, hφg, hφl, hφd, hφq⟩, ψ, hψg, hψl, hψd, hψq⟩
  -- the class of `a0` in the level `0` lifts to a cycle `c` of the level `0` of `C`
  obtain ⟨c, hc, hdc, a', ha', hda'⟩ := (hφq 0).2 (1, 0) (mem_ite_prod_top_bot.2 rfl) (by simp)
  have ha'2 : a'.2 = 0 := mem_ite_prod_top_bot.1 ha'
  have hφc : φ c = (1, 0) := by
    have h0 : φ c - (1, 0) = 0 := by
      rw [← hda']
      refine Prod.ext ?_ ?_ <;> simp [ha'2]
    exact sub_eq_zero.1 h0
  -- its part `c₀` of degree `0` is a cycle of the level, with the same image
  obtain ⟨c₀, hc₀, hc₀e, hdc₀, r, hr, hre, hcr⟩ := hC.exists_cycle_of_mem_level hc hdc 0
  have h1 : (φ c₀).2 = 0 := by
    have := hφg 0 c₀ hc₀e
    simpa [AddSubgroup.mem_prod] using this
  have h2 : (φ r).1 = 0 := by
    have hle : (⨆ j, ⨆ (_ : j ≠ 0), gradeC j) ≤
        (AddSubgroup.prod ⊥ ⊤ : AddSubgroup (MvPolynomial Empty k × MvPolynomial Empty k)).comap
          φ.toAddMonoidHom := by
      refine iSup₂_le fun j hj x hx => ?_
      have := hφg j x hx
      simp only [AddSubgroup.mem_prod, hj, if_false, AddSubgroup.mem_bot] at this
      exact AddSubgroup.mem_prod.2 ⟨AddSubgroup.mem_bot.2 this.1, AddSubgroup.mem_top _⟩
    exact AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 (hle hre)).1
  have hφc₀ : φ c₀ = (1, 0) := by
    have h3 : φ c₀ + φ r = (1, 0) := by rw [← map_add, hcr, hφc]
    have h4 := congrArg Prod.fst h3
    simp only [Prod.fst_add, h2, add_zero] at h4
    exact Prod.ext h4 h1
  -- the shifted complex has nothing in degree `0`, so `c₀` bounds in the level `0` of `C`
  have hψc₀ : ψ c₀ = 0 := by
    have := hψg 0 c₀ hc₀e
    simpa [AddSubgroup.mem_prod, Prod.ext_iff] using this
  obtain ⟨c', hc', hdc'⟩ := (hψq 0).1 c₀ hc₀ hdc₀ ⟨0, zero_mem _, by rw [map_zero, hψc₀]⟩
  -- hence `a0` bounds in the level `0` of `A`, which it does not
  have h5 : (φ c').2 = 0 := mem_ite_prod_top_bot.1 (hφl 0 c' hc')
  have h6 : φ c₀ = 0 := by
    rw [← hdc', hφd]
    exact Prod.ext h5 rfl
  rw [hφc₀] at h6
  exact one_ne_zero (congrArg Prod.fst h6)

/-- Membership in the level `0` of a family of levels that is a line for `s < 1`. -/
theorem mem_ite_span_singleton {x : (MvPolynomial Empty k × MvPolynomial Empty k) ×
    (MvPolynomial Empty k × MvPolynomial Empty k)} :
    x ∈ (if 1 ≤ (0 : Unit → ℚ) () then
        (⊤ : Submodule (MvPolynomial Empty k) ((MvPolynomial Empty k × MvPolynomial Empty k) ×
          (MvPolynomial Empty k × MvPolynomial Empty k)))
      else Submodule.span (MvPolynomial Empty k) {((1, 0), (1, 0))}) ↔
      x ∈ Submodule.span (MvPolynomial Empty k) {((1, 0), (1, 0))} := by
  have h10 : ¬ (1 : ℚ) ≤ 0 := by norm_num
  simp [h10]

/-- **A level spanned by a sum of two elements of different degrees is not allowed.**  On the sum
of the complex `k a0 + k a1` of `Grid.not_filteredQuasiIsomorphic_degree_shift` and of its degree
shift, let the level `s` be the line spanned by the sum of the two copies of `a0` for `s < 1` and
everything for `s ≥ 1`.  All the laws of a filtered complex hold but the last: the line is not
the sum of its parts of each degree.  This is the third complex through which, without that
law, the complex would be quasi-isomorphic to its degree shift. -/
theorem not_isFilteredComplex_of_level_eq_span_add [Nontrivial k] (g : Empty → Unit → ℚ) :
    ¬ IsFilteredComplex (k := k) g
      (fun e : ℤ => (AddSubgroup.prod
        (AddSubgroup.prod (if e = 0 then ⊤ else ⊥) (if e = 1 then ⊤ else ⊥))
        (AddSubgroup.prod (if e = 1 then ⊤ else ⊥) (if e = 2 then ⊤ else ⊥)) :
        AddSubgroup ((MvPolynomial Empty k × MvPolynomial Empty k) ×
          (MvPolynomial Empty k × MvPolynomial Empty k))))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else
        Submodule.span (MvPolynomial Empty k) {((1, 0), (1, 0))})
      (((LinearMap.inl (MvPolynomial Empty k) (MvPolynomial Empty k) (MvPolynomial Empty k)).comp
          (LinearMap.snd (MvPolynomial Empty k) (MvPolynomial Empty k)
            (MvPolynomial Empty k))).prodMap
        ((LinearMap.inl (MvPolynomial Empty k) (MvPolynomial Empty k) (MvPolynomial Empty k)).comp
          (LinearMap.snd (MvPolynomial Empty k) (MvPolynomial Empty k)
            (MvPolynomial Empty k)))) := by
  intro h
  obtain ⟨c₀, hc₀, hc₀e, r, -, hre, hcr⟩ :=
    h.exists_add_of_mem_level (mem_ite_span_singleton.2 (Submodule.subset_span rfl)) 0
  -- the part of degree `0` lies on the line and has no component in the second copy
  have h1 : c₀.1.1 = 0 := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (mem_ite_span_singleton.1 hc₀)
    have ha : a = 0 := by simpa using hc₀e.2.1
    simp [ha]
  -- the rest has no component of degree `0`
  have h2 : r.1.1 = 0 := by
    have hle : (⨆ j : ℤ, ⨆ (_ : j ≠ 0), (AddSubgroup.prod
        (AddSubgroup.prod (if j = 0 then ⊤ else ⊥) (if j = 1 then ⊤ else ⊥))
        (AddSubgroup.prod (if j = 1 then ⊤ else ⊥) (if j = 2 then ⊤ else ⊥)) :
        AddSubgroup ((MvPolynomial Empty k × MvPolynomial Empty k) ×
          (MvPolynomial Empty k × MvPolynomial Empty k)))) ≤
        AddSubgroup.prod (AddSubgroup.prod ⊥ ⊤) ⊤ := by
      refine iSup₂_le fun j hj x hx => ?_
      have := hx.1.1
      simp only [hj, if_false] at this
      exact ⟨⟨this, trivial⟩, trivial⟩
    exact (hle hre).1.1
  have h3 := congrArg (fun x : (MvPolynomial Empty k × MvPolynomial Empty k) ×
    (MvPolynomial Empty k × MvPolynomial Empty k) => x.1.1) hcr
  simp only [Prod.fst_add, h1, h2, add_zero] at h3
  exact zero_ne_one h3

end DegreeShift

end Grid
