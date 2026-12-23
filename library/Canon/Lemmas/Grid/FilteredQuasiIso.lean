/-
Consequences of the laws of a filtered complex, and basic facts on filtered quasi-isomorphisms.
-/
import Canon.Grid.Filtered
import Canon.Lemmas.GradedModule.Internal
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
# Filtered complexes and filtered quasi-isomorphisms

Consequences of the laws of `Grid.IsFilteredComplex`; the identity and the filtered chain
homotopy equivalences are filtered quasi-isomorphisms; a filtered quasi-isomorphism is a filtered
chain map inducing bijections on the homology of all levels; quasi-isomorphism of filtered
complexes is reflexive and symmetric, holds between isomorphic complexes and preserves the
vanishing of the homology of every level.  Shifts and mapping cones of filtered chain maps are
filtered complexes; the levels of the cone are acyclic exactly when the map is a filtered
quasi-isomorphism; the cones of chain homotopic maps are quasi-isomorphic; the cone of a variable
acting injectively and strictly is quasi-isomorphic to the quotient by that variable.  Filtered
quasi-isomorphisms compose, the two projections of a homotopy pullback along a filtered
quasi-isomorphism are filtered quasi-isomorphisms, and so quasi-isomorphism of filtered complexes
is transitive.
-/

universe u v w w'

namespace Grid

/-- If two subgroups are the sums of their homogeneous parts, so is their product, for the
grading of the product by the products of the pieces, the degrees of the first factor being
reindexed along a bijection. -/
theorem prod_le_iSup_inf_prod {A B : Type v} [AddCommGroup A] [AddCommGroup B]
    {LA : AddSubgroup A} {LB : AddSubgroup B} {GA : ℤ → AddSubgroup A} {GB : ℤ → AddSubgroup B}
    (π : ℤ ≃ ℤ) (hA : LA ≤ ⨆ e, LA ⊓ GA e) (hB : LB ≤ ⨆ e, LB ⊓ GB e) :
    LA.prod LB ≤ ⨆ e, LA.prod LB ⊓ (GA (π e)).prod (GB e) := by
  intro x hx
  have h1 : ((x.1, 0) : A × B) ∈ ⨆ e, LA.prod LB ⊓ (GA (π e)).prod (GB e) := by
    refine AddSubgroup.iSup_induction (C := fun a => ((a, 0) : A × B) ∈
      ⨆ e, LA.prod LB ⊓ (GA (π e)).prod (GB e)) _ (hA hx.1) (fun e a ha => ?_) (zero_mem _)
      fun a a' ha ha' => ?_
    · refine AddSubgroup.mem_iSup_of_mem (π.symm e) ⟨⟨ha.1, LB.zero_mem⟩, ?_, (GB _).zero_mem⟩
      rw [Equiv.apply_symm_apply]
      exact ha.2
    · have h := add_mem ha ha'
      rwa [Prod.mk_add_mk, add_zero] at h
  have h2 : ((0, x.2) : A × B) ∈ ⨆ e, LA.prod LB ⊓ (GA (π e)).prod (GB e) := by
    refine AddSubgroup.iSup_induction (C := fun b => ((0, b) : A × B) ∈
      ⨆ e, LA.prod LB ⊓ (GA (π e)).prod (GB e)) _ (hB hx.2) (fun e b hb => ?_) (zero_mem _)
      fun b b' hb hb' => ?_
    · exact AddSubgroup.mem_iSup_of_mem e ⟨⟨LA.zero_mem, hb.1⟩, (GA _).zero_mem, hb.2⟩
    · have h := add_mem hb hb'
      rwa [Prod.mk_add_mk, add_zero] at h
  have h := add_mem h1 h2
  rwa [Prod.mk_add_mk, add_zero, zero_add] at h

section Complex

variable {k : Type u} [CommRing k] {σ : Type w} {ι : Type w'} {M : Type v} [AddCommGroup M]
  [Module (MvPolynomial σ k) M] {g : σ → ι → ℚ} {grade : ℤ → AddSubgroup M}
  {level : (ι → ℚ) → Submodule (MvPolynomial σ k) M} {d : M →ₗ[MvPolynomial σ k] M}

/-- In a filtered complex the level `s - g i`, into which the variable `U_i` carries the level
`s`, is contained in the level `s`. -/
theorem IsFilteredComplex.level_sub_le (h : IsFilteredComplex g grade level d) (i : σ)
    (s : ι → ℚ) : level (s - g i) ≤ level s :=
  h.level_mono _ _ (sub_le_self s (h.weight_nonneg i))

/-- The graded pieces of a filtered complex in two different degrees meet in zero. -/
theorem IsFilteredComplex.grade_inf_grade (h : IsFilteredComplex g grade level d) {e e' : ℤ}
    (hee' : e ≠ e') : grade e ⊓ grade e' = ⊥ := by
  have hind := ((GradedModule.isInternal_addSubgroup_iff grade).1 h.grade_isInternal).1
  exact (hind.pairwiseDisjoint hee').eq_bot

/-- The graded pieces of a filtered complex span it. -/
theorem IsFilteredComplex.iSup_grade (h : IsFilteredComplex g grade level d) :
    ⨆ e, grade e = ⊤ :=
  ((GradedModule.isInternal_addSubgroup_iff grade).1 h.grade_isInternal).2

/-- Shifting the grading and the filtration of a filtered complex gives a filtered complex: the
piece of degree `e` of the shifted complex is the piece of degree `e + a`, and its level `s` is
the level `s + b`. -/
theorem IsFilteredComplex.shift (h : IsFilteredComplex g grade level d) (a : ℤ) (b : ι → ℚ) :
    IsFilteredComplex g (fun e => grade (e + a)) (fun s => level (s + b)) d where
  weight_nonneg := h.weight_nonneg
  grade_isInternal := GradedModule.isInternal_comp_equiv (Equiv.addRight a) h.grade_isInternal
  C_smul_mem_grade c e m hm := h.C_smul_mem_grade c _ m hm
  X_smul_mem_grade i e m hm := by
    have h1 := h.X_smul_mem_grade i _ m hm
    have he : e + a - 2 = e - 2 + a := by ring
    rwa [he] at h1
  level_mono s t hst := h.level_mono _ _ (add_le_add_left hst b)
  X_smul_mem_level i s m hm := by
    have h1 := h.X_smul_mem_level i _ m hm
    have hs : s + b - g i = s - g i + b := by abel
    rwa [hs] at h1
  exists_level_eq_top := by
    obtain ⟨s₀, hs₀⟩ := h.exists_level_eq_top
    exact ⟨s₀ - b, fun s hs => hs₀ _ (sub_le_iff_le_add.1 hs)⟩
  level_le_iSup_inf_grade s :=
    (h.level_le_iSup_inf_grade (s + b)).trans
      ((Equiv.addRight a).iSup_comp (g := fun e => (level (s + b)).toAddSubgroup ⊓ grade e)).ge
  d_mem_level s m hm := h.d_mem_level _ m hm
  d_mem_grade e m hm := by
    have h1 := h.d_mem_grade _ m hm
    have he : e + a - 1 = e - 1 + a := by ring
    rwa [he] at h1
  d_comp_d := h.d_comp_d

/-- In a filtered complex the `j`-th power of a variable lowers the degree by `2 * j`. -/
theorem IsFilteredComplex.X_pow_smul_mem_grade (h : IsFilteredComplex g grade level d) (i : σ)
    (j : ℕ) {e : ℤ} {x : M} (hx : x ∈ grade e) :
    (MvPolynomial.X i ^ j : MvPolynomial σ k) • x ∈ grade (e - 2 * j) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have h1 := h.X_smul_mem_grade i _ _ ih
    have he : e - 2 * (j : ℤ) - 2 = e - 2 * ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [he, smul_smul, ← pow_succ'] at h1
    exact h1

/-- In a filtered complex the `j`-th power of the variable `U_i` carries the level `s` into the
level `s - j • g i`. -/
theorem IsFilteredComplex.X_pow_smul_mem_level (h : IsFilteredComplex g grade level d) (i : σ)
    (j : ℕ) {s : ι → ℚ} {x : M} (hx : x ∈ level s) :
    (MvPolynomial.X i ^ j : MvPolynomial σ k) • x ∈ level (s - j • g i) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have h1 := h.X_smul_mem_level i _ _ ih
    have hs : s - j • g i - g i = s - (j + 1) • g i := by rw [add_smul, one_smul]; abel
    rw [hs, smul_smul, ← pow_succ'] at h1
    exact h1

/-- In a filtered complex the monomial `a U^m` carries the piece of degree `e` into the piece of
degree `e - 2 (m_1 + ⋯ + m_n)`. -/
theorem IsFilteredComplex.monomial_smul_mem_grade (h : IsFilteredComplex g grade level d)
    (m : σ →₀ ℕ) (a : k) {e : ℤ} {x : M} (hx : x ∈ grade e) :
    (MvPolynomial.monomial m a : MvPolynomial σ k) • x ∈
      grade (e - 2 * m.sum fun _ j => (j : ℤ)) := by
  classical
  induction m using Finsupp.induction with
  | zero => simpa using h.C_smul_mem_grade a e x hx
  | single_add i j f hi hj ih =>
    have h1 := h.X_pow_smul_mem_grade i j ih
    rw [smul_smul, ← MvPolynomial.monomial_single_add] at h1
    have he : e - 2 * (f.sum fun _ j => (j : ℤ)) - 2 * (j : ℤ) =
        e - 2 * (Finsupp.single i j + f).sum fun _ j => (j : ℤ) := by
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
        Finsupp.sum_single_index (by simp)]
      ring
    rw [he] at h1
    exact h1

/-- In a filtered complex the monomial `a U^m` carries the level `s` into the level
`s - (m_1 g(1) + ⋯ + m_n g(n))`. -/
theorem IsFilteredComplex.monomial_smul_mem_level (h : IsFilteredComplex g grade level d)
    (m : σ →₀ ℕ) (a : k) {s : ι → ℚ} {x : M} (hx : x ∈ level s) :
    (MvPolynomial.monomial m a : MvPolynomial σ k) • x ∈
      level (s - m.sum fun i j => j • g i) := by
  classical
  induction m using Finsupp.induction with
  | zero => simpa using (level s).smul_mem (MvPolynomial.C a) hx
  | single_add i j f hi hj ih =>
    have h1 := h.X_pow_smul_mem_level i j ih
    rw [smul_smul, ← MvPolynomial.monomial_single_add] at h1
    have hs : s - (f.sum fun i j => j • g i) - j • g i =
        s - (Finsupp.single i j + f).sum fun i j => j • g i := by
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul]),
        Finsupp.sum_single_index (by simp)]
      abel
    rw [hs] at h1
    exact h1

end Complex

section QuasiIso

variable {R R' : Type u} [CommRing R] [CommRing R'] {ρ : R →+* R'} {ι : Type w'} {A B : Type v}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R' B]
  {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule R A} {dA : A →ₗ[R] A}
  {gradeB : ℤ → AddSubgroup B} {levelB : (ι → ℚ) → Submodule R' B} {dB : B →ₗ[R'] B}

/-- The identity map of a graded and filtered module with an endomorphism is a filtered
quasi-isomorphism. -/
theorem isFilteredQuasiIso_id (gradeA : ℤ → AddSubgroup A) (levelA : (ι → ℚ) → Submodule R A)
    (dA : A →ₗ[R] A) : IsFilteredQuasiIso gradeA levelA dA gradeA levelA dA LinearMap.id := by
  refine ⟨fun e a ha => ha, fun s a ha => ha, fun a => rfl, fun s => ⟨?_, ?_⟩⟩
  · rintro a ha hda ⟨b, hb, hdb⟩
    exact ⟨b, hb, hdb⟩
  · intro b hb hdb
    exact ⟨b, hb, hdb, 0, zero_mem _, by simp⟩

/-- A filtered quasi-isomorphism preserves and reflects the vanishing of the homology of every
level: every cycle of the level `s` of the source bounds in that level exactly when every cycle
of the level `s` of the target does. -/
theorem IsFilteredQuasiIso.acyclic_iff {φ : A →ₛₗ[ρ] B}
    (h : IsFilteredQuasiIso gradeA levelA dA gradeB levelB dB φ) (s : ι → ℚ) :
    (∀ a ∈ levelA s, dA a = 0 → ∃ a' ∈ levelA s, dA a' = a) ↔
      ∀ b ∈ levelB s, dB b = 0 → ∃ b' ∈ levelB s, dB b' = b := by
  obtain ⟨-, hl, hc, hq⟩ := h
  constructor
  · intro hA b hb hdb
    obtain ⟨a, ha, hda, b', hb', hdb'⟩ := (hq s).2 b hb hdb
    obtain ⟨a', ha', rfl⟩ := hA a ha hda
    refine ⟨φ a' - b', sub_mem (hl s a' ha') hb', ?_⟩
    rw [map_sub, hdb', ← hc]
    abel
  · intro hB a ha hda
    have hcyc : dB (φ a) = 0 := by rw [← hc, hda, map_zero]
    exact (hq s).1 a ha hda (hB (φ a) (hl s a ha) hcyc)

/-- A filtered chain homotopy equivalence is a filtered quasi-isomorphism: a grading-preserving
filtered chain map `φ` with a filtered chain map `ψ` backwards and filtered maps `H`, `K` with
`∂H + H∂ = ψφ - 1` and `∂K + K∂ = φψ - 1`. -/
theorem isFilteredQuasiIso_of_homotopyEquiv {B : Type v} [AddCommGroup B] [Module R B]
    {gradeB : ℤ → AddSubgroup B} {levelB : (ι → ℚ) → Submodule R B} {dB : B →ₗ[R] B}
    (φ : A →ₗ[R] B) (ψ : B →ₗ[R] A) (H : A →ₗ[R] A) (K : B →ₗ[R] B)
    (hφg : ∀ e a, a ∈ gradeA e → φ a ∈ gradeB e)
    (hφl : ∀ s a, a ∈ levelA s → φ a ∈ levelB s) (hφd : ∀ a, φ (dA a) = dB (φ a))
    (hψl : ∀ s b, b ∈ levelB s → ψ b ∈ levelA s) (hψd : ∀ b, ψ (dB b) = dA (ψ b))
    (hHl : ∀ s a, a ∈ levelA s → H a ∈ levelA s) (hKl : ∀ s b, b ∈ levelB s → K b ∈ levelB s)
    (hH : ∀ a, dA (H a) + H (dA a) = ψ (φ a) - a) (hK : ∀ b, dB (K b) + K (dB b) = φ (ψ b) - b) :
    IsFilteredQuasiIso gradeA levelA dA gradeB levelB dB φ := by
  refine ⟨hφg, hφl, hφd, fun s => ⟨?_, ?_⟩⟩
  · rintro a ha hda ⟨b, hb, hdb⟩
    refine ⟨ψ b - H a, sub_mem (hψl s b hb) (hHl s a ha), ?_⟩
    have h1 := hH a
    rw [hda, map_zero, add_zero, ← hdb, hψd] at h1
    rw [map_sub, h1]
    abel
  · intro b hb hdb
    refine ⟨ψ b, hψl s b hb, ?_, K b, hKl s b hb, ?_⟩
    · rw [← hψd, hdb, map_zero]
    · have h1 := hK b
      rw [hdb, map_zero, add_zero] at h1
      exact h1

/-- The map induced by a chain map `φ` carrying the submodule `LA` into the submodule `LB`, from
the homology of `LA` to the homology of `LB`; the homology of a submodule is the quotient of its
cycles by the boundaries of its elements. -/
noncomputable def levelHomologyMap {LA : Submodule R A} {LB : Submodule R' B} (φ : A →ₛₗ[ρ] B)
    (hl : ∀ a ∈ LA, φ a ∈ LB) (hc : ∀ a, φ (dA a) = dB (φ a)) :
    (↥(LinearMap.ker dA ⊓ LA) ⧸ (LA.map dA).comap (LinearMap.ker dA ⊓ LA).subtype) →ₛₗ[ρ]
      (↥(LinearMap.ker dB ⊓ LB) ⧸ (LB.map dB).comap (LinearMap.ker dB ⊓ LB).subtype) :=
  Submodule.mapQ _ _
    ((φ.domRestrict (LinearMap.ker dA ⊓ LA)).codRestrict (LinearMap.ker dB ⊓ LB) fun a =>
      Submodule.mem_inf.2 ⟨by
        have h := LinearMap.mem_ker.1 (Submodule.mem_inf.1 a.2).1
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, ← hc, h, map_zero],
        hl _ (Submodule.mem_inf.1 a.2).2⟩)
    (by
      rintro ⟨a, ha⟩ ⟨a', ha', h⟩
      refine ⟨φ a', hl a' ha', ?_⟩
      rw [← hc, h]
      rfl)

/-- The induced map on the homology of a level sends the class of a cycle to the class of its
image. -/
theorem levelHomologyMap_mk {LA : Submodule R A} {LB : Submodule R' B} (φ : A →ₛₗ[ρ] B)
    (hl : ∀ a ∈ LA, φ a ∈ LB) (hc : ∀ a, φ (dA a) = dB (φ a)) (a : A)
    (ha : a ∈ LinearMap.ker dA ⊓ LA) (ha' : φ a ∈ LinearMap.ker dB ⊓ LB) :
    levelHomologyMap φ hl hc (Submodule.Quotient.mk ⟨a, ha⟩) = Submodule.Quotient.mk ⟨φ a, ha'⟩ :=
  rfl

/-- A grading-preserving filtered chain map is a filtered quasi-isomorphism exactly when it
induces a bijection from the homology of every level of the source to the homology of the level
of the target with the same index. -/
theorem isFilteredQuasiIso_iff_bijective (φ : A →ₛₗ[ρ] B)
    (hg : ∀ (e : ℤ) (a : A), a ∈ gradeA e → φ a ∈ gradeB e)
    (hl : ∀ (s : ι → ℚ), ∀ a ∈ levelA s, φ a ∈ levelB s) (hc : ∀ a, φ (dA a) = dB (φ a)) :
    IsFilteredQuasiIso gradeA levelA dA gradeB levelB dB φ ↔
      ∀ s, Function.Bijective (levelHomologyMap (dA := dA) (dB := dB) φ (hl s) hc) := by
  have hmem : ∀ s a, a ∈ LinearMap.ker dA ⊓ levelA s → φ a ∈ LinearMap.ker dB ⊓ levelB s := by
    intro s a ha
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 ha
    rw [LinearMap.mem_ker] at h1
    exact Submodule.mem_inf.2 ⟨by rw [LinearMap.mem_ker, ← hc, h1, map_zero], hl s a h2⟩
  have key : ∀ s, ((∀ a ∈ levelA s, dA a = 0 → (∃ b ∈ levelB s, dB b = φ a) →
        ∃ a' ∈ levelA s, dA a' = a) ∧
      (∀ b ∈ levelB s, dB b = 0 → ∃ a ∈ levelA s, dA a = 0 ∧ ∃ b' ∈ levelB s, dB b' = φ a - b)) ↔
      Function.Bijective (levelHomologyMap (dA := dA) (dB := dB) φ (hl s) hc) := by
    intro s
    refine and_congr ?_ ?_
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      constructor
      · intro h x hx
        induction x using Submodule.Quotient.induction_on with
        | _ x =>
          obtain ⟨a, ha⟩ := x
          rw [LinearMap.mem_ker, levelHomologyMap_mk φ (hl s) hc a ha (hmem s a ha),
            Submodule.Quotient.mk_eq_zero] at hx
          obtain ⟨b, hb, hdb⟩ := hx
          rw [Submodule.Quotient.mk_eq_zero]
          obtain ⟨a', ha', h'⟩ := h a ha.2 (LinearMap.mem_ker.1 ha.1) ⟨b, hb, hdb⟩
          exact ⟨a', ha', h'⟩
      · intro h a ha hda hb
        have hker : a ∈ LinearMap.ker dA ⊓ levelA s := ⟨LinearMap.mem_ker.2 hda, ha⟩
        have h0 := h (Submodule.Quotient.mk ⟨a, hker⟩) (by
          rw [LinearMap.mem_ker, levelHomologyMap_mk φ (hl s) hc a hker (hmem s a hker),
            Submodule.Quotient.mk_eq_zero]
          exact hb)
        rw [Submodule.Quotient.mk_eq_zero] at h0
        exact h0
    · constructor
      · intro h y
        induction y using Submodule.Quotient.induction_on with
        | _ y =>
          obtain ⟨b, hb⟩ := y
          obtain ⟨a, ha, hda, b', hb', hdb'⟩ := h b hb.2 (LinearMap.mem_ker.1 hb.1)
          have hker : a ∈ LinearMap.ker dA ⊓ levelA s := ⟨LinearMap.mem_ker.2 hda, ha⟩
          refine ⟨Submodule.Quotient.mk ⟨a, hker⟩, ?_⟩
          rw [levelHomologyMap_mk φ (hl s) hc a hker (hmem s a hker), Submodule.Quotient.eq]
          exact ⟨b', hb', hdb'⟩
      · intro h b hb hdb
        have hker : b ∈ LinearMap.ker dB ⊓ levelB s := ⟨LinearMap.mem_ker.2 hdb, hb⟩
        obtain ⟨x, hx⟩ := h (Submodule.Quotient.mk ⟨b, hker⟩)
        induction x using Submodule.Quotient.induction_on with
        | _ x =>
          obtain ⟨a, ha⟩ := x
          rw [levelHomologyMap_mk φ (hl s) hc a ha (hmem s a ha), Submodule.Quotient.eq] at hx
          obtain ⟨b', hb', hdb'⟩ := hx
          exact ⟨a, ha.2, LinearMap.mem_ker.1 ha.1, b', hb', hdb'⟩
  constructor
  · intro h s
    exact (key s).1 (h.2.2.2 s)
  · intro h
    exact ⟨hg, fun s a ha => hl s a ha, hc, fun s => (key s).2 (h s)⟩

end QuasiIso

section Quasi

variable {k : Type u} [CommRing k] {σ τ τ' : Type w} {ι : Type w'} {g : σ → ι → ℚ}
  {A B : Type v} [AddCommGroup A] [AddCommGroup B]

/-- The comparison of complexes over two polynomial rings used in the proofs of invariance: `A`
is a module over `k[τ]`, `B` over `k[τ']`, and there are a filtered complex over `k[σ]` and
filtered quasi-isomorphisms from it that are semilinear along the renamings by `u` and by `u'`.
By `Grid.FilteredQuasiIsomorphicAlong.restrictScalars` this gives
`Grid.FilteredQuasiIsomorphic` for `A` and `B` with their scalars restricted to `k[σ]`, and by
`Grid.filteredQuasiIsomorphicAlong_id_iff` it is that relation when both renamings are the
identity. -/
def FilteredQuasiIsomorphicAlong (g : σ → ι → ℚ) (u : σ → τ) (u' : σ → τ')
    [Module (MvPolynomial τ k) A] [Module (MvPolynomial τ' k) B]
    (gradeA : ℤ → AddSubgroup A) (levelA : (ι → ℚ) → Submodule (MvPolynomial τ k) A)
    (dA : A →ₗ[MvPolynomial τ k] A) (gradeB : ℤ → AddSubgroup B)
    (levelB : (ι → ℚ) → Submodule (MvPolynomial τ' k) B) (dB : B →ₗ[MvPolynomial τ' k] B) :
    Prop :=
  ∃ (C : Type v) (_ : AddCommGroup C) (_ : Module (MvPolynomial σ k) C)
    (gradeC : ℤ → AddSubgroup C) (levelC : (ι → ℚ) → Submodule (MvPolynomial σ k) C)
    (dC : C →ₗ[MvPolynomial σ k] C),
    IsFilteredComplex g gradeC levelC dC ∧
    (∃ φ : C →ₛₗ[(MvPolynomial.rename u : MvPolynomial σ k →ₐ[k] MvPolynomial τ k).toRingHom] A,
      IsFilteredQuasiIso gradeC levelC dC gradeA levelA dA φ) ∧
    ∃ ψ : C →ₛₗ[(MvPolynomial.rename u' : MvPolynomial σ k →ₐ[k] MvPolynomial τ' k).toRingHom] B,
      IsFilteredQuasiIso gradeC levelC dC gradeB levelB dB ψ

/-- A linear map over a polynomial ring, as a map semilinear along the renaming of the variables
by the identity. -/
noncomputable def renameIdSemilinear [Module (MvPolynomial σ k) A] [Module (MvPolynomial σ k) B]
    (f : A →ₗ[MvPolynomial σ k] B) :
    A →ₛₗ[(MvPolynomial.rename id : MvPolynomial σ k →ₐ[k] MvPolynomial σ k).toRingHom] B where
  toFun := f
  map_add' := f.map_add
  map_smul' p x := by simp [MvPolynomial.rename_id]

/-- A map semilinear along the renaming of the variables by the identity, as a linear map. -/
noncomputable def ofRenameIdSemilinear [Module (MvPolynomial σ k) A]
    [Module (MvPolynomial σ k) B]
    (f : A →ₛₗ[(MvPolynomial.rename id : MvPolynomial σ k →ₐ[k] MvPolynomial σ k).toRingHom] B) :
    A →ₗ[MvPolynomial σ k] B where
  toFun := f
  map_add' := f.map_add
  map_smul' p x := by
    have h := f.map_smulₛₗ p x
    simpa [MvPolynomial.rename_id] using h

section

variable [Module (MvPolynomial τ k) A] [Module (MvPolynomial τ' k) B]
  {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial τ k) A}
  {dA : A →ₗ[MvPolynomial τ k] A} {gradeB : ℤ → AddSubgroup B}
  {levelB : (ι → ℚ) → Submodule (MvPolynomial τ' k) B} {dB : B →ₗ[MvPolynomial τ' k] B}
  {u : σ → τ} {u' : σ → τ'}

/-- Quasi-isomorphism of filtered complexes is symmetric. -/
theorem FilteredQuasiIsomorphicAlong.symm
    (h : FilteredQuasiIsomorphicAlong g u u' gradeA levelA dA gradeB levelB dB) :
    FilteredQuasiIsomorphicAlong g u' u gradeB levelB dB gradeA levelA dA := by
  obtain ⟨C, i1, i2, gradeC, levelC, dC, hC, hφ, hψ⟩ := h
  exact ⟨C, i1, i2, gradeC, levelC, dC, hC, hψ, hφ⟩

/-- Quasi-isomorphic complexes have the same acyclic levels: every cycle of the level `s` of the
one bounds in that level exactly when every cycle of the level `s` of the other does. -/
theorem FilteredQuasiIsomorphicAlong.acyclic_iff
    (h : FilteredQuasiIsomorphicAlong g u u' gradeA levelA dA gradeB levelB dB) (s : ι → ℚ) :
    (∀ a ∈ levelA s, dA a = 0 → ∃ a' ∈ levelA s, dA a' = a) ↔
      ∀ b ∈ levelB s, dB b = 0 → ∃ b' ∈ levelB s, dB b' = b := by
  obtain ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩ := h
  exact (hφ.acyclic_iff s).symm.trans (hψ.acyclic_iff s)

end

section

variable [Module (MvPolynomial σ k) A] [Module (MvPolynomial σ k) B]
  {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial σ k) A}
  {dA : A →ₗ[MvPolynomial σ k] A} {gradeB : ℤ → AddSubgroup B}
  {levelB : (ι → ℚ) → Submodule (MvPolynomial σ k) B} {dB : B →ₗ[MvPolynomial σ k] B}

/-- With the identity renamings the comparison along renamings is the quasi-isomorphism of
complexes over one polynomial ring. -/
theorem filteredQuasiIsomorphicAlong_id_iff :
    FilteredQuasiIsomorphicAlong g id id gradeA levelA dA gradeB levelB dB ↔
      FilteredQuasiIsomorphic g gradeA levelA dA gradeB levelB dB := by
  constructor
  · rintro ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩
    exact ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨ofRenameIdSemilinear φ, hφ⟩,
      ofRenameIdSemilinear ψ, hψ⟩
  · rintro ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩
    exact ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨renameIdSemilinear φ, hφ⟩,
      renameIdSemilinear ψ, hψ⟩

/-- Quasi-isomorphism of complexes over one polynomial ring is symmetric. -/
theorem FilteredQuasiIsomorphic.symm
    (h : FilteredQuasiIsomorphic g gradeA levelA dA gradeB levelB dB) :
    FilteredQuasiIsomorphic g gradeB levelB dB gradeA levelA dA := by
  obtain ⟨C, i1, i2, gradeC, levelC, dC, hC, hφ, hψ⟩ := h
  exact ⟨C, i1, i2, gradeC, levelC, dC, hC, hψ, hφ⟩

/-- Quasi-isomorphic complexes over one polynomial ring have the same acyclic levels. -/
theorem FilteredQuasiIsomorphic.acyclic_iff
    (h : FilteredQuasiIsomorphic g gradeA levelA dA gradeB levelB dB) (s : ι → ℚ) :
    (∀ a ∈ levelA s, dA a = 0 → ∃ a' ∈ levelA s, dA a' = a) ↔
      ∀ b ∈ levelB s, dB b = 0 → ∃ b' ∈ levelB s, dB b' = b :=
  (filteredQuasiIsomorphicAlong_id_iff.2 h).acyclic_iff s

/-- A filtered complex is quasi-isomorphic to itself. -/
theorem FilteredQuasiIsomorphic.refl (h : IsFilteredComplex g gradeA levelA dA) :
    FilteredQuasiIsomorphic g gradeA levelA dA gradeA levelA dA :=
  ⟨A, inferInstance, inferInstance, gradeA, levelA, dA, h,
    ⟨LinearMap.id, isFilteredQuasiIso_id gradeA levelA dA⟩,
    LinearMap.id, isFilteredQuasiIso_id gradeA levelA dA⟩

/-- A filtered complex is quasi-isomorphic to every complex isomorphic to it by a linear
isomorphism that commutes with the differentials and matches the graded pieces and the levels. -/
theorem filteredQuasiIsomorphic_of_linearEquiv (h : IsFilteredComplex g gradeA levelA dA)
    (e : A ≃ₗ[MvPolynomial σ k] B) (hd : ∀ a, e (dA a) = dB (e a))
    (hg : ∀ (n : ℤ) (a : A), e a ∈ gradeB n ↔ a ∈ gradeA n)
    (hl : ∀ (s : ι → ℚ) (a : A), e a ∈ levelB s ↔ a ∈ levelA s) :
    FilteredQuasiIsomorphic g gradeA levelA dA gradeB levelB dB := by
  refine ⟨A, inferInstance, inferInstance, gradeA, levelA, dA, h,
    ⟨LinearMap.id, isFilteredQuasiIso_id gradeA levelA dA⟩,
    e.toLinearMap, fun n a ha => (hg n a).2 ha, fun s a ha => (hl s a).2 ha,
    hd, fun s => ⟨?_, ?_⟩⟩
  · rintro a ha hda ⟨b, hb, hdb⟩
    refine ⟨e.symm b, (hl s _).1 (by simpa using hb), ?_⟩
    apply e.injective
    rw [hd, LinearEquiv.apply_symm_apply]
    exact hdb
  · intro b hb hdb
    refine ⟨e.symm b, (hl s _).1 (by simpa using hb), ?_, 0, zero_mem _, ?_⟩
    · apply e.injective
      rw [hd, LinearEquiv.apply_symm_apply, hdb, map_zero]
    · rw [map_zero]
      exact (sub_eq_zero.2 (e.apply_symm_apply b)).symm

end

end Quasi

section Cone

/-- The differential `D (a, b) = (∂ a, φ a - ∂ b)` of the mapping cone of a map `φ : A → B`
between modules with endomorphisms. -/
def coneDifferential {R : Type u} [CommRing R] {A B : Type v} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (dA : A →ₗ[R] A) (dB : B →ₗ[R] B) (φ : A →ₗ[R] B) :
    (A × B) →ₗ[R] (A × B) :=
  (dA ∘ₗ LinearMap.fst R A B).prod (φ ∘ₗ LinearMap.fst R A B - dB ∘ₗ LinearMap.snd R A B)

/-- A grading-preserving filtered chain map is a filtered quasi-isomorphism exactly when every
level of its mapping cone is acyclic: every cycle of the differential of the cone in the product
of the levels `s` is the boundary of an element of that product. -/
theorem isFilteredQuasiIso_iff_cone_acyclic {R : Type u} [CommRing R] {ι : Type w'}
    {A B : Type v} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule R A} {dA : A →ₗ[R] A}
    {gradeB : ℤ → AddSubgroup B} {levelB : (ι → ℚ) → Submodule R B} {dB : B →ₗ[R] B}
    (φ : A →ₗ[R] B) (hg : ∀ e a, a ∈ gradeA e → φ a ∈ gradeB e)
    (hl : ∀ s a, a ∈ levelA s → φ a ∈ levelB s) (hc : ∀ a, φ (dA a) = dB (φ a)) :
    IsFilteredQuasiIso gradeA levelA dA gradeB levelB dB φ ↔
      ∀ (s : ι → ℚ), ∀ m ∈ (levelA s).prod (levelB s), coneDifferential dA dB φ m = 0 →
        ∃ m' ∈ (levelA s).prod (levelB s), coneDifferential dA dB φ m' = m := by
  constructor
  · rintro ⟨-, -, -, hq⟩ s ⟨a, b⟩ ⟨ha, hb⟩ hm
    have hda : dA a = 0 := congrArg Prod.fst hm
    have hdb : φ a - dB b = 0 := congrArg Prod.snd hm
    obtain ⟨a', ha', rfl⟩ := (hq s).1 a ha hda ⟨b, hb, (sub_eq_zero.1 hdb).symm⟩
    have hcyc : dB (φ a' - b) = 0 := by rw [map_sub, ← hc, hdb]
    obtain ⟨a'', ha'', hda'', b'', hb'', hdb''⟩ :=
      (hq s).2 (φ a' - b) (sub_mem (hl s a' ha') hb) hcyc
    refine ⟨(a' - a'', -b''), ⟨sub_mem ha' ha'', neg_mem hb''⟩, Prod.ext ?_ ?_⟩
    · change dA (a' - a'') = dA a'
      rw [map_sub, hda'', sub_zero]
    · change φ (a' - a'') - dB (-b'') = b
      rw [map_neg, hdb'', map_sub]
      abel
  · intro h
    refine ⟨hg, hl, hc, fun s => ⟨?_, ?_⟩⟩
    · rintro a ha hda ⟨b, hb, hdb⟩
      obtain ⟨m', hm', hdm'⟩ := h s (a, b) ⟨ha, hb⟩
        (Prod.ext hda (sub_eq_zero.2 hdb.symm))
      exact ⟨m'.1, hm'.1, congrArg Prod.fst hdm'⟩
    · intro b hb hdb
      obtain ⟨m', hm', hdm'⟩ := h s (0, b) ⟨zero_mem _, hb⟩
        (Prod.ext (map_zero dA) (by
          change φ 0 - dB b = 0
          rw [map_zero, hdb, sub_zero]))
      have h1 : dA m'.1 = 0 := congrArg Prod.fst hdm'
      have h2 : φ m'.1 - dB m'.2 = b := congrArg Prod.snd hdm'
      refine ⟨m'.1, hm'.1, h1, m'.2, hm'.2, ?_⟩
      rw [← h2]
      abel

variable {k : Type u} [CommRing k] {σ : Type w} {ι : Type w'} {g : σ → ι → ℚ} {A B : Type v}
  [AddCommGroup A] [AddCommGroup B] [Module (MvPolynomial σ k) A] [Module (MvPolynomial σ k) B]
  {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial σ k) A}
  {dA : A →ₗ[MvPolynomial σ k] A} {gradeB : ℤ → AddSubgroup B}
  {levelB : (ι → ℚ) → Submodule (MvPolynomial σ k) B} {dB : B →ₗ[MvPolynomial σ k] B}

/-- The mapping cone of a filtered chain map `φ : A → B` between filtered complexes is a filtered
complex: the module `A × B`, whose piece of degree `e` is the product of the piece of degree
`e - 1` of `A` and the piece of degree `e` of `B`, whose level `s` is the product of the levels
`s`, with the differential `D (a, b) = (∂ a, φ a - ∂ b)`. -/
theorem isFilteredComplex_cone (hA : IsFilteredComplex g gradeA levelA dA)
    (hB : IsFilteredComplex g gradeB levelB dB) (φ : A →ₗ[MvPolynomial σ k] B)
    (hφg : ∀ e a, a ∈ gradeA e → φ a ∈ gradeB e) (hφl : ∀ s a, a ∈ levelA s → φ a ∈ levelB s)
    (hφd : ∀ a, φ (dA a) = dB (φ a)) :
    IsFilteredComplex g (fun e => (gradeA (e - 1)).prod (gradeB e))
      (fun s => (levelA s).prod (levelB s)) (coneDifferential dA dB φ) where
  weight_nonneg := hA.weight_nonneg
  grade_isInternal :=
    GradedModule.isInternal_prod
      (GradedModule.isInternal_comp_equiv (Equiv.subRight (1 : ℤ)) hA.grade_isInternal)
      hB.grade_isInternal
  C_smul_mem_grade a e m hm :=
    ⟨hA.C_smul_mem_grade a _ m.1 hm.1, hB.C_smul_mem_grade a _ m.2 hm.2⟩
  X_smul_mem_grade i e m hm := by
    refine ⟨?_, hB.X_smul_mem_grade i _ m.2 hm.2⟩
    have h := hA.X_smul_mem_grade i _ m.1 hm.1
    have he : e - 1 - 2 = e - 2 - 1 := by ring
    rw [he] at h
    exact h
  level_mono s t hst := Submodule.prod_mono (hA.level_mono s t hst) (hB.level_mono s t hst)
  X_smul_mem_level i s m hm :=
    ⟨hA.X_smul_mem_level i s m.1 hm.1, hB.X_smul_mem_level i s m.2 hm.2⟩
  exists_level_eq_top := by
    obtain ⟨sA, hsA⟩ := hA.exists_level_eq_top
    obtain ⟨sB, hsB⟩ := hB.exists_level_eq_top
    refine ⟨sA ⊔ sB, fun s hs => ?_⟩
    rw [hsA s (le_sup_left.trans hs), hsB s (le_sup_right.trans hs), Submodule.prod_top]
  level_le_iSup_inf_grade s :=
    prod_le_iSup_inf_prod (Equiv.subRight (1 : ℤ)) (hA.level_le_iSup_inf_grade s)
      (hB.level_le_iSup_inf_grade s)
  d_mem_level s m hm :=
    ⟨hA.d_mem_level s m.1 hm.1, sub_mem (hφl s m.1 hm.1) (hB.d_mem_level s m.2 hm.2)⟩
  d_mem_grade e m hm := by
    obtain ⟨h1, h2⟩ := AddSubgroup.mem_prod.1 hm
    exact AddSubgroup.mem_prod.2 ⟨hA.d_mem_grade _ m.1 h1,
      (gradeB (e - 1)).sub_mem (hφg _ m.1 h1) (hB.d_mem_grade e m.2 h2)⟩
  d_comp_d := by
    refine LinearMap.ext fun m => Prod.ext ?_ ?_
    · exact LinearMap.congr_fun hA.d_comp_d m.1
    · have h1 : dB (dB m.2) = 0 := LinearMap.congr_fun hB.d_comp_d m.2
      change φ (dA m.1) - dB (φ m.1 - dB m.2) = 0
      rw [map_sub, h1, hφd, sub_zero, sub_self]

/-- The mapping cones of two chain homotopic maps are quasi-isomorphic: for a filtered chain map
`φ₁ : A → B` between filtered complexes, a map `φ₂ : A → B` and a filtered map `H : A → B`
raising the degree by one with `∂ H + H ∂ = φ₁ - φ₂`, the cones of `φ₁` and of `φ₂` are
quasi-isomorphic. -/
theorem filteredQuasiIsomorphic_cone_of_homotopy (hA : IsFilteredComplex g gradeA levelA dA)
    (hB : IsFilteredComplex g gradeB levelB dB) (φ₁ φ₂ H : A →ₗ[MvPolynomial σ k] B)
    (hφg : ∀ e a, a ∈ gradeA e → φ₁ a ∈ gradeB e) (hφl : ∀ s a, a ∈ levelA s → φ₁ a ∈ levelB s)
    (hφd : ∀ a, φ₁ (dA a) = dB (φ₁ a)) (hHg : ∀ e a, a ∈ gradeA e → H a ∈ gradeB (e + 1))
    (hHl : ∀ s a, a ∈ levelA s → H a ∈ levelB s)
    (hH : ∀ a, dB (H a) + H (dA a) = φ₁ a - φ₂ a) :
    FilteredQuasiIsomorphic g (fun e => (gradeA (e - 1)).prod (gradeB e))
      (fun s => (levelA s).prod (levelB s)) (coneDifferential dA dB φ₁)
      (fun e => (gradeA (e - 1)).prod (gradeB e)) (fun s => (levelA s).prod (levelB s))
      (coneDifferential dA dB φ₂) := by
  let e : (A × B) ≃ₗ[MvPolynomial σ k] (A × B) :=
    { toFun := fun m => (m.1, m.2 - H m.1)
      map_add' := fun m m' => by
        ext
        · rfl
        · change m.2 + m'.2 - H (m.1 + m'.1) = m.2 - H m.1 + (m'.2 - H m'.1)
          rw [map_add]
          abel
      map_smul' := fun p m => by
        ext
        · rfl
        · change p • m.2 - H (p • m.1) = p • (m.2 - H m.1)
          rw [map_smul, smul_sub]
      invFun := fun m => (m.1, m.2 + H m.1)
      left_inv := fun m => by
        ext
        · rfl
        · change m.2 - H m.1 + H m.1 = m.2
          abel
      right_inv := fun m => by
        ext
        · rfl
        · change m.2 + H m.1 - H m.1 = m.2
          abel }
  refine filteredQuasiIsomorphic_of_linearEquiv (isFilteredComplex_cone hA hB φ₁ hφg hφl hφd) e
    ?_ ?_ ?_
  · intro m
    ext
    · rfl
    · change φ₁ m.1 - dB m.2 - H (dA m.1) = φ₂ m.1 - dB (m.2 - H m.1)
      have h : φ₁ m.1 = dB (H m.1) + H (dA m.1) + φ₂ m.1 := by
        rw [hH m.1]
        abel
      rw [map_sub, h]
      abel
  · intro n m
    have h1 : m.1 ∈ gradeA (n - 1) → H m.1 ∈ gradeB n := fun hm => by
      have h := hHg _ m.1 hm
      rwa [sub_add_cancel] at h
    constructor
    · intro hm
      obtain ⟨h, h'⟩ := AddSubgroup.mem_prod.1 hm
      refine AddSubgroup.mem_prod.2 ⟨h, ?_⟩
      have h2 := (gradeB n).add_mem h' (h1 h)
      change m.2 - H m.1 + H m.1 ∈ gradeB n at h2
      rwa [sub_add_cancel] at h2
    · intro hm
      obtain ⟨h, h'⟩ := AddSubgroup.mem_prod.1 hm
      exact AddSubgroup.mem_prod.2 ⟨h, (gradeB n).sub_mem h' (h1 h)⟩
  · intro s m
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨h, ?_⟩
      have h2 := add_mem h' (hHl s m.1 h)
      change m.2 - H m.1 + H m.1 ∈ levelB s at h2
      rwa [sub_add_cancel] at h2
    · rintro ⟨h, h'⟩
      exact ⟨h, sub_mem h' (hHl s m.1 h)⟩

end Cone

section Roof

variable {k : Type u} [CommRing k] {σ : Type w} {ι : Type w'} {g : σ → ι → ℚ} {A B : Type v}
  [AddCommGroup A] [AddCommGroup B] [Module (MvPolynomial σ k) A] [Module (MvPolynomial σ k) B]
  {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial σ k) A}
  {dA : A →ₗ[MvPolynomial σ k] A} {gradeB : ℤ → AddSubgroup B}
  {levelB : (ι → ℚ) → Submodule (MvPolynomial σ k) B} {dB : B →ₗ[MvPolynomial σ k] B}

/-- A filtered complex is quasi-isomorphic to the target of every filtered quasi-isomorphism
out of it. -/
theorem filteredQuasiIsomorphic_of_isFilteredQuasiIso (h : IsFilteredComplex g gradeA levelA dA)
    (φ : A →ₗ[MvPolynomial σ k] B) (hφ : IsFilteredQuasiIso gradeA levelA dA gradeB levelB dB φ) :
    FilteredQuasiIsomorphic g gradeA levelA dA gradeB levelB dB :=
  ⟨A, inferInstance, inferInstance, gradeA, levelA, dA, h,
    ⟨LinearMap.id, isFilteredQuasiIso_id gradeA levelA dA⟩,
    φ, hφ⟩

/-- Filtered chain homotopy equivalent complexes are quasi-isomorphic. -/
theorem filteredQuasiIsomorphic_of_homotopyEquiv (h : IsFilteredComplex g gradeA levelA dA)
    (φ : A →ₗ[MvPolynomial σ k] B) (ψ : B →ₗ[MvPolynomial σ k] A)
    (H : A →ₗ[MvPolynomial σ k] A) (K : B →ₗ[MvPolynomial σ k] B)
    (hφg : ∀ e a, a ∈ gradeA e → φ a ∈ gradeB e)
    (hφl : ∀ s a, a ∈ levelA s → φ a ∈ levelB s) (hφd : ∀ a, φ (dA a) = dB (φ a))
    (hψl : ∀ s b, b ∈ levelB s → ψ b ∈ levelA s) (hψd : ∀ b, ψ (dB b) = dA (ψ b))
    (hHl : ∀ s a, a ∈ levelA s → H a ∈ levelA s) (hKl : ∀ s b, b ∈ levelB s → K b ∈ levelB s)
    (hH : ∀ a, dA (H a) + H (dA a) = ψ (φ a) - a) (hK : ∀ b, dB (K b) + K (dB b) = φ (ψ b) - b) :
    FilteredQuasiIsomorphic g gradeA levelA dA gradeB levelB dB :=
  filteredQuasiIsomorphic_of_isFilteredQuasiIso h φ
    (isFilteredQuasiIso_of_homotopyEquiv φ ψ H K hφg hφl hφd hψl hψd hHl hKl hH hK)

/-- A filtered complex is quasi-isomorphic to the zero complex exactly when all its levels are
acyclic: every cycle of a level is the boundary of an element of that level. -/
theorem filteredQuasiIsomorphic_punit_iff (h : IsFilteredComplex g gradeA levelA dA) :
    FilteredQuasiIsomorphic g gradeA levelA dA (fun _ => (⊥ : AddSubgroup PUnit.{v + 1}))
        (fun _ => ⊥) (0 : PUnit.{v + 1} →ₗ[MvPolynomial σ k] PUnit.{v + 1}) ↔
      ∀ s, ∀ a ∈ levelA s, dA a = 0 → ∃ a' ∈ levelA s, dA a' = a := by
  constructor
  · intro hq s
    exact (hq.acyclic_iff s).2 fun b _ _ => ⟨0, zero_mem _, Subsingleton.elim _ _⟩
  · intro hac
    refine filteredQuasiIsomorphic_of_isFilteredQuasiIso h 0
      ⟨fun e a _ => Subsingleton.elim _ _, fun s a _ => Subsingleton.elim _ _,
        fun a => Subsingleton.elim _ _, fun s => ⟨fun a ha hda _ => hac s a ha hda, ?_⟩⟩
    intro b _ _
    exact ⟨0, zero_mem _, map_zero _, 0, zero_mem _, Subsingleton.elim _ _⟩

/-- The mapping cone of the identity of a filtered complex is quasi-isomorphic to the zero
complex. -/
theorem filteredQuasiIsomorphic_cone_id_punit (h : IsFilteredComplex g gradeA levelA dA) :
    FilteredQuasiIsomorphic g (fun e => (gradeA (e - 1)).prod (gradeA e))
      (fun s => (levelA s).prod (levelA s)) (coneDifferential dA dA LinearMap.id)
      (fun _ => (⊥ : AddSubgroup PUnit.{v + 1})) (fun _ => ⊥)
      (0 : PUnit.{v + 1} →ₗ[MvPolynomial σ k] PUnit.{v + 1}) :=
  (filteredQuasiIsomorphic_punit_iff
    (isFilteredComplex_cone h h LinearMap.id (fun _ _ ha => ha) (fun _ _ ha => ha)
      fun _ => rfl)).2
    ((isFilteredQuasiIso_iff_cone_acyclic (gradeA := gradeA) (levelA := levelA) (dA := dA)
      (gradeB := gradeA) (levelB := levelA) (dB := dA) LinearMap.id (fun _ _ ha => ha)
      (fun _ _ ha => ha) fun _ => rfl).1 (isFilteredQuasiIso_id gradeA levelA dA))

end Roof

section Variable

variable {k : Type u} [CommRing k] {σ : Type w} {ι : Type w'} {M : Type v} [AddCommGroup M]
  [Module (MvPolynomial σ k) M] {g : σ → ι → ℚ} {grade : ℤ → AddSubgroup M}
  {level : (ι → ℚ) → Submodule (MvPolynomial σ k) M} {d : M →ₗ[MvPolynomial σ k] M}

/-- The endomorphism induced by a linear endomorphism `d` of a module over a polynomial ring on
the quotient of the module by the image of the variable `U_i`. -/
noncomputable def variableQuotientMap (d : M →ₗ[MvPolynomial σ k] M) (i : σ) :
    (M ⧸ LinearMap.range (LinearMap.lsmul (MvPolynomial σ k) M (MvPolynomial.X i)))
      →ₗ[MvPolynomial σ k]
      (M ⧸ LinearMap.range (LinearMap.lsmul (MvPolynomial σ k) M (MvPolynomial.X i))) :=
  Submodule.mapQ _ _ d (by
    rintro _ ⟨c, rfl⟩
    exact ⟨d c, by simp⟩)

/-- The mapping cone of the variable `U_i` of a filtered complex `C`, as a map to `C` from the
complex `C` shifted by two in the grading and by `g i` in the filtration, is a filtered complex:
its piece of degree `e` is the product of the pieces of degrees `e + 1` and `e` of `C`, and its
level `s` is the product of the levels `s + g i` and `s`. -/
theorem isFilteredComplex_cone_X (h : IsFilteredComplex g grade level d) (i : σ) :
    IsFilteredComplex g (fun e => (grade (e + 1)).prod (grade e))
      (fun s => (level (s + g i)).prod (level s))
      (coneDifferential d d (LinearMap.lsmul (MvPolynomial σ k) M (MvPolynomial.X i))) := by
  have h1 := isFilteredComplex_cone (h.shift 2 (g i)) h
    (LinearMap.lsmul (MvPolynomial σ k) M (MvPolynomial.X i))
    (fun e a ha => by
      have h2 := h.X_smul_mem_grade i _ a ha
      rwa [add_sub_cancel_right] at h2)
    (fun s a ha => by
      have h2 := h.X_smul_mem_level i _ a ha
      rwa [add_sub_cancel_right] at h2)
    (fun a => by simp)
  have he : (fun e : ℤ => (grade (e - 1 + 2)).prod (grade e)) =
      fun e => (grade (e + 1)).prod (grade e) := by
    funext e
    have : e - 1 + 2 = e + 1 := by ring
    rw [this]
  rw [← he]
  exact h1

/-- For a filtered complex `C` on which the variable `U_i` acts injectively and strictly for the
filtration, the projection `(a, b) ↦ [b]` of the mapping cone of `U_i` onto the quotient of `C`
by the image of `U_i` is a filtered quasi-isomorphism.  The quotient carries the images of the
graded pieces and of the levels of `C`, and the opposite of the endomorphism induced by the
differential, which has the same cycles and the same boundaries as the induced endomorphism. -/
theorem isFilteredQuasiIso_cone_X_mkQ (h : IsFilteredComplex g grade level d) (i : σ)
    (hinj : ∀ m : M, (MvPolynomial.X i : MvPolynomial σ k) • m = 0 → m = 0)
    (hstrict : ∀ (s : ι → ℚ) (m : M),
      (MvPolynomial.X i : MvPolynomial σ k) • m ∈ level s → m ∈ level (s + g i)) :
    IsFilteredQuasiIso (fun e => (grade (e + 1)).prod (grade e))
      (fun s => (level (s + g i)).prod (level s))
      (coneDifferential d d (LinearMap.lsmul (MvPolynomial σ k) M (MvPolynomial.X i)))
      (fun e => (grade e).map (Submodule.mkQ (LinearMap.range
        (LinearMap.lsmul (MvPolynomial σ k) M (MvPolynomial.X i)))).toAddMonoidHom)
      (fun s => (level s).map (Submodule.mkQ _)) (-variableQuotientMap d i)
      (Submodule.mkQ _ ∘ₗ LinearMap.snd (MvPolynomial σ k) M M) := by
  have hdd : ∀ m, d (d m) = 0 := fun m => LinearMap.congr_fun h.d_comp_d m
  refine ⟨fun e m hm => ⟨m.2, (AddSubgroup.mem_prod.1 hm).2, rfl⟩,
    fun s m hm => ⟨m.2, hm.2, rfl⟩, fun m => ?_, fun s => ⟨?_, ?_⟩⟩
  · change Submodule.Quotient.mk ((MvPolynomial.X i : MvPolynomial σ k) • m.1 - d m.2) =
      -Submodule.Quotient.mk (d m.2)
    rw [Submodule.Quotient.mk_sub, sub_eq_neg_self]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨m.1, rfl⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩ hD ⟨q, ⟨b', hb', rfl⟩, hq⟩
    have hda : d a = 0 := congrArg Prod.fst hD
    have hdb : (MvPolynomial.X i : MvPolynomial σ k) • a - d b = 0 := congrArg Prod.snd hD
    have hq' : -Submodule.Quotient.mk (d b') = Submodule.Quotient.mk b := hq
    rw [← Submodule.Quotient.mk_neg, eq_comm, Submodule.Quotient.eq] at hq'
    obtain ⟨c, hc⟩ := hq'
    have hc' : (MvPolynomial.X i : MvPolynomial σ k) • c = b + d b' := by
      have : (MvPolynomial.X i : MvPolynomial σ k) • c = b - -d b' := hc
      rw [this, sub_neg_eq_add]
    have hcl : c ∈ level (s + g i) :=
      hstrict s c (by rw [hc']; exact add_mem hb (h.d_mem_level s b' hb'))
    have hdc : d c = a := by
      refine sub_eq_zero.1 (hinj _ ?_)
      rw [smul_sub, ← map_smul, hc', map_add, hdd, add_zero]
      exact (sub_eq_zero.2 (sub_eq_zero.1 hdb).symm)
    refine ⟨(c, b'), ⟨hcl, hb'⟩, Prod.ext hdc ?_⟩
    change (MvPolynomial.X i : MvPolynomial σ k) • c - d b' = b
    rw [hc', add_sub_cancel_right]
  · rintro q ⟨b, hb, rfl⟩ hq
    have hq' : -Submodule.Quotient.mk (d b) = 0 := hq
    rw [neg_eq_zero, Submodule.Quotient.mk_eq_zero] at hq'
    obtain ⟨a, ha⟩ := hq'
    have ha' : (MvPolynomial.X i : MvPolynomial σ k) • a = d b := ha
    have hal : a ∈ level (s + g i) :=
      hstrict s a (by rw [ha']; exact h.d_mem_level s b hb)
    have hda : d a = 0 := by
      apply hinj
      rw [← map_smul, ha', hdd]
    refine ⟨(a, b), ⟨hal, hb⟩, Prod.ext hda ?_, 0, zero_mem _, ?_⟩
    · change (MvPolynomial.X i : MvPolynomial σ k) • a - d b = 0
      rw [ha', sub_self]
    · rw [map_zero]
      exact (sub_self _).symm

/-- For a filtered complex `C` on which the variable `U_i` acts injectively and strictly for the
filtration, the mapping cone of `U_i` is quasi-isomorphic to the quotient of `C` by the image of
`U_i`, with the images of the graded pieces and of the levels and the opposite of the induced
differential. -/
theorem filteredQuasiIsomorphic_cone_X_quotient (h : IsFilteredComplex g grade level d) (i : σ)
    (hinj : ∀ m : M, (MvPolynomial.X i : MvPolynomial σ k) • m = 0 → m = 0)
    (hstrict : ∀ (s : ι → ℚ) (m : M),
      (MvPolynomial.X i : MvPolynomial σ k) • m ∈ level s → m ∈ level (s + g i)) :
    FilteredQuasiIsomorphic g (fun e => (grade (e + 1)).prod (grade e))
      (fun s => (level (s + g i)).prod (level s))
      (coneDifferential d d (LinearMap.lsmul (MvPolynomial σ k) M (MvPolynomial.X i)))
      (fun e => (grade e).map (Submodule.mkQ (LinearMap.range
        (LinearMap.lsmul (MvPolynomial σ k) M (MvPolynomial.X i)))).toAddMonoidHom)
      (fun s => (level s).map (Submodule.mkQ _)) (-variableQuotientMap d i) :=
  filteredQuasiIsomorphic_of_isFilteredQuasiIso (isFilteredComplex_cone_X h i) _
    (isFilteredQuasiIso_cone_X_mkQ h i hinj hstrict)

end Variable

section Comp

variable {R R' : Type u} [CommRing R] [CommRing R'] {ρ : R →+* R'} {ι : Type w'} {A B C : Type v}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R' C]
  {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule R A} {dA : A →ₗ[R] A}
  {gradeB : ℤ → AddSubgroup B} {levelB : (ι → ℚ) → Submodule R B} {dB : B →ₗ[R] B}
  {gradeC : ℤ → AddSubgroup C} {levelC : (ι → ℚ) → Submodule R' C} {dC : C →ₗ[R'] C}

/-- The composite of two filtered quasi-isomorphisms is a filtered quasi-isomorphism. -/
theorem IsFilteredQuasiIso.comp {f : A →ₗ[R] B} {φ : B →ₛₗ[ρ] C}
    (hf : IsFilteredQuasiIso gradeA levelA dA gradeB levelB dB f)
    (hφ : IsFilteredQuasiIso gradeB levelB dB gradeC levelC dC φ) :
    IsFilteredQuasiIso gradeA levelA dA gradeC levelC dC (φ.comp f) := by
  obtain ⟨hfg, hfl, hfd, hfq⟩ := hf
  obtain ⟨hφg, hφl, hφd, hφq⟩ := hφ
  refine ⟨fun e a ha => hφg e _ (hfg e a ha), fun s a ha => hφl s _ (hfl s a ha), fun a => ?_,
    fun s => ⟨?_, ?_⟩⟩
  · change φ (f (dA a)) = dC (φ (f a))
    rw [hfd, hφd]
  · rintro a ha hda ⟨c, hc, hdc⟩
    have h1 : dB (f a) = 0 := by rw [← hfd, hda, map_zero]
    obtain ⟨b, hb, hdb⟩ := (hφq s).1 (f a) (hfl s a ha) h1 ⟨c, hc, hdc⟩
    exact (hfq s).1 a ha hda ⟨b, hb, hdb⟩
  · intro c hc hdc
    obtain ⟨b, hb, hdb, c', hc', hdc'⟩ := (hφq s).2 c hc hdc
    obtain ⟨a, ha, hda, b', hb', hdb'⟩ := (hfq s).2 b hb hdb
    refine ⟨a, ha, hda, φ b' + c', add_mem (hφl s b' hb') hc', ?_⟩
    change dC (φ b' + c') = φ (f a) - c
    rw [map_add, ← hφd, hdb', hdc', map_sub]
    abel

end Comp

section Pullback

variable {R : Type u} [CommRing R] {ι : Type w'} {C C' B : Type v} [AddCommGroup C]
  [AddCommGroup C'] [AddCommGroup B] [Module R C] [Module R C'] [Module R B]
  {gradeC : ℤ → AddSubgroup C} {levelC : (ι → ℚ) → Submodule R C} {dC : C →ₗ[R] C}
  {gradeC' : ℤ → AddSubgroup C'} {levelC' : (ι → ℚ) → Submodule R C'} {dC' : C' →ₗ[R] C'}
  {gradeB : ℤ → AddSubgroup B} {levelB : (ι → ℚ) → Submodule R B} {dB : B →ₗ[R] B}

/-- The homotopy pullback of two filtered chain maps `ψ : C → B` and `φ' : C' → B`: the cone of
`ψ - φ'` on `C × C'`.  If `φ'` is a filtered quasi-isomorphism, so is the projection to `C`. -/
theorem isFilteredQuasiIso_pullback_fst (ψ : C →ₗ[R] B) (φ' : C' →ₗ[R] B)
    (hψl : ∀ s c, c ∈ levelC s → ψ c ∈ levelB s) (hψd : ∀ c, ψ (dC c) = dB (ψ c))
    (hφ' : IsFilteredQuasiIso gradeC' levelC' dC' gradeB levelB dB φ') :
    IsFilteredQuasiIso (fun e => ((gradeC e).prod (gradeC' e)).prod (gradeB (e + 1)))
      (fun s => ((levelC s).prod (levelC' s)).prod (levelB s))
      (coneDifferential (dC.prodMap dC') dB
        (ψ ∘ₗ LinearMap.fst R C C' - φ' ∘ₗ LinearMap.snd R C C'))
      gradeC levelC dC (LinearMap.fst R C C' ∘ₗ LinearMap.fst R (C × C') B) := by
  obtain ⟨-, hφl, hφd, hφq⟩ := hφ'
  refine ⟨fun e m hm => hm.1.1, fun s m hm => hm.1.1, fun m => rfl, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨c, c'⟩, b⟩ ⟨⟨hc, hc'⟩, hb⟩ hm ⟨c₀, hc₀, hdc₀⟩
    have hdc' : dC' c' = 0 := congrArg (fun m => m.1.2) hm
    have h3 : ψ c - φ' c' - dB b = 0 := congrArg Prod.snd hm
    change dC c₀ = c at hdc₀
    change c ∈ levelC s at hc
    change c' ∈ levelC' s at hc'
    change b ∈ levelB s at hb
    have h4 : dB (ψ c₀ - b) = φ' c' := by
      rw [map_sub, ← hψd, hdc₀]
      exact sub_eq_of_eq_add (by rw [← sub_eq_zero, ← h3]; abel)
    obtain ⟨c'₀, hc'₀, hdc'₀⟩ := (hφq s).1 c' hc' hdc' ⟨ψ c₀ - b, sub_mem (hψl s c₀ hc₀) hb, h4⟩
    have hβ : dB (ψ c₀ - φ' c'₀ - b) = 0 := by
      rw [map_sub, map_sub, ← hψd, ← hφd, hdc₀, hdc'₀]
      exact h3
    obtain ⟨z', hz', hdz', b', hb', hdb'⟩ := (hφq s).2 (ψ c₀ - φ' c'₀ - b)
      (sub_mem (sub_mem (hψl s c₀ hc₀) (hφl s c'₀ hc'₀)) hb) hβ
    refine ⟨((c₀, c'₀ + z'), -b'), ⟨⟨hc₀, add_mem hc'₀ hz'⟩, neg_mem hb'⟩, ?_⟩
    refine Prod.ext (Prod.ext hdc₀ ?_) ?_
    · change dC' (c'₀ + z') = c'
      rw [map_add, hdc'₀, hdz', add_zero]
    · change ψ c₀ - φ' (c'₀ + z') - dB (-b') = b
      rw [map_neg, hdb', map_add]
      abel
  · intro c hc hdc
    have h1 : dB (ψ c) = 0 := by rw [← hψd, hdc, map_zero]
    obtain ⟨z', hz', hdz', b', hb', hdb'⟩ := (hφq s).2 (ψ c) (hψl s c hc) h1
    refine ⟨((c, z'), -b'), ⟨⟨hc, hz'⟩, neg_mem hb'⟩, Prod.ext (Prod.ext hdc hdz') ?_,
      0, zero_mem _, ?_⟩
    · change ψ c - φ' z' - dB (-b') = 0
      rw [map_neg, hdb']
      abel
    · change dC 0 = c - c
      rw [map_zero, sub_self]

/-- In the homotopy pullback of two filtered chain maps `ψ : C → B` and `φ' : C' → B`, the
projection to `C'` is a filtered quasi-isomorphism if `ψ` is. -/
theorem isFilteredQuasiIso_pullback_snd (ψ : C →ₗ[R] B) (φ' : C' →ₗ[R] B)
    (hφl : ∀ s c, c ∈ levelC' s → φ' c ∈ levelB s) (hφd : ∀ c, φ' (dC' c) = dB (φ' c))
    (hψ : IsFilteredQuasiIso gradeC levelC dC gradeB levelB dB ψ) :
    IsFilteredQuasiIso (fun e => ((gradeC e).prod (gradeC' e)).prod (gradeB (e + 1)))
      (fun s => ((levelC s).prod (levelC' s)).prod (levelB s))
      (coneDifferential (dC.prodMap dC') dB
        (ψ ∘ₗ LinearMap.fst R C C' - φ' ∘ₗ LinearMap.snd R C C'))
      gradeC' levelC' dC' (LinearMap.snd R C C' ∘ₗ LinearMap.fst R (C × C') B) := by
  obtain ⟨-, hψl, hψd, hψq⟩ := hψ
  refine ⟨fun e m hm => hm.1.2, fun s m hm => hm.1.2, fun m => rfl, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨c, c'⟩, b⟩ ⟨⟨hc, hc'⟩, hb⟩ hm ⟨c'₀, hc'₀, hdc'₀⟩
    have hdc : dC c = 0 := congrArg (fun m => m.1.1) hm
    have h3 : ψ c - φ' c' - dB b = 0 := congrArg Prod.snd hm
    change dC' c'₀ = c' at hdc'₀
    change c ∈ levelC s at hc
    change c' ∈ levelC' s at hc'
    change b ∈ levelB s at hb
    have h4 : dB (φ' c'₀ + b) = ψ c := by
      rw [map_add, ← hφd, hdc'₀]
      exact (sub_eq_zero.1 (by rw [← h3]; abel)).symm
    obtain ⟨c₀, hc₀, hdc₀⟩ := (hψq s).1 c hc hdc ⟨φ' c'₀ + b, add_mem (hφl s c'₀ hc'₀) hb, h4⟩
    have hβ : dB (ψ c₀ - φ' c'₀ - b) = 0 := by
      rw [map_sub, map_sub, ← hψd, ← hφd, hdc₀, hdc'₀]
      exact h3
    obtain ⟨z, hz, hdz, b', hb', hdb'⟩ := (hψq s).2 (ψ c₀ - φ' c'₀ - b)
      (sub_mem (sub_mem (hψl s c₀ hc₀) (hφl s c'₀ hc'₀)) hb) hβ
    refine ⟨((c₀ - z, c'₀), -b'), ⟨⟨sub_mem hc₀ hz, hc'₀⟩, neg_mem hb'⟩, ?_⟩
    refine Prod.ext (Prod.ext ?_ hdc'₀) ?_
    · change dC (c₀ - z) = c
      rw [map_sub, hdc₀, hdz, sub_zero]
    · change ψ (c₀ - z) - φ' c'₀ - dB (-b') = b
      rw [map_neg, hdb', map_sub]
      abel
  · intro c' hc' hdc'
    have h1 : dB (φ' c') = 0 := by rw [← hφd, hdc', map_zero]
    obtain ⟨z, hz, hdz, b', hb', hdb'⟩ := (hψq s).2 (φ' c') (hφl s c' hc') h1
    refine ⟨((z, c'), b'), ⟨⟨hz, hc'⟩, hb'⟩, Prod.ext (Prod.ext hdz hdc') ?_,
      0, zero_mem _, ?_⟩
    · change ψ z - φ' c' - dB b' = 0
      rw [hdb', sub_self]
    · change dC' 0 = c' - c'
      rw [map_zero, sub_self]

end Pullback

section Trans

variable {k : Type u} [CommRing k] {σ : Type w} {ι : Type w'} {g : σ → ι → ℚ}

/-- The direct sum of two filtered complexes is a filtered complex. -/
theorem isFilteredComplex_prod {A B : Type v} [AddCommGroup A] [AddCommGroup B]
    [Module (MvPolynomial σ k) A] [Module (MvPolynomial σ k) B]
    {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial σ k) A}
    {dA : A →ₗ[MvPolynomial σ k] A} {gradeB : ℤ → AddSubgroup B}
    {levelB : (ι → ℚ) → Submodule (MvPolynomial σ k) B} {dB : B →ₗ[MvPolynomial σ k] B}
    (hA : IsFilteredComplex g gradeA levelA dA) (hB : IsFilteredComplex g gradeB levelB dB) :
    IsFilteredComplex g (fun e => (gradeA e).prod (gradeB e))
      (fun s => (levelA s).prod (levelB s)) (dA.prodMap dB) where
  weight_nonneg := hA.weight_nonneg
  grade_isInternal := GradedModule.isInternal_prod hA.grade_isInternal hB.grade_isInternal
  C_smul_mem_grade a e m hm :=
    ⟨hA.C_smul_mem_grade a _ m.1 hm.1, hB.C_smul_mem_grade a _ m.2 hm.2⟩
  X_smul_mem_grade i e m hm :=
    ⟨hA.X_smul_mem_grade i _ m.1 hm.1, hB.X_smul_mem_grade i _ m.2 hm.2⟩
  level_mono s t hst := Submodule.prod_mono (hA.level_mono s t hst) (hB.level_mono s t hst)
  X_smul_mem_level i s m hm :=
    ⟨hA.X_smul_mem_level i s m.1 hm.1, hB.X_smul_mem_level i s m.2 hm.2⟩
  exists_level_eq_top := by
    obtain ⟨sA, hsA⟩ := hA.exists_level_eq_top
    obtain ⟨sB, hsB⟩ := hB.exists_level_eq_top
    refine ⟨sA ⊔ sB, fun s hs => ?_⟩
    rw [hsA s (le_sup_left.trans hs), hsB s (le_sup_right.trans hs), Submodule.prod_top]
  level_le_iSup_inf_grade s :=
    prod_le_iSup_inf_prod (Equiv.refl ℤ) (hA.level_le_iSup_inf_grade s)
      (hB.level_le_iSup_inf_grade s)
  d_mem_level s m hm := ⟨hA.d_mem_level s m.1 hm.1, hB.d_mem_level s m.2 hm.2⟩
  d_mem_grade e m hm := by
    obtain ⟨h1, h2⟩ := AddSubgroup.mem_prod.1 hm
    exact AddSubgroup.mem_prod.2 ⟨hA.d_mem_grade _ m.1 h1, hB.d_mem_grade _ m.2 h2⟩
  d_comp_d := LinearMap.ext fun m =>
    Prod.ext (LinearMap.congr_fun hA.d_comp_d m.1) (LinearMap.congr_fun hB.d_comp_d m.2)

variable {τ τ' τ'' : Type w} {A B D : Type v} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
  [Module (MvPolynomial τ k) A] [Module (MvPolynomial τ' k) B] [Module (MvPolynomial τ'' k) D]
  {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial τ k) A}
  {dA : A →ₗ[MvPolynomial τ k] A} {gradeB : ℤ → AddSubgroup B}
  {levelB : (ι → ℚ) → Submodule (MvPolynomial τ' k) B} {dB : B →ₗ[MvPolynomial τ' k] B}
  {gradeD : ℤ → AddSubgroup D} {levelD : (ι → ℚ) → Submodule (MvPolynomial τ'' k) D}
  {dD : D →ₗ[MvPolynomial τ'' k] D} {u : σ → τ} {u' : σ → τ'} {u'' : σ → τ''}

/-- **Quasi-isomorphism of filtered complexes is transitive.**  If `A` is quasi-isomorphic to `B`
and `B` to `D`, all regarded over the polynomial ring on `σ`, and the middle complex `B` is a
filtered complex over its own polynomial ring for degrees `g'` of its variables that restrict to
the degrees `g` along the renaming `u'`, then `A` is quasi-isomorphic to `D`: the third complex
is the homotopy pullback of the two maps to `B`. -/
theorem FilteredQuasiIsomorphicAlong.trans {g' : τ' → ι → ℚ} (hg' : ∀ i, g' (u' i) = g i)
    (hB : IsFilteredComplex g' gradeB levelB dB)
    (h₁ : FilteredQuasiIsomorphicAlong g u u' gradeA levelA dA gradeB levelB dB)
    (h₂ : FilteredQuasiIsomorphicAlong g u' u'' gradeB levelB dB gradeD levelD dD) :
    FilteredQuasiIsomorphicAlong g u u'' gradeA levelA dA gradeD levelD dD := by
  obtain ⟨C, iC1, iC2, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩ := h₁
  obtain ⟨C', iC'1, iC'2, gradeC', levelC', dC', hC', ⟨φ', hφ'⟩, ψ', hψ'⟩ := h₂
  let _ : Module (MvPolynomial σ k) B := Module.compHom B
    (MvPolynomial.rename u' : MvPolynomial σ k →ₐ[k] MvPolynomial τ' k).toRingHom
  have hsmul : ∀ (p : MvPolynomial σ k) (b : B), p • b = MvPolynomial.rename u' p • b :=
    fun p b => rfl
  let levelBσ : (ι → ℚ) → Submodule (MvPolynomial σ k) B := fun s =>
    { carrier := levelB s
      add_mem' := (levelB s).add_mem
      zero_mem' := (levelB s).zero_mem
      smul_mem' := fun p b hb => by
        rw [hsmul]
        exact (levelB s).smul_mem _ hb }
  let dBσ : B →ₗ[MvPolynomial σ k] B :=
    { toFun := dB
      map_add' := dB.map_add
      map_smul' := fun p b => by
        rw [hsmul, hsmul]
        exact dB.map_smul _ b }
  let ψσ : C →ₗ[MvPolynomial σ k] B :=
    { toFun := ψ
      map_add' := ψ.map_add
      map_smul' := fun p c => by
        rw [hsmul]
        exact ψ.map_smulₛₗ p c }
  let φ'σ : C' →ₗ[MvPolynomial σ k] B :=
    { toFun := φ'
      map_add' := φ'.map_add
      map_smul' := fun p c => by
        rw [hsmul]
        exact φ'.map_smulₛₗ p c }
  have hBσ : IsFilteredComplex g gradeB levelBσ dBσ :=
    { weight_nonneg := hC.weight_nonneg
      grade_isInternal := hB.grade_isInternal
      C_smul_mem_grade := fun a e m hm => by
        rw [hsmul, MvPolynomial.rename_C]
        exact hB.C_smul_mem_grade a e m hm
      X_smul_mem_grade := fun i e m hm => by
        rw [hsmul, MvPolynomial.rename_X]
        exact hB.X_smul_mem_grade (u' i) e m hm
      level_mono := fun s t hst => hB.level_mono s t hst
      X_smul_mem_level := fun i s m hm => by
        rw [hsmul, MvPolynomial.rename_X, ← hg' i]
        exact hB.X_smul_mem_level (u' i) s m hm
      exists_level_eq_top := by
        obtain ⟨s₀, hs₀⟩ := hB.exists_level_eq_top
        refine ⟨s₀, fun s hs => ?_⟩
        ext b
        have h := hs₀ s hs
        constructor
        · intro _
          trivial
        · intro _
          change b ∈ levelB s
          rw [h]
          trivial
      level_le_iSup_inf_grade := fun s => hB.level_le_iSup_inf_grade s
      d_mem_level := fun s m hm => hB.d_mem_level s m hm
      d_mem_grade := fun e m hm => hB.d_mem_grade e m hm
      d_comp_d := LinearMap.ext fun m => LinearMap.congr_fun hB.d_comp_d m }
  have hψσ : IsFilteredQuasiIso gradeC levelC dC gradeB levelBσ dBσ ψσ := hψ
  have hφ'σ : IsFilteredQuasiIso gradeC' levelC' dC' gradeB levelBσ dBσ φ'σ := hφ'
  have hX := isFilteredComplex_prod hC hC'
  have hcone := (isFilteredComplex_cone hX hBσ
    (ψσ ∘ₗ LinearMap.fst (MvPolynomial σ k) C C' - φ'σ ∘ₗ LinearMap.snd (MvPolynomial σ k) C C')
    (fun e a ha => (gradeB e).sub_mem (hψσ.1 e a.1 ha.1) (hφ'σ.1 e a.2 ha.2))
    (fun s a ha => sub_mem (hψσ.2.1 s a.1 ha.1) (hφ'σ.2.1 s a.2 ha.2))
    (fun a => by
      change ψσ (dC a.1) - φ'σ (dC' a.2) = dBσ (ψσ a.1 - φ'σ a.2)
      rw [map_sub, hψσ.2.2.1, hφ'σ.2.2.1])).shift 1 0
  have hgrade : (fun e : ℤ => ((gradeC (e + 1 - 1)).prod (gradeC' (e + 1 - 1))).prod
      (gradeB (e + 1))) = fun e : ℤ => ((gradeC e).prod (gradeC' e)).prod (gradeB (e + 1)) :=
    funext fun e => by rw [add_sub_cancel_right]
  have hlevel : (fun s : ι → ℚ => ((levelC (s + 0)).prod (levelC' (s + 0))).prod
      (levelBσ (s + 0))) = fun s : ι → ℚ => ((levelC s).prod (levelC' s)).prod (levelBσ s) :=
    funext fun s => by rw [add_zero]
  rw [hgrade, hlevel] at hcone
  refine ⟨(C × C') × B, inferInstance, inferInstance, _, _, _, hcone, ⟨φ.comp
    (LinearMap.fst (MvPolynomial σ k) C C' ∘ₗ LinearMap.fst (MvPolynomial σ k) (C × C') B), ?_⟩,
    ψ'.comp (LinearMap.snd (MvPolynomial σ k) C C' ∘ₗ
      LinearMap.fst (MvPolynomial σ k) (C × C') B), ?_⟩
  · exact (isFilteredQuasiIso_pullback_fst ψσ φ'σ hψσ.2.1 hψσ.2.2.1 hφ'σ).comp hφ
  · exact (isFilteredQuasiIso_pullback_snd ψσ φ'σ hφ'σ.2.1 hφ'σ.2.2.1 hψσ).comp hψ'

end Trans

section Transitive

variable {k : Type u} [CommRing k] {σ : Type w} {ι : Type w'} {g : σ → ι → ℚ}
  {A B D : Type v} [AddCommGroup A] [Module (MvPolynomial σ k) A] [AddCommGroup B]
  [Module (MvPolynomial σ k) B] [AddCommGroup D] [Module (MvPolynomial σ k) D]
  {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial σ k) A}
  {dA : A →ₗ[MvPolynomial σ k] A} {gradeB : ℤ → AddSubgroup B}
  {levelB : (ι → ℚ) → Submodule (MvPolynomial σ k) B} {dB : B →ₗ[MvPolynomial σ k] B}
  {gradeD : ℤ → AddSubgroup D} {levelD : (ι → ℚ) → Submodule (MvPolynomial σ k) D}
  {dD : D →ₗ[MvPolynomial σ k] D}

/-- Quasi-isomorphism of complexes over one polynomial ring is transitive through a filtered
complex. -/
theorem FilteredQuasiIsomorphic.trans (hB : IsFilteredComplex g gradeB levelB dB)
    (h₁ : FilteredQuasiIsomorphic g gradeA levelA dA gradeB levelB dB)
    (h₂ : FilteredQuasiIsomorphic g gradeB levelB dB gradeD levelD dD) :
    FilteredQuasiIsomorphic g gradeA levelA dA gradeD levelD dD :=
  filteredQuasiIsomorphicAlong_id_iff.1 (FilteredQuasiIsomorphicAlong.trans (fun _ => rfl) hB
    (filteredQuasiIsomorphicAlong_id_iff.2 h₁) (filteredQuasiIsomorphicAlong_id_iff.2 h₂))

end Transitive

section Restrict

variable {k : Type u} [CommRing k] {σ τ τ' : Type w} {ι : Type w'} {g : σ → ι → ℚ}
  {A B : Type v} [AddCommGroup A] [AddCommGroup B] [Module (MvPolynomial τ k) A]
  [Module (MvPolynomial τ' k) B] {gradeA : ℤ → AddSubgroup A}
  {levelA : (ι → ℚ) → Submodule (MvPolynomial τ k) A} {dA : A →ₗ[MvPolynomial τ k] A}
  {gradeB : ℤ → AddSubgroup B} {levelB : (ι → ℚ) → Submodule (MvPolynomial τ' k) B}
  {dB : B →ₗ[MvPolynomial τ' k] B} {u : σ → τ} {u' : σ → τ'}
  [Algebra (MvPolynomial σ k) (MvPolynomial τ k)] [Module (MvPolynomial σ k) A]
  [IsScalarTower (MvPolynomial σ k) (MvPolynomial τ k) A]
  [Algebra (MvPolynomial σ k) (MvPolynomial τ' k)] [Module (MvPolynomial σ k) B]
  [IsScalarTower (MvPolynomial σ k) (MvPolynomial τ' k) B]

/-- A comparison along the renamings `u` and `u'` is a quasi-isomorphism over `k[σ]` of the two
complexes with their scalars restricted along the homomorphisms that rename the variables by `u`
and by `u'`. -/
theorem FilteredQuasiIsomorphicAlong.restrictScalars
    (hu : algebraMap (MvPolynomial σ k) (MvPolynomial τ k) =
      (MvPolynomial.rename u : MvPolynomial σ k →ₐ[k] MvPolynomial τ k).toRingHom)
    (hu' : algebraMap (MvPolynomial σ k) (MvPolynomial τ' k) =
      (MvPolynomial.rename u' : MvPolynomial σ k →ₐ[k] MvPolynomial τ' k).toRingHom)
    (h : FilteredQuasiIsomorphicAlong g u u' gradeA levelA dA gradeB levelB dB) :
    FilteredQuasiIsomorphic g gradeA (fun s => (levelA s).restrictScalars (MvPolynomial σ k))
      (dA.restrictScalars (MvPolynomial σ k)) gradeB
      (fun s => (levelB s).restrictScalars (MvPolynomial σ k))
      (dB.restrictScalars (MvPolynomial σ k)) := by
  obtain ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩ := h
  refine ⟨C, i1, i2, gradeC, levelC, dC, hC,
    ⟨{ toFun := φ, map_add' := φ.map_add, map_smul' := fun p c => ?_ }, hφ⟩,
    { toFun := ψ, map_add' := ψ.map_add, map_smul' := fun p c => ?_ }, hψ⟩
  · rw [RingHom.id_apply, φ.map_smulₛₗ, ← algebraMap_smul (MvPolynomial τ k) p (φ c), hu]
  · rw [RingHom.id_apply, ψ.map_smulₛₗ, ← algebraMap_smul (MvPolynomial τ' k) p (ψ c), hu']

end Restrict

end Grid
