/-
A differential given by components as a family of local complexes.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.Cancellation
import Mathlib.Data.Fintype.BigOperators

/-!
# Families of local complexes from matrices

A differential given by its components between pairs of an outer and a local state, each component
changing one of the two, is the total complex of a family of local complexes.  If it squares to
zero, that family is a natural complex.

* `GlFoam.StateFamily.ofMatrix`: the family.
* `GlFoam.StateFamily.totalDiff_ofMatrix`: its total complex.
* `GlFoam.StateFamily.isNaturalComplex_ofMatrix`: it is natural.
* `GlFoam.StateFamily.Equivalent.exists_components`: equivalent families give maps and homotopies
  of the two matrices, component by component.
-/

namespace GlFoam

namespace StateFamily

variable {k R : Type} [CommRing k] [CommRing R] {O Λ : Type} [Fintype Λ] {M : O → Λ → Type}
  [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)]

/-- The family of the components `T`: those that change the outer state are the steps, the others
times `s` are the local differentials. -/
def ofMatrix (deg : Λ → ℤ) (part : ∀ o l, ℤ → Submodule k (M o l)) (s : O → ℤ)
    (T : ∀ x y : O × Λ, M x.1 x.2 →ₗ[R] M y.1 y.2) : StateFamily k R M where
  deg := deg
  part := part
  step o o' := LinearMap.pi fun l => (T (o, l) (o', l)).comp (LinearMap.proj l)
  diff o := LinearMap.pi fun l' => ∑ l, (s o • T (o, l) (o, l')).comp (LinearMap.proj l)

variable (deg : Λ → ℤ) (part : ∀ o l, ℤ → Submodule k (M o l)) (s : O → ℤ)
  (T : ∀ x y : O × Λ, M x.1 x.2 →ₗ[R] M y.1 y.2)

/-- A step of the family. -/
theorem step_ofMatrix_apply (o o' : O) (a : ∀ l, M o l) (l : Λ) :
    (ofMatrix deg part s T).step o o' a l = T (o, l) (o', l) (a l) :=
  rfl

/-- A differential of the family. -/
theorem diff_ofMatrix_apply (o : O) (a : ∀ l, M o l) (l' : Λ) :
    (ofMatrix deg part s T).diff o a l' = ∑ l, s o • T (o, l) (o, l') (a l) := by
  simp [ofMatrix]

/-- The differential of the family at a single local state. -/
theorem diff_ofMatrix_single [DecidableEq Λ] (o : O) (l l' : Λ) (a : M o l) :
    (ofMatrix deg part s T).diff o (Pi.single l a) l' = s o • T (o, l) (o, l') a := by
  rw [diff_ofMatrix_apply, Finset.sum_eq_single l (fun m _ hm => by simp [hm])
    fun hm => absurd (Finset.mem_univ l) hm, Pi.single_eq_same]

variable {deg part s T}

/-- The total complex of the family has the given components. -/
theorem totalDiff_ofMatrix [Fintype O] [DecidableEq O] (hs : ∀ o, s o * s o = 1)
    (hT : ∀ x y, T x y ≠ 0 → (x.1 = y.1 ∨ x.2 = y.2) ∧ x ≠ y) (a : ∀ x : O × Λ, M x.1 x.2)
    (z : O × Λ) :
    (ofMatrix deg part s T).totalDiff s a z = ∑ y, T y z (a y) := by
  obtain ⟨o', l'⟩ := z
  have h₀ : ∀ y, y.1 ≠ o' → y.2 ≠ l' → T y (o', l') (a y) = 0 := fun y h₁ h₂ => by
    by_contra h
    exact (hT y _ fun h' => h (by rw [h', LinearMap.zero_apply])).1.elim h₁ h₂
  have h₁ : T (o', l') (o', l') (a (o', l')) = 0 := by
    by_contra h
    exact (hT _ _ fun h' => h (by rw [h', LinearMap.zero_apply])).2 rfl
  show s o' • (ofMatrix deg part s T).diff o' (fun l => a (o', l)) l' +
    ∑ o, T (o, l') (o', l') (a (o, l')) = _
  rw [diff_ofMatrix_apply, Finset.smul_sum]
  simp only [smul_smul, hs, one_smul]
  rw [Fintype.sum_prod_type,
    ← Finset.add_sum_erase _ (fun o => ∑ l, T (o, l) (o', l') (a (o, l))) (Finset.mem_univ o'),
    ← Finset.add_sum_erase _ (fun o => T (o, l') (o', l') (a (o, l'))) (Finset.mem_univ o'),
    h₁, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun o ho => (Finset.sum_eq_single
    (f := fun l => T (o, l) (o', l') (a (o, l))) l' ?_ ?_).symm
  · exact fun l _ hl => h₀ (o, l) (Finset.ne_of_mem_erase ho) hl
  · exact fun hl => absurd (Finset.mem_univ l') hl

/-- Components that square to zero, raise the degree by one and keep the parts give a natural
complex, when the sign changes along the steps. -/
theorem isNaturalComplex_ofMatrix [Fintype O] [DecidableEq O] [DecidableEq Λ] (degO : O → ℤ)
    (hT : ∀ x y, T x y ≠ 0 → (x.1 = y.1 ∨ x.2 = y.2) ∧
      degO y.1 + deg y.2 = degO x.1 + deg x.2 + 1)
    (hpart : ∀ x y j (a : M x.1 x.2), a ∈ part x.1 x.2 j → T x y a ∈ part y.1 y.2 j)
    (hsign : ∀ o o' l, s o' = -s o ∨ T (o, l) (o', l) = 0)
    (hsq : ∀ x z a, ∑ y, T y z (T x y a) = 0) :
    (ofMatrix deg part s T).IsNaturalComplex := by
  classical
  have self_zero : ∀ x, T x x = 0 := fun x => by
    by_contra h
    have := (hT x x h).2
    omega
  have vanish : ∀ x y z a, x.1 ≠ y.1 → x.2 ≠ y.2 → T y z (T x y a) = 0 := fun x y z a h₁ h₂ => by
    by_contra h
    exact (hT x y fun h' => h (by rw [h', LinearMap.zero_apply, map_zero])).1.elim h₁ h₂
  have vanish' : ∀ x y z a, y.1 ≠ z.1 → y.2 ≠ z.2 → T y z (T x y a) = 0 := fun x y z a h₁ h₂ => by
    by_contra h
    exact (hT y z fun h' => h (by rw [h', LinearMap.zero_apply])).1.elim h₁ h₂
  have commute : ∀ o o' l l'' a, s o' • T (o', l) (o', l'') (T (o, l) (o', l) a) =
      s o • T (o, l'') (o', l'') (T (o, l) (o, l'') a) := by
    intro o o' l l'' a
    by_cases hl : l = l''
    · subst hl
      simp [self_zero]
    by_cases ho : o = o'
    · subst ho
      simp [self_zero]
    rcases hsign o o' l, hsign o o' l'' with ⟨h₁ | h₁, h₂ | h₂⟩
    iterate 3
      · have hs : s o' = -s o ∨ (T (o, l) (o', l) = 0 ∧ T (o, l'') (o', l'') = 0) := by tauto
        rcases hs with hs | ⟨ha, hb⟩
        · have h := hsq (o, l) (o', l'') a
          rw [Finset.sum_eq_add (o', l) (o, l'') (by simp [Ne.symm ho])
            (fun y _ hy => ?_) (by simp) (by simp)] at h
          · rw [hs, neg_smul, ← smul_neg, neg_eq_iff_add_eq_zero.2 h]
          · by_cases h1 : y.1 = o
            · exact vanish' _ _ _ _ (fun e => ho (h1.symm.trans e))
                fun e => hy.2 (Prod.ext h1 e)
            by_cases h2 : y.2 = l
            · exact vanish' _ _ _ _ (fun e => hy.1 (Prod.ext e h2))
                fun e => hl (h2.symm.trans e)
            exact vanish _ _ _ _ (Ne.symm h1) (Ne.symm h2)
        · simp [ha, hb]
    · simp [h₁, h₂]
  refine ⟨⟨fun o l l' a => ⟨fun h => ?_, fun j hj => ?_⟩, fun o o' a => funext fun l'' => ?_⟩,
    fun o a => funext fun l'' => ?_⟩
  · rw [diff_ofMatrix_single]
    by_contra hne
    have := (hT (o, l) (o, l') fun h' => hne (by rw [h', LinearMap.zero_apply, smul_zero])).2
    dsimp only [ofMatrix] at h this
    omega
  · rw [diff_ofMatrix_single]
    exact zsmul_mem (hpart (o, l) (o, l') j a hj) _
  · simp only [diff_ofMatrix_apply, step_ofMatrix_apply, map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun l _ => commute o o' l l'' (a l)
  · simp only [diff_ofMatrix_apply, map_sum, map_zsmul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.smul_sum, ← Finset.smul_sum]
    have h := hsq (o, l) (o, l'') (a l)
    rw [Fintype.sum_prod_type,
      Finset.sum_eq_single o (fun o₁ _ ho₁ => ?_) fun ho => absurd (Finset.mem_univ o) ho] at h
    · rw [h, smul_zero, smul_zero]
    refine Finset.sum_eq_zero fun l₁ _ => ?_
    by_cases h1 : l₁ = l
    · subst h1
      by_cases h2 : l₁ = l''
      · subst h2
        by_contra hne
        have e₁ := (hT (o, l₁) (o₁, l₁) fun h' => hne (by simp [h'])).2
        have e₂ := (hT (o₁, l₁) (o, l₁) fun h' => hne (by simp [h'])).2
        omega
      · exact vanish' _ _ _ _ ho₁ h2
    · exact vanish _ _ _ _ (Ne.symm ho₁) (Ne.symm h1)

/-- A map between one local index of each family, applied componentwise, is natural when it
commutes with the components between outer states. -/
theorem isNaturalMap_component [DecidableEq Λ] {Λ' : Type} [Fintype Λ'] [DecidableEq Λ']
    {M' : O → Λ' → Type} [∀ o l, AddCommGroup (M' o l)] [∀ o l, Module R (M' o l)]
    [∀ o l, Module k (M' o l)] {deg' : Λ' → ℤ} {part' : ∀ o l, ℤ → Submodule k (M' o l)}
    {s' : O → ℤ} {T' : ∀ x y : O × Λ', M' x.1 x.2 →ₗ[R] M' y.1 y.2} {n : ℤ} {a : Λ} {b : Λ'}
    (φ : ∀ o, M o a →ₗ[R] M' o b) (hdeg : deg' b = deg a + n)
    (hpart : ∀ o j x, x ∈ part o a j → φ o x ∈ part' o b j)
    (hcomm : ∀ o o' x, T' (o, b) (o', b) (φ o x) = φ o' (T (o, a) (o', a) x)) :
    IsNaturalMap (ofMatrix deg part s T) (ofMatrix deg' part' s' T') n fun o =>
      (LinearMap.single R (M' o) b).comp ((φ o).comp (LinearMap.proj a)) := by
  refine ⟨fun o l l' x => ?_, fun o o' x => funext fun l' => ?_⟩
  · show (_ → Pi.single b (φ o (Pi.single l x a)) l' = 0) ∧
      ∀ j, x ∈ part o l j → Pi.single b (φ o (Pi.single l x a)) l' ∈ part' o l' j
    by_cases hb : l' = b
    · subst hb
      rw [Pi.single_eq_same]
      by_cases hl : l = a
      · subst hl
        rw [Pi.single_eq_same]
        exact ⟨fun h => absurd hdeg h, fun j hj => hpart o j x hj⟩
      · rw [Pi.single_eq_of_ne (Ne.symm hl), map_zero]
        exact ⟨fun _ => rfl, fun j _ => Submodule.zero_mem _⟩
    · rw [Pi.single_eq_of_ne hb]
      exact ⟨fun _ => rfl, fun j _ => Submodule.zero_mem _⟩
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single,
      step_ofMatrix_apply]
    by_cases hb : l' = b
    · subst hb
      rw [Pi.single_eq_same, Pi.single_eq_same, hcomm]
    · rw [Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hb, map_zero]

/-- The chains read over pairs of states, with the signs `σ`. -/
def signedEquiv {ι : Type} {X : ι → Type} [∀ r, AddCommGroup (X r)] [∀ r, Module R (X r)]
    (E : O × Λ ≃ ι) (σ : O × Λ → ℤ) (hσ : ∀ x, σ x * σ x = 1) :
    (∀ r, X r) ≃ₗ[R] ∀ x : O × Λ, X (E (x.1, x.2)) :=
  (LinearEquiv.piCongrLeft R X E).symm.trans
    (LinearEquiv.piCongrRight fun x => LinearEquiv.ofInvolutive
      (σ x • (LinearMap.id : X (E x) →ₗ[R] _)) fun a => by
        simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, hσ, one_smul])

section Components

variable [DecidableEq Λ] [Fintype O] [DecidableEq O]
  {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ r, AddCommGroup (X r)]
  [∀ r, Module R (X r)] [∀ r, Module k (X r)] {E : O × Λ ≃ ι}
  {Λ' : Type} [Fintype Λ'] [DecidableEq Λ'] {ι' : Type} [Fintype ι'] [DecidableEq ι']
  {X' : ι' → Type} [∀ r, AddCommGroup (X' r)] [∀ r, Module R (X' r)] [∀ r, Module k (X' r)]
  {E' : O × Λ' ≃ ι'}

omit [Fintype O] [DecidableEq O] [DecidableEq Λ] [Fintype Λ] [Fintype ι] in
/-- The image of one chain under the signed reading, at an index. -/
theorem signedEquiv_single {σ : O × Λ → ℤ} (hσ : ∀ x, σ x * σ x = 1) (x : O × Λ)
    (a : X (E (x.1, x.2))) [DecidableEq (O × Λ)] :
    signedEquiv (R := R) (X := X) E σ hσ (Pi.single (E (x.1, x.2)) a) =
      Pi.single (M := fun x : O × Λ => X (E (x.1, x.2))) x (σ x • a) := by
  funext y
  show σ y • (Pi.single (E x) a : ∀ r, X r) (E y) = _
  by_cases h : y = x
  · subst h
    simp
  · rw [Pi.single_eq_of_ne (E.injective.ne h), Pi.single_eq_of_ne h, smul_zero]

omit [Fintype Λ] [Fintype Λ'] in
/-- **From families to components.**  If the complexes with the components `T` and `T'` are, up
to signs, the total complexes of two equivalent families, there are matrices in both directions
and matrices of homotopies, of the degrees and keeping the parts, with the equations of a
homotopy equivalence at every pair of indices. -/
theorem Equivalent.exists_components
    {F : StateFamily k R fun o l => X (E (o, l))} {F' : StateFamily k R fun o l => X' (E' (o, l))}
    (h : Equivalent F F') (degO : O → ℤ) (s : O → ℤ) (hs : ∀ o, s o * s o = 1)
    (hstep : ∀ o o', s o' = -s o ∨ F.step o o' = 0)
    (hstep' : ∀ o o', s o' = -s o ∨ F'.step o o' = 0)
    (d : ι → ℤ) (d' : ι' → ℤ) (P : ∀ r, ℤ → Submodule k (X r))
    (P' : ∀ r, ℤ → Submodule k (X' r))
    (hd : ∀ x : O × Λ, d (E x) = degO x.1 + F.deg x.2)
    (hd' : ∀ x : O × Λ', d' (E' x) = degO x.1 + F'.deg x.2)
    (hP : ∀ o l, F.part o l = P (E (o, l))) (hP' : ∀ o l, F'.part o l = P' (E' (o, l)))
    (T : ∀ r r', X r →ₗ[R] X r') (T' : ∀ r r', X' r →ₗ[R] X' r')
    (σ : O × Λ → ℤ) (σ' : O × Λ' → ℤ) (hσ : ∀ x, σ x * σ x = 1) (hσ' : ∀ x, σ' x * σ' x = 1)
    (hT : ∀ a z, F.totalDiff s (signedEquiv (R := R) (X := X) E σ hσ a) z =
      σ z • ∑ r, T r (E (z.1, z.2)) (a r))
    (hT' : ∀ a z, F'.totalDiff s (signedEquiv (R := R) (X := X') E' σ' hσ' a) z =
      σ' z • ∑ r, T' r (E' (z.1, z.2)) (a r)) :
    ∃ (f : ∀ r r', X r →ₗ[R] X' r') (g : ∀ r r', X' r →ₗ[R] X r')
      (u : ∀ r r', X r →ₗ[R] X r') (v : ∀ r r', X' r →ₗ[R] X' r'),
      ((∀ r r', f r r' ≠ 0 → d' r' = d r) ∧ (∀ r r', g r r' ≠ 0 → d r' = d' r) ∧
        (∀ r r', u r r' ≠ 0 → d r' + 1 = d r) ∧ ∀ r r', v r r' ≠ 0 → d' r' + 1 = d' r) ∧
      ((∀ r r' j a, a ∈ P r j → f r r' a ∈ P' r' j) ∧ (∀ r r' j a, a ∈ P' r j → g r r' a ∈ P r' j) ∧
        (∀ r r' j a, a ∈ P r j → u r r' a ∈ P r' j) ∧
        ∀ r r' j a, a ∈ P' r j → v r r' a ∈ P' r' j) ∧
      ((∀ r r'' a, ∑ r', T' r' r'' (f r r' a) = ∑ r', f r' r'' (T r r' a)) ∧
        ∀ r r'' a, ∑ r', T r' r'' (g r r' a) = ∑ r', g r' r'' (T' r r' a)) ∧
      (∀ r r'' a, ∑ r', g r' r'' (f r r' a) =
        Pi.single (M := X) r a r'' + ∑ r', T r' r'' (u r r' a) + ∑ r', u r' r'' (T r r' a)) ∧
      ∀ r r'' a, ∑ r', f r' r'' (g r r' a) =
        Pi.single (M := X') r a r'' + ∑ r', T' r' r'' (v r r' a) + ∑ r', v r' r'' (T' r r' a) := by
  classical
  obtain ⟨f, g, u, v, ⟨hf, hg, hu, hv⟩, ⟨cf, cg⟩, hgf, hfg⟩ :=
    h.exists_total degO s hs hstep hstep'
  let S := signedEquiv (R := R) (X := X) E σ hσ
  let S' := signedEquiv (R := R) (X := X') E' σ' hσ'
  let dd : (∀ r, X r) →ₗ[R] ∀ r, X r :=
    LinearMap.pi fun r' => ∑ r, (T r r').comp (LinearMap.proj r)
  let dd' : (∀ r, X' r) →ₗ[R] ∀ r, X' r :=
    LinearMap.pi fun r' => ∑ r, (T' r r').comp (LinearMap.proj r)
  have hS : ∀ a, S (dd a) = F.totalDiff s (S a) := fun a => funext fun z => by
    rw [hT]
    show σ z • dd a (E z) = _
    simp [dd]
  have hS' : ∀ a, S' (dd' a) = F'.totalDiff s (S' a) := fun a => funext fun z => by
    rw [hT']
    show σ' z • dd' a (E' z) = _
    simp [dd']
  let f₁ := (S'.symm.toLinearMap.comp f).comp S.toLinearMap
  let g₁ := (S.symm.toLinearMap.comp g).comp S'.toLinearMap
  let u₁ := (S.symm.toLinearMap.comp u).comp S.toLinearMap
  let v₁ := (S'.symm.toLinearMap.comp v).comp S'.toLinearMap
  -- components of a conjugated homogeneous map
  have comp_mem : ∀ {Λ₁ Λ₂ ι₁ ι₂ : Type} [DecidableEq ι₁] [DecidableEq Λ₁] [DecidableEq Λ₂]
      {X₁ : ι₁ → Type} [∀ r, AddCommGroup (X₁ r)] [∀ r, Module R (X₁ r)] [∀ r, Module k (X₁ r)]
      {X₂ : ι₂ → Type} [∀ r, AddCommGroup (X₂ r)] [∀ r, Module R (X₂ r)] [∀ r, Module k (X₂ r)]
      {E₁ : O × Λ₁ ≃ ι₁} {E₂ : O × Λ₂ ≃ ι₂} {σ₁ : O × Λ₁ → ℤ} {σ₂ : O × Λ₂ → ℤ}
      (h₁ : ∀ x, σ₁ x * σ₁ x = 1) (h₂ : ∀ x, σ₂ x * σ₂ x = 1)
      {D₁ : O × Λ₁ → ℤ} {D₂ : O × Λ₂ → ℤ} {Q₁ : ∀ x : O × Λ₁, ℤ → Submodule k (X₁ (E₁ (x.1, x.2)))}
      {Q₂ : ∀ x : O × Λ₂, ℤ → Submodule k (X₂ (E₂ (x.1, x.2)))} {n : ℤ}
      {w : (∀ x : O × Λ₁, X₁ (E₁ (x.1, x.2))) →ₗ[R] ∀ x : O × Λ₂, X₂ (E₂ (x.1, x.2))}
      (_ : IsHomogeneousMap D₁ D₂ Q₁ Q₂ n w) (x : O × Λ₁) (y : O × Λ₂)
      (a : X₁ (E₁ (x.1, x.2))),
      (D₂ y ≠ D₁ x + n →
        (signedEquiv (R := R) (X := X₂) E₂ σ₂ h₂).symm
          (w (signedEquiv (R := R) (X := X₁) E₁ σ₁ h₁ (Pi.single (E₁ (x.1, x.2)) a)))
            (E₂ (y.1, y.2)) = 0) ∧
      ∀ j, a ∈ Q₁ x j → (signedEquiv (R := R) (X := X₂) E₂ σ₂ h₂).symm
          (w (signedEquiv (R := R) (X := X₁) E₁ σ₁ h₁ (Pi.single (E₁ (x.1, x.2)) a)))
            (E₂ (y.1, y.2)) ∈
        Q₂ y j := by
    intro Λ₁ Λ₂ ι₁ ι₂ _ _ _ X₁ _ _ _ X₂ _ _ _ E₁ E₂ σ₁ σ₂ h₁ h₂ D₁ D₂ Q₁ Q₂ n w hw x y a
    rw [signedEquiv_single]
    set b := w (Pi.single (M := fun x : O × Λ₁ => X₁ (E₁ (x.1, x.2))) x (σ₁ x • a))
    have hb : (signedEquiv (R := R) (X := X₂) E₂ σ₂ h₂).symm b (E₂ (y.1, y.2)) = σ₂ y • b y := by
      have e : σ₂ y • (signedEquiv (R := R) (X := X₂) E₂ σ₂ h₂).symm b (E₂ (y.1, y.2)) = b y :=
        congrFun ((signedEquiv (R := R) (X := X₂) E₂ σ₂ h₂).apply_symm_apply b) y
      rw [← e, smul_smul, h₂, one_smul]
    rw [hb]
    exact ⟨fun hne => (congrArg (σ₂ y • ·) ((hw x y _).1 hne)).trans (smul_zero _),
      fun j hj => zsmul_mem ((hw x y _).2 j (zsmul_mem hj _)) _⟩
  have sum_comp : ∀ {ι₁ ι₂ ι₃ : Type} [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
      {X₁ : ι₁ → Type} [∀ r, AddCommGroup (X₁ r)] [∀ r, Module R (X₁ r)]
      {X₂ : ι₂ → Type} [∀ r, AddCommGroup (X₂ r)] [∀ r, Module R (X₂ r)]
      {X₃ : ι₃ → Type} [∀ r, AddCommGroup (X₃ r)] [∀ r, Module R (X₃ r)]
      (w : (∀ r, X₁ r) →ₗ[R] ∀ r, X₂ r) (w' : (∀ r, X₂ r) →ₗ[R] ∀ r, X₃ r) (r : ι₁) (a : X₁ r)
      (r'' : ι₃), ∑ r', w' (Pi.single r' (w (Pi.single r a) r')) r'' =
        w' (w (Pi.single r a)) r'' := by
    intro ι₁ ι₂ ι₃ _ _ _ X₁ _ _ X₂ _ _ X₃ _ _ w w' r a r''
    rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]
  have dd_single : ∀ r a r', dd (Pi.single r a) r' = T r r' a := fun r a r' => by
    simp only [dd, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb])
      fun hb => absurd (Finset.mem_univ r) hb, Pi.single_eq_same]
  have dd'_single : ∀ r a r', dd' (Pi.single r a) r' = T' r r' a := fun r a r' => by
    simp only [dd', LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb])
      fun hb => absurd (Finset.mem_univ r) hb, Pi.single_eq_same]
  refine ⟨fun r r' => (LinearMap.proj r').comp (f₁.comp (LinearMap.single R X r)),
    fun r r' => (LinearMap.proj r').comp (g₁.comp (LinearMap.single R X' r)),
    fun r r' => (LinearMap.proj r').comp (u₁.comp (LinearMap.single R X r)),
    fun r r' => (LinearMap.proj r').comp (v₁.comp (LinearMap.single R X' r)),
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro r r' hne
    obtain ⟨x, rfl⟩ := E.surjective r
    obtain ⟨y, rfl⟩ := E'.surjective r'
    by_contra hdeg
    refine hne (LinearMap.ext fun a => (comp_mem hσ hσ' hf x y a).1 fun e => hdeg ?_)
    rw [hd', hd, e, add_zero]
  · intro r r' hne
    obtain ⟨x, rfl⟩ := E'.surjective r
    obtain ⟨y, rfl⟩ := E.surjective r'
    by_contra hdeg
    refine hne (LinearMap.ext fun a => (comp_mem hσ' hσ hg x y a).1 fun e => hdeg ?_)
    rw [hd', hd, e, add_zero]
  · intro r r' hne
    obtain ⟨x, rfl⟩ := E.surjective r
    obtain ⟨y, rfl⟩ := E.surjective r'
    by_contra hdeg
    refine hne (LinearMap.ext fun a => (comp_mem hσ hσ hu x y a).1 fun e => hdeg ?_)
    rw [hd, hd, e]
    omega
  · intro r r' hne
    obtain ⟨x, rfl⟩ := E'.surjective r
    obtain ⟨y, rfl⟩ := E'.surjective r'
    by_contra hdeg
    refine hne (LinearMap.ext fun a => (comp_mem hσ' hσ' hv x y a).1 fun e => hdeg ?_)
    rw [hd', hd', e]
    omega
  · intro r r' j a ha
    obtain ⟨x, rfl⟩ := E.surjective r
    obtain ⟨y, rfl⟩ := E'.surjective r'
    rw [← hP'] at *
    exact (comp_mem hσ hσ' hf x y a).2 j (by rw [hP]; exact ha)
  · intro r r' j a ha
    obtain ⟨x, rfl⟩ := E'.surjective r
    obtain ⟨y, rfl⟩ := E.surjective r'
    rw [← hP] at *
    exact (comp_mem hσ' hσ hg x y a).2 j (by rw [hP']; exact ha)
  · intro r r' j a ha
    obtain ⟨x, rfl⟩ := E.surjective r
    obtain ⟨y, rfl⟩ := E.surjective r'
    rw [← hP] at *
    exact (comp_mem hσ hσ hu x y a).2 j ha
  · intro r r' j a ha
    obtain ⟨x, rfl⟩ := E'.surjective r
    obtain ⟨y, rfl⟩ := E'.surjective r'
    rw [← hP'] at *
    exact (comp_mem hσ' hσ' hv x y a).2 j ha
  · intro r r'' a
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
    simp only [← dd_single, ← dd'_single]
    rw [sum_comp, sum_comp]
    refine congrFun (S'.injective ?_) r''
    simp only [f₁, LinearMap.comp_apply, LinearEquiv.coe_coe, hS', LinearEquiv.apply_symm_apply]
    rw [hS, cf]
  · intro r r'' a
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
    simp only [← dd_single, ← dd'_single]
    rw [sum_comp, sum_comp]
    refine congrFun (S.injective ?_) r''
    simp only [g₁, LinearMap.comp_apply, LinearEquiv.coe_coe, hS, LinearEquiv.apply_symm_apply]
    rw [hS', cg]
  · intro r r'' a
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
    simp only [← dd_single]
    rw [sum_comp, sum_comp, sum_comp, ← Pi.add_apply, ← Pi.add_apply]
    refine congrFun (S.injective ?_) r''
    simp only [f₁, g₁, u₁, LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, hS,
      LinearEquiv.apply_symm_apply]
    exact hgf _
  · intro r r'' a
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
    simp only [← dd'_single]
    rw [sum_comp, sum_comp, sum_comp, ← Pi.add_apply, ← Pi.add_apply]
    refine congrFun (S'.injective ?_) r''
    simp only [f₁, g₁, v₁, LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, hS',
      LinearEquiv.apply_symm_apply]
    exact hfg _

end Components

end StateFamily

end GlFoam
