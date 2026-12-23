/-
Filtered complexes over a polynomial ring with every variable acting as its negative.
-/
import Canon.Grid.Filtered
import Canon.Lemmas.Grid.FilteredQuasiIso

/-!
# Filtered complexes with the variables negated

The substitution `U_i ↦ -U_i` is an automorphism of the polynomial ring that preserves its
grading.  A filtered complex over the polynomial ring stays a filtered complex when every
variable acts as its negative, and a filtered quasi-isomorphism stays one.  So two filtered
complexes that are quasi-isomorphic stay quasi-isomorphic when both are replaced by complexes
isomorphic to them through isomorphisms that anticommute with the variables.

## Main definitions and results

* `Grid.negVars`: the automorphism `U_i ↦ -U_i` of the polynomial ring.
* `Grid.Negated M`: a module over the polynomial ring with every variable acting as its
  negative; `Grid.IsFilteredComplex.negated`.
* `Grid.FilteredQuasiIsomorphicAlong.of_negVars`: quasi-isomorphism of filtered complexes is carried
  along two isomorphisms that are semilinear along `U_i ↦ -U_i`.
-/

universe u v w w'

namespace Grid

open MvPolynomial

noncomputable section

variable {k : Type u} [CommRing k] {σ : Type w}

/-- The endomorphism of the polynomial ring sending every variable to its negative. -/
def negVars (σ : Type w) (k : Type u) [CommRing k] : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  aeval fun i => -X i

/-- Negating the variables sends a variable to its negative. -/
@[simp] theorem negVars_X (i : σ) : negVars σ k (X i) = -X i :=
  aeval_X _ i

/-- Negating the variables fixes the constants. -/
theorem negVars_C (a : k) : negVars σ k (C a) = C a :=
  aeval_C _ a

/-- Negating the variables twice is the identity. -/
@[simp] theorem negVars_negVars (p : MvPolynomial σ k) : negVars σ k (negVars σ k p) = p := by
  have h : (negVars σ k).comp (negVars σ k) = AlgHom.id k (MvPolynomial σ k) :=
    algHom_ext fun i => by simp
  exact AlgHom.congr_fun h p

/-- Negating the variables multiplies the monomial `U^m` by the sign `(-1)^(m_1 + ⋯ + m_n)`. -/
theorem negVars_monomial (m : σ →₀ ℕ) (a : k) :
    negVars σ k (monomial m a) = (-1) ^ (m.sum fun _ j => j) * monomial m a := by
  unfold negVars
  rw [aeval_monomial, monomial_eq]
  have h : (m.prod fun i e => (-X i : MvPolynomial σ k) ^ e) =
      (-1) ^ (m.sum fun _ j => j) * m.prod fun i e => (X i : MvPolynomial σ k) ^ e := by
    rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod, Finsupp.prod,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => neg_pow _ _
  rw [h, algebraMap_eq]
  ring

/-- Negating the variables commutes with the renaming of the variables. -/
theorem rename_negVars {τ : Type w} (f : σ → τ) (p : MvPolynomial σ k) :
    rename f (negVars σ k p) = negVars τ k (rename f p) := by
  have h : (rename f).comp (negVars σ k) = (negVars τ k).comp (rename f) :=
    algHom_ext fun i => by simp
  exact AlgHom.congr_fun h p

/-! ### A module with the variables negated -/

variable {ι : Type w'} {M : Type v} [AddCommGroup M] [Module (MvPolynomial σ k) M]

/-- The additive group `M`, a module over a polynomial ring, regarded as a module over the same
ring with every variable acting as its negative. -/
def Negated (M : Type v) : Type v := M

namespace Negated

/-- The additive group structure of `M`, on `M` with its variables negated. -/
instance : AddCommGroup (Negated M) := inferInstanceAs (AddCommGroup M)

/-- The module structure of `M` with its variables negated: a polynomial acts as the polynomial
with every variable replaced by its negative. -/
instance : Module (MvPolynomial σ k) (Negated M) :=
  Module.compHom M (negVars σ k).toRingHom

variable (k σ)

/-- The identity map from `M` with its variables negated to `M`, semilinear along the
substitution `U_i ↦ -U_i`. -/
def out : Negated M →ₛₗ[(negVars σ k).toRingHom] M where
  toFun m := m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A submodule of `M`, as a submodule of `M` with its variables negated. -/
def level (L : Submodule (MvPolynomial σ k) M) : Submodule (MvPolynomial σ k) (Negated M) where
  carrier := {m | out k σ m ∈ L}
  add_mem' ha hb := L.add_mem ha hb
  zero_mem' := L.zero_mem
  smul_mem' p _ hm := L.smul_mem (negVars σ k p) hm

/-- An endomorphism of `M`, as an endomorphism of `M` with its variables negated. -/
def map (d : M →ₗ[MvPolynomial σ k] M) : Negated M →ₗ[MvPolynomial σ k] Negated M where
  toFun m := d (out k σ m)
  map_add' a b := d.map_add (out k σ a) (out k σ b)
  map_smul' p m := d.map_smul (negVars σ k p) (out k σ m)

variable {k σ}

/-- An element lies in a submodule of `M` with its variables negated exactly when it lies in
the submodule of `M`. -/
@[simp] theorem mem_level {L : Submodule (MvPolynomial σ k) M} {m : Negated M} :
    m ∈ level k σ L ↔ out k σ m ∈ L := Iff.rfl

/-- The scalar multiplication of `M` with its variables negated. -/
theorem out_smul (p : MvPolynomial σ k) (m : Negated M) :
    out k σ (p • m) = negVars σ k p • out k σ m := rfl

end Negated

variable {g : σ → ι → ℚ} {grade : ℤ → AddSubgroup M}
  {level : (ι → ℚ) → Submodule (MvPolynomial σ k) M} {d : M →ₗ[MvPolynomial σ k] M}

/-- A filtered complex over a polynomial ring is a filtered complex when every variable acts as
its negative. -/
theorem IsFilteredComplex.negated (h : IsFilteredComplex g grade level d) :
    IsFilteredComplex (M := Negated M) g grade (fun s => Negated.level k σ (level s))
      (Negated.map k σ d) where
  weight_nonneg := h.weight_nonneg
  grade_isInternal := h.grade_isInternal
  C_smul_mem_grade a e m hm := by
    have h1 := h.C_smul_mem_grade a e (Negated.out k σ m) hm
    rw [← negVars_C (σ := σ)] at h1
    exact h1
  X_smul_mem_grade i e m hm := by
    have h1 := (grade (e - 2)).neg_mem (h.X_smul_mem_grade i e (Negated.out k σ m) hm)
    rw [← neg_smul, ← negVars_X (k := k)] at h1
    exact h1
  level_mono s t hst m hm := h.level_mono s t hst hm
  X_smul_mem_level i s m hm := by
    have h1 := (level (s - g i)).neg_mem (h.X_smul_mem_level i s (Negated.out k σ m) hm)
    rw [← neg_smul, ← negVars_X (k := k)] at h1
    exact h1
  exists_level_eq_top := by
    obtain ⟨s₀, hs₀⟩ := h.exists_level_eq_top
    refine ⟨s₀, fun s hs => ?_⟩
    ext m
    simp only [Negated.mem_level, hs₀ s hs, Submodule.mem_top]
  level_le_iSup_inf_grade s := h.level_le_iSup_inf_grade s
  d_mem_level s m hm := h.d_mem_level s (Negated.out k σ m) hm
  d_mem_grade e m hm := h.d_mem_grade e (Negated.out k σ m) hm
  d_comp_d := by
    ext m
    exact LinearMap.congr_fun h.d_comp_d (Negated.out k σ m)

/-! ### Transport of a quasi-isomorphism -/

section Transport

variable {τ τ₁ : Type w} {A A₁ C : Type v} [AddCommGroup A] [Module (MvPolynomial τ k) A]
  [AddCommGroup A₁] [Module (MvPolynomial τ₁ k) A₁] [AddCommGroup C]
  [Module (MvPolynomial σ k) C] {u : σ → τ} {u₁ : σ → τ₁}
  {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial τ k) A}
  {dA : A →ₗ[MvPolynomial τ k] A} {gradeA₁ : ℤ → AddSubgroup A₁}
  {levelA₁ : (ι → ℚ) → Submodule (MvPolynomial τ₁ k) A₁} {dA₁ : A₁ →ₗ[MvPolynomial τ₁ k] A₁}
  {gradeC : ℤ → AddSubgroup C} {levelC : (ι → ℚ) → Submodule (MvPolynomial σ k) C}
  {dC : C →ₗ[MvPolynomial σ k] C}

/-- A filtered quasi-isomorphism from a complex `C` to a complex `A₁`, followed by an isomorphism
of `A₁` onto a complex `A` that anticommutes with the variables, is a filtered quasi-isomorphism
from `C` with its variables negated to `A`. -/
theorem exists_isFilteredQuasiIso_negated
    (φ : C →ₛₗ[(rename u₁ : MvPolynomial σ k →ₐ[k] MvPolynomial τ₁ k).toRingHom] A₁)
    (hφ : IsFilteredQuasiIso gradeC levelC dC gradeA₁ levelA₁ dA₁ φ) (Φ : A₁ ≃+ A)
    (hΦ : ∀ (p : MvPolynomial σ k) (a : A₁),
      Φ (rename u₁ p • a) = rename u (negVars σ k p) • Φ a)
    (hgrade : ∀ (e : ℤ) (a : A₁), a ∈ gradeA₁ e → Φ a ∈ gradeA e)
    (hlevel : ∀ (s : ι → ℚ) (a : A₁), Φ a ∈ levelA s ↔ a ∈ levelA₁ s)
    (hd : ∀ a, Φ (dA₁ a) = dA (Φ a)) :
    ∃ ψ : Negated C →ₛₗ[(rename u : MvPolynomial σ k →ₐ[k] MvPolynomial τ k).toRingHom] A,
      IsFilteredQuasiIso (A := Negated C) gradeC (fun s => Negated.level k σ (levelC s))
        (Negated.map k σ dC) gradeA levelA dA ψ := by
  obtain ⟨hφg, hφl, hφd, hφs⟩ := hφ
  refine ⟨{ toFun := fun c => Φ (φ (Negated.out k σ c))
            map_add' := fun a b => by
              rw [map_add, map_add, map_add]
            map_smul' := fun p c => ?_ }, fun e c hc => hgrade e _ (hφg e _ hc),
    fun s c hc => (hlevel s _).2 (hφl s _ hc), fun c => ?_, fun s => ⟨?_, ?_⟩⟩
  · rw [Negated.out_smul, φ.map_smulₛₗ]
    change Φ (rename u₁ (negVars σ k p) • φ (Negated.out k σ c)) = rename u p • _
    rw [hΦ, negVars_negVars]
  · change Φ (φ (dC (Negated.out k σ c))) = dA (Φ (φ (Negated.out k σ c)))
    rw [hφd, hd]
  · rintro c hc hdc ⟨b, hb, hdb⟩
    refine (hφs s).1 c hc hdc ⟨Φ.symm b, (hlevel s _).1 (by rwa [Φ.apply_symm_apply]), ?_⟩
    apply Φ.injective
    rw [hd, Φ.apply_symm_apply]
    exact hdb
  · intro b hb hdb
    obtain ⟨c, hc, hdc, b', hb', hdb'⟩ := (hφs s).2 (Φ.symm b)
      ((hlevel s _).1 (by rwa [Φ.apply_symm_apply])) (by
        apply Φ.injective
        rw [hd, Φ.apply_symm_apply, hdb, map_zero])
    refine ⟨c, hc, hdc, Φ b', (hlevel s _).2 hb', ?_⟩
    rw [← hd, hdb', map_sub, Φ.apply_symm_apply]
    rfl

variable {τ' τ₁' : Type w} {B B₁ : Type v} [AddCommGroup B] [Module (MvPolynomial τ' k) B]
  [AddCommGroup B₁] [Module (MvPolynomial τ₁' k) B₁] {u' : σ → τ'} {u₁' : σ → τ₁'}
  {gradeB : ℤ → AddSubgroup B} {levelB : (ι → ℚ) → Submodule (MvPolynomial τ' k) B}
  {dB : B →ₗ[MvPolynomial τ' k] B} {gradeB₁ : ℤ → AddSubgroup B₁}
  {levelB₁ : (ι → ℚ) → Submodule (MvPolynomial τ₁' k) B₁} {dB₁ : B₁ →ₗ[MvPolynomial τ₁' k] B₁}

/-- **Quasi-isomorphism of filtered complexes is carried along isomorphisms that anticommute
with the variables.**  Let the complexes `A₁` and `B₁` be quasi-isomorphic, and let `Φ` and `Ψ`
be isomorphisms of `A₁` onto `A` and of `B₁` onto `B` that commute with the differentials, match
the levels, preserve the degrees, and carry the action of a polynomial `p` to the action of the
polynomial `p` with its variables negated.  Then `A` and `B` are quasi-isomorphic: the third
complex is the one of `A₁` and `B₁` with its variables negated. -/
theorem FilteredQuasiIsomorphicAlong.of_negVars
    (h : FilteredQuasiIsomorphicAlong g u₁ u₁' gradeA₁ levelA₁ dA₁ gradeB₁ levelB₁ dB₁)
    (Φ : A₁ ≃+ A)
    (hΦ : ∀ (p : MvPolynomial σ k) (a : A₁),
      Φ (rename u₁ p • a) = rename u (negVars σ k p) • Φ a)
    (hΦgrade : ∀ (e : ℤ) (a : A₁), a ∈ gradeA₁ e → Φ a ∈ gradeA e)
    (hΦlevel : ∀ (s : ι → ℚ) (a : A₁), Φ a ∈ levelA s ↔ a ∈ levelA₁ s)
    (hΦd : ∀ a, Φ (dA₁ a) = dA (Φ a))
    (Ψ : B₁ ≃+ B)
    (hΨ : ∀ (p : MvPolynomial σ k) (b : B₁),
      Ψ (rename u₁' p • b) = rename u' (negVars σ k p) • Ψ b)
    (hΨgrade : ∀ (e : ℤ) (b : B₁), b ∈ gradeB₁ e → Ψ b ∈ gradeB e)
    (hΨlevel : ∀ (s : ι → ℚ) (b : B₁), Ψ b ∈ levelB s ↔ b ∈ levelB₁ s)
    (hΨd : ∀ b, Ψ (dB₁ b) = dB (Ψ b)) :
    FilteredQuasiIsomorphicAlong g u u' gradeA levelA dA gradeB levelB dB := by
  obtain ⟨C, _, _, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩ := h
  exact ⟨Negated C, inferInstance, inferInstance, gradeC,
    fun s => Negated.level k σ (levelC s), Negated.map k σ dC, hC.negated,
    exists_isFilteredQuasiIso_negated φ hφ Φ hΦ hΦgrade hΦlevel hΦd,
    exists_isFilteredQuasiIso_negated ψ hψ Ψ hΨ hΨgrade hΨlevel hΨd⟩

end Transport

end

end Grid
