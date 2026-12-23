/-
Roofs of filtered quasi-isomorphisms from one map between complexes over two polynomial rings.
-/
import Canon.Grid.Filtered
import Canon.Lemmas.Grid.FilteredQuasiIso

/-!
# Roofs of filtered quasi-isomorphisms from one map

Two filtered chain complexes are quasi-isomorphic (`Grid.FilteredQuasiIsomorphicAlong`) when a third
filtered complex maps to both by filtered quasi-isomorphisms.  This file produces such roofs from
a single map between complexes over two polynomial rings: the third complex is the source with
its variables renamed.

## Main definitions and results

* `Grid.Renamed u M`: a module over a polynomial ring, regarded over another polynomial ring
  whose variable `i` acts as the variable `u i`; `Grid.IsFilteredComplex.renamed`.
* `Grid.FilteredQuasiIsomorphicAlong.of_map`: a filtered quasi-isomorphism from a filtered complex,
  commuting with the renamed variables, gives a roof.
-/

universe u v w w'

namespace Grid

/-! ### A module over a polynomial ring with its variables renamed -/

noncomputable section Renamed

variable {k : Type u} [CommRing k] {σ τ : Type w} {ι : Type w'} {M : Type v} [AddCommGroup M]
  [Module (MvPolynomial τ k) M]

/-- The additive group `M`, a module over the polynomial ring `k[τ]`, regarded as a module over
`k[σ]`: the variable `i` acts as the variable `u i`. -/
def Renamed (_u : σ → τ) (M : Type v) : Type v := M

namespace Renamed

variable (k) (u : σ → τ)

/-- The additive group structure of `M`, on `M` with its variables renamed. -/
instance : AddCommGroup (Renamed u M) := inferInstanceAs (AddCommGroup M)

/-- The module structure of `M` with its variables renamed: a polynomial acts as its image
under the renaming of the variables. -/
instance : Module (MvPolynomial σ k) (Renamed u M) :=
  Module.compHom M (MvPolynomial.rename u : MvPolynomial σ k →ₐ[k] MvPolynomial τ k).toRingHom

/-- The identity map from `M` with its variables renamed to `M`, semilinear along the renaming
of the variables. -/
def out : Renamed u M →ₛₗ[(MvPolynomial.rename u : MvPolynomial σ k →ₐ[k]
    MvPolynomial τ k).toRingHom] M where
  toFun m := m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A submodule of `M` over `k[τ]`, as a submodule of `M` with its variables renamed. -/
def level (L : Submodule (MvPolynomial τ k) M) : Submodule (MvPolynomial σ k) (Renamed u M) where
  carrier := {m | out k u m ∈ L}
  add_mem' ha hb := L.add_mem ha hb
  zero_mem' := L.zero_mem
  smul_mem' p _ hm := L.smul_mem (MvPolynomial.rename u p) hm

/-- An endomorphism of `M` over `k[τ]`, as an endomorphism of `M` with its variables renamed. -/
def map (d : M →ₗ[MvPolynomial τ k] M) : Renamed u M →ₗ[MvPolynomial σ k] Renamed u M where
  toFun m := d (out k u m)
  map_add' a b := d.map_add (out k u a) (out k u b)
  map_smul' p m := d.map_smul (MvPolynomial.rename u p) (out k u m)

variable {k u}

/-- An element lies in a submodule of `M` with its variables renamed exactly when it lies in
the submodule of `M`. -/
@[simp] theorem mem_level {L : Submodule (MvPolynomial τ k) M} {m : Renamed u M} :
    m ∈ level k u L ↔ out k u m ∈ L := Iff.rfl

end Renamed

variable {u : σ → τ} {g : σ → ι → ℚ} {g' : τ → ι → ℚ} {grade : ℤ → AddSubgroup M}
  {level : (ι → ℚ) → Submodule (MvPolynomial τ k) M} {d : M →ₗ[MvPolynomial τ k] M}

/-- A filtered complex over `k[τ]` is a filtered complex over `k[σ]` when the variable `i` acts
as the variable `u i`, the degrees of the variables being carried along. -/
theorem IsFilteredComplex.renamed (h : IsFilteredComplex g' grade level d)
    (hg : ∀ i, g' (u i) = g i) :
    IsFilteredComplex (M := Renamed u M) g grade (fun s => Renamed.level k u (level s))
      (Renamed.map k u d) where
  weight_nonneg i := hg i ▸ h.weight_nonneg (u i)
  grade_isInternal := h.grade_isInternal
  C_smul_mem_grade a e m hm := by
    have h1 := h.C_smul_mem_grade a e (Renamed.out k u m) hm
    rw [← MvPolynomial.rename_C (R := k) u] at h1
    exact h1
  X_smul_mem_grade i e m hm := by
    have h1 := h.X_smul_mem_grade (u i) e (Renamed.out k u m) hm
    rw [← MvPolynomial.rename_X (R := k) u] at h1
    exact h1
  level_mono s t hst m hm := h.level_mono s t hst hm
  X_smul_mem_level i s m hm := by
    have h1 := h.X_smul_mem_level (u i) s (Renamed.out k u m) hm
    rw [hg, ← MvPolynomial.rename_X (R := k) u] at h1
    exact h1
  exists_level_eq_top := by
    obtain ⟨s₀, hs₀⟩ := h.exists_level_eq_top
    refine ⟨s₀, fun s hs => ?_⟩
    ext m
    simp only [Renamed.mem_level, hs₀ s hs, Submodule.mem_top]
  level_le_iSup_inf_grade s := h.level_le_iSup_inf_grade s
  d_mem_level s m hm := h.d_mem_level s (Renamed.out k u m) hm
  d_mem_grade e m hm := h.d_mem_grade e (Renamed.out k u m) hm
  d_comp_d := by
    ext m
    exact LinearMap.congr_fun h.d_comp_d (Renamed.out k u m)

/-- The identity from a complex with its variables renamed is a filtered quasi-isomorphism. -/
theorem isFilteredQuasiIso_out :
    IsFilteredQuasiIso (A := Renamed u M) grade (fun s => Renamed.level k u (level s))
      (Renamed.map k u d) grade level d (Renamed.out k u) :=
  ⟨fun _ _ ha => ha, fun _ _ ha => ha, fun _ => rfl, fun _ =>
    ⟨fun _ _ _ ⟨b, hb, hdb⟩ => ⟨b, hb, hdb⟩,
      fun b hb hdb => ⟨b, hb, hdb, 0, zero_mem _, by rw [map_zero]; exact (sub_self b).symm⟩⟩⟩

end Renamed

/-! ### Roofs -/

section Roof

variable {k : Type u} [CommRing k] {σ τ τ' : Type w} {ι : Type w'} {A B : Type v}
  [AddCommGroup A] [Module (MvPolynomial τ k) A] [AddCommGroup B] [Module (MvPolynomial τ' k) B]
  {g : σ → ι → ℚ} {u : σ → τ} {u' : σ → τ'} {gradeA : ℤ → AddSubgroup A}
  {levelA : (ι → ℚ) → Submodule (MvPolynomial τ k) A} {dA : A →ₗ[MvPolynomial τ k] A}
  {gradeB : ℤ → AddSubgroup B} {levelB : (ι → ℚ) → Submodule (MvPolynomial τ' k) B}
  {dB : B →ₗ[MvPolynomial τ' k] B}

/-- A filtered quasi-isomorphism out of a filtered complex, commuting with the variables `i` of
the common polynomial ring as they act on the two sides, makes the two complexes
quasi-isomorphic: the roof is the source itself with its variables renamed. -/
theorem FilteredQuasiIsomorphicAlong.of_map {gA : τ → ι → ℚ}
    (hA : IsFilteredComplex gA gradeA levelA dA) (hgA : ∀ i, gA (u i) = g i) (φ : A →+ B)
    (hφ : ∀ (p : MvPolynomial σ k) (a : A),
      φ (MvPolynomial.rename u p • a) = MvPolynomial.rename u' p • φ a)
    (hgrade : ∀ (e : ℤ) (a : A), a ∈ gradeA e → φ a ∈ gradeB e)
    (hlevel : ∀ (s : ι → ℚ) (a : A), a ∈ levelA s → φ a ∈ levelB s)
    (hd : ∀ a, φ (dA a) = dB (φ a))
    (hinj : ∀ (s : ι → ℚ), ∀ a ∈ levelA s, dA a = 0 → (∃ b ∈ levelB s, dB b = φ a) →
      ∃ a' ∈ levelA s, dA a' = a)
    (hsurj : ∀ (s : ι → ℚ), ∀ b ∈ levelB s, dB b = 0 →
      ∃ a ∈ levelA s, dA a = 0 ∧ ∃ b' ∈ levelB s, dB b' = φ a - b) :
    FilteredQuasiIsomorphicAlong g u u' gradeA levelA dA gradeB levelB dB :=
  ⟨Renamed u A, inferInstance, inferInstance, gradeA, fun s => Renamed.level k u (levelA s),
    Renamed.map k u dA, hA.renamed hgA, ⟨Renamed.out k u, isFilteredQuasiIso_out⟩,
    ⟨{ toFun := fun a => φ (Renamed.out k u a)
       map_add' := fun a b => φ.map_add (Renamed.out k u a) (Renamed.out k u b)
       map_smul' := fun p a => hφ p (Renamed.out k u a) },
      hgrade, hlevel, hd, fun s => ⟨hinj s, hsurj s⟩⟩⟩

end Roof

end Grid
