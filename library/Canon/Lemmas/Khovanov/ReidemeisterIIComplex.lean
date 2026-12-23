import Canon.Lemmas.Khovanov.ReidemeisterII
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The second Reidemeister move for cube complexes: degree by degree

`Canon/Lemmas/Khovanov/ReidemeisterII.lean` treats the type II move on one module `C` with an
endomorphism `d`.  Here the decomposition `C = X₁ ⊕ X₂ ⊕ X₃` is made explicit by three
projections, it is shown to respect a grading of `C` by submodules `P i` that `d` raises and
the maps `t`, `u` lower, and the results are carried to the homology groups written as
subquotients of `C`.

## Main results

* `ReidemeisterII.proj₁_add_proj₂_add_proj₃`: the three projections add up to the identity;
* `ReidemeisterII.exists_homologyEquiv`: a map onto `X₁` that anticommutes with the
  differentials induces, after multiplication by a unit, an isomorphism of the homology groups
  `(ker d ⊓ P i) / d (P (i - 1))`.
-/

namespace ReidemeisterII

universe u

section Projections

variable {R : Type u} [Ring R] {C : Type*} [AddCommGroup C] [Module R C]

/-- The component in `X₁` of an element of `C`. -/
def proj₁ (d : C →ₗ[R] C) (p : Bool → Bool → C →ₗ[R] C) (t u : C →ₗ[R] C) : C →ₗ[R] C :=
  (LinearMap.id + alpha d p t) ∘ₗ p false true ∘ₗ (LinearMap.id - d ∘ₗ u)

/-- The component in `X₂` of an element of `C`. -/
def proj₂ (d : C →ₗ[R] C) (p : Bool → Bool → C →ₗ[R] C) (u : C →ₗ[R] C) : C →ₗ[R] C :=
  p false false ∘ₗ (LinearMap.id - d ∘ₗ u) + d ∘ₗ u

/-- The component in `X₃` of an element of `C`. -/
def proj₃ (d : C →ₗ[R] C) (p : Bool → Bool → C →ₗ[R] C) (t u : C →ₗ[R] C) : C →ₗ[R] C :=
  p true true ∘ₗ (LinearMap.id - d ∘ₗ u) +
    t ∘ₗ p true true ∘ₗ (d ∘ₗ p true false + d ∘ₗ p false true) ∘ₗ (LinearMap.id - d ∘ₗ u)

variable {d : C →ₗ[R] C} {p : Bool → Bool → C →ₗ[R] C} {t u : C →ₗ[R] C}

/-- The component in `X₁`, written out. -/
theorem proj₁_apply (c : C) :
    proj₁ d p t u c =
      p false true (c - d (u c)) - t (p true true (d (p false true (c - d (u c))))) := by
  simp [proj₁, alpha, sub_eq_add_neg]

/-- The component in `X₂`, written out. -/
theorem proj₂_apply (c : C) : proj₂ d p u c = p false false (c - d (u c)) + d (u c) := by
  simp [proj₂]

/-- The component in `X₃`, written out. -/
theorem proj₃_apply (c : C) :
    proj₃ d p t u c = p true true (c - d (u c)) +
      t (p true true (d (p true false (c - d (u c))) + d (p false true (c - d (u c))))) := by
  simp [proj₃]

/-- The first projection takes values in `X₁`. -/
theorem proj₁_mem (c : C) : proj₁ d p t u c ∈ X₁ d p t := by
  rw [proj₁_apply]
  exact mem_X₁.2 ⟨c - d (u c), rfl⟩

/-- The second projection takes values in `X₂`. -/
theorem proj₂_mem (hu : IsCoefficientMap d p t u) (c : C) : proj₂ d p u c ∈ X₂ d p := by
  rw [proj₂_apply]
  exact mem_X₂.2 ⟨c - d (u c), u c, by rw [hu.mem]⟩

/-- The third projection takes values in `X₃`. -/
theorem proj₃_mem (c : C) : proj₃ d p t u c ∈ X₃ p t := by
  rw [proj₃_apply]
  exact mem_X₃.2 ⟨c - d (u c), _, rfl⟩

/-- An element of the `(1,0)`-part that `u` annihilates is recovered from the `(1,1)`-component
of its differential. -/
theorem IsCoefficientMap.eq_t (hp : IsParts p) (hd : IsCubeDifferential d p)
    (ht : IsUnitMap d p t) (hu : IsCoefficientMap d p t u) {c : C}
    (hc : u (p true false c) = 0) :
    p true false c = t (p true true (d (p true false c))) := by
  obtain ⟨y, hy⟩ := hu.ker c hc
  have h1 : p true true (t (p true true (d (p true true y)))) = 0 := by
    rw [← ht.mem]
    exact hp.orth _ _ _ _ _ (by decide)
  rw [hy, ht.d_t, map_sub, hp.idem, hd.d_p11 hp y, h1, sub_zero]

/-- The three projections add up to the identity. -/
theorem proj₁_add_proj₂_add_proj₃ (hp : IsParts p) (hd : IsCubeDifferential d p)
    (ht : IsUnitMap d p t) (hu : IsCoefficientMap d p t u) (c : C) :
    proj₁ d p t u c + proj₂ d p u c + proj₃ d p t u c = c := by
  have h0 : u (d (u c)) = u c := by
    have := hu.u_d (u c)
    rwa [hu.mem] at this
  have h1 : u (p true false (c - d (u c))) = 0 := by
    rw [← hu.eq_p, map_sub, h0, sub_self]
  have h2 := hu.eq_t hp hd ht h1
  have h3 := hp.sum (c - d (u c))
  rw [proj₁_apply, proj₂_apply, proj₃_apply, map_add, map_add]
  linear_combination (norm := abel) h3 - h2

/-- A cycle of `X₂` is the differential of its image under `u`, which lies in `X₂`. -/
theorem d_u_of_mem_X₂ (hd : IsCubeDifferential d p) (hu : IsCoefficientMap d p t u) {x : C}
    (hx : x ∈ X₂ d p) (hdx : d x = 0) : d (u x) = x ∧ u x ∈ X₂ d p := by
  obtain ⟨z, y, rfl⟩ := mem_X₂.1 hx
  have h1 : d (p false false z) = 0 := by simpa [hd.sq] using hdx
  have h2 : p false false z = 0 := by rw [← hu.u_d, h1, map_zero]
  rw [h2, zero_add, hu.u_d]
  exact ⟨rfl, mem_X₂.2 ⟨y, 0, by simp⟩⟩

/-- A cycle of `X₃` is the differential of the image under `t` of its `(1,1)`-component, which
lies in `X₃`. -/
theorem d_t_of_mem_X₃ (hp : IsParts p) (hd : IsCubeDifferential d p) (ht : IsUnitMap d p t)
    {x : C} (hx : x ∈ X₃ p t) (hdx : d x = 0) :
    d (t (p true true x)) = x ∧ t (p true true x) ∈ X₃ p t := by
  refine ⟨?_, mem_X₃.2 ⟨0, x, by simp⟩⟩
  obtain ⟨z, y, rfl⟩ := mem_X₃.1 hx
  have h1 := hd.d_p11 hp z
  have h2 := hd.d_p11 hp y
  have h3 := ht.d_t y
  have h4 := ht.d_t z
  have h5 : p true true (t (d (p true true y))) = 0 := by
    rw [h2, ← ht.mem]
    exact hp.orth _ _ _ _ _ (by decide)
  have h6 : p true true (d (p true true z + t (p true true y))) = 0 := by rw [hdx, map_zero]
  rw [map_add, map_add, h3, map_sub, h5, ← h1, hp.idem] at h6
  have h7 : p true true y = -d (p true true z) := by
    linear_combination (norm := abel) h6
  have h8 : p true true (t (p true true y)) = 0 := by
    rw [← ht.mem]
    exact hp.orth _ _ _ _ _ (by decide)
  rw [map_add, hp.idem, h8, add_zero, h4, h7, map_neg]
  abel

/-- The hypotheses on degrees for the type II move: `P i` is the part of degree `i` of `C`; the
four projections keep the degree, the differential raises it by one, and `t` and `u` lower it by
one. -/
structure IsGraded (P : ℤ → Submodule R C) (d : C →ₗ[R] C) (p : Bool → Bool → C →ₗ[R] C)
    (t u : C →ₗ[R] C) : Prop where
  /-- the projections onto the four parts keep the degree -/
  p_mem : ∀ a b i, ∀ x ∈ P i, p a b x ∈ P i
  /-- the differential raises the degree by one -/
  d_mem : ∀ i, ∀ x ∈ P i, d x ∈ P (i + 1)
  /-- `t` lowers the degree by one -/
  t_mem : ∀ i, ∀ x ∈ P (i + 1), t x ∈ P i
  /-- `u` lowers the degree by one -/
  u_mem : ∀ i, ∀ x ∈ P (i + 1), u x ∈ P i

variable {P : ℤ → Submodule R C}

/-- The element `c - d (u c)` has the degree of `c`. -/
theorem IsGraded.sub_d_u_mem (hg : IsGraded P d p t u) (i : ℤ) {c : C} (hc : c ∈ P i) :
    c - d (u c) ∈ P i := by
  have h1 : u c ∈ P (i - 1) := hg.u_mem (i - 1) c (by rwa [sub_add_cancel])
  have h2 := hg.d_mem (i - 1) _ h1
  rw [sub_add_cancel] at h2
  exact Submodule.sub_mem _ hc h2

/-- The first projection keeps the degree. -/
theorem IsGraded.proj₁_mem (hg : IsGraded P d p t u) (i : ℤ) {c : C} (hc : c ∈ P i) :
    proj₁ d p t u c ∈ P i := by
  have h1 := hg.p_mem false true i _ (hg.sub_d_u_mem i hc)
  rw [proj₁_apply]
  exact Submodule.sub_mem _ h1 (hg.t_mem i _ (hg.p_mem true true (i + 1) _ (hg.d_mem i _ h1)))

/-- The second projection keeps the degree. -/
theorem IsGraded.proj₂_mem (hg : IsGraded P d p t u) (i : ℤ) {c : C} (hc : c ∈ P i) :
    proj₂ d p u c ∈ P i := by
  have h1 : u c ∈ P (i - 1) := hg.u_mem (i - 1) c (by rwa [sub_add_cancel])
  have h2 := hg.d_mem (i - 1) _ h1
  rw [sub_add_cancel] at h2
  rw [proj₂_apply]
  exact Submodule.add_mem _ (hg.p_mem false false i _ (hg.sub_d_u_mem i hc)) h2

/-- The third projection keeps the degree. -/
theorem IsGraded.proj₃_mem (hg : IsGraded P d p t u) (i : ℤ) {c : C} (hc : c ∈ P i) :
    proj₃ d p t u c ∈ P i := by
  have h0 := hg.sub_d_u_mem i hc
  rw [proj₃_apply]
  exact Submodule.add_mem _ (hg.p_mem true true i _ h0)
    (hg.t_mem i _ (hg.p_mem true true (i + 1) _ (Submodule.add_mem _
      (hg.d_mem i _ (hg.p_mem true false i _ h0)) (hg.d_mem i _ (hg.p_mem false true i _ h0)))))

end Projections

section Homology

variable {R : Type u} [Ring R] {C C₀ : Type*} [AddCommGroup C] [Module R C] [AddCommGroup C₀]
  [Module R C₀] {d : C →ₗ[R] C} {p : Bool → Bool → C →ₗ[R] C} {t u : C →ₗ[R] C}
  {d₀ : C₀ →ₗ[R] C₀} {ρ : C₀ →ₗ[R] C} {P : ℤ → Submodule R C} {Q : ℤ → Submodule R C₀}

/-- Injectivity on homology, with degrees: if the image of `z` is the differential of an
element of degree `i`, then `z` is the differential of an element of degree `i`. -/
theorem graded_homology_injective (hp : IsParts p) (hd : IsCubeDifferential d p)
    (ht : IsUnitMap d p t) (hu : IsCoefficientMap d p t u) (hg : IsGraded P d p t u)
    (hρ : ∀ z, ρ (d₀ z) = d (ρ z)) (hinj : Function.Injective ρ)
    (hrange : LinearMap.range ρ = X₁ d p t) (hρQ : ∀ i z, ρ z ∈ P i → z ∈ Q i) (i : ℤ) {z : C₀}
    {c : C} (hc : c ∈ P i) (h : ρ z = d c) : ∃ z' ∈ Q i, z = d₀ z' := by
  have hz : ρ z ∈ X₁ d p t := hrange ▸ LinearMap.mem_range_self ρ z
  have hsum := proj₁_add_proj₂_add_proj₃ hp hd ht hu c
  have key := decomposition_unique hp ht hu
    (Submodule.sub_mem _ hz (d_mem_X₁ hp hd ht (proj₁_mem (u := u) c)))
    (Submodule.neg_mem _ (d_mem_X₂ hd (proj₂_mem hu c)))
    (Submodule.neg_mem _ (d_mem_X₃ hp hd ht (proj₃_mem (u := u) c)))
    (by rw [h, ← hsum, map_add, map_add, hsum]; abel)
  obtain ⟨z', hz'⟩ : proj₁ d p t u c ∈ LinearMap.range ρ := hrange ▸ proj₁_mem c
  refine ⟨z', hρQ i z' (hz' ▸ hg.proj₁_mem i hc), hinj ?_⟩
  rw [hρ, hz']
  exact sub_eq_zero.1 key.1

/-- Surjectivity on homology, with degrees: every cycle of degree `i` differs from the image of
a cycle of degree `i` by the differential of an element of degree `i - 1`. -/
theorem graded_homology_surjective (hp : IsParts p) (hd : IsCubeDifferential d p)
    (ht : IsUnitMap d p t) (hu : IsCoefficientMap d p t u) (hg : IsGraded P d p t u)
    (hρ : ∀ z, ρ (d₀ z) = d (ρ z)) (hinj : Function.Injective ρ)
    (hrange : LinearMap.range ρ = X₁ d p t) (hρQ : ∀ i z, ρ z ∈ P i → z ∈ Q i) (i : ℤ) {c : C}
    (hc : c ∈ P i) (hdc : d c = 0) :
    ∃ z ∈ Q i, d₀ z = 0 ∧ ∃ c' ∈ P (i - 1), c - ρ z = d c' := by
  have hsum := proj₁_add_proj₂_add_proj₃ hp hd ht hu c
  have key := decomposition_unique hp ht hu (d_mem_X₁ hp hd ht (proj₁_mem (u := u) c))
    (d_mem_X₂ hd (proj₂_mem hu c)) (d_mem_X₃ hp hd ht (proj₃_mem (u := u) c))
    (by rw [← map_add, ← map_add, hsum]; exact hdc)
  obtain ⟨k2, -⟩ := d_u_of_mem_X₂ hd hu (proj₂_mem hu c) key.2.1
  obtain ⟨k3, -⟩ := d_t_of_mem_X₃ hp hd ht (proj₃_mem (u := u) c) key.2.2
  obtain ⟨z, hz⟩ : proj₁ d p t u c ∈ LinearMap.range ρ := hrange ▸ proj₁_mem c
  have h2 : proj₂ d p u c ∈ P (i - 1 + 1) := by
    rw [sub_add_cancel]
    exact hg.proj₂_mem i hc
  have h3 : proj₃ d p t u c ∈ P (i - 1 + 1) := by
    rw [sub_add_cancel]
    exact hg.proj₃_mem i hc
  refine ⟨z, hρQ i z (hz ▸ hg.proj₁_mem i hc), hinj ?_,
    u (proj₂ d p u c) + t (p true true (proj₃ d p t u c)),
    Submodule.add_mem _ (hg.u_mem (i - 1) _ h2)
      (hg.t_mem (i - 1) _ (hg.p_mem true true _ _ h3)), ?_⟩
  · rw [hρ, hz, key.1, map_zero]
  · rw [map_add, k2, k3, hz, sub_eq_iff_eq_add, add_comm _ (proj₁ d p t u c), ← add_assoc]
    exact hsum.symm

end Homology

section Equiv

variable {R : Type u} [CommRing R] {C C₀ : Type*} [AddCommGroup C] [Module R C]
  [AddCommGroup C₀] [Module R C₀] {d : C →ₗ[R] C} {p : Bool → Bool → C →ₗ[R] C}
  {t u : C →ₗ[R] C} {d₀ : C₀ →ₗ[R] C₀} {ρ : C₀ →ₗ[R] C} {P : ℤ → Submodule R C}
  {Q : ℤ → Submodule R C₀}

/-- The type II move on homology groups written as subquotients.  Let `ρ` be an injective linear
map onto `X₁` that anticommutes with the differentials and matches the degrees `Q i` of its
source with the degrees `P i` of its target.  Then for every unit `s` the map `z ↦ s • ρ z`
induces an isomorphism from the homology `(ker d₀ ⊓ Q i) / d₀ (Q (i - 1))` of the source onto
the homology `(ker d ⊓ P i) / d (P (i - 1))` of the target. -/
theorem exists_homologyEquiv (hp : IsParts p) (hd : IsCubeDifferential d p)
    (ht : IsUnitMap d p t) (hu : IsCoefficientMap d p t u) (hg : IsGraded P d p t u)
    (hρ : ∀ z, ρ (d₀ z) = -d (ρ z)) (hinj : Function.Injective ρ)
    (hrange : LinearMap.range ρ = X₁ d p t) (hQP : ∀ i, ∀ z ∈ Q i, ρ z ∈ P i)
    (hρQ : ∀ i z, ρ z ∈ P i → z ∈ Q i) (s : Rˣ) (i : ℤ) :
    ∃ e : (↥(LinearMap.ker d₀ ⊓ Q i) ⧸
          (Submodule.map d₀ (Q (i - 1))).comap (LinearMap.ker d₀ ⊓ Q i).subtype) ≃ₗ[R]
        (↥(LinearMap.ker d ⊓ P i) ⧸
          (Submodule.map d (P (i - 1))).comap (LinearMap.ker d ⊓ P i).subtype),
      ∀ (z : ↥(LinearMap.ker d₀ ⊓ Q i)) (hz : (s : R) • ρ z ∈ LinearMap.ker d ⊓ P i),
        e (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨(s : R) • ρ z, hz⟩ := by
  have hρ' : ∀ z, ρ ((-d₀) z) = d (ρ z) := fun z => by
    rw [LinearMap.neg_apply, map_neg, hρ, neg_neg]
  have hcyc : ∀ z ∈ LinearMap.ker d₀ ⊓ Q i, ((s : R) • ρ) z ∈ LinearMap.ker d ⊓ P i := by
    intro z hz
    refine ⟨?_, Submodule.smul_mem _ _ (hQP i z hz.2)⟩
    have h1 : d₀ z = 0 := hz.1
    have h2 : d (ρ z) = 0 := by
      have := hρ z
      rw [h1, map_zero] at this
      exact neg_eq_zero.1 this.symm
    change d ((s : R) • ρ z) = 0
    rw [map_smul, h2, smul_zero]
  have hbd : (Submodule.map d₀ (Q (i - 1))).comap (LinearMap.ker d₀ ⊓ Q i).subtype ≤
      ((Submodule.map d (P (i - 1))).comap (LinearMap.ker d ⊓ P i).subtype).comap
        (((s : R) • ρ).restrict hcyc) := by
    rintro ⟨z, hz⟩ ⟨w, hw, hwz⟩
    refine ⟨-((s : R) • ρ w), Submodule.neg_mem _ (Submodule.smul_mem _ _ (hQP _ w hw)), ?_⟩
    change d (-((s : R) • ρ w)) = (s : R) • ρ z
    have h1 : d₀ w = z := hwz
    rw [map_neg, map_smul, ← smul_neg, ← hρ, h1]
  have hbij : Function.Bijective (Submodule.mapQ _ _ (((s : R) • ρ).restrict hcyc) hbd) := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro q hq
      induction q using Submodule.Quotient.induction_on with
      | _ z =>
        rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
        obtain ⟨c, hc, hcz⟩ := hq
        have hcz' : d c = (s : R) • ρ z.1 := hcz
        have h1 : ρ z.1 = d ((↑s⁻¹ : R) • c) := by
          rw [map_smul, hcz', smul_smul, Units.inv_mul, one_smul]
        obtain ⟨z', hz', hzz'⟩ := graded_homology_injective hp hd ht hu hg hρ' hinj hrange hρQ
          (i - 1) (Submodule.smul_mem _ _ hc) h1
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨-z', Submodule.neg_mem _ hz', ?_⟩
        change d₀ (-z') = z.1
        rw [hzz', LinearMap.neg_apply, map_neg]
    · intro q
      induction q using Submodule.Quotient.induction_on with
      | _ c =>
        have hc1 : d ((↑s⁻¹ : R) • c.1) = 0 := by
          have : d c.1 = 0 := c.2.1
          rw [map_smul, this, smul_zero]
        obtain ⟨z, hz, hdz, c', hc', hcc'⟩ := graded_homology_surjective hp hd ht hu hg hρ'
          hinj hrange hρQ i (Submodule.smul_mem _ (↑s⁻¹ : R) c.2.2) hc1
        have hdz' : d₀ z = 0 := by
          rw [LinearMap.neg_apply] at hdz
          exact neg_eq_zero.1 hdz
        refine ⟨Submodule.Quotient.mk ⟨z, hdz', hz⟩, ?_⟩
        rw [Submodule.mapQ_apply, Submodule.Quotient.eq]
        refine ⟨-((s : R) • c'), Submodule.neg_mem _ (Submodule.smul_mem _ _ hc'), ?_⟩
        change d (-((s : R) • c')) = (s : R) • ρ z - c.1
        rw [map_neg, map_smul, ← hcc', smul_sub, smul_smul, Units.mul_inv, one_smul]
        abel
  refine ⟨LinearEquiv.ofBijective _ hbij, fun z hz => ?_⟩
  rfl

end Equiv

end ReidemeisterII
