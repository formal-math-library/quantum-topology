import Canon.Homology.SpectralSequence
import Canon.Lemmas.Homology.FiniteFiltration

/-!
# The homology of a page, and convergence for filtrations of finite length

Two general facts on the spectral sequence of a filtered complex, in the local form of
`Canon.Homology.SpectralSequence` (consecutive terms joined by linear maps, each with a family
of submodules indexed by the integers).

## Main results

* `FilteredComplex.nonempty_homology_pageDifferential_equiv`: the kernel of the differential
  `d_r` leaving `E_r^p` modulo the image of the differential `d_r` arriving there is `E_(r+1)^p`,
  for every integer `r`.
* `FilteredComplex.converges_of_bounded`: the spectral sequence of a filtered complex whose
  filtrations have finite length converges.
-/

namespace FilteredComplex

universe u v

variable {R : Type u} [Ring R]

section Mk

variable {A B C D : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  {dIn : A →ₗ[R] B} {dOut : B →ₗ[R] C} {dNext : C →ₗ[R] D} {FA : ℤ → Submodule R A}
  {FB : ℤ → Submodule R B} {FC : ℤ → Submodule R C} {FD : ℤ → Submodule R D} {r p : ℤ}

/-- The class in `E_r^p` of an element of `Z_r^p` vanishes exactly when the element lies in the
submodule by which `Z_r^p` is divided. -/
theorem page_mk_eq_zero {z : ↥(cycles dOut FB FC r p)} :
    (Submodule.Quotient.mk z : page dIn dOut FA FB FC r p) = 0 ↔
      (z : B) ∈ boundaries dIn dOut FA FB FC r p :=
  Submodule.Quotient.mk_eq_zero _

/-- Two elements of `Z_r^p` have the same class in `E_r^p` exactly when their difference lies in
the submodule by which `Z_r^p` is divided. -/
theorem page_mk_eq_mk {z z' : ↥(cycles dOut FB FC r p)} :
    (Submodule.Quotient.mk z : page dIn dOut FA FB FC r p) = Submodule.Quotient.mk z' ↔
      (z : B) - z' ∈ boundaries dIn dOut FA FB FC r p :=
  Submodule.Quotient.eq _

/-- The differential `d_r` on the class of an element of `Z_r^p`: the class of its image. -/
theorem pageDifferential_mk (hIn : dOut ∘ₗ dIn = 0) (hOut : dNext ∘ₗ dOut = 0)
    (z : ↥(cycles dOut FB FC r p)) :
    pageDifferential dIn dOut dNext FA FB FC FD hIn hOut r p (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (cyclesMap dOut dNext FB FC FD hOut r p z) :=
  rfl

/-- The map induced on the cycles up to filtration is the given map on elements. -/
theorem coe_cyclesMap (hOut : dNext ∘ₗ dOut = 0) (z : ↥(cycles dOut FB FC r p)) :
    (cyclesMap dOut dNext FB FC FD hOut r p z : C) = dOut z :=
  rfl

end Mk

section PageHomology

variable {M₀ M₁ M₂ M₃ M₄ : Type v} [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] [AddCommGroup M₄] [Module R M₄]

/-- **The homology of a page is the next page.**  For five consecutive terms
`M₀ → M₁ → M₂ → M₃ → M₄` of a complex with decreasing families of submodules, the kernel of the
differential `d_r` leaving the term `E_r^(p + r)` at `M₂`, modulo the image of the differential
`d_r` arriving from the term `E_r^p` at `M₁`, is isomorphic to the term `E_(r+1)^(p + r)` at
`M₂`, for every integer `r`. -/
theorem nonempty_homology_pageDifferential_equiv (d₀ : M₀ →ₗ[R] M₁) (d₁ : M₁ →ₗ[R] M₂)
    (d₂ : M₂ →ₗ[R] M₃) (d₃ : M₃ →ₗ[R] M₄) (F₀ : ℤ → Submodule R M₀) (F₁ : ℤ → Submodule R M₁)
    (F₂ : ℤ → Submodule R M₂) (F₃ : ℤ → Submodule R M₃) (F₄ : ℤ → Submodule R M₄)
    (h₀₁ : d₁ ∘ₗ d₀ = 0) (h₁₂ : d₂ ∘ₗ d₁ = 0) (h₂₃ : d₃ ∘ₗ d₂ = 0)
    (hF₁ : ∀ p, F₁ (p + 1) ≤ F₁ p) (hF₂ : ∀ p, F₂ (p + 1) ≤ F₂ p) (hF₃ : ∀ p, F₃ (p + 1) ≤ F₃ p)
    (r p : ℤ) :
    Nonempty ((↥(LinearMap.ker (pageDifferential d₁ d₂ d₃ F₁ F₂ F₃ F₄ h₁₂ h₂₃ r (p + r))) ⧸
        (LinearMap.range (pageDifferential d₀ d₁ d₂ F₀ F₁ F₂ F₃ h₀₁ h₁₂ r p)).submoduleOf _) ≃ₗ[R]
      page d₁ d₂ F₁ F₂ F₃ (r + 1) (p + r)) := by
  have hd₂₁ : ∀ x, d₂ (d₁ x) = 0 := fun x => LinearMap.congr_fun h₁₂ x
  have hd₃₂ : ∀ x, d₃ (d₂ x) = 0 := fun x => LinearMap.congr_fun h₂₃ x
  have hle : cycles d₂ F₂ F₃ (r + 1) (p + r) ≤ cycles d₂ F₂ F₃ r (p + r) := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_cycles.mp hz
    refine mem_cycles.mpr ⟨h1, hF₃ (p + r + r) ?_⟩
    rwa [show p + r + r + 1 = p + r + (r + 1) from add_assoc _ _ _]
  let K := LinearMap.ker (pageDifferential d₁ d₂ d₃ F₁ F₂ F₃ F₄ h₁₂ h₂₃ r (p + r))
  let I := LinearMap.range (pageDifferential d₀ d₁ d₂ F₀ F₁ F₂ F₃ h₀₁ h₁₂ r p)
  let ψ : ↥(cycles d₂ F₂ F₃ (r + 1) (p + r)) →ₗ[R] page d₁ d₂ F₁ F₂ F₃ r (p + r) :=
    (Submodule.mkQ _).comp (Submodule.inclusion hle)
  have hψK : ∀ z, ψ z ∈ K := fun z => by
    rw [LinearMap.mem_ker]
    change pageDifferential d₁ d₂ d₃ F₁ F₂ F₃ F₄ h₁₂ h₂₃ r (p + r)
      (Submodule.Quotient.mk (Submodule.inclusion hle z)) = 0
    rw [pageDifferential_mk, page_mk_eq_zero, coe_cyclesMap]
    refine Submodule.mem_sup_left (mem_cycles.mpr ⟨?_, ?_⟩)
    · have h := (mem_cycles.mp z.2).2
      rwa [show p + r + (r + 1) = p + r + r + 1 by ring] at h
    · change d₃ (d₂ (z : M₂)) ∈ _
      rw [hd₃₂]
      exact zero_mem _
  let φ : ↥(cycles d₂ F₂ F₃ (r + 1) (p + r)) →ₗ[R] ↥K ⧸ I.submoduleOf K :=
    (Submodule.mkQ _).comp (ψ.codRestrict K hψK)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨⟨x, hxK⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hz0 : pageDifferential d₁ d₂ d₃ F₁ F₂ F₃ F₄ h₁₂ h₂₃ r (p + r)
        (Submodule.Quotient.mk z) = 0 := hxK
    rw [pageDifferential_mk, page_mk_eq_zero, coe_cyclesMap] at hz0
    obtain ⟨u, v, hu1, -, hv1, hv2, huv⟩ := mem_boundaries.mp hz0
    have hv1' : v ∈ F₂ (p + r + 1) := by
      rwa [show p + r + r - r + 1 = p + r + 1 by ring] at hv1
    have hz' : (z : M₂) - v ∈ cycles d₂ F₂ F₃ (r + 1) (p + r) := by
      refine mem_cycles.mpr ⟨sub_mem (mem_cycles.mp z.2).1 (hF₂ _ hv1'), ?_⟩
      rw [map_sub, huv, add_sub_cancel_right, show p + r + (r + 1) = p + r + r + 1 by ring]
      exact hu1
    refine ⟨⟨(z : M₂) - v, hz'⟩, ?_⟩
    change Submodule.Quotient.mk (⟨ψ ⟨(z : M₂) - v, hz'⟩, hψK _⟩ : ↥K) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hxK⟩
    congr 1
    apply Subtype.ext
    change (Submodule.Quotient.mk (Submodule.inclusion hle ⟨(z : M₂) - v, hz'⟩) :
      page d₁ d₂ F₁ F₂ F₃ r (p + r)) = Submodule.Quotient.mk z
    rw [page_mk_eq_mk]
    change (z : M₂) - v - (z : M₂) ∈ _
    rw [sub_sub_cancel_left]
    refine neg_mem (Submodule.mem_sup_left (mem_cycles.mpr ⟨hv1', ?_⟩))
    rw [show p + r + 1 + (r - 1) = p + r + r by ring]
    exact hv2
  have hker : LinearMap.ker φ = (boundaries d₁ d₂ F₁ F₂ F₃ (r + 1) (p + r)).submoduleOf
      (cycles d₂ F₂ F₃ (r + 1) (p + r)) := by
    ext z
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (⟨ψ z, hψK z⟩ : ↥K) = 0 ↔
      (z : M₂) ∈ boundaries d₁ d₂ F₁ F₂ F₃ (r + 1) (p + r)
    rw [Submodule.Quotient.mk_eq_zero]
    change ψ z ∈ I ↔ _
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [pageDifferential_mk] at hy
      have h : (cyclesMap d₁ d₂ F₁ F₂ F₃ h₁₂ r p c : M₂) - (z : M₂) ∈
          boundaries d₁ d₂ F₁ F₂ F₃ r (p + r) := page_mk_eq_mk.mp hy
      rw [coe_cyclesMap] at h
      obtain ⟨a, b, ha1, -, hb1, hb2, hab⟩ := mem_boundaries.mp h
      have hz : (z : M₂) = -a + d₁ ((c : M₁) - b) := by
        have hz' : (z : M₂) = d₁ c - (a + d₁ b) := by
          rw [← hab]
          abel
        rw [map_sub, hz']
        abel
      refine mem_boundaries.mpr ⟨-a, (c : M₁) - b, neg_mem ha1, ?_, ?_, ?_, hz⟩
      · have h2 : d₂ (-a) = d₂ (z : M₂) := by
          rw [hz, map_add, hd₂₁, add_zero]
        rw [h2]
        exact (mem_cycles.mp z.2).2
      · rw [show p + r - (r + 1) + 1 = p by ring]
        refine sub_mem (mem_cycles.mp c.2).1 (hF₁ p ?_)
        rwa [show p + r - r + 1 = p + 1 by ring] at hb1
      · rw [map_sub]
        exact sub_mem (mem_cycles.mp c.2).2 hb2
    · intro h
      obtain ⟨a, c, ha1, ha2, hc1, hc2, hac⟩ := mem_boundaries.mp h
      rw [show p + r - (r + 1) + 1 = p by ring] at hc1
      refine ⟨Submodule.Quotient.mk ⟨c, mem_cycles.mpr ⟨hc1, hc2⟩⟩, ?_⟩
      rw [pageDifferential_mk]
      change _ = (Submodule.Quotient.mk (Submodule.inclusion hle z) :
        page d₁ d₂ F₁ F₂ F₃ r (p + r))
      rw [page_mk_eq_mk, coe_cyclesMap]
      change d₁ c - (z : M₂) ∈ _
      rw [hac, sub_add_cancel_right]
      refine neg_mem (Submodule.mem_sup_left (mem_cycles.mpr ⟨ha1, hF₃ _ ?_⟩))
      rwa [show p + r + 1 + (r - 1) + 1 = p + r + (r + 1) by ring]
  exact ⟨((Submodule.quotEquivOfEq _ _ hker).symm.trans
    (φ.quotKerEquivOfSurjective hsurj)).symm⟩

end PageHomology

section Converges

variable {A B C : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- Equal numerators and equal denominators give isomorphic quotients `M / (N ∩ M)`, by an
isomorphism under which the classes of one element correspond. -/
theorem exists_subquotient_congr {M M' N N' : Submodule R B} (hM : M = M') (hN : N = N') :
    ∃ e : (↥M ⧸ N.submoduleOf M) ≃ₗ[R] (↥M' ⧸ N'.submoduleOf M'),
      ∀ (x : ↥M) (y : ↥M'), (x : B) = y →
        e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  subst hM hN
  exact ⟨LinearEquiv.refl _ _, fun x y h => by rw [Subtype.ext h]; rfl⟩

/-- **Convergence for filtrations of finite length.**  Let `A → B → C` be three consecutive terms
of a filtered complex: the composite is zero, the three families of submodules decrease and the
maps respect them.  If the filtration of `A` is constant below `p₀`, the filtration of `C` is
zero at `p₁`, and every boundary in a step of the filtration of `B` is the image of an element of
the filtration of `A`, then the spectral sequence converges: every limit term `E_∞^p` is the
`p`-th graded piece of the homology, classes of one element corresponding. -/
theorem converges_of_bounded (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (hd : dOut ∘ₗ dIn = 0)
    (hA : ∀ p, FA (p + 1) ≤ FA p) (hB : ∀ p, FB (p + 1) ≤ FB p) (hC : ∀ p, FC (p + 1) ≤ FC p)
    (hIn : ∀ p, FA p ≤ (FB p).comap dIn) (hOut : ∀ p, FB p ≤ (FC p).comap dOut) {p₀ p₁ : ℤ}
    (hA₀ : ∀ p ≤ p₀, FA p = FA p₀) (hC₁ : FC p₁ = ⊥)
    (hrange : ∀ p, FB p ⊓ LinearMap.range dIn ≤ (FA p₀).map dIn) :
    Converges dIn dOut FA FB FC := by
  refine ⟨⟨hd, hA, hB, hC, hIn, hOut⟩, fun p => ?_⟩
  have hAanti : Antitone FA := antitone_int_of_succ_le hA
  have hCanti : Antitone FC := antitone_int_of_succ_le hC
  obtain ⟨e, he⟩ := exists_pageInfty_equiv_cycles dIn dOut FA FB FC hd hAanti
    (antitone_int_of_succ_le hB) hCanti hA₀ hC₁ p
  obtain ⟨e', he'⟩ := exists_subquotient_congr (M := FB p ⊓ LinearMap.ker dOut) rfl
    (congrArg (FB (p + 1) ⊓ LinearMap.ker dOut ⊔ ·) (le_antisymm
      (inf_le_inf_left _ (LinearMap.map_le_range)) (le_inf inf_le_left (hrange p))))
  exact ⟨e.trans e', fun x y hxy => (congrArg e' (he x y hxy)).trans (he' y y rfl)⟩

end Converges

end FilteredComplex
