/-
Generators of complexes with one line, and edges of cones.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Laurent

/-!
# Generators of complexes with one line

## Main definitions

* `FloerTheory.TwistedInfinity.boundaryClass D`: classes of vectors modulo the boundaries of `D`.
* `FloerTheory.TwistedInfinity.IsLine χ D c`: the cycle `c` generates the homology `ℤ` of `D`.

## Main results

* `FloerTheory.TwistedInfinity.HasOneLine.exists_isLine`,
  `FloerTheory.TwistedInfinity.IsLine.hasOneLine`: a complex has one line if and only if it has a
  generator.
* `FloerTheory.TwistedInfinity.IsLine.exists_edge_eq`: two edges of cones that are quasi-isomorphisms
  up to an element with the value one have the same values up to a sign.
-/

open Matrix FloerTheory.TorsionNonvanishing

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {G : Type*} [Fintype G] {A : Type*} [CommRing A]

/-! ### Classes modulo boundaries -/

/-- The class of a vector modulo the boundaries of a finite complex. -/
abbrev boundaryClass (D : Matrix G G A) : (G → A) →ₗ[A] (G → A) ⧸ LinearMap.range D.mulVecLin :=
  Submodule.mkQ _

/-- The class is zero for boundaries. -/
theorem boundaryClass_eq_zero {D : Matrix G G A} {x : G → A} :
    boundaryClass D x = 0 ↔ ∃ w, D *ᵥ w = x :=
  (Submodule.Quotient.mk_eq_zero _).trans LinearMap.mem_range

/-- A generator of the homology of a complex with one line. -/
structure IsLine (χ : A →+* ℤ) (D : Matrix G G A) (c : G → A) : Prop where
  /-- It is a cycle. -/
  cycle : D *ᵥ c = 0
  /-- The ring acts through the character. -/
  smul (f : A) : f • boundaryClass D c = χ f • boundaryClass D c
  /-- No multiple is a boundary. -/
  eq_zero {n : ℤ} : n • boundaryClass D c = 0 → n = 0
  /-- Its multiples are all classes. -/
  exists_eq {z : G → A} : D *ᵥ z = 0 → ∃ n : ℤ, boundaryClass D z = n • boundaryClass D c

/-- A complex with one line has a generator. -/
theorem HasOneLine.exists_isLine {χ : A →+* ℤ} {D : Matrix G G A} (h : HasOneLine χ D) :
    ∃ c, IsLine χ D c := by
  obtain ⟨e, he, hk⟩ := h
  obtain ⟨c, hc⟩ := he 1
  have h₁ (z : LinearMap.ker D.mulVecLin) : boundaryClass D z.1 = 0 ↔ e z = 0 :=
    boundaryClass_eq_zero.trans (hk z).symm
  have h₂ (n : ℤ) : n • boundaryClass D c.1 = 0 ↔ n = 0 := by
    rw [← map_zsmul]
    exact (h₁ (n • c)).trans (by simp [hc])
  refine ⟨c, c.2, fun f => ?_, fun {n} => (h₂ n).1, fun {z} hz => ⟨e ⟨z, hz⟩, ?_⟩⟩
  · rw [← sub_eq_zero, ← map_smul, ← map_zsmul, ← map_sub]
    refine (h₁ (f • c - χ f • c)).2 ?_
    simp [hc]
  · rw [← sub_eq_zero, ← map_zsmul, ← map_sub]
    refine (h₁ (⟨z, hz⟩ - e ⟨z, hz⟩ • c)).2 ?_
    simp [hc]

/-- A complex with a generator has one line. -/
theorem IsLine.hasOneLine {χ : A →+* ℤ} {D : Matrix G G A} {c : G → A} (h : IsLine χ D c) :
    HasOneLine χ D := by
  have hu (m n : ℤ) (hmn : m • boundaryClass D c = n • boundaryClass D c) : m = n :=
    sub_eq_zero.1 (h.eq_zero (by rw [sub_smul, hmn, sub_self]))
  choose e he using fun z : LinearMap.ker D.mulVecLin => h.exists_eq (z := z) z.2
  refine ⟨⟨⟨e, fun x y => hu _ _ ?_⟩, fun f x => hu _ _ ?_⟩, fun n => ⟨⟨n • c, ?_⟩, hu _ _ ?_⟩,
    fun v => ?_⟩
  · rw [← he, add_smul, ← he, ← he, ← map_add]
    rfl
  · rw [← he, smul_eq_mul, mul_comm, mul_smul, ← h.smul, smul_comm, ← he, ← map_smul]
    rfl
  · rw [LinearMap.mem_ker, map_zsmul]
    exact (congrArg (n • ·) h.cycle).trans (smul_zero n)
  · exact (he _).symm.trans (map_zsmul _ _ _)
  · rw [← boundaryClass_eq_zero, he]
    exact ⟨fun h₀ => by
      have h₀ : e v = 0 := h₀
      rw [h₀, zero_smul], h.eq_zero⟩

/-! ### Cones -/

variable {G₁ G₂ : Type*} [Fintype G₁] [Fintype G₂] {D₁ : Matrix G₁ G₁ A} {D₂ : Matrix G₂ G₂ A}

/-- The map of classes of an edge of a cone. -/
def edgeMap {X : Matrix G₂ G₁ A} (hX : D₂ * X + X * D₁ = 0) :
    ((G₁ → A) ⧸ LinearMap.range D₁.mulVecLin) →ₗ[A] (G₂ → A) ⧸ LinearMap.range D₂.mulVecLin :=
  Submodule.mapQ _ _ X.mulVecLin (by
    rintro _ ⟨w, rfl⟩
    exact ⟨-(X *ᵥ w), by
      simp only [mulVecLin_apply, mulVec_neg, mulVec_mulVec]
      rw [eq_neg_of_add_eq_zero_left hX, neg_mulVec, neg_neg]⟩)

theorem edgeMap_boundaryClass {X : Matrix G₂ G₁ A} (hX : D₂ * X + X * D₁ = 0) (p : G₁ → A) :
    edgeMap hX (boundaryClass D₁ p) = boundaryClass D₂ (X *ᵥ p) := rfl

/-- The image of a generator under an edge that is a quasi-isomorphism up to an element. -/
theorem IsLine.edge {χ : A →+* ℤ} {p : G₁ → A} (h : IsLine χ D₁ p) {X : Matrix G₂ G₁ A}
    (hX : D₂ * X + X * D₁ = 0) {a : A} (ha : χ a = 1)
    (hk : ∀ z, cone D₁ D₂ X *ᵥ z = 0 → ∃ w, cone D₁ D₂ X *ᵥ w = a • z) :
    (∀ {n : ℤ}, n • boundaryClass D₂ (X *ᵥ p) = 0 → n = 0) ∧ ∀ {y}, D₂ *ᵥ y = 0 →
      ∃ n : ℤ, a • boundaryClass D₂ y = n • boundaryClass D₂ (X *ᵥ p) := by
  constructor
  · intro n hn
    rw [← map_zsmul, boundaryClass_eq_zero] at hn
    obtain ⟨q, hq⟩ := hn
    obtain ⟨w, hw⟩ := hk (Sum.elim (n • p) (-q)) (by
      rw [cone_mulVec, mulVec_smul, h.cycle, mulVec_smul, mulVec_neg, hq, smul_zero,
        add_neg_cancel, Sum.elim_zero_zero])
    rw [← Sum.elim_comp_inl_inr w, cone_mulVec] at hw
    have h₁ : D₁ *ᵥ (w ∘ Sum.inl) = a • n • p := funext fun i => congrFun hw (.inl i)
    have h₂ := boundaryClass_eq_zero.2 ⟨_, h₁⟩
    rw [map_smul, map_zsmul, smul_comm, h.smul, ha, one_smul] at h₂
    exact h.eq_zero h₂
  · intro y hy
    obtain ⟨w, hw⟩ := hk (Sum.elim 0 y) (by
      rw [cone_mulVec, mulVec_zero, mulVec_zero, hy, add_zero, Sum.elim_zero_zero])
    rw [← Sum.elim_comp_inl_inr w, cone_mulVec] at hw
    have h₁ : D₁ *ᵥ (w ∘ Sum.inl) = 0 := funext fun i => (congrFun hw (.inl i)).trans (by simp)
    have h₂ : X *ᵥ (w ∘ Sum.inl) + D₂ *ᵥ (w ∘ Sum.inr) = a • y :=
      funext fun i => congrFun hw (.inr i)
    obtain ⟨n, hn⟩ := h.exists_eq h₁
    refine ⟨n, ?_⟩
    rw [← map_smul, ← h₂, map_add, boundaryClass_eq_zero.2 ⟨_, rfl⟩, add_zero,
      ← edgeMap_boundaryClass hX, hn, map_zsmul, edgeMap_boundaryClass]

/-- Two edges that are quasi-isomorphisms up to an element agree up to a sign. -/
theorem IsLine.exists_edge_eq {χ : A →+* ℤ} {p : G₁ → A} (h : IsLine χ D₁ p) {X Y : Matrix G₂ G₁ A}
    (hX : D₂ * X + X * D₁ = 0) (hY : D₂ * Y + Y * D₁ = 0) {a : A} (ha : χ a = 1)
    (hk : ∀ z, cone D₁ D₂ X *ᵥ z = 0 → ∃ w, cone D₁ D₂ X *ᵥ w = a • z)
    (hk' : ∀ z, cone D₁ D₂ Y *ᵥ z = 0 → ∃ w, cone D₁ D₂ Y *ᵥ w = a • z) :
    ∃ u : ℤˣ, boundaryClass D₂ (Y *ᵥ p) = (u : ℤ) • boundaryClass D₂ (X *ᵥ p) := by
  have h₁ {Z : Matrix G₂ G₁ A} (hZ : D₂ * Z + Z * D₁ = 0) : D₂ *ᵥ (Z *ᵥ p) = 0 := by
    rw [mulVec_mulVec, eq_neg_of_add_eq_zero_left hZ, neg_mulVec, ← mulVec_mulVec, h.cycle,
      mulVec_zero, neg_zero]
  have h₂ {Z : Matrix G₂ G₁ A} (hZ : D₂ * Z + Z * D₁ = 0) :
      a • boundaryClass D₂ (Z *ᵥ p) = boundaryClass D₂ (Z *ᵥ p) := by
    rw [← edgeMap_boundaryClass hZ, ← map_smul, h.smul, ha, one_smul]
  obtain ⟨m, hm⟩ := (h.edge hX ha hk).2 (h₁ hY)
  obtain ⟨n, hn⟩ := (h.edge hY ha hk').2 (h₁ hX)
  rw [h₂ hY] at hm
  rw [h₂ hX] at hn
  have hmn : n * m = 1 := sub_eq_zero.1 ((h.edge hX ha hk).1 (by
    rw [sub_smul, mul_smul, ← hm, ← hn, one_smul, sub_self]))
  exact ⟨⟨m, n, (mul_comm m n).trans hmn, hmn⟩, hm⟩

end FloerTheory.TwistedInfinity
