/-
Rational relative classes as fractions of integral ones.
-/
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.FurtherTheory.DefiniteForm.Forget
import Canon.Lemmas.RelativeCohomology.IntegralDetection
import Canon.Lemmas.SingularCohomology.FreeRank
import Canon.Lemmas.SingularCohomology.IntegralExtension

/-!
# Integral and rational relative classes

A relative cocycle with integral values is one with rational values.  When the homology of the pair
is finitely generated, every rational relative class has a multiple that comes from an integral one.

## Main results

* `FurtherTheory.rationalCocycle`: the rational cocycle of an integral relative cocycle.
* `FurtherTheory.exists_smul_mk_eq_rationalCocycle`: a common denominator.
* `FurtherTheory.relativeToAbsolute_rationalCocycle_eq_zero_iff`: the classes that vanish
  rationally.
-/

open Set Module AlgebraicTopology

noncomputable section

namespace FurtherTheory

variable {X : Type} [TopologicalSpace X] {S : Set X} {q : ℕ}

/-- The rational cocycle of an integral relative cocycle. -/
def rationalCocycle (α : relativeCocycles ℤ X ℤ S q) : relativeCocycles ℚ X ℚ S q :=
  ⟨(Int.castRingHom ℚ).toAddMonoidHom ∘ α.1, mem_relativeCochains_iff_forall.2 fun σ hσ => by
      simp [mem_relativeCochains_iff_forall.1 α.2.1 σ hσ],
    mem_singularCocycles_iff.2 (by
      rw [singularCoboundary_comp_addMonoidHom_ringChange ℤ ℚ, mem_singularCocycles_iff.1 α.2.2]
      funext τ
      simp)⟩

/-- The value of the rational cocycle on a chain. -/
theorem linearCombination_rationalCocycle (α : relativeCocycles ℤ X ℤ S q)
    (c : singularChain X q) :
    Finsupp.linearCombination ℤ (rationalCocycle α).1 c = (Finsupp.linearCombination ℤ α.1 c : ℚ) :=
  linearCombination_comp_addMonoidHom _ α.1 c

/-- The values of a homomorphism to the rational numbers on a finitely generated group have a
common denominator. -/
theorem exists_forall_mul_eq_intCast {M : Type*} [AddCommGroup M] {G : Submodule ℤ M} (hG : G.FG)
    (f : M →ₗ[ℤ] ℚ) : ∃ n : ℕ, n ≠ 0 ∧ ∀ g ∈ G, ∃ k : ℤ, (k : ℚ) = n * f g := by
  classical
  obtain ⟨s, rfl⟩ := hG
  refine ⟨∏ x ∈ s, (f x).den, Finset.prod_ne_zero_iff.2 fun x _ => (f x).den_ne_zero,
    fun g hg => ?_⟩
  induction hg using Submodule.span_induction with
  | mem x hx =>
    refine ⟨(∏ y ∈ s.erase x, (f y).den : ℕ) * (f x).num, ?_⟩
    rw [← Finset.prod_erase_mul _ _ hx]
    push_cast
    rw [mul_assoc, Rat.den_mul_eq_num]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    exact ⟨k + l, by rw [Int.cast_add, hk, hl, map_add, mul_add]⟩
  | smul r x _ hx =>
    obtain ⟨k, hk⟩ := hx
    exact ⟨r * k, by rw [Int.cast_mul, hk, map_smul, zsmul_eq_mul, mul_left_comm]⟩

/-- **A common denominator.**  When the homology of the pair is finitely generated, every rational
relative class has a multiple that comes from an integral one. -/
theorem exists_smul_mk_eq_rationalCocycle {m N N' : ℕ} (hX : IsHomologyFinite X N)
    (hS : IsHomologyFinite S N') (φ : relativeCocycles ℚ X ℚ S (m + 1)) :
    ∃ (n : ℕ) (α : relativeCocycles ℤ X ℤ S (m + 1)), n ≠ 0 ∧
      (n : ℚ) • (Submodule.Quotient.mk φ : relativeCohomology ℚ X ℚ S (m + 1)) =
        Submodule.Quotient.mk (rationalCocycle α) := by
  obtain ⟨G, hfg, -, hgen⟩ := exists_fg_relativeCycles (m := m) hX hS
  obtain ⟨n, hn, hnG⟩ := exists_forall_mul_eq_intCast hfg (Finsupp.linearCombination ℤ φ.1)
  have hφS := mem_relativeCochains_iff_forall.1 φ.2.1
  have hint : ∀ z : relativeCycles X S (m + 1), ∃ k : ℤ,
      (k : ℚ) = n * Finsupp.linearCombination ℤ φ.1 (z : singularChain X (m + 1)) := by
    rintro ⟨z, hz⟩
    obtain ⟨u, hu, b, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hgen hz)
    obtain ⟨g, hg, c, hc, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨k, hk⟩ := hnG g hg
    refine ⟨k, hk.trans (congrArg ((n : ℚ) * ·) ?_)⟩
    rw [map_add, map_add, linearCombination_eq_zero_of_mem_relativeCochains φ.2.1 hc,
      ← linearCombination_singularCoboundary_eq (R := ℚ), mem_singularCocycles_iff.1 φ.2.2]
    simp
  choose l hl using hint
  obtain ⟨α, hα, hαl⟩ := exists_mem_relativeCocycles_eq_int
    (AddMonoidHom.mk' l fun a b => Int.cast_injective (α := ℚ) <| by
      rw [Int.cast_add, hl, hl, hl, Submodule.coe_add, map_add, mul_add]).toIntLinearMap
    (fun z hz => Int.cast_injective (α := ℚ) <| (hl z).trans <| by
      rw [linearCombination_eq_zero_of_mem_relativeCochains φ.2.1 hz, mul_zero, Int.cast_zero])
    (fun w z hz => Int.cast_injective (α := ℚ) <| (hl z).trans <| by
      rw [hz, ← linearCombination_singularCoboundary_eq (R := ℚ), mem_singularCocycles_iff.1 φ.2.2]
      simp)
  refine ⟨n, ⟨α, hα⟩, hn, ?_⟩
  have h0 : ∀ z ∈ relativeCycles X S (m + 1), Finsupp.linearCombination ℤ
      ((n : ℚ) • φ.1 - (rationalCocycle ⟨α, hα⟩).1) z = 0 := fun z hz => by
    rw [linearCombination_sub_cochain, linearCombination_smul_cochain,
      linearCombination_rationalCocycle, hαl ⟨z, hz⟩, smul_eq_mul, sub_eq_zero]
    exact (hl ⟨z, hz⟩).symm
  obtain ⟨χ, hχ, hδ⟩ := exists_isVanishingOn_coboundary_eq (R := ℚ)
    (Module.Baer.of_divisible ℚ) h0
  rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    relativeCohomology.mk_eq_zero_iff]
  exact mem_relativeCoboundaries_succ_iff.2 ⟨χ, mem_relativeCochains_iff_forall.2 hχ, hδ⟩

/-- The image of an integral relative class in rational cohomology is zero exactly when its image in
integral cohomology is torsion. -/
theorem relativeToAbsolute_rationalCocycle_eq_zero_iff {m N : ℕ} (hX : IsHomologyFinite X N)
    (α : relativeCocycles ℤ X ℤ S (m + 1)) :
    relativeToAbsolute ℚ X ℚ S (m + 1) (Submodule.Quotient.mk (rationalCocycle α)) = 0 ↔
      relativeToAbsolute ℤ X ℤ S (m + 1) (Submodule.Quotient.mk α) ∈ Submodule.torsion ℤ _ := by
  have hcyc : ∀ c ∈ relativeCycles X (∅ : Set X) (m + 1), singularChainBoundary X (m + 1) c = 0 :=
    fun c hc => singularChainBoundary_eq_zero_of_mem_relativeCycles_empty ⟨c, hc⟩
  constructor
  · intro h
    obtain ⟨χ, -, hχ⟩ := mem_relativeCoboundaries_succ_iff.1
      ((relativeToAbsolute_mk_eq_zero_iff ℚ ℚ S _ _).1 h)
    have h0 : ∀ c ∈ relativeCycles X (∅ : Set X) (m + 1), Finsupp.linearCombination ℤ α.1 c = 0 :=
      fun c hc => Int.cast_injective (α := ℚ) <| by
        rw [← linearCombination_rationalCocycle, ← hχ, linearCombination_singularCoboundary_eq,
          hcyc c hc, map_zero, Int.cast_zero]
    obtain ⟨k, hk, hkα⟩ := exists_zsmul_eq_zero_of_kronecker_eq_zero (hX.1 m)
      (c := relativeCohomology.forget ℤ X ℤ S (m + 1) (Submodule.Quotient.mk α))
      (LinearMap.ext fun y => by
        obtain ⟨z, rfl⟩ := intCycleClass_surjective y
        exact (kronecker_mk_cycleClass_symm ⟨α.1, α.2.2⟩ z.1 (hcyc z z.2)).trans (h0 z z.2))
    refine (Submodule.mem_torsion_iff _).2 ⟨⟨k, mem_nonZeroDivisors_of_ne_zero hk⟩, ?_⟩
    refine (relativeCohomology.forget_empty_bijective ℤ ℤ (rfl : (∅ : Set X) = ∅) (m + 1)).1 ?_
    change relativeCohomology.forget ℤ X ℤ ∅ (m + 1) (k • relativeToAbsolute ℤ X ℤ S (m + 1) _) = _
    rw [map_smul, forget_relativeToAbsolute, map_zero]
    exact hkα
  · intro h
    obtain ⟨k, hk⟩ := (Submodule.mem_torsion_iff _).1 h
    change k.1 • relativeToAbsolute ℤ X ℤ S (m + 1) (Submodule.Quotient.mk α) = 0 at hk
    rw [← (isLinearMap_relativeToAbsolute ℤ ℤ S _).map_smul, ← Submodule.Quotient.mk_smul,
      relativeToAbsolute_mk_eq_zero_iff] at hk
    obtain ⟨η, -, hη⟩ := mem_relativeCoboundaries_succ_iff.1 hk
    obtain ⟨χ, hχ, hδ⟩ := exists_isVanishingOn_coboundary_eq (R := ℚ) (S := (∅ : Set X))
      (φ := (rationalCocycle α).1) (Module.Baer.of_divisible ℚ) fun c hc => by
        have h1 : k.1 • Finsupp.linearCombination ℤ α.1 c = 0 := by
          rw [← linearCombination_smul_cochain]
          refine (congrArg (Finsupp.linearCombination ℤ · c) hη.symm).trans ?_
          rw [linearCombination_singularCoboundary_eq, hcyc c hc, map_zero]
        rw [linearCombination_rationalCocycle,
          (smul_eq_zero.1 h1).resolve_left (nonZeroDivisors.ne_zero k.2), Int.cast_zero]
    exact (relativeToAbsolute_mk_eq_zero_iff ℚ ℚ S _ _).2 (mem_relativeCoboundaries_succ_iff.2
      ⟨χ, mem_relativeCochains_iff_forall.2 hχ, hδ⟩)

end FurtherTheory

end
