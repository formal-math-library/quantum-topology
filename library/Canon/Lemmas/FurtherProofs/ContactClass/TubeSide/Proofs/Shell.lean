/-
A product presented by a map of the plane times the interval.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Basic

/-!
# Products presented by the plane

A tame compression body without circles is presented as the image of the plane times the interval,
with fibres those of the parametrisation of the torus.  So it is homeomorphic to the product of the
torus with the interval.

## Main results

* `FurtherProofs.ContactClass.exists_homeomorph_of_isTameCompressionBody`
-/

noncomputable section

open Set Filter Function Topology BorderedFloer FloerTheory.BorderedUniqueness

namespace FurtherProofs.ContactClass

private abbrev Cube : Type := (unitInterval × unitInterval) × unitInterval

variable {M : Type*} [TopologicalSpace M] [T2Space M] {bd : Set M} {φ : ℝ × ℝ → M} {W S : Set M}
  {a : Fin 0 → Circle → M} {l : Fin 2 → Circle → M}
  {e : Fin 0 → Metric.closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M} {P : (ℝ × ℝ) × ℝ → M}

/-- **A body without circles is a product.** -/
theorem exists_homeomorph_of_isTameCompressionBody (hφ : IsBorderedStructure bd φ)
    (hP : IsTameCompressionBody bd φ W S a l e P) :
    ∃ Ψ : range φ × unitInterval ≃ₜ W, ∀ p, ((Ψ p : M) ∈ bd ↔ p.2 = 0) ∧
      ((Ψ p : M) ∈ S ↔ p.2 = 1) := by
  have hW : ∀ z : (ℝ × ℝ) × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → P z ∈ W := fun z hz =>
    (hP.image_eq.subset (mem_image_of_mem P ⟨mem_univ z.1, hz⟩)).1
  let ι : Cube → (ℝ × ℝ) × ℝ := fun z => ((z.1.1, z.1.2), z.2)
  have hι : Continuous ι := by fun_prop
  let p : C(Cube, range φ × unitInterval) := ⟨fun z : Cube => (⟨φ (ι z).1, mem_range_self _⟩, z.2),
    ((hφ.continuous.comp (continuous_fst.comp hι)).subtype_mk _).prodMk continuous_snd⟩
  let g : C(Cube, W) := ⟨fun z => ⟨P (ι z), hW _ z.2.2⟩,
    (hP.continuousOn.comp_continuous hι fun z => ⟨mem_univ _, z.2.2⟩).subtype_mk _⟩
  -- every point of the plane is over one of the square
  have hsq : ∀ x : ℝ × ℝ, ∃ y : unitInterval × unitInterval, φ (y.1, y.2) = φ x := fun x =>
    ⟨(⟨Int.fract x.1, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract x.2, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩), (hφ.apply_eq_iff _ _).2
        ⟨-⌊x.1⌋, -⌊x.2⌋, Prod.ext (by simp [Int.fract, sub_eq_add_neg])
          (by simp [Int.fract, sub_eq_add_neg])⟩⟩
  have hp : Surjective p := by
    rintro ⟨⟨_, x, rfl⟩, t⟩
    obtain ⟨y, hy⟩ := hsq x
    exact ⟨(y, t), Prod.ext (Subtype.ext hy) rfl⟩
  have hfib : ∀ z w, p z = p w ↔ g z = g w := fun z w => by
    rw [Subtype.ext_iff, Prod.ext_iff, Subtype.ext_iff]
    refine Iff.trans ?_ (hP.apply_eq_iff _ _ _ z.2.2 _ w.2.2).symm
    rw [and_comm, Subtype.ext_iff]
    rfl
  have hq : IsQuotientMap p := p.continuous.isClosedMap.isQuotientMap p.continuous hp
  have hf : FactorsThrough g p := fun z w hzw => (hfib z w).1 hzw
  let G : C(range φ × unitInterval, W) := hq.lift g hf
  have hG : ∀ z, G (p z) = g z := fun z => DFunLike.congr_fun (hq.lift_comp g hf) z
  have hbij : Bijective G := by
    constructor
    · intro x y hxy
      obtain ⟨z, rfl⟩ := hp x
      obtain ⟨w, rfl⟩ := hp y
      exact (hfib z w).2 (by rw [← hG, ← hG, hxy])
    · rintro ⟨y, hy⟩
      obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hP.image_eq.superset (⟨hy, by simp⟩ : y ∈ W \ _)
      obtain ⟨u, hu⟩ := hsq x
      refine ⟨p (u, ⟨t, ht⟩), (hG _).trans (Subtype.ext ?_)⟩
      exact (hP.apply_eq_iff _ _ _ ht _ ht).2 ⟨rfl, hu⟩
  have : CompactSpace (range φ) := by
    have hr : range φ = range fun y : unitInterval × unitInterval => φ (y.1, y.2) :=
      Subset.antisymm (range_subset_iff.2 fun x => hsq x) (range_subset_iff.2 fun y => ⟨_, rfl⟩)
    exact isCompact_iff_compactSpace.1 (hr ▸ isCompact_range (hφ.continuous.comp (by fun_prop)))
  refine ⟨G.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hbij), fun x => ?_⟩
  obtain ⟨z, rfl⟩ := hp x
  have hz : ((G (p z) : W) : M) = P (ι z) := congrArg Subtype.val (hG z)
  change (((G (p z) : W) : M) ∈ bd ↔ z.2 = 0) ∧ (((G (p z) : W) : M) ∈ S ↔ z.2 = 1)
  rw [hz]
  constructor
  · rw [← hφ.range_eq]
    constructor
    · rintro ⟨y, hy⟩
      rw [← hP.apply_zero] at hy
      exact Subtype.ext ((hP.apply_eq_iff _ _ _ (by simp) _ z.2.2).1 hy).1.symm
    · intro h0
      exact ⟨(ι z).1, by rw [← hP.apply_zero, show (0 : ℝ) = z.2 by simp [h0]]⟩
  · refine ⟨fun h => Subtype.ext ((hP.top_iff _ _ z.2.2).1 (.inl h)), fun h => ?_⟩
    exact ((hP.top_iff (ι z).1 _ z.2.2).2 (congrArg Subtype.val h)).resolve_right
      fun ⟨i, _⟩ => i.elim0

end FurtherProofs.ContactClass

end
