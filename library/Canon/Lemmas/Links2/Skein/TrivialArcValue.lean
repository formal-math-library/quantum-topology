/-
The value of a trivial arc next to a stated tangle.
-/
import Canon.Lemmas.Skein.BigonIso
import Canon.Lemmas.Skein.TurnBackArcValue

/-!
# The value of a trivial arc next to a stated tangle

A trivial arc at the boundary of a stated tangle multiplies its class in the stated skein module
by a scalar, `Skein.arcCoeff r μ ν`, that depends on the states of its two ends alone.  The
defining relations give this for three of the four pairs of states.  The fourth value is computed
in the half-plane and carried to the surface through the chart of the arc.

The scalar is determined: in the stated skein algebra of the bigon no two multiples of the unit
coincide, since the counit sends the unit to `1`.

## Main statements

* `Skein.StatedSkein.mk_eq_arcCoeff_smul_of_isTrivialArcUnion`: the value of a trivial arc.
* `Skein.Bigon.smul_one_inj`: multiples of the unit in the stated skein algebra of the bigon.
* `Skein.Bigon.mk_rightCapTangle`: the value of the trivial arc at the right edge of the bigon.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace StatedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} (R : Type*) [CommRing R] (r : Rˣ)

/-- **The value of a trivial arc.**  A stated tangle with a trivial arc added at the boundary,
which has the state `μ` on its higher and the state `ν` on its lower end, is `arcCoeff r μ ν`
times the tangle without the arc. -/
theorem mk_eq_arcCoeff_smul_of_isTrivialArcUnion {μ ν : ℤˣ} {T T' : StatedSurfaceTangle I S}
    (h : StatedTangle.IsTrivialArcUnion o μ ν T T') :
    mk o R r T' = arcCoeff r μ ν • mk o R r T := by
  obtain ⟨ψ, f, hψ, hf, hdisj, hno, hB, he⟩ := h
  have hlow : Prod.map ψ f (HalfPlaneBoundary.bpt 1, (-1 / 4 : ℝ)) ∈ Prod.map ψ f '' lowerEnd :=
    mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero 1, HalfPlaneBoundary.bpt_val_one 1,
      by norm_num [abs_le]⟩
  have hupp : Prod.map ψ f (HalfPlaneBoundary.bpt (-1), (5 / 4 : ℝ)) ∈
      Prod.map ψ f '' upperEnd :=
    mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero (-1), HalfPlaneBoundary.bpt_val_one (-1),
      by norm_num [abs_le]⟩
  refine mk_union_image_eq_smul R r hψ hf hdisj
    (fun q hq hqb hqc => hno q hq hqb hqc _ hlow _ hupp) (A := returnTangle μ ν)
    (fun p hp => ?_) ?_ (fun l => ?_) (mk_returnTangle R r μ ν)
  · rw [returnTangle_bands] at hp
    obtain ⟨h1, h2⟩ := hp
    have hx : 0 ≤ p.1.1 0 := p.1.2
    have hb := abs_le_one_iff_mul_self_le_one.2 (by nlinarith : p.1.1 1 * p.1.1 1 ≤ 1)
    rw [abs_le] at hb h2
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k <;> rw [abs_le] <;> constructor <;> simp <;> nlinarith
    · rw [abs_le]
      constructor <;> linarith
  · rw [hB, returnTangle_bands]
  · rw [he]
    ext p
    simp only [addEnds, mem_union, mem_ofPred_eq, mem_image, mem_returnTangle_ends]
    constructor
    · rintro ((hp | ⟨⟨q, hq, rfl⟩, rfl⟩) | ⟨⟨q, hq, rfl⟩, rfl⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨q, Or.inl ⟨hq, rfl⟩, rfl⟩
      · exact Or.inr ⟨q, Or.inr ⟨hq, rfl⟩, rfl⟩
    · rintro (hp | ⟨q, ⟨hq, rfl⟩ | ⟨hq, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inl hp)
      · exact Or.inl (Or.inr ⟨⟨q, hq, rfl⟩, rfl⟩)
      · exact Or.inr ⟨⟨q, hq, rfl⟩, rfl⟩

end StatedSkein

namespace Bigon

/-- Two multiples of the unit of the stated skein algebra of the bigon are equal only if their
coefficients are. -/
theorem smul_one_inj (R : Type*) [CommRing R] (r : Rˣ) {v w : R} :
    v • (1 : StatedSkein orientation R r) = w • (1 : StatedSkein orientation R r) ↔ v = w := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨ε, hε⟩ := exists_counit R r
  have h1 := congrArg ε h
  have h0 : ε 1 = 1 := by
    have h2 := hε 0 ![] ![]
    rwa [if_pos rfl, arcs, arcs_zero] at h2
  rwa [map_smul, map_smul, h0, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1

/-- The trivial arc at the right edge of the bigon, for all states of its two ends. -/
theorem mk_rightCapTangle {R : Type*} [CommRing R] (r : Rˣ) (σ : Bool → ℤˣ) :
    StatedSkein.mk orientation R r (rightCapTangle σ) =
      arcCoeff r (σ true) (σ false) • (1 : StatedSkein orientation R r) :=
  StatedSkein.mk_eq_arcCoeff_smul_of_isTrivialArcUnion R r (isTrivialArcUnion_rightCapTangle σ)

end Bigon

end Skein
