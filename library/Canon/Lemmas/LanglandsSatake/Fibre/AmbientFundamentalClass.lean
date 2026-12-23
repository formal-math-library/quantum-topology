import Canon.Lemmas.ClassicalLanglands.DModule.ChartDimension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClass
import Canon.Lemmas.LanglandsStatement.Satake.AmbientCharts
import Canon.Lemmas.LanglandsStatement.Satake.AmbientInclusion

/-!
# Fundamental classes of the inclusions of the lattice ambients

A chart of the ambient of level `N` of dimensions `d` has `Σ d_j (m_j - d_j)` coordinates, `m_j`
the number of slots. The inclusion in the next level adds `s_j` to `d_j` and `2 s_j` to `m_j`, so
it has the codimension `Σ s_j (m_j + s_j)` everywhere and a fundamental class in that degree.

## Main results

* `LanglandsStatement.MatrixRealisation.dimensionLocus_le_preimage_ambientInclusion`
* `LanglandsStatement.MatrixRealisation.exists_isFundamentalClass_ambientInclusion`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry ClassicalLanglands DerivedGeometry
  TopologicalSpace

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

/-- A chart of the dimensions `d` lies in the part of dimension `Σ d_j (m_j - d_j)`. -/
theorem mem_dimensionLocus_of_mem_standardChart {d : ρ.AmbientDim N}
    {J : ∀ j, Fin (d j) → ρ.Slots j N} (hJ : ∀ j, Function.Injective (J j))
    {x : (ρ.latticeAmbient N k).left} (hx : x ∈ Set.range (ρ.standardChart N k hJ)) :
    x ∈ dimensionLocus (ρ.latticeAmbient N k)
      (∑ j, (d j : ℕ) * (Fintype.card (ρ.Slots j N) - d j)) := by
  classical
  have hcard : Nat.card (Grassmannian.ProductVariables J) =
      ∑ j, (d j : ℕ) * (Fintype.card (ρ.Slots j N) - d j) := by
    rw [Nat.card_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl]
    congr 2
    exact (Set.card_range_of_injective (hJ j)).trans (Fintype.card_fin _)
  have hU := ρ.isAffineOpen_frameChart N k hJ fun _ => 1
  have := smooth_sections (k := k) hU
  rw [← hcard]
  exact le_dimensionLocus_of_coordinateSystem hU (ρ.frameCoordinates N k hJ (fun _ => 1)
    (Finite.equivFin _)) (by rwa [← SetLike.mem_coe, Scheme.Hom.coe_opensRange, frameChart_one])

/-- The codimension of the ambient of level `N` in the next. -/
theorem dimensionLocus_le_preimage_ambientInclusion (q : ℕ) :
    dimensionLocus (ρ.latticeAmbient N k) q ≤ (ρ.ambientInclusion N k).left ⁻¹ᵁ
      dimensionLocus (ρ.latticeAmbient (N + 1) k)
        (q + ∑ j, ρ.size j * (Fintype.card (ρ.Slots j N) + ρ.size j)) := by
  intro x hx
  obtain ⟨d, J, hJ, hxc⟩ := ρ.exists_mem_range_standardChart N k x
  obtain rfl := dimensionLocus_unique hx (ρ.mem_dimensionLocus_of_mem_standardChart N hJ hxc)
  obtain ⟨d', J', hJ', hyc⟩ :=
    ρ.exists_mem_range_standardChart (N + 1) k ((ρ.ambientInclusion N k).left x)
  have hd : ∀ j, (d' j : ℕ) = d j + ρ.size j := fun j => by
    obtain ⟨z, hz⟩ := (ρ.mem_range_standardChart N k hJ x).1 hxc j
    have hy := (ρ.mem_range_standardChart (N + 1) k hJ' _).1 hyc j
    have hcomm : (ρ.ambientInclusion N k).left ≫ ρ.ambientFactor (N + 1) k j =
        ρ.ambientFactor N k j ≫ (ρ.factorInclusion j N k).left :=
      congrArg CommaMorphism.left (Pi.map_π (fun j => ρ.factorInclusion j N k) j)
    rw [latticeFactorChart, Scheme.Hom.comp_apply] at hz
    rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply, ← hz,
      ← Scheme.Hom.comp_apply (latticeFactorι k (ρ.Slots j N) (d j)),
      ρ.latticeFactorι_factorInclusion N k j (d j), Scheme.Hom.comp_apply] at hy
    exact (congrArg Fin.val (eq_of_latticeFactorι_mem_range k (hJ' j) hy)).symm
  have hy := ρ.mem_dimensionLocus_of_mem_standardChart (N + 1) hJ' hyc
  have hsum : (∑ j, (d' j : ℕ) * (Fintype.card (ρ.Slots j (N + 1)) - d' j)) =
      (∑ j, (d j : ℕ) * (Fintype.card (ρ.Slots j N) - d j)) +
        ∑ j, ρ.size j * (Fintype.card (ρ.Slots j N) + ρ.size j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : Fintype.card (ρ.Slots j (N + 1)) =
        Fintype.card (ρ.Slots j N) + 2 * ρ.size j := by
      simp only [Fintype.card_ulift, Fintype.card_prod, Fintype.card_fin]
      ring
    obtain ⟨e, he⟩ := Nat.le.dest (Nat.lt_succ_iff.1 (d j).2)
    rw [hd, hs]
    generalize (d j : ℕ) = a at he ⊢
    rw [← he, show a + e + 2 * ρ.size j - (a + ρ.size j) = e + ρ.size j by omega,
      Nat.add_sub_cancel_left]
    ring
  rwa [hsum] at hy

variable [CharZero k] [IsAlgClosed k]

/-- **The inclusion of a lattice ambient in the next has a fundamental class**, in the degree of
its codimension. -/
theorem exists_isFundamentalClass_ambientInclusion
    [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion N k))]
    [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion N k))] :
    ∃ (e : ℕ) (γ : Ext (structureModule (ρ.latticeAmbient (N + 1) k))
        ((pushforwardDModule (ρ.ambientInclusion N k)).obj
          (structureModule (ρ.latticeAmbient N k))) e),
      IsFundamentalClass γ :=
  have := ρ.isClosedImmersion_ambientInclusion N k
  ⟨_, LanglandsSatake.exists_isFundamentalClass (ρ.ambientInclusion N k)
    (ρ.dimensionLocus_le_preimage_ambientInclusion N)⟩

end LanglandsStatement.MatrixRealisation

end
