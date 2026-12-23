/-
The fusion matrices of the small representations as numbers of fusion forms.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallFusionConnected
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallFusionForms
import Canon.Lemmas.FurtherProofs.LevelVacua.TopLevel

/-!
# The labels of the small representations

Every matrix in `FurtherProofs.LevelVacua.smallFusion` belongs to a label: its entries are the
numbers of the fusion forms on the top level of the module of this label
(`LevelVacua.LevelData.exists_finrank_fusionForms_eq`).
-/

open LieAlgebra LieAlgebra.AffineDatum Module QuantumGroup FarTopology.ConformalBlocks
open FurtherProofs.LevelVacua (minusculeFusion shortRootFusion smallFusion)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua.LevelData

variable {D : LevelData} {C : CartanDatum D.index}

/-- The vectors of the coroots on the top level. -/
theorem topVector_mem_weightVectors (a : D.Label) :
    D.topVector a ∈ D.datum.gen.weightVectors (topAction (D.rep a)) fun i => (a.1 i : ℤ) :=
  Basis.mem_weightVectors.2 fun i => Subtype.ext ((D.isIntegrable a).weight i)

theorem topAction_e_topVector (a : D.Label) (i : D.index) :
    topAction (D.rep a) (D.datum.gen.e i) (D.topVector a) = 0 :=
  Subtype.ext ((D.isIntegrable a).raise i)

/-- The labels of level `K` are the dominant weights of level at most `K`. -/
theorem exists_labelEquiv (hC : C.IsSimple) (hcm : D.datum.comark = C.comark) :
    ∃ e : D.Label ≃ FurtherProofs.LevelVacua.Label C D.level, ∀ x i, (e x).1 i = x.1 i := by
  have h (w : D.index → ℕ) : (∑ i, D.datum.comark i * w i ≤ D.level) ↔
      (fun i => (w i : ℤ)) ∈ Verlinde.levelWeights C D.level := by
    rw [FurtherProofs.LevelVacua.mem_levelWeights_iff hC,
      C.corootPairing_highestRoot_eq_sum_comark, ← hcm]
    exact ⟨fun h => ⟨fun _ => Int.natCast_nonneg _, by exact_mod_cast h⟩,
      fun h => by exact_mod_cast h.2⟩
  refine ⟨Equiv.ofBijective (fun x => ⟨fun i => x.1 i, (h x.1).1 x.2⟩) ⟨fun x y hxy => ?_,
    fun ⟨μ, hμ⟩ => ?_⟩, fun _ _ => rfl⟩
  · exact Subtype.ext (funext fun i => Int.natCast_inj.1 (congrFun (congrArg Subtype.val hxy) i))
  · have h0 := ((FurtherProofs.LevelVacua.mem_levelWeights_iff hC μ).1 hμ).1
    lift μ to D.index → ℕ using h0
    exact ⟨⟨μ, (h μ).2 hμ⟩, rfl⟩

/-- **The small fusion matrices** count fusion forms. -/
theorem exists_finrank_fusionForms_eq (hC : C.IsSimple)
    (hA : ∀ i j, D.datum.gen.A i j = C.cartan j i) (hcm : D.datum.comark = C.comark)
    {A : Matrix (FurtherProofs.LevelVacua.Label C D.level)
      (FurtherProofs.LevelVacua.Label C D.level) ℤ} (hA' : A ∈ smallFusion C D.level) :
    ∃ a : D.Label, ∀ (x y : D.Label) (x' y' : FurtherProofs.LevelVacua.Label C D.level),
      (∀ i, x'.1 i = x.1 i) → (∀ i, y'.1 i = y.1 i) →
      (finrank ℂ (fusionForms (topAction (D.rep a)) x y) : ℤ) = A x' y' := by
  obtain ⟨e, he⟩ := exists_labelEquiv hC hcm
  have hlabel {μ : D.index → ℤ} (hμ : μ ∈ Verlinde.levelWeights C D.level) :
      ∃ a : D.Label, (fun i => (a.1 i : ℤ)) = μ := by
    obtain ⟨a, ha⟩ := e.surjective ⟨μ, hμ⟩
    exact ⟨a, funext fun i => by rw [← he, ha]⟩
  have hirr (a : D.Label) (S : Submodule ℂ (topSpace (D.rep a)))
      (hS : ∀ x, ∀ u ∈ S, topAction (D.rep a) x u ∈ S) : S = ⊥ ∨ S = ⊤ :=
    or_iff_not_imp_left.2 fun h => topSpace_eq_top a h hS
  have hne (a : D.Label) : D.topVector a ≠ 0 := fun h =>
    (D.isIntegrable a).ne_zero (congrArg Subtype.val h)
  have hsub {x y : D.Label} {x' y' : FurtherProofs.LevelVacua.Label C D.level}
      (hx : ∀ i, x'.1 i = x.1 i) (hy : ∀ i, y'.1 i = y.1 i) :
      y'.1 - x'.1 = fun i => (y.1 i : ℤ) - x.1 i := funext fun i => by rw [Pi.sub_apply, hx, hy]
  rcases hA' with ⟨i, hi, hik, rfl⟩ | ⟨hk, rfl⟩
  · obtain ⟨a, ha⟩ := hlabel hik
    refine ⟨a, fun x y x' y' hx hy => ?_⟩
    have := finite_topSpace a
    rw [finrank_fusionForms_minuscule hC hA hcm (hirr a) (hne a) (topAction_e_topVector a) hi
      (ha ▸ topVector_mem_weightVectors a), ← hsub hx hy, minusculeFusion]
  · obtain ⟨a, ha⟩ := hlabel hk
    refine ⟨a, fun x y x' y' hx hy => ?_⟩
    have := finite_topSpace a
    rw [finrank_fusionForms_highestShortRoot hC hA hcm (hirr a) (hne a) (topAction_e_topVector a)
      (ha ▸ topVector_mem_weightVectors a) (by rwa [← Verlinde.LevelWeights.coe_eq]),
      ← hsub hx hy, shortRootFusion]
    have h1 : y' = x' ↔ y = x := by
      simp only [Subtype.ext_iff, funext_iff, hx, hy, Nat.cast_inj]
    have h2 (i : D.index) : x'.1 i ≠ 0 ↔ x.1 i ≠ 0 := by rw [hx, Nat.cast_ne_zero]
    have h3 : C.corootPairing C.highestRoot x'.1 = D.level ↔ x.coord none = 0 := by
      have h4 := x.2
      have h5 : C.corootPairing C.highestRoot x'.1 = (∑ i, D.datum.comark i * x.1 i : ℕ) := by
        rw [C.corootPairing_highestRoot_eq_sum_comark, ← hcm]
        push_cast
        simp only [hx]
      rw [h5, Nat.cast_inj, Label.coord]
      omega
    congr! 6
    · exact h1.symm
    · exact (h2 _).symm
    · exact h3.symm

end LevelVacua.LevelData
