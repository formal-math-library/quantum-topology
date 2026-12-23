/-
Tame auxiliary data of a link with an arc are read over an orbifold.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.PathOrientations
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.SliceTerm
import Canon.Lemmas.FurtherProofs.SingularSigns.BaseSigns

/-!
# Tame auxiliary data over an orbifold

## Main result

* `SingularInstanton.AuxData.exists_isReadOver`: **tame auxiliary data** are read over an orbifold.
-/

open scoped Manifold Quaternion
open FurtherProofs.Orbifold SingularInstanton
open Metric (sphere)

noncomputable section

set_option maxSynthPendingDepth 3

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

/-- **Tame auxiliary data** are read over an orbifold. -/
theorem SingularInstanton.AuxData.exists_isReadOver {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} (a : AuxData Γ M)
    (ha : IsTame Γ.complement a.metric M a.perturbation) (J : TangentField Γ.link) :
    ∃ (N : SliceDatum (𝓡 3)) (_ : CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)) (R : Gram)
      (r : N.Slice → ℍ[ℝ]) (v : N.UnitForm) (𝒮 : WeightedSpaces N Γ.complement a.metric),
        a.IsReadOver J N R r v 𝒮 := by
  obtain ⟨-, -, hG, -, -, hA, -⟩ := a.isAdmissible
  obtain ⟨ζ, T, F, R, hζ, h⟩ := hG.exists_isSphere hA
  obtain ⟨P, -, hP⟩ := h.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ) ha
  have h' : IsSphere Γ.complement a.metric M R (sliceDatum P).bundle fun x : ConeSphere ζ => x.1 :=
    h
  obtain ⟨v, hv⟩ := h.exists_unitForm (N := P) hζ J
  obtain ⟨𝒮, h𝒮⟩ := h'.exists_weightedSpaces
  exact ⟨_, inferInstance, R, _, v, 𝒮, h', h.isTermOf hP, hv, h𝒮⟩
