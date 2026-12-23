/-
Conjugacy classes as quasi-Hamiltonian spaces.
-/
import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ConjugacyClass
import Canon.Lemmas.Geometry.Manifold.Slice.Orbit

/-!
# The conjugacy class as a quasi-Hamiltonian space

A conjugacy class gets its charts from orbit slices; its two-form is determined by the values
on generating fields.

## Main results

* `LieGroup.exists_isQuasiHamiltonian_conjugacyClass`.
-/

open Set Function Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]

/-- A conjugacy class is an embedded submanifold, and the inclusion is the moment map of one
quasi-Hamiltonian structure with prescribed values on generating fields. -/
theorem exists_isQuasiHamiltonian_conjugacyClass
    (m : OrthogonalStructure I G) (_hm : ∀ X, X ≠ 0 → 0 < m.form X X) (c : G) :
    letI : MulAction G (MulAction.orbit (ConjAct G) c) :=
      MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
    ∃ (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (MulAction.orbit (ConjAct G) c))
      (_ : IsManifold (𝓡 n) ∞ (MulAction.orbit (ConjAct G) c)),
      Manifold.IsEmbeddedSubmanifold (𝓡 n) I
        (Subtype.val : MulAction.orbit (ConjAct G) c → G) ∧
      (∀ p : MulAction.orbit (ConjAct G) c,
        Function.Surjective fun ξ : GroupLieAlgebra I G =>
          generatingVectorField I (𝓡 n) ξ p) ∧
      ∃ σ : (p : MulAction.orbit (ConjAct G) c) → TangentSpace (𝓡 n) p [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ p ξ η, σ p ![generatingVectorField I (𝓡 n) ξ p, generatingVectorField I (𝓡 n) η p] =
          1 / 2 * (m.form (mfderiv I I (fun h : G => p.1 * h * p.1⁻¹) 1 ξ) η -
            m.form (mfderiv I I (fun h : G => p.1 * h * p.1⁻¹) 1 η) ξ)) ∧
        (∀ σ' : (p : MulAction.orbit (ConjAct G) c) → TangentSpace (𝓡 n) p [⋀^Fin 2]→L[ℝ] ℝ,
          (∀ p ξ η,
            σ' p ![generatingVectorField I (𝓡 n) ξ p, generatingVectorField I (𝓡 n) η p] =
              1 / 2 * (m.form (mfderiv I I (fun h : G => p.1 * h * p.1⁻¹) 1 ξ) η -
            m.form (mfderiv I I (fun h : G => p.1 * h * p.1⁻¹) 1 η) ξ)) →
          σ' = σ) ∧
        IsQuasiHamiltonian (𝓡 n) m σ Subtype.val := by
  let _ : MulAction G G := MulAction.compHom G (ConjAct.toConjAct (G := G)).toMonoidHom
  let _ : SMul G G := MulAction.toSemigroupAction.toSMul
  let act : MulAction G (MulAction.orbit (ConjAct G) c) :=
    MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
  let _ : SMul G (MulAction.orbit (ConjAct G) c) := act.toSemigroupAction.toSMul
  have hsmul : ContMDiffSMul I I ∞ G G := by
    have hg : ContMDiff (I.prod I) I ∞ (Prod.fst : G × G → G) := contMDiff_fst
    exact ⟨(hg.mul contMDiff_snd).mul hg.inv⟩
  let n := Module.finrank ℝ (LinearMap.range (orbitMapDeriv I I c (1 : G)))
  let d : ∀ p : MulAction.orbit (ConjAct G) c,
      SliceAt I (EuclideanSpace ℝ (Fin n)) (MulAction.orbit (ConjAct G) c) p.1 := fun p =>
    Classical.choice (nonempty_sliceAt_orbit (G := G) (I := I) (J := I) c rfl p.2)
  let _ := sliceChartedSpace d
  have := isManifold_slice d
  have hval := contMDiff_slice_val d
  have hsm : ContMDiffSMul I (𝓡 n) ∞ G (MulAction.orbit (ConjAct G) c) := by
    have hg : ContMDiff (I.prod (𝓡 n)) I ∞
        (Prod.fst : G × MulAction.orbit (ConjAct G) c → G) := contMDiff_fst
    exact ⟨contMDiff_slice_of_comp_val d ((hg.mul (hval.comp contMDiff_snd)).mul hg.inv)⟩
  have hsurj : ∀ p : MulAction.orbit (ConjAct G) c,
      Surjective (infinitesimalAt (G := G) I (𝓡 n) p) := fun p =>
    surjective_mfderiv_orbitMap (G := G) (I := I) (J := I) c rfl d p
  obtain ⟨σ, h₁, h₂, h₃⟩ := exists_isQuasiHamiltonian_of_homogeneous m _hm hval
    (fun g p => rfl) (injective_mfderiv_slice_val d) hsurj ⟨c, MulAction.mem_orbit_self c⟩
    fun p => by
      obtain ⟨g, hg⟩ := p.2
      exact ⟨ConjAct.ofConjAct g, Subtype.ext hg⟩
  exact ⟨n, _, this, ⟨Topology.IsEmbedding.subtypeVal, hval, injective_mfderiv_slice_val d⟩,
    hsurj, σ, h₁, h₂, h₃⟩

end LieGroup

end
