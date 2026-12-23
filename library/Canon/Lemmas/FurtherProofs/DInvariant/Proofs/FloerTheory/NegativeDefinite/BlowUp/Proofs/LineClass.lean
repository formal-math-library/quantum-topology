import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.BlowUp.LineGenerator
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.BlowUp.Proofs.Classes
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.BlowUp.Proofs.Determinant
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.ChernClass.Comparison

/-!
# The Chern class on the exceptional sphere is a generator

The non-zero vectors of the determinant line along the exceptional sphere map over it to the
punctured plane, which has no classes of degree two.  So by the Gysin sequence the class dual to
the line is an integral multiple of the restricted first Chern class, whose coefficient is
therefore a sign.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsBlowUp.eq_one_or_neg_one`: its
  coefficient is a sign. -/

open scoped Manifold ContDiff Topology

open Set Function Metric Topology AlgebraicTopology BordismB Kirby Kirby.ProjectivePlane

open FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

open FurtherProofs.DInvariant.HandleCalculus.Wall.BlowUp (C2 planeChart affineCoord)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

open FurtherProofs.DInvariant

/-- Four-space. -/
@[reducible] private def R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The two-sphere. -/
@[reducible] private def S2 : Type := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- Cocycles of one class have the same value on a cycle. -/
theorem linearCombination_eq_of_mk_eq {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    {φ ψ : singularCocyclesB R X R 2}
    (e : (Submodule.Quotient.mk φ : singularCohomologyB R X R 2) = Submodule.Quotient.mk ψ)
    {μ : singularChain X 2} (hμ : singularChainBoundary X 2 μ = 0) :
    Finsupp.linearCombination ℤ φ.1 μ = Finsupp.linearCombination ℤ ψ.1 μ := by
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_mk_iff.1 e)
  have h0 : Finsupp.linearCombination ℤ (singularCoboundary R X R 1 η) μ = 0 := by
    rw [linearCombination_singularCoboundary_eq (R := R), hμ, map_zero]
  rw [hη, linearCombination_sub_cochain, sub_eq_zero] at h0
  exact h0

variable {A B : BordismB.ClosedOrientedManifold 3} {W W' : BordismB A B} {i : R4 → W.carrier}
  {j₁ : W.carrier → W'.carrier} {j₂ : reversedPlane.carrier → W'.carrier}

/-- **On the exceptional sphere the first Chern class is a generator**: when the pair is
multiplication by `i` in both charts along the sphere, the rational image of its first Chern
class restricts to `±` the class dual to the line. -/
theorem IsBlowUp.eq_one_or_neg_one (h : IsBlowUp W W' i j₁ j₂)
    (S : AlmostComplexPair W'.orientation)
    (hS : ∀ (k : Fin 3) (q : C2), k ≠ 2 → q.2 = 0 →
      chartMap j₂ k q ∉ S.punctures ∧ IsComplexAt j₂ S.J k q)
    {c : relativeCohomology ℤ W'.carrier ℤ (∅ : Set W'.carrier) 2} (hc : S.IsChernClass c)
    {d : relativeCohomology ℚ W'.carrier ℚ (∅ : Set W'.carrier) 2} (hd : IsRationalImage c d)
    {o : Manifold.Orientation (𝓡 2) S2} {μ : singularChain S2 2}
    (hμ : Manifold.IsFundamentalCycle o μ) {a : singularCochain ProjectivePlane ℤ 2}
    {α : singularCohomologyB ℚ ProjectivePlane ℚ 2} (hα : IsLineClass μ a α) {k : ℚ}
    (hk : singularCohomologyB.map ℚ ℚ 2 h.exceptional
        (relativeCohomology.forget ℚ W'.carrier ℚ ∅ 2 d) =
      k • singularCohomologyB.map ℚ ℚ 2 infLine α) :
    k = 1 ∨ k = -1 := by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology W'.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) W'.carrier
  have : PathConnectedSpace S2 := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  obtain ⟨n, ι, hι, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 4) (M := W'.carrier)
  rw [S.isChernClass_iff hι hinj] at hc
  have hmem : ∀ z, h.exceptional z ∉ S.punctures := fun z => by
    obtain ⟨k, q, hk, e⟩ : ∃ k q, k ≠ 2 ∧ planeChart k q = infLine z := by
      obtain ⟨q, e | e⟩ := HandleCalculus.Wall.BlowUp.exists_planeChart (line_infinity_ne_origin z)
      · exact ⟨1, q, by decide, e⟩
      · exact ⟨0, q, by decide, e⟩
    have h' := (hS k q hk (snd_eq_zero_of_planeChart_eq hk e)).1
    rwa [show chartMap j₂ k q = h.exceptional z from congrArg (planeMap j₂) e] at h'
  let r : C(S2, ↥(S.punctures : Set W'.carrier)ᶜ) :=
    ⟨fun z => ⟨h.exceptional z, hmem z⟩, h.exceptional.continuous.subtype_mk _⟩
  obtain ⟨Λ, hΛ⟩ := h.exists_toPuncturedPlane hι hinj r (fun _ => rfl) hS
  let T : PlaneFamily S2 n := (S.planeFamily ι hι hinj).comap r
  obtain ⟨φ, ψ, hcast, rfl, rfl⟩ := hd
  obtain ⟨ha, -, haμ, hcoc, rfl⟩ := hα
  let β : singularCocyclesB ℤ S2 ℤ 2 := ⟨singularCochainMap ℤ ℤ 2 infLine a,
    mem_singularCocycles_iff.2 (by rw [← singularCochainMap_singularCoboundary, ha, map_zero])⟩
  obtain ⟨m, hm⟩ := exists_eq_zsmul_chernClass T subsingleton_cohomology_two_puncturedPlane
    (sphereProj.comp toInfinity) Λ hΛ (Submodule.Quotient.mk β)
  have hT : T.chernClass ℤ = singularCohomologyB.map ℤ ℤ 2 h.exceptional
      (relativeCohomology.forget ℤ W'.carrier ℤ ∅ 2 (Submodule.Quotient.mk φ)) := by
    rw [show T = (S.planeFamily ι hι hinj).comap r from rfl, PlaneFamily.chernClass_comap, ← hc,
      singularCohomologyB.map_map]
    rfl
  have hμ0 : singularChainBoundary S2 2 μ = 0 := hμ.boundary_eq_zero
  set ν : ℤ := Finsupp.linearCombination ℤ φ.1 (singularChainPush 2 h.exceptional μ) with hν
  have h1 : (1 : ℤ) = m * ν := by
    have hφ : singularCochainMap ℤ ℤ 2 h.exceptional φ.1 ∈ singularCocyclesB ℤ S2 ℤ 2 :=
      mem_singularCocycles_iff.2 (by
        rw [← singularCochainMap_singularCoboundary, φ.2.2, map_zero])
    rw [hT] at hm
    have e := linearCombination_eq_of_mk_eq (φ := β)
      (ψ := m • (⟨_, hφ⟩ : singularCocyclesB ℤ S2 ℤ 2)) hm hμ0
    rw [← haμ, hν, linearCombination_singularChainPush, linearCombination_singularChainPush]
    refine e.trans ?_
    exact linearCombination_smul_cochain m _ μ
  have h2 : (ν : ℚ) = k := by
    have hψ : singularCochainMap ℚ ℚ 2 h.exceptional ψ.1 ∈ singularCocyclesB ℚ S2 ℚ 2 :=
      mem_singularCocycles_iff.2 (by
        rw [← singularCochainMap_singularCoboundary, ψ.2.2, map_zero])
    have hα' : singularCochainMap ℚ ℚ 2 infLine (fun σ => (a σ : ℚ)) ∈
        singularCocyclesB ℚ S2 ℚ 2 :=
      mem_singularCocycles_iff.2 (by
        rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 hcoc, map_zero])
    have e := linearCombination_eq_of_mk_eq (φ := (⟨_, hψ⟩ : singularCocyclesB ℚ S2 ℚ 2))
      (ψ := k • (⟨_, hα'⟩ : singularCocyclesB ℚ S2 ℚ 2)) hk hμ0
    rw [show (k • (⟨_, hα'⟩ : singularCocyclesB ℚ S2 ℚ 2)).1 =
        k • singularCochainMap ℚ ℚ 2 infLine (fun σ => (a σ : ℚ)) from rfl,
      linearCombination_smul_cochain] at e
    change Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ 2 h.exceptional ψ.1) μ = _ at e
    rw [show singularCochainMap ℚ ℚ 2 infLine (fun σ => (a σ : ℚ)) =
        (fun σ => (a σ : ℚ)) ∘ singularSimplexMap 2 infLine from rfl,
      ← linearCombination_singularChainPush, linearCombination_intCast, haμ,
      show singularCochainMap ℚ ℚ 2 h.exceptional ψ.1 =
        ψ.1 ∘ singularSimplexMap 2 h.exceptional from rfl,
      ← linearCombination_singularChainPush,
      show ψ.1 = fun σ => (φ.1 σ : ℚ) from funext hcast, linearCombination_intCast,
      Int.cast_one, smul_eq_mul, mul_one] at e
    exact e
  rw [← h2]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (u := ν) (v := m) (by rw [mul_comm, ← h1])
    with e | e <;> simp [e]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

end
