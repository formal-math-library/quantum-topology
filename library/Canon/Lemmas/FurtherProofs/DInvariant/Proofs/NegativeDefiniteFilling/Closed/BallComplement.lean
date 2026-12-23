import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.BundlePullback
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.Forget
import Canon.Lemmas.SingularCohomology.Chains

/-!
# The complement of an open ball

Let `i` be an open embedding of `ℝ⁴` in `X` and `j` an embedding of `V` onto the complement of
the image of the open unit ball.  When the three-sphere has no cohomology in degrees one and two,
restriction along `j` is bijective in degree two: excise the open ball, enlarged to radius two,
whose trace on `V` is a collar of the sphere.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.bijective_map_ballComplement`: the bijection.
-/

open Set Function Metric Topology AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

/-- The shell `1 ≤ ‖v‖ < 2` is homotopy equivalent to the unit sphere. -/
theorem nonempty_homotopyEquiv_shell {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Nonempty (ContinuousMap.HomotopyEquiv {v : E // 1 ≤ ‖v‖ ∧ ‖v‖ < 2} (sphere (0 : E) 1)) := by
  have hne : ∀ v : {v : E // 1 ≤ ‖v‖ ∧ ‖v‖ < 2}, ‖v.1‖ ≠ 0 := fun v =>
    (zero_lt_one.trans_le v.2.1).ne'
  have hf : ∀ v : {v : E // 1 ≤ ‖v‖ ∧ ‖v‖ < 2}, ‖v.1‖⁻¹ • v.1 ∈ sphere (0 : E) 1 := fun v => by
    simp [norm_smul, hne v]
  have hg : ∀ v : sphere (0 : E) 1, 1 ≤ ‖(v : E)‖ ∧ ‖(v : E)‖ < 2 := fun v => by
    simp [mem_sphere_zero_iff_norm.1 v.2]
  let f : C({v : E // 1 ≤ ‖v‖ ∧ ‖v‖ < 2}, sphere (0 : E) 1) :=
    ⟨fun v => ⟨_, hf v⟩,
      Continuous.subtype_mk ((continuous_subtype_val.norm.inv₀ hne).smul continuous_subtype_val) hf⟩
  let g : C(sphere (0 : E) 1, {v : E // 1 ≤ ‖v‖ ∧ ‖v‖ < 2}) :=
    ⟨fun v => ⟨v, hg v⟩, continuous_subtype_val.subtype_mk hg⟩
  let c : unitInterval × {v : E // 1 ≤ ‖v‖ ∧ ‖v‖ < 2} → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * ‖p.2.1‖⁻¹ + p.1
  have hc : ∀ p : unitInterval × {v : E // 1 ≤ ‖v‖ ∧ ‖v‖ < 2},
      ‖c p • p.2.1‖ = (1 - (p.1 : ℝ)) + p.1 * ‖p.2.1‖ := fun p => by
    have h1 := unitInterval.one_minus_nonneg p.1
    have h0 := unitInterval.nonneg p.1
    rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, mul_assoc,
      inv_mul_cancel₀ (hne p.2), mul_one]
  refine ⟨⟨f, g, ⟨?_⟩, ?_⟩⟩
  · exact
      { toFun := fun p => ⟨c p • p.2.1, by
          rw [hc]
          have h1 := unitInterval.one_minus_nonneg p.1
          have h0 := unitInterval.nonneg p.1
          constructor <;> nlinarith [p.2.2.1, p.2.2.2]⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.smul ?_ (by fun_prop)) _
          exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            ((continuous_subtype_val.comp continuous_snd).norm.inv₀ fun p => hne p.2)).add
              (continuous_subtype_val.comp continuous_fst)
        map_zero_left := fun v => Subtype.ext (by simp [c, f, g])
        map_one_left := fun v => Subtype.ext (by simp [c]) }
  · rw [show f.comp g = ContinuousMap.id _ from ContinuousMap.ext fun v => Subtype.ext (by
      simp [f, g, mem_sphere_zero_iff_norm.1 v.2])]

variable {R : Type} [CommRing R] {X V : Type} [TopologicalSpace X] [TopologicalSpace V]

/-- **Restriction to the complement of an open ball is bijective in degree two.** -/
theorem bijective_map_ballComplement
    (h₁ : Subsingleton (singularCohomologyB R (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) R 1))
    (h₂ : Subsingleton (singularCohomologyB R (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) R 2))
    {i : EuclideanSpace ℝ (Fin 4) → X} (hi : IsOpenEmbedding i)
    (hK : IsClosed (i '' closedBall 0 1)) (j : C(V, X)) (hj : Topology.IsEmbedding j)
    (hr : range j = (i '' ball 0 1)ᶜ) :
    Bijective (relativeCohomology.map R R 2 j (mapsTo_empty (j : V → X) (∅ : Set X)) :
      relativeCohomology R X R (∅ : Set X) 2 →ₗ[R] relativeCohomology R V R (∅ : Set V) 2) := by
  set O : Set X := i '' ball 0 2
  have hOo : IsOpen O := hi.isOpenMap _ isOpen_ball
  have hcov : interior (range j) ∪ interior O = univ := by
    refine eq_univ_of_forall fun x => ?_
    rw [hOo.interior_eq]
    by_cases hx : x ∈ i '' closedBall 0 1
    · exact Or.inr (image_mono (closedBall_subset_ball one_lt_two) hx)
    · refine Or.inl (mem_interior.2 ⟨_, fun y hy => ?_, hK.isOpen_compl, hx⟩)
      rw [hr]
      exact fun h => hy (image_mono ball_subset_closedBall h)
  have hcO : ∀ n ≠ 0, Subsingleton (singularCohomologyB R O R n) := fun n hn => by
    have : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin 4)) 2) :=
      (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self two_pos⟩
    have : ContractibleSpace O :=
      ((hi.isEmbedding.comp Topology.IsEmbedding.subtypeVal).toHomeomorph.trans
        (Homeomorph.setCongr (show range (i ∘ Subtype.val) = O by
          rw [range_comp, Subtype.range_coe]))).symm.contractibleSpace
    exact subsingleton_singularCohomology_of_contractibleSpace R O R hn
  have hcP : ∀ n,
      Subsingleton (singularCohomologyB R (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) R n) →
      Subsingleton (singularCohomologyB R ↥(j ⁻¹' O) R n) := fun n _ => by
    have e : {v : EuclideanSpace ℝ (Fin 4) // 1 ≤ ‖v‖ ∧ ‖v‖ < 2} ≃ₜ ↥(j ⁻¹' O) := by
      refine (hi.isEmbedding.comp Topology.IsEmbedding.subtypeVal).toHomeomorph.trans
        ((Homeomorph.setCongr ?_).trans
          (hj.comp Topology.IsEmbedding.subtypeVal).toHomeomorph.symm)
      rw [range_comp, range_comp, Subtype.range_coe_subtype, Subtype.range_coe,
        image_preimage_eq_inter_range, hr, ← sdiff_eq, ← image_sdiff hi.injective]
      congr 1
      ext v
      simp [and_comm]
    exact (singularCohomologyB.equivOfHomotopyEquiv R R n
      (e.symm.toHomotopyEquiv.trans nonempty_homotopyEquiv_shell.some)).symm.toEquiv.subsingleton
  have : Subsingleton (singularCohomologyB R O R 1) := hcO 1 one_ne_zero
  have : Subsingleton (singularCohomologyB R O R (1 + 1)) := hcO 2 two_ne_zero
  have : Subsingleton (singularCohomologyB R ↥(j ⁻¹' O) R 1) := hcP 1 h₁
  have : Subsingleton (singularCohomologyB R ↥(j ⁻¹' O) R (1 + 1)) := hcP 2 h₂
  have hO := relativeCohomology.forget_bijective_of_subsingleton (X := X) R R (S := O) (n := 1)
  have hP := relativeCohomology.forget_bijective_of_subsingleton (X := V) R R (S := j ⁻¹' O)
    (n := 1)
  have hex := relativeCohomology.bijective_map_excision (A := R) R j hj O hcov 2
    (mapsTo_preimage _ _)
  have hX : Bijective (relativeCohomology.forget R X R (∅ : Set X) 2) :=
    relativeCohomology.forget_empty_bijective R R rfl 2
  have hV : Bijective (relativeCohomology.forget R V R (∅ : Set V) 2) :=
    relativeCohomology.forget_empty_bijective R R rfl 2
  have hB : Bijective (singularCohomologyB.map R R 2 j) := by
    refine (Bijective.of_comp_iff _ hO).1 ?_
    convert hP.comp hex using 1
    funext a
    exact (relativeCohomology.forget_map R R 2 j _ a).symm
  refine (Bijective.of_comp_iff' hV _).1 ?_
  convert hB.comp hX using 1
  funext a
  exact relativeCohomology.forget_map R R 2 j _ a

end FurtherProofs.DInvariant.FloerAnalysis

end
