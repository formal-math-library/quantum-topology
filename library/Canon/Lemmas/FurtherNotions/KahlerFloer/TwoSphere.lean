/-
Floer data of the two-sphere with itself.
-/
import Canon.Lemmas.FurtherNotions.AbouzaidSmith.Sphere.Regular
import Canon.Lemmas.FurtherNotions.KahlerFloer.Degrees
import Canon.Lemmas.FurtherNotions.KahlerFloer.SpherePair

/-!
# The sphere of Hermitian matrices with itself

The sphere of Hermitian matrices in the fibre over two points has data for its Floer cohomology with
itself in which the complex structure is the path of almost complex structures and the isotopy ends
with the bent sphere.  The generators are the two poles, of the degrees zero and two, so the
differential is zero.

## Main results

* `FurtherNotions.KahlerFloer.exists_floerData_roundSphere`
-/

open Function Set EmbeddedKahler HeegaardFloer SymplecticKhovanov
open FurtherTheory.SymplecticKhovanov KhovanovStudies.SymplecticKhovanov
open FurtherNotions.AbouzaidSmith.Sphere
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KahlerFloer

/-- **Floer data of the sphere with itself.** -/
theorem exists_floerData_roundSphere : ∃ (θ₀ : ℝ)
    (D : FloerData sphereFibre (fibreVolume 1) roundSphere (fun _ => θ₀) roundSphere fun _ => θ₀),
    D.J = complexStructurePath (d := 2 * 1) D.M ∧ D.flow 1 '' roundSphere = bentSphere ∧
      BijOn D.ι (D.firstSet ∩ D.secondSet) {pole 1, pole (-1)} ∧
      (∀ (x : D.Generator) (k : ℤ), D.HasDegree x k ↔ poleDegree (D.ι x) = k) ∧
      D.differential = 0 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨M, i₁, i₂, -, i₄, ι, hι, hr⟩ :=
    SeidelSmith.exists_isKahlerEmbedding_fibre le_rfl injective_symmetricPoints
  replace hr : range ι = sphereFibre := hr
  obtain ⟨θ₀, H, Φ, θ, hc, h₀, hΦ, hθ, h0, hphase, hb, hpole⟩ := exists_spherePair
  have hη := isVolumeFormOn_fibre le_rfl injective_symmetricPoints
  -- the image of the sphere
  obtain ⟨-, θ', h₁, hθ'⟩ := exists_isGradedLagrangian_flow hι (hr.symm ▸ hΦ) (hr.symm ▸ h₀) hc
    (hθ.comp (f := fun y => (y, (1 : ℝ))) (by fun_prop) fun y hy => ⟨hy, h1⟩)
    fun y hy => hphase y hy 1 h1
  have hdeg : ∀ y ∈ roundSphere ∩ bentSphere, Φ 1 y = y ∧
      HasMaslovDegree sphereFibre y (tangent roundSphere y) θ₀ (tangent bentSphere y) (θ y 1)
        (poleDegree y) := fun y hy => by
    obtain rfl | rfl := mem_both_iff.1 hy
    · exact ⟨(hpole (.inl rfl)).1, (hpole (.inl rfl)).2 _ (by norm_num [poleDegree_one])⟩
    · exact ⟨(hpole (.inr rfl)).1, (hpole (.inr rfl)).2 _ (by norm_num [poleDegree_neg_one])⟩
  let D : FloerData sphereFibre (fibreVolume 1) roundSphere (fun _ => θ₀) roundSphere fun _ => θ₀ :=
    { M := M
      ι := ι
      isKahlerEmbedding := hι
      range_eq := hr
      isVolumeFormOn := hη
      isGradedLagrangian_fst := h₀
      isGradedLagrangian_snd := h₀
      isCompact_fst := hc
      isCompact_snd := hc
      hamiltonian := H
      flow := Φ
      isHamiltonianFlow := hΦ
      grading := θ
      continuousOn_grading := hθ
      grading_zero := h0
      hasSquaredPhase := hphase
      J := complexStructurePath M
      isRegularPath := by
        rw [hb] at h₁ ⊢
        refine ⟨SeidelSmith.isFloerPath_complexStructurePath hι, fun y hy => ?_, ?_⟩
        · obtain ⟨d, e, α, he, h⟩ := (hdeg y hy).2
          exact SeidelSmith.HasAngleDegree.inf_eq_bot ⟨d, e, α, he.linearIndependent, h⟩
        · refine isRegularFor_spheres hι hr isExactPath_roundSphere (hr ▸ hη) (hr ▸ h₀) h₁
            fun z hz => ?_
          obtain ⟨h2, h3⟩ := hdeg _ hz
          have h4 := hθ' _ hz.1
          rw [h2] at h4
          rwa [hr, h4] }
  have hgen : ∀ x : D.Generator, D.ι x ∈ roundSphere ∩ bentSphere := fun x =>
    ⟨x.2.1, hb.le x.2.2⟩
  have hdeg' : ∀ (x : D.Generator) (k : ℤ),
      D.HasDegree x k ↔ poleDegree (D.ι x) = k := fun x k => by
    have h2 : D.HasDegree x (poleDegree (D.ι x)) := by
      obtain ⟨h3, h4⟩ := hdeg _ (hgen x)
      refine ⟨D.ι x, (hgen x).1, h3, ?_⟩
      rw [show D.flow 1 '' roundSphere = bentSphere from hb]
      exact h4
    exact ⟨(existsUnique_hasDegree D x).unique h2, fun h => h ▸ h2⟩
  refine ⟨θ₀, D, rfl, hb, ⟨fun x hx => mem_both_iff.1 (hgen ⟨x, hx⟩),
    hι.1.isEmbedding.injective.injOn, fun y hy => ?_⟩, hdeg', ?_⟩
  · have h2 := mem_both_iff.2 hy
    obtain ⟨x, rfl⟩ : y ∈ range ι := hr ▸ h₀.1 h2.1
    exact ⟨x, ⟨h2.1, hb.ge h2.2⟩, rfl⟩
  · have h2 : ∀ x y : D.Generator, rigidStrips D.J D.firstSet D.secondSet x.1 y.1 = ∅ := by
      intro x y
      refine not_nonempty_iff_eq_empty.1 fun h => ?_
      have h3 := (hdeg' x _).1 (hasDegree_add_one ((hdeg' y _).2 rfl) h)
      rw [poleDegree, poleDegree] at h3
      split_ifs at h3 <;> omega
    exact Finsupp.lhom_ext fun y c => by
      simp only [FloerData.differential, Finsupp.linearCombination_single, h2, ncard_empty,
        Nat.cast_zero, Finsupp.single_zero, finsum_zero, smul_zero, LinearMap.zero_apply]

end FurtherNotions.KahlerFloer
