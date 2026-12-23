/-
The closed curves of each degree count in the resolved conifold with the Lagrangian of a circle.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Form
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Proofs.Confinement
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Proofs.SphereNumbers

/-!
# The counts of the closed curves

Let the resolved conifold carry its complex structure, and let `L` be the Lagrangian of a circle in
the plane.  Then the count of the curves with boundary on `L` is not zero for the class of winding
number zero and degree `D` over `ℂP¹`, for each `D`.

## Main result

* `FurtherProofs.OoguriVafa.exists_forall_ne_zero`: **the counts are not zero.**
-/

open ConifoldTransition Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open Homfly (Annulus.region)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- **The counts of the closed curves** in the resolved conifold `X` are not zero: there are a
Lagrangian `L` of an unknot and an admissible almost complex structure so that for every spin
structure, vector field and 4-chain on `L` the count of the curves of winding number zero and degree
`D` is not zero, with either sign of the closed components. -/
theorem exists_forall_ne_zero : ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ)
    (σ : SymplecticForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) ConifoldProduct)
    (J : BareCurves.EndoField (EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) ConifoldProduct)
    (hJ : IsConifoldStructure ConifoldProduct.embed σ J)
    (i : SkeinCount.thickening Annulus.region → ConifoldProduct),
    K.toLink.IsUnknot ∧ K.IsSelfLinkingNumber 0 ∧ IsResolvedConifold η ConifoldProduct.embed σ ∧
    IsKnotLagrangian η (fun t => spherePoint (K.toFun 0 t))
      (fun t => fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t)) (ConifoldProduct.embed ∘ i) ∧
    ∀ (p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)) (𝔰 : SpinStructureB _ p₀)
      (B : Brane J i 𝔰) (d), IsDegree ConifoldProduct.embed i d →
      ∀ Z : ℤ → ℤ → CountSkein Annulus.region,
        (∀ A, IsCount B σ hJ.toIsAlmostComplexStructure (ofClass A)
            (CompletedSkein.of (Z (d A).1 (d A).2)) ∨
          IsTotalCount B σ hJ.toIsAlmostComplexStructure A (Z (d A).1 (d A).2)) →
        ∀ D : ℕ, Z 0 (2 * D) ≠ 0 := by
  obtain ⟨K, κ, c₀, ι, hK, hK0, hc₀, hι, hκ⟩ := exists_isKnotLagrangian_family
  have hc₁ : 0 < c₀ / 2 := half_pos hc₀
  have hle : c₀ / 2 ≤ c₀ := half_le_self hc₀.le
  have he := ConifoldProduct.isSmoothEmbedding_embed
  have hr := ConifoldProduct.range_embed
  -- two Kähler forms with the same Lagrangian; the curves are counted for the second one
  have hη := (hι c₀ (right_mem_Ioc.2 hc₀)).1
  have hη' := (hι (c₀ / 2) ⟨hc₁, hle⟩).1
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_apply he hr hη
  obtain ⟨σ', hσ'⟩ := exists_symplecticForm_apply he hr hη'
  obtain ⟨J, hJ, ht', hcomp, hJe⟩ := exists_complexStructure he hr hη' hσ'
  have hX : IsResolvedConifold (fun x => coneForm + c₀ • κ x) ConifoldProduct.embed σ :=
    ⟨hη, (hι c₀ (right_mem_Ioc.2 hc₀)).2.1, he, hr, hσ⟩
  have hX' : IsResolvedConifold (fun x => coneForm + (c₀ / 2) • κ x) ConifoldProduct.embed σ' :=
    ⟨hη', (hι (c₀ / 2) ⟨hc₁, hle⟩).2.1, he, hr, hσ'⟩
  have h : IsComplexConifold ConifoldProduct.embed J := ⟨hJ, he, hr, hJe⟩
  choose i hi using fun m => hr.ge ((hι c₀ (right_mem_Ioc.2 hc₀)).mem m).1
  obtain rfl : ConifoldProduct.embed ∘ i = ι := funext hi
  have hL := hι c₀ (right_mem_Ioc.2 hc₀)
  have hL' := hι (c₀ / 2) ⟨hc₁, hle⟩
  obtain ⟨hemb, hcl, h0⟩ := isSmoothEmbedding_of_isKnotLagrangian hX hL
  refine ⟨K, _, σ', J, h.isConifoldStructure hX', i, hK, hK0, hX', hL',
    fun p₀ 𝔰 B d hd Z hZ D => ?_⟩
  obtain ⟨x₀, hx₀, -⟩ := hd.exists_zeroSection
  have hA : d ((D : ℤ) • x₀) = (0, 2 * (D : ℤ)) := by simp [hx₀, mul_comm]
  have hDA := hZ ((D : ℤ) • x₀)
  rw [hA] at hDA
  refine ne_zero_of_isCount_or_isTotalCount (by positivity : 1 / (D.factorial : ℚ) ≠ 0)
    (eventually_planeNumber_sum_eq hc₁ hX' h (fun c hc => hι c ⟨hc.1, hc.2.trans hle⟩) B hd
      (fun m O hO hzO => ?_) D hA) hDA
  -- the solutions of winding number zero are closed and near the zero section
  refine exists_forall_boundary_eq_empty (σ := σ) he hr hJ (h.isConifoldStructure hX).isTamed ht'
    hcomp hJe (fun x v w => ?_) (fun r hr0 => ?_) hemb hcl h0
      (isSmoothEmbedding_of_isKnotLagrangian hX' hL').2.2 (fun p => (hL.mem p).2) hd m hO hzO
  · rw [hσ, hσ']
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  · obtain ⟨C, hC⟩ := hκ r hr0
    refine ⟨1 + c₀ / 2 * C, fun x hx v => ?_⟩
    have h1 := hC _ (hr.le (mem_range_self x)) hx _
      ((range_mfderiv_eq he hr x).le (mem_range_self v))
    rw [hσ', hJe]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    nlinarith

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
