/-
The densities of the two parts of a solution on a short neck.
-/
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckHolomorphic
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckParts

/-!
# The densities of the two parts

The area density of a solution on a short neck is the sum of those of its two parts, and neither is
negative.  So it bounds the Dirichlet density of the point on the torus and the area density of the
points outside, with constants that do not depend on the neck.

## Main results

* `FurtherProofs.FloerNaturality.ShortNeck.areaDensity_eq`: the sum.
* `FurtherProofs.FloerNaturality.ShortNeck.sq_norm_torusPoint_le`: the bounds.
-/

open MeasureTheory Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open SymmetricProductSpace FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **The Dirichlet density of the solutions of a path** is bounded by their area density, which is
not negative. -/
theorem exists_sq_norm_fderiv_le {D : PointedDiagram} {A : AnalyticData D} {L : D.target.Path D.d}
    (hL : A.IsPath L) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : SymmetricProductSpace D.Surface D.d → E}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, E) ∞ e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ × ℝ → SymmetricProductSpace D.Surface D.d) (w : ℂ),
      w.re ∈ Icc (0 : ℝ) 1 →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) u (Complex.equivRealProdCLM w) →
      (points (u (Complex.equivRealProdCLM w))).Nodup →
      (show Fin D.d → ℂ from
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) u (Complex.equivRealProdCLM w) (1, 0)) +
        (show Fin D.d → ℂ from L w.re (u (Complex.equivRealProdCLM w))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) u (Complex.equivRealProdCLM w) (0, 1))) = 0 →
      0 ≤ areaDensity A.metric (u ∘ Complex.equivRealProdCLM) w ∧
        ‖fderiv ℝ (e ∘ u) (Complex.equivRealProdCLM w)‖ ^ 2 ≤
          C * areaDensity A.metric (u ∘ Complex.equivRealProdCLM) w := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨J₀, ⟨-, -, hV, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C, hC0, hC⟩ := Stab.exists_forall_sq_norm_fderiv_le G hV hdiag hg hL he
  refine ⟨C, hC0, fun u w hw hu hn heq => hC u w 1 ⟨zero_le_one, le_rfl⟩ hw hu hn ?_⟩
  have h1 : Complex.equivRealProdCLM (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) := by simp
  have hI : Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) := by simp
  rw [scaleToI_one_of_isPath hL hw]
  refine Eq.trans (congrArg₂ (fun a b : Fin D.d → ℂ => a + b) ?_
    (congrArg (L w.re (u (Complex.equivRealProdCLM w))) ?_)) heq
  · exact (mfderiv_comp_equivRealProd_apply hu 1).trans (by rw [h1])
  · exact (mfderiv_comp_equivRealProd_apply hu Complex.I).trans (by rw [hI])

namespace ShortNeck

variable {D : PointedDiagram} {N : NeckPlace D} {A : AnalyticData D} {J : D.target.Path D.d}
  {U : Set AngleTorus} {K : ℝ≥0} {b : ℝ} {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
  (M : ShortNeck N A J U K b P)

/-- The metric on the surface of the neck. -/
abbrev metric : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : M.marking.Carrier => TangentSpace 𝓘(ℝ, ℂ) p :=
  (markedData (D := N.model M.shrunk) M.marking M.data).metric

variable {v : ℝ × ℝ → SymmetricProductSpace M.marking.Carrier (D.d + 1)}

/-- **The sum of the densities.** -/
theorem areaDensity_eq {w : ℂ}
    (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) v (Complex.equivRealProdCLM w))
    (hz : v (Complex.equivRealProdCLM w) ∈ M.split.target)
    (hn : (points (v (Complex.equivRealProdCLM w))).Nodup) :
    areaDensity M.metric (v ∘ Complex.equivRealProdCLM) w =
      M.metric.inner (M.torusPart (M.torusPoint (v (Complex.equivRealProdCLM w))))
        (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.torusPart
          (M.torusPoint (v (Complex.equivRealProdCLM w)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun z => M.torusPoint (v z))
            (Complex.equivRealProdCLM w) (1, 0))) : ℂ)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.torusPart (M.torusPoint (v (Complex.equivRealProdCLM w)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun z => M.torusPoint (v z))
            (Complex.equivRealProdCLM w) (0, 1))) +
      areaDensity A.metric ((fun z => M.outerPoints (v z)) ∘ Complex.equivRealProdCLM) w := by
  set z := Complex.equivRealProdCLM w with hzw
  have hdC : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
      (v ∘ Complex.equivRealProdCLM) w :=
    hv.comp w Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt
  refine (areaDensity_eq_inner_add M.outer M.isOpen_inner M.disjoint_outer_inner
    M.contMDiffOn_outer.1 M.contMDiffOn_outer.2 (g := A.metric) (g' := M.metric)
    (fun x hx => M.metric_outer hx) hdC hz hn).trans (congrArg (· + _) ?_)
  have hi := (mfderiv_eq_splitDeriv M.outer M.isOpen_inner M.disjoint_outer_inner
    M.contMDiffOn_outer.1 M.contMDiffOn_outer.2 hv hz).2.1
  obtain ⟨-, hin, hpt, hpe⟩ := M.split_symm_mem hz
  set y := M.torusPoint (v z) with hy
  have hys : y ∈ M.torusPart.source := M.torusPart.map_target hpt
  have hdy : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun z => M.torusPoint (v z)) z :=
    ((M.contMDiffOn_torusPart.2.contMDiffAt
      (M.torusPart.open_target.mem_nhds hpt)).mdifferentiableAt (by simp)).comp z hi
  have hdt : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.torusPart y :=
    (M.contMDiffOn_torusPart.1.contMDiffAt
      (M.torusPart.open_source.mem_nhds hys)).mdifferentiableAt (by simp)
  have hev : (fun z => (M.split.symm (v z)).2) =ᶠ[𝓝 z]
      M.torusPart ∘ fun z => M.torusPoint (v z) := by
    filter_upwards [hi.continuousAt.eventually (M.torusPart.open_target.mem_nhds hpt)] with z' hz'
    exact (M.torusPart.right_inv hz').symm
  have hder : ∀ a : ℂ,
      (derivAt (fun w => (M.split.symm ((v ∘ Complex.equivRealProdCLM) w)).2) w a : ℂ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.torusPart y (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun z => M.torusPoint (v z)) z (Complex.equivRealProdCLM a)) := fun a => by
    refine (mfderiv_comp_equivRealProd_apply (F := fun z => (M.split.symm (v z)).2) hi a).trans ?_
    rw [hev.mfderiv_eq]
    exact DFunLike.congr_fun (mfderiv_comp z hdt hdy) _
  have h1 : Complex.equivRealProdCLM (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) := by simp
  have hI : Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) := by simp
  have key : ∀ p q : M.marking.Carrier, p = q → ∀ a b : ℂ,
      metricAt M.metric p a b = metricAt M.metric q a b := by
    rintro _ _ rfl _ _; rfl
  refine (key _ _ hpe.symm _ _).trans ?_
  exact congrArg₂ (fun a b : ℂ => metricAt M.metric (M.torusPart y) (Complex.I * a) b)
    ((hder 1).trans (by rw [h1])) ((hder Complex.I).trans (by rw [hI]))

section Solution

variable {w : ℂ} (hw : w.re ∈ Ioo (0 : ℝ) 1) {O : Set (ℝ × ℝ)}
  {T₀ T₁ : Set (SymmetricProductSpace M.marking.Carrier (D.d + 1))}
  (hv : IsStripSolution T₀ T₁ (fun z => M.path z.1) O v)
  (hO : Complex.equivRealProdCLM w ∈ O)
  (hz : v (Complex.equivRealProdCLM w) ∈ M.split.target)
  (hn : (points (v (Complex.equivRealProdCLM w))).Nodup) {c : ℝ} (hc : 0 < c)
  (hpos : ∀ y (u : ℂ), c * ‖u‖ ^ 2 ≤ ((starRingEnd ℂ) u * (show ℂ from P y u)).im)

include hw hv hO hz hn hc hpos

/-- **The bounds.**  The area density of a solution bounds the Dirichlet density of the point on the
torus and the area density of the points outside, which is not negative. -/
theorem sq_norm_torusPoint_le :
    ‖fderiv ℝ (torusEmbedding ∘ fun z => M.torusPoint (v z)) (Complex.equivRealProdCLM w)‖ ^ 2 ≤
        4 * K / c * areaDensity M.metric (v ∘ Complex.equivRealProdCLM) w ∧
      0 ≤ areaDensity A.metric ((fun z => M.outerPoints (v z)) ∘ Complex.equivRealProdCLM) w ∧
      areaDensity A.metric ((fun z => M.outerPoints (v z)) ∘ Complex.equivRealProdCLM) w ≤
        areaDensity M.metric (v ∘ Complex.equivRealProdCLM) w := by
  have hre : (Complex.equivRealProdCLM w).1 = w.re := by simp
  have hzO : Complex.equivRealProdCLM w ∈ O ∩ Ioo (0 : ℝ) 1 ×ˢ univ :=
    ⟨hO, by rw [mem_prod, hre]; exact ⟨hw, mem_univ _⟩⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) v (Complex.equivRealProdCLM w) :=
    hv.mdifferentiableAt hzO
  obtain ⟨⟨L, hL, hLp⟩, -⟩ := M.exists_isProductAt (Ioo_subset_Icc_self hzO.2.1) hz
  obtain ⟨heq, h2⟩ := M.equation_of_isProductAt hv hzO hz hLp
  have h3 := mfderiv_eq_splitDeriv M.outer M.isOpen_inner M.disjoint_outer_inner
    M.contMDiffOn_outer.1 M.contMDiffOn_outer.2 hd hz
  have hp := (M.split_symm_mem hz).2.2.1
  have ht := (M.contMDiffOn_torusPart.2.contMDiffAt
    (M.torusPart.open_target.mem_nhds hp)).mdifferentiableAt (by simp)
  rw [hre] at heq
  -- the points outside
  obtain ⟨C, -, hC⟩ := exists_sq_norm_fderiv_le hL (e := fun _ => (0 : ℝ)) contMDiff_const
  have hout := (hC (fun z => M.outerPoints (v z)) w (Ioo_subset_Icc_self hw) h3.1
    ((nodup_split_iff _ _ _ hz).1 hn) heq).1
  -- the point on the torus
  have hsq : ∀ u, P (M.torusPoint (v (Complex.equivRealProdCLM w)))
      (P (M.torusPoint (v (Complex.equivRealProdCLM w))) u) = -u :=
    M.isTorusStructure.isAlmostComplexPath.1 0 (left_mem_Icc.2 zero_le_one) _
  have hle := sq_norm_fderiv_torusEmbedding_le (y := fun w => M.torusPoint (v w))
    (ht.comp (f := fun w => (M.split.symm (v w)).2) (Complex.equivRealProdCLM w) h3.2.1) hc hsq
    (hpos _) (equation_comp (v := fun w => (M.split.symm (v w)).2) (q := M.torusPart.symm) h3.2.1 ht
      (M.mfderiv_torusPart_symm hp) h2)
  have h0 := (mul_nonneg_iff_of_pos_left (by positivity)).1 ((sq_nonneg _).trans hle)
  have hK : (0 : ℝ) < K := by
    refine K.coe_nonneg.lt_of_ne fun h => ?_
    have h1 := (M.area_torusPart (M.torusPart.map_target hp) (u := 1) (v := Complex.I)
      (by simp)).trans_eq (congrArg (· * _) h.symm)
    norm_num at h1
  have harea := M.area_torusPart (M.torusPart.map_target hp) h0
  have hin := (mul_nonneg_iff_of_pos_left hK).1 (h0.trans harea)
  rw [M.areaDensity_eq hd hz hn]
  refine ⟨hle.trans ((mul_le_mul_of_nonneg_left harea (by positivity)).trans ?_), hout,
    le_add_of_nonneg_left hin⟩
  rw [← mul_assoc, div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hout) (by positivity)

end Solution

end ShortNeck

end FurtherProofs.FloerNaturality
