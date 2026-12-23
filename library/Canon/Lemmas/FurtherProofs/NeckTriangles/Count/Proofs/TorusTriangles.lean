/-
The thin triangles of the torus are regular.
-/
import Canon.Lemmas.FloerAnalysis.HS.ProductRegular
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleLimitAtComplexStructure
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ThinDiagram
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.TorusDiscs

/-!
# Thin triangles of the torus

A thin triangle of the torus is a regular triangle of the first symmetric product: its index is
zero, and as the directions of its edges turn like those of a triangle with straight edges the
linearised equation has no kernel.

## Main results

* `FurtherProofs.NeckTriangles.exists_lift_thinTriangle`: the index of the class.
* `FurtherProofs.NeckTriangles.isRegularTriangle_thinTriangle`: the regular triangle.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis.Stab FloerAnalysis.OneHandle FloerTheory.TorusTwist AngleTorus

variable {h : ℝ} {e : C(closedBall (0 : ℂ) 1, AngleTorus)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The class of a thin triangle** of the torus has index zero: its lift to the plane starts over
an angle of sine `-1`. -/
theorem exists_lift_thinTriangle (h0 : 0 < h) (h1 : h ≤ 1) (he : IsThinTriangle h e)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : ∀ z, u z = pointDiffeo.symm (e z)) :
    ∃ (hW : IsWhitneyTriangle (torus fun _ : Fin 1 => range (thinTriple h 0))
        (torus fun _ : Fin 1 => range (thinTriple h 1))
        (torus fun _ : Fin 1 => range (thinTriple h 2)) (pointDiffeo.symm (proj (-(π / 2 : ℝ))))
        (pointDiffeo.symm (proj (h * Complex.I))) (pointDiffeo.symm (proj 0)) u) (F : ℂ → ℂ),
      ContinuousOn F (closedBall 0 1) ∧ HasThinEdges h F ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          diskExtension u z = SymmetricProductSpace.mk fun _ => proj (F z)) ∧
        Real.sin (F (-Complex.I)).re ≠ 1 ∧
        IsTriangleIndex (fun _ => range (thinTriple h 0)) (fun _ => range (thinTriple h 1))
          (fun _ => range (thinTriple h 2)) (Quot.mk _ ⟨u, hW⟩) 0 := by
  obtain ⟨⟨c1, c2, c3, e1, e2, e3⟩, hol⟩ := he
  have hmem : ∀ (i : Fin 3) {q : AngleTorus}, q ∈ range (thinTriple h i) →
      pointDiffeo.symm q ∈ torus fun _ : Fin 1 => range (thinTriple h i) := fun i q hq =>
    mem_torus_iff_pointDiffeo.2 (by rwa [pointDiffeo.apply_symm_apply])
  have hW : IsWhitneyTriangle (torus fun _ : Fin 1 => range (thinTriple h 0))
      (torus fun _ : Fin 1 => range (thinTriple h 1))
      (torus fun _ : Fin 1 => range (thinTriple h 2)) (pointDiffeo.symm (proj (-(π / 2 : ℝ))))
      (pointDiffeo.symm (proj (h * Complex.I))) (pointDiffeo.symm (proj 0)) u :=
    ⟨fun z hz => (hu z).trans (congrArg _ (c1 z hz)),
      fun z hz => (hu z).trans (congrArg _ (c2 z hz)),
      fun z hz => (hu z).trans (congrArg _ (c3 z hz)), fun z hz h => hu z ▸ hmem 0 (e1 z hz h),
      fun z hz h h' => hu z ▸ hmem 1 (e2 z hz h h'), fun z hz h h' => hu z ▸ hmem 2 (e3 z hz h h')⟩
  obtain ⟨F, hF, hE, huF⟩ := exists_lift_of_isWhitneyTriangle (abs_le.2 ⟨by linarith, h1⟩) hW
  have hsin : Real.sin (F (-Complex.I)).re ≠ 1 := fun h' => by
    have h2 := huF (-Complex.I) (by simp)
    rw [diskExtension, dif_pos (by simp), hu, c1 _ rfl] at h2
    have h3 := congrArg pointDiffeo h2
    rw [pointDiffeo.apply_symm_apply, pointDiffeo_mk] at h3
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h3)
    obtain ⟨l, hl⟩ := Real.sin_eq_one_iff.1 h'
    rw [← hl, show (((-(π / 2 : ℝ)) : ℂ)).re = -(π / 2) by simp] at hk
    have h4 : (1 : ℝ) + 2 * l + 2 * k = 0 := by
      have := Real.pi_pos
      field_simp at hk
      linarith
    have h5 : (1 : ℤ) + 2 * l + 2 * k = 0 := by exact_mod_cast h4
    omega
  have hindex := isTriangleIndex_of_hasThinEdges h0 h1 hF hE huF hW
  rw [if_neg hsin] at hindex
  exact ⟨hW, F, hF, hE, huF, hsin, hindex⟩

/-- **Thin triangles of the torus are regular.** -/
theorem isRegularTriangle_thinTriangle (h0 : 0 < h) (h1 : h ≤ 1) (hp : 2 < p) (hp' : p ≠ ⊤)
    (he : IsThinTriangle h e) {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : ∀ z, u z = pointDiffeo.symm (e z)) :
    IsRegularTriangle p (fun _ => complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1))
      (torus fun _ : Fin 1 => range (thinTriple h 0))
      (torus fun _ : Fin 1 => range (thinTriple h 1))
      (torus fun _ : Fin 1 => range (thinTriple h 2)) (pointDiffeo.symm (proj (-(π / 2 : ℝ))))
      (pointDiffeo.symm (proj (h * Complex.I))) (pointDiffeo.symm (proj 0)) u := by
  have hh : |h| ≤ 1 := abs_le.2 ⟨by linarith, h1⟩
  set D := torusMultiDiagram (n := 3) (by norm_num) (isTorusSystem_thinTriple h0.ne' hh)
  obtain ⟨Δ⟩ := D.nonempty_multiAnalyticData
  obtain ⟨hus, -, hI⟩ := torusDisc_equation he.2 hu
  obtain ⟨hW, F, hF, hE, huF, hsin, hindex⟩ := exists_lift_thinTriangle h0 h1 he hu
  -- the chart family
  set J₀ : TriangleFamilySpace (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 :=
    ⟨fun _ => complexStructure (SymmetricProductSpace D.Surface D.d),
      Δ.isTriangleFamily_complexStructure 0 1 2⟩
  have hcs := Δ.isNearlySymmetricPathFor_complexStructurePath
  have hsm := Δ.isSmoothTriangle_of_mem (i := 0) (j := 1) (l := 2) (by decide) (by decide)
    (by decide) hcs hcs hcs (J := J₀) (k := Quot.mk _ ⟨u, hW⟩)
    ⟨hW, rfl, fun z hz => (hus z hz).contMDiffWithinAt, hI⟩
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩ := Δ.hasTriangleCharts (by decide) (by decide) (by decide)
    hcs hcs hcs hp' 1 J₀ _ _ _ u hsm
  obtain ⟨_, hco⟩ := (Δ.hasTriangleCoefficients (i := 0) (j := 1) (l := 2) (by decide) (by decide)
    _ _ _ 1).exists_const hΦ J₀ 0
  have hball : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩
  have hzero := puncturedMap_eq_zero_of_section hΦ (J := fun _ : EuclideanSpace ℝ (Fin 0) => J₀.1)
    (c := 0) (fun z hz => (J₀.2.2.1 z (hball hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) hsm.2.1 hsm.2.2
    hξ
  have hd₀ := ((Punctured.contDiffOn_puncturedMap hp hp' hco).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
      (mem_puncturedDomain_of_isTriangleSection hΦ.radius_pos
        (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hξ))).differentiableAt (by simp)
  have hFred := Δ.hasTriangleFredholm (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
    hcs hcs hcs hp hp' 1 J₀ _ _ _ u hsm Φ Ψ V W ρ R hΦ ξ hξ
  have hInd := Δ.hasTriangleFredholmIndex (i := 0) (j := 1) (l := 2) (by decide) (by decide)
    (by decide) hcs hcs hcs hp hp' 1 J₀ _ _ _ u hsm hW 0 hindex Φ Ψ V W ρ R hΦ ξ hξ
  rw [fderiv_comp_inr_eq_slice hd₀] at hFred hInd
  obtain ⟨L, hLc, ha, hc, hb, hx, hy, hv⟩ := exists_thinTurns h0 hF hE
  rw [if_neg hsin] at hx
  have hbij := bijective_fderiv_slice_productTriangle (d := 1) (h := fun _ => proj)
    (O := fun _ => univ) (χ := fun _ => planeChart) (w := fun _ => F)
    (α := fun _ => thinTriple h 0) (β := fun _ => thinTriple h 1) (γ := fun _ => thinTriple h 2)
    hp hp' (fun _ => isImmersedChart_proj) (fun _ => hF) (fun _ => mapsTo_univ _ _)
    (Subsingleton.pairwise) (D.isCurveFamily_curve 0) (D.isCurveFamily_curve 1)
    (D.isCurveFamily_curve 2) 1 1 1
    (σa := fun t _ => Circle.exp (F (Complex.exp (t * Complex.I))).re)
    (σb := fun t _ => Circle.exp (F (Complex.exp (t * Complex.I))).re)
    (σc := fun t _ => Circle.exp (F (Complex.exp (t * Complex.I))).im)
    (La := fun _ _ => 0) (Lb := fun t _ => L t) (Lc := fun _ _ => π / 2)
    (mx := fun _ => 0) (my := fun _ => 0) (mv := fun _ => 0)
    (fun t ht _ => (ha t ht _ rfl).1) (fun t ht _ => (hc t ht _ rfl).1)
    (fun t ht _ => (hb t ht _ rfl).1) (fun _ => continuousOn_const) (fun _ => continuousOn_const)
    (fun _ => hLc.continuousOn) (fun t ht _ => (ha t ht _ rfl).2) (fun t ht _ => (hc t ht _ rfl).2)
    (fun t ht _ => (hb t ht _ rfl).2) (fun _ => hx) (fun _ => hy) (fun _ => hv) (fun _ => rfl)
    hΦ hco (fun z => by
      rw [← huF z z.2, StripDisc.diskExtension_apply z.2]) hξ hzero hFred hInd
  refine ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ, hzero, ?_⟩
  rw [fderiv_comp_inr_eq_slice hd₀]
  exact hbij.2

end FurtherProofs.NeckTriangles

end
