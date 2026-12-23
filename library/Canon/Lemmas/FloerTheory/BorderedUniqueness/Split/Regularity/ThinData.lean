/-
Static coordinates along products of thin triangles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleProduct
import Canon.Lemmas.FloerAnalysis.Diag.HermitianMetric
import Canon.Lemmas.FloerAnalysis.GLUA.DiagramFlattening
import Canon.Lemmas.FloerAnalysis.HS.ProductRegular
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartExists
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# Chart families along products of thin triangles

The complex structure is nearly symmetric off the diagonal, so the tori of curve families have
straightening coordinates for it, and at a common point of two crossing families one chart makes
them the real and the imaginary vectors.  Hence thin triangles whose product is smooth off the
vertices have a chart family, and in every chart family the complex structure has coefficients.

## Main results

* `FloerTheory.BorderedUniqueness.IsThinTriangles.exists_chart`: the chart family.
* `FloerTheory.BorderedUniqueness.exists_isPuncturedCoeff_smulI`: the coefficients.
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {m : ℕ} {a b c : Fin m → Circle → S}

omit [RiemannSurface S] [Nonempty S] [CompactSpace S] in
/-- A tuple on the torus of a curve family has distinct points. -/
theorem notMem_diagonal_of_mem_torus (ha : CurveFamily.IsCurveFamily a)
    {x : SymmetricProductSpace S m} (hx : x ∈ torus (range ∘ a)) :
    x ∉ SymmetricProductSpace.mk '' {p : Fin m → S | ¬ Function.Injective p} := by
  obtain ⟨p, hp, rfl⟩ := hx
  rintro ⟨q, hq, he⟩
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 he
  refine hq fun i j hij => σ.symm.injective ?_
  by_contra hne
  refine disjoint_left.1 (ha.disjoint hne) (hp (σ.symm i)) ?_
  simpa [hij] using hp (σ.symm j)

variable (ha : CurveFamily.IsCurveFamily a)
  (hsa : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
include ha hsa

/-- The torus of smooth circles has straightening coordinates for the complex structure. -/
theorem exists_straightening_smulI {x : SymmetricProductSpace S m} (hx : x ∈ torus (range ∘ a)) :
    ∃ G, TorusChart.IsStraightening StandardDisk.smulI x (torus (range ∘ a))
      (TorusChart.coordIm m) G := by
  obtain ⟨g, hg⟩ := Diag.exists_hermitianMetric (S := S)
  exact TorusChart.exists_torusStraightening ha hsa hg
    (ComplexStructurePath.isNearlySymmetricPathFor_smul_I Subset.rfl g) hx
    (notMem_diagonal_of_mem_torus ha hx)

/-- The torus of smooth circles is flattened. -/
theorem isFlattened_torus : GLUB.IsFlattened (d := m) (torus (range ∘ a)) := fun z hz => by
  obtain ⟨G, hG⟩ := exists_straightening_smulI ha hsa hz
  exact ⟨_, GLUA.straightenedChart_mem_maximalAtlas hG, (GLUA.straightenedChart_centre hG).1,
    fun w hw => (GLUA.mem_iff_straightenedChart hG hw).trans TorusChart.coordIm_eq_zero_iff⟩

/-- At a common point of the tori of crossing families one chart makes them the real and the
imaginary vectors. -/
theorem exists_crossingChart (hb : CurveFamily.IsCurveFamily b)
    (hsb : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hab : CurveFamily.Crosses a b) {x : SymmetricProductSpace S m}
    (hxa : x ∈ torus (range ∘ a)) (hxb : x ∈ torus (range ∘ b)) :
    ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin m → ℂ) (∞ : ℕ∞ω) (SymmetricProductSpace S m),
      x ∈ χ.source ∧ χ x = 0 ∧ ∀ z ∈ χ.source,
        (z ∈ torus (range ∘ a) ↔ χ z ∈ CR.realSubspace m) ∧
        (z ∈ torus (range ∘ b) ↔ χ z ∈ imaginarySubspace m) := by
  obtain ⟨g, hg⟩ := Diag.exists_hermitianMetric (S := S)
  obtain ⟨G, -, -, hl, hu, -⟩ := TorusChart.exists_generatorStraightening ha hb hsa hsb hab hg
    (ComplexStructurePath.isNearlySymmetricPathFor_smul_I Subset.rfl g) hxa hxb
    (notMem_diagonal_of_mem_torus ha hxa)
  obtain ⟨hmem, h0⟩ := GLUA.straightenedChart_centre hl
  refine ⟨_, GLUA.straightenedChart_mem_maximalAtlas hl, hmem, h0, fun z hz =>
    ⟨(GLUA.mem_iff_straightenedChart hl hz).trans TorusChart.coordIm_eq_zero_iff,
      (GLUA.mem_iff_straightenedChart hu hz).trans (TorusChart.coordRe_eq_zero_iff.trans ?_)⟩⟩
  exact forall_congr' fun k => by simp [Complex.mul_im]

/-- **The coefficients of the complex structure** in a chart family along a triangle of three
families of smooth circles. -/
theorem exists_isPuncturedCoeff_smulI (hb : CurveFamily.IsCurveFamily b)
    (hsb : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hc : CurveFamily.IsCurveFamily c)
    (hsc : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    {x y v : SymmetricProductSpace S m} {Φ : (ℝ × ℝ) × (Fin m → ℂ) → SymmetricProductSpace S m}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S m → Fin m → ℂ} {V : Set ((ℝ × ℝ) × (Fin m → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S m)} {ρ R : ℝ}
    (h : IsTriangleChart (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v
      Φ Ψ V W ρ R) :
    ∃ R₁, Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
      (triangleLead Φ (smulIFamily S m)) (triangleZero Φ (smulIFamily S m)) := by
  obtain ⟨M, γ, Z, hE⟩ := h.exists_isEndReduction 1
  refine ⟨M + 1, hE.isPuncturedCoeff h isOpen_univ
    (fun x₀ => (contDiffOn_coefficients_family
      (J := fun _ : ℂ => (StandardDisk.smulI 0 :
        ∀ q : SymmetricProductSpace S m, TangentSpace 𝓘(ℝ, Fin m → ℂ) q →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin m → ℂ) q))
      (ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_snd).contMDiffOn x₀).comp
        contDiff_snd.contDiffOn fun q hq => hq.2)
    (fun _ _ _ _ _ w => ?_) (Jab := StandardDisk.smulI) (Jbc := StandardDisk.smulI)
    (Jac := StandardDisk.smulI) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) ?_⟩
  · show Complex.I • Complex.I • (show Fin m → ℂ from w) = -(show Fin m → ℂ from w)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  rintro Tk (rfl | rfl | rfl) _ _ _ _ q hq
  exacts [exists_straightening_smulI ha hsa hq, exists_straightening_smulI hb hsb hq,
    exists_straightening_smulI hc hsc hq]

omit ha hsa

variable {α β γ : Fin m → Circle → S} {U P : Set S} {xL yL vL : Fin m → S}
  {Ψ : Fin m → C(closedBall (0 : ℂ) 1, S)}

/-- **A chart family along the product of thin triangles** in which it reads
small. -/
theorem IsThinTriangles.exists_chart (h : IsThinTriangles U P α β γ xL yL vL Ψ)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ (diskExtension (thinPart Ψ))
      puncturedTriangle) :
    ∃ (Φ : (ℝ × ℝ) × (Fin m → ℂ) → SymmetricProductSpace S m)
      (Θ : (ℝ × ℝ) × SymmetricProductSpace S m → Fin m → ℂ) (V : _) (W : _) (ρ R : ℝ),
      IsTriangleChart (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        (SymmetricProductSpace.mk xL) (SymmetricProductSpace.mk yL) (SymmetricProductSpace.mk vL)
        Φ Θ V W ρ R ∧
      ∀ q ∈ triangleStrip, (q, stripForm (thinPart Ψ) q) ∈ W ∧
        ‖Θ (q, stripForm (thinPart Ψ) q)‖ ≤ ρ / 4 := by
  have hW := h.isWhitneyTriangle_thinPart
  obtain ⟨hα, hβ, hγ⟩ := h.isCurveFamily
  have hsα := fun k => h.smooth k (α k) (by simp)
  have hsβ := fun k => h.smooth k (β k) (by simp)
  have hsγ := fun k => h.smooth k (γ k) (by simp)
  obtain ⟨⟨mxa, mxb⟩, ⟨myb, myc⟩, mva, mvc⟩ := hW.vertices_mem_inter
  obtain ⟨ex, hex, hxe, hx0, hxf⟩ := exists_crossingChart hα hsα hβ hsβ h.crosses.1 mxa mxb
  obtain ⟨ey, hey, hye, hy0, hyf⟩ := exists_crossingChart hβ hsβ hγ hsγ h.crosses.2.1 myb myc
  obtain ⟨ev, hev, hve, hv0, hvf⟩ := exists_crossingChart hα hsα hγ hsγ h.crosses.2.2 mva mvc
  set re := CR.realSubspace m
  set im := imaginarySubspace m
  have hfr : m ≤ Module.finrank ℝ re := finrank_realSubspace.ge
  have hfi : m ≤ Module.finrank ℝ im := le_finrank_imaginarySubspace m
  have hd : IsTriangleData ![torus (range ∘ α), torus (range ∘ β), torus (range ∘ γ)]
      ![SymmetricProductSpace.mk xL, SymmetricProductSpace.mk yL, SymmetricProductSpace.mk vL]
      (stripForm (thinPart Ψ)) ![ex, ey, ev] ![![re, im, re], ![re, re, im], ![re, re, im]] := by
    refine ⟨StripDisc.continuousOn_stripForm _, contMDiffOn_stripForm_triangle hsm, ?_,
      fun a p hp => stripForm_mem_openEdge hW a hp, fun V hV => ?_, fun V hV => ?_, fun k => ?_,
      fun k => ?_, fun k => ?_, fun a => ?_, fun k a hne z hz => ?_, fun k a _ => ?_, ?_⟩
    · rw [StripDisc.stripForm_eq, map_zero, stripMap_zero_eq,
        StripDisc.diskExtension_apply (by simp : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1)]
      exact hW.2.1 _ rfl
    · obtain ⟨M, hM⟩ := StripDisc.exists_mapsTo_halfStrip_bot hW.isWhitneyDisk_union hV
      exact ⟨M, fun q hq hqM => by simpa using hM (x := (q.1, -q.2)) ⟨hq.1, le_neg.1 hqM⟩⟩
    · obtain ⟨M, hM⟩ := StripDisc.exists_mapsTo_halfStrip_top hW.isWhitneyDisk_union hV
      exact ⟨M, fun q hq hqM => hM ⟨hq.1, hqM⟩⟩
    · fin_cases k
      exacts [⟨contMDiffOn_of_mem_maximalAtlas hex, contMDiffOn_symm_of_mem_maximalAtlas hex⟩,
        ⟨contMDiffOn_of_mem_maximalAtlas hey, contMDiffOn_symm_of_mem_maximalAtlas hey⟩,
        ⟨contMDiffOn_of_mem_maximalAtlas hev, contMDiffOn_symm_of_mem_maximalAtlas hev⟩]
    · fin_cases k
      exacts [hxe, hye, hve]
    · fin_cases k
      exacts [hx0, hy0, hv0]
    · fin_cases a
      exacts [isFlattened_torus hα hsα, isFlattened_torus hβ hsβ, isFlattened_torus hγ hsγ]
    · fin_cases k <;> fin_cases a <;> first
        | exact absurd rfl hne
        | exact (hxf z hz).1 | exact (hxf z hz).2 | exact (hyf z hz).1 | exact (hyf z hz).2
        | exact (hvf z hz).1 | exact (hvf z hz).2
    · fin_cases k <;> fin_cases a <;> first | exact hfr | exact hfi
    · exact disjoint_real_imaginarySubspace m
  obtain ⟨A, hA, hAinj, hA₀, hA₁⟩ := GLUA.exists_rotation m
  obtain ⟨Ω, κ, Γ, F, O, R, δ, ε, hF, -⟩ := hd.exists_coordinates_top hA (fun s _ => hAinj s)
    (fun w hw => by rw [hA₁]; exact hw) (fun w hw => hA₀ w hw)
  obtain ⟨ρ, hρ, hc⟩ := hF.exists_chart hd
  obtain ⟨R₀, -, hc⟩ := hc ρ ⟨hρ, le_rfl⟩
  obtain ⟨Φ, Θ, W, P₀, hΦ, -, -, -, hread⟩ :=
    hc (R₀ + 1) (lt_add_one R₀) (δ / 2) ⟨half_pos hF.delta_pos, le_rfl⟩
  exact ⟨Φ, Θ, _, W, ρ, _, hΦ, hread⟩

end FloerTheory.BorderedUniqueness

end
