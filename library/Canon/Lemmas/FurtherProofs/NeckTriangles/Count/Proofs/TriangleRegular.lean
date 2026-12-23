/-
The regularity of the triangles of a long neck.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.GeneratorFactor
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.PairChart
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.ProductTriangle
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.TorusTriangles
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.Triangles
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkCutoffs

/-!
# Regular triangles of a long neck

A triangle of a long neck that is the pair of a regular triangle of the surface and a regular
triangle of the torus is regular: near it the structures are products, as the structure of the
surface is the complex structure when the triangle of the torus is near a marked point.

## Main results

* `FurtherProofs.NeckTriangles.hasFamilyCoefficients`: families have coefficients.
* `FurtherProofs.NeckTriangles.IsNeckTriple.exists_product`: the structures near a pair.
* `FurtherProofs.NeckTriangles.IsNeckTriple.isRegularTriangle_pair`: regular pairs.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerTheory.TorusTwist

/-- A family over the triangle has coefficients in the chart families. -/
theorem hasFamilyCoefficients {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
    (hij : i ≠ j) (hjl : j ≠ l)
    {P₁ P₂ P₃ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {τ : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric P₁ P₂ P₃ τ K) (x y v : SymmetricProductSpace D.Surface D.d) :
    HasFamilyCoefficients K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v :=
  fun _ _ _ _ _ _ h => (Δ.hasTriangleCoefficients hij hjl P₁ P₂ P₃ τ).exists_const h ⟨K, hK⟩ 0

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {ρ t : ℝ} {χ : AngleTorus → ℝ} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  {F : OpenPartialHomeomorph
    (SymmetricProductSpace D.Surface D.d × SymmetricProductSpace AngleTorus 1)
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hsrc : ∀ q, q ∈ F.source ↔ sumTuple q.1 (pointDiffeo q.2) ∈ Θ.source)
  (hval : ∀ q, F q = Θ (sumTuple q.1 (pointDiffeo q.2)))
include h hsrc

include hval in
/-- The map on pairs carries the pairs of points of the tori to the points of the tori. -/
theorem IsNeckTriple.apply_pair_mem_torus_iff (i : Fin 3)
    {q : SymmetricProductSpace D.Surface D.d × SymmetricProductSpace AngleTorus 1}
    (hq : q ∈ F.source) :
    F q ∈ torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i) ↔
      q.1 ∈ torus (range ∘ D.curve i) ∧ q.2 ∈ torus fun _ : Fin 1 => range (T.circle i) := by
  rw [hval]
  exact (h.apply_mem_torus_iff ((hsrc q).1 hq) i).trans (and_congr_right'
    (mem_torus_iff_pointDiffeo (γ := fun _ => range (T.circle i))).symm)

variable {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
  {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hu : IsPairDisc Θ u e u')
include hu

/-- **Near a pair** of a map to the surface and one to the torus the structures of families of a
long neck are products. -/
theorem IsNeckTriple.exists_product (hρ : ρ < 2 * T.radius) {G : D.FamilyOn}
    {G' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
    (hG : IsNeckFamily S C O t χ c hc hdis β Δ' Θ e G G')
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hw : ∀ z, w z = pointDiffeo.symm (e z))
    (hJF : ∀ (χ : AngleTorus → ℝ)
      (J : ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
      (J' : ∀ y : SymmetricProductSpace (ModelSurface c) (D.d + 1),
        TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) y),
      (∀ y ∈ Θ.source, ∀ v : Fin (D.d + 1) → ℂ,
        mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ y (sumStructure χ J y v) =
          J' (Θ y) (mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ y v)) →
      ∀ q ∈ F.source, ∀ (v : Fin D.d → ℂ) (τ : Fin 1 → ℂ),
        J' (F q) (mfderiv ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) F q
            ((v, τ) : (Fin D.d → ℂ) × (Fin 1 → ℂ))) =
          mfderiv ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) F q
            ((Scaling.scaleToI (χ (pointDiffeo q.2)) (Scaling.modelMap (J q.1)) v,
              Complex.I • τ) : (Fin D.d → ℂ) × (Fin 1 → ℂ))) :
    ∃ U : Set (ℂ × SymmetricProductSpace D.Surface D.d × SymmetricProductSpace AngleTorus 1),
      IsOpen U ∧ (∀ z : closedBall (0 : ℂ) 1, ((z : ℂ), u z, w z) ∈ U) ∧
      (∀ q ∈ U, q.2 ∈ F.source) ∧
      ∀ z ∈ puncturedTriangle, ∀ q, (z, q) ∈ U → ∀ (α : Fin D.d → ℂ) (τ : Fin 1 → ℂ),
        G' z (F q) (mfderiv ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) F q
            ((α, τ) : (Fin D.d → ℂ) × (Fin 1 → ℂ))) =
          mfderiv ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) F q
            ((G z q.1 α, Complex.I • τ) : (Fin D.d → ℂ) × (Fin 1 → ℂ)) := by
  have hpw : ∀ z, pointDiffeo (w z) = e z := fun z => by rw [hw, pointDiffeo.apply_symm_apply]
  -- the triangle of the torus is off the marked points, or the family is the complex structure
  set N := crossNbhd (3 / 2) \ markDiscs T.mark ρ
  have hN : IsOpen N := (isOpen_crossNbhd _).sdiff (isCompact_markDiscs _ _).isClosed
  set M : Set AngleTorus := AngleTorus.proj '' ⋃ i, ball (T.mark i) (2 * T.radius)
  have hM : IsOpen M := isOpenMap_proj _ (isOpen_iUnion fun i => isOpen_ball)
  obtain ⟨Z, hZ, hZe⟩ := isOpen_induced_iff.1 (hM.preimage e.continuous)
  refine ⟨{q | q.2 ∈ F.source ∧ (pointDiffeo q.2.2 ∈ N ∨ q.1 ∈ Z)},
    (F.open_source.preimage continuous_snd).inter ((hN.preimage (pointDiffeo.continuous.comp
      (continuous_snd.comp continuous_snd))).union (hZ.preimage continuous_fst)), fun z => ?_,
    fun q hq => hq.1, fun z hz q hq α τ => ?_⟩
  · refine ⟨(hsrc _).2 (by rw [hpw]; exact hu.mem_source z), ?_⟩
    by_cases hm : e z ∈ markDiscs T.mark ρ
    · have hz : z ∈ Subtype.val ⁻¹' Z := hZe ▸ image_mono (iUnion_mono fun i =>
        closedBall_subset_ball hρ) hm
      exact Or.inr hz
    · refine Or.inl ?_
      rw [hpw]
      exact ⟨crossNbhd_mono (by norm_num) (h.mem_crossNbhd (hu.mem_source z)), hm⟩
  · refine (hJF χ _ _ (hG.isMarkedStructure z hz).intertwines _ hq.1 α τ).trans (congrArg (fun a =>
      mfderiv ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) F q
        ((a, Complex.I • τ) : (Fin D.d → ℂ) × (Fin 1 → ℂ))) ?_)
    refine DFunLike.congr_fun (f := Scaling.scaleToI _ (Scaling.modelMap (G z q.1))) ?_ α
    rcases hq.2 with hN | hz'
    · obtain ⟨h₁, h₂⟩ := isUnit_of_isNearlySymmetricPathFor Δ (hG.isNearlySymmetric z hz)
        (left_mem_Icc.2 zero_le_one) q.1
      rw [h.cutoff_eq_one _ hN.1 hN.2]
      exact Scaling.scaleToI_one h₁ h₂
    · have hm : e ⟨z, hz.1⟩ ∈ M := (hZe ▸ hz' : (⟨z, hz.1⟩ : closedBall (0 : ℂ) 1) ∈ e ⁻¹' M)
      have hI : Scaling.modelMap (G z q.1) = Scaling.mulI (Fin D.d → ℂ) :=
        ContinuousLinearMap.ext (hG.eq_I ⟨z, hz.1⟩ (image_mono (iUnion_mono fun i =>
          ball_subset_closedBall) hm) q.1)
      exact (congrArg _ hI).trans ((Scaling.scaleToI_mulI _).trans hI.symm)

omit hsrc

/-- **A pair of regular triangles** of the surface and of the torus is a regular triangle of a long
neck. -/
theorem IsNeckTriple.isRegularTriangle_pair {p : ℝ≥0∞} [Fact (1 ≤ p)] (hρ : ρ < 2 * T.radius)
    (hp : 2 < p) (hp' : p ≠ ⊤) (he : T.IsTriangle e)
    {x y v : SymmetricProductSpace D.Surface D.d} {a b r : AngleTorus}
    (hreg : IsRegularTriangle p K (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))
      (torus (range ∘ D.curve 2)) x y v u)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hw : ∀ z, w z = pointDiffeo.symm (e z))
    (hregT : IsRegularTriangle p
      (fun _ => complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1))
      (torus fun _ : Fin 1 => range (T.circle 0)) (torus fun _ : Fin 1 => range (T.circle 1))
      (torus fun _ : Fin 1 => range (T.circle 2)) (pointDiffeo.symm a) (pointDiffeo.symm b)
      (pointDiffeo.symm r) w) :
    IsRegularTriangle p K'
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2))
      (Θ (sumTuple x a)) (Θ (sumTuple y b)) (Θ (sumTuple v r)) u' := by
  set T₁ := torusMultiDiagram (by norm_num) T.isTorusSystem
  obtain ⟨Δ₁⟩ := T₁.nonempty_multiAnalyticData
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    compactSpace_symmetricProduct (D.pair 0 1 (by decide))
  have : SecondCountableTopology (SymmetricProductSpace D.Surface D.d) :=
    secondCountableTopology_symmetricProduct (D.pair 0 1 (by decide))
  have : CompactSpace (SymmetricProductSpace AngleTorus 1) :=
    compactSpace_symmetricProduct (T₁.pair 0 1 (by decide))
  have : SecondCountableTopology (SymmetricProductSpace AngleTorus 1) :=
    secondCountableTopology_symmetricProduct (T₁.pair 0 1 (by decide))
  obtain ⟨F, hsrc, hval, hF, hF', hJF⟩ := exists_pairChart h.contMDiffOn h.contMDiffOn_symm
  obtain ⟨-, τ, -, hK⟩ := S.regular_family
  obtain ⟨τ', -, hK'⟩ := h.family
  have htorus := fun i q (hq : q ∈ F.source) => h.apply_pair_mem_torus_iff hsrc hval i hq
  obtain ⟨U, hU, huU, hUF, hJU⟩ := h.exists_product hsrc hu hρ (h.isNeckFamily he) hw hJF
  have key := isRegularTriangle_prod hp hp' hF hF' (htorus 0) (htorus 1) (htorus 2) hreg hregT hU
    huU hUF (hasFamilyCoefficients Δ (by decide) (by decide) hK x y v)
    (hasFamilyCoefficients Δ₁ (i := 0) (j := 1) (l := 2) (by decide) (by decide)
      (Δ₁.isTriangleFamily_complexStructure 0 1 2) _ _ _)
    (hasFamilyCoefficients Δ' (by decide) (by decide) hK' _ _ _) hJU (u := u') fun z => by
      rw [hval, hw, pointDiffeo.apply_symm_apply, hu.apply]
  simp only [hval, pointDiffeo.apply_symm_apply] at key
  exact key

end FurtherProofs.NeckTriangles

end
