/-
Regular frozen families over the triangle are dense.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.FrozenFamilies
import Canon.Lemmas.FloerAnalysis.TRI.TriangleDensity

/-!
# Regularity among frozen families

Let the families be the complex structure over a closed set `W` of points of the triangle and on a
closed set `Cs` of tuples.  If every triangle takes, somewhere off the ends and off `W`, a value
off `Cs` and off the closure of `V`, the directions that vanish over `W` and on `Cs` still make
the parametrised equation onto, so with the inputs of generic regularity the frozen families
with regular triangles are dense among the frozen families.

## Main results

* `FloerAnalysis.isNullSingularAt_of_triangleFamily`: null singular parameters in any family.
* `FloerAnalysis.exists_finset_surjective_frozen`: the directions.
* `FloerAnalysis.exists_isGδ_dense_regular_frozenFamilySpace`: the residual set.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedMap puncturedDomain)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {a b c : Fin d → Set S} {B : Set S}
  {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
  {W : Set ℂ} {Cs : Set (SymmetricProductSpace S d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {x y v : SymmetricProductSpace S d}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}

omit [CompactSpace S] in
/-- Where a smooth family of families has an onto derivative at the section of a triangle of a
piece, its small singular parameters near this triangle are null. -/
theorem isNullSingularAt_of_triangleFamily (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfab : (torus a ∩ torus b).Finite) (hfbc : (torus b ∩ torus c).Finite)
    (hfac : (torus a ∩ torus c).Finite)
    (hcoef : HasTriangleCoefficients a b c B V g Jab Jbc Jac T)
    (hfred : HasTriangleFredholm a b c B V g Jab Jbc Jac T p)
    {piece : TriangleFamilySpace a b c B V g Jab Jbc Jac T →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hmem : ∀ K, ∀ w ∈ piece K, ∃ x y v,
      IsSmoothTriangle (torus a) (torus b) (torus c) K.1 x y v w)
    (hsec : HasNearbySections a b c B V g Jab Jbc Jac T p piece)
    (h : IsTriangleChart (torus a) (torus b) (torus c) x y v Φ Ψ V₀ W₀ ρ R) {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {F : EuclideanSpace ℝ (Fin m) → TriangleFamilySpace a b c B V g Jab Jbc Jac T}
    (hU : IsOpen U) (h0 : 0 ∈ U) (hFc : ContinuousAt F 0)
    (hsm : ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin m) × (ℂ × (Fin d → ℂ)) =>
        coefficients (fun _ => (F q.1).1 q.2.1) x₀ (0, q.2.2))
      (U ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hup : u ∈ piece (F 0))
    (hu : IsSmoothTriangle (torus a) (torus b) (torus c) (F 0).1 x y v u)
    {ξ : PuncturedSections d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hsurj : Function.Surjective (fderiv ℝ
      (puncturedMap (triangleLead Φ fun r => (F r).1) (triangleZero Φ fun r => (F r).1)) (0, ξ))) :
    TR.IsNullSingularAt piece (fun K => IsRegularPieceTriangle a b c p K.1) F u := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  obtain ⟨R', hsc⟩ := hcoef x y v Φ Ψ V₀ W₀ ρ R h U F hU hsm
  have hξD : ((0 : EuclideanSpace ℝ (Fin m)), ξ) ∈ puncturedDomain (p := p) U ρ :=
    ⟨h0, hξ.exists_norm_le⟩
  have hopen := Punctured.isOpen_puncturedDomain (d := d) (hC := isSpaced_zero) hp hp' hsc.isOpen ρ
  have hf := Punctured.contDiffOn_puncturedMap (hC := isSpaced_zero) hp hp' hsc
  -- both equations are differentiable at the sections of the domain
  have hdiff : ∀ q ∈ puncturedDomain (d := d) (p := p) (hC := isSpaced_zero) U ρ,
      DifferentiableAt ℝ (puncturedMap (hC := isSpaced_zero)
          (triangleLead Φ fun r => (F r).1) (triangleZero Φ fun r => (F r).1)) q ∧
        DifferentiableAt ℝ (puncturedMap (hC := isSpaced_zero)
          (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => (F q.1).1)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => (F q.1).1))
          ((0 : EuclideanSpace ℝ (Fin 0)), q.2) := by
    intro q hq
    obtain ⟨R₀, hab⟩ := hcoef.exists_const h (F q.1) 0
    have hq₀ : ((0 : EuclideanSpace ℝ (Fin 0)), q.2) ∈
        puncturedDomain (p := p) (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ := ⟨mem_univ _, hq.2⟩
    exact ⟨(hf.contDiffAt (hopen.mem_nhds hq)).differentiableAt (by simp),
      ((Punctured.contDiffOn_puncturedMap (p := p) hp hp' hab).contDiffAt
        ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds hq₀)).differentiableAt
          (by simp)⟩
  have : FiniteDimensional ℝ ((fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ fun r => (F r).1) (triangleZero Φ fun r => (F r).1)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m))
          (PuncturedSections d isSpaced_zero p))).ker := by
    rw [← fderiv_puncturedMap_const Φ (fun r => (F r).1) 0 (0 : EuclideanSpace ℝ (Fin 0)) ξ
      (hdiff _ hξD).1 (hdiff _ hξD).2]
    exact (hfred (F 0) x y v u hu Φ Ψ V₀ W₀ ρ R h ξ hξ).finite_ker
  obtain ⟨O, hO, hzO, hOD, hnull⟩ :=
    exists_nhds_null_singular_parameters volume hopen hf hξD hsurj
  obtain ⟨U₁, hU₁, O', hO', hsub⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds hzO)
  have ht : Tendsto (fun q : EuclideanSpace ℝ (Fin m) ×
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) => (F q.1, q.2))
      (𝓝 0 ×ˢ 𝓝 u) (𝓝 (F 0, u)) := by
    rw [nhds_prod_eq]
    exact hFc.tendsto.prodMap tendsto_id
  obtain ⟨s, hs, N, hN, hsubN⟩ := mem_prod_iff.1
    (ht.eventually (hsec (F 0) x y v u hup hu Φ Ψ V₀ W₀ ρ R h ξ hξ O' hO'))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hs hU₁)
  refine ⟨_, inter_mem hN (eventually_vertices_eq hfab hfbc hfac hu.1), δ, hδ,
    measure_mono_null ?_ hnull⟩
  rintro r ⟨hr, w, ⟨hwp, hwN, hwv⟩, hnot⟩
  obtain ⟨x', y', v', hw⟩ := hmem _ w hwp
  obtain ⟨rfl, rfl, rfl⟩ := hwv x' y' v' hw.1
  obtain ⟨hrs, hrU⟩ := hball (mem_ball_zero_iff.2 hr)
  obtain ⟨η, hη, hwη, hzero⟩ := hsubN (mk_mem_prod hrs hwN) hwp hw
  have hmemO : (r, η) ∈ O := hsub ⟨hrU, hη⟩
  have hz : puncturedMap (triangleLead Φ fun r => (F r).1) (triangleZero Φ fun r => (F r).1)
      (r, η) = 0 :=
    (puncturedMap_const Φ (fun r => (F r).1) r (0 : EuclideanSpace ℝ (Fin 0)) η).symm.trans hzero
  exact ⟨(r, η), ⟨hmemO, hz, fun hs' => hnot ⟨x', y', v', hw.1, isRegularTriangle_of_family h hwη
    (J := fun r => (F r).1) ⟨hz, hs'⟩ (hdiff _ (hOD hmemO)).1 (hdiff _ (hOD hmemO)).2⟩⟩, rfl⟩

/-- Near a triangle with a value off `Cs` and the closure of `V` at a point off the ends and off
`W`, finitely many directions that vanish over `W` and on `Cs` give, at the sections of the
triangles of the piece of the same family, an onto derivative in every family in directions
containing them. -/
theorem exists_finset_surjective_frozen (hp : 2 < p) (hp' : p ≠ ⊤)
    (htriple : torus a ∩ torus b ∩ torus c = ∅) (hW : IsClosed W) (hCs : IsClosed Cs)
    (hcoef : HasTriangleCoefficients a b c B V g Jab Jbc Jac T)
    (hfred : HasTriangleFredholm a b c B V g Jab Jbc Jac T p)
    {piece : TriangleFamilySpace a b c B V g Jab Jbc Jac T →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hsec : HasNearbySections a b c B V g Jab Jbc Jac T p piece)
    (h : IsTriangleChart (torus a) (torus b) (torus c) x y v Φ Ψ V₀ W₀ ρ R)
    {J : TriangleFamilySpace a b c B V g Jab Jbc Jac T}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hup : u ∈ piece J)
    (hu : IsSmoothTriangle (torus a) (torus b) (torus c) J.1 x y v u)
    (hfree : ∃ z ∈ closedBall (0 : ℂ) 1, z ∈ offEnds T ∧ z ∉ W ∧
      diskExtension u z ∉ closure V ∪ Cs)
    {ξ₀ : PuncturedSections d isSpaced_zero p}
    (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u) :
    ∃ Ys : Finset {Y : TriangleDirection V T //
        (∀ z ∈ W, Y.cutoff z = 0) ∧ ∀ x ∈ Cs, Y.field 0 x = 0},
      ∀ᶠ w in 𝓝 u, w ∈ piece J →
        IsSmoothTriangle (torus a) (torus b) (torus c) J.1 x y v w →
          ∃ ξ : PuncturedSections d isSpaced_zero p, IsTriangleSection Φ ρ (Punctured.rep ξ) w ∧
            ∀ {m : ℕ} (Y : Fin m → {Y : TriangleDirection V T //
                (∀ z ∈ W, Y.cutoff z = 0) ∧ ∀ x ∈ Cs, Y.field 0 x = 0}), ↑Ys ⊆ range Y →
              Function.Surjective (fderiv ℝ (puncturedMap
                (triangleLead Φ fun r => (triangleDirectionFamily J (fun i => (Y i).1) r).1)
                (triangleZero Φ fun r => (triangleDirectionFamily J (fun i => (Y i).1) r).1))
                (0, ξ)) := by
  classical
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨hJs, hJn, -⟩ := J.2
  have hballP : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩
  have hf := hu.2.1.mono hballP
  set C' := closure V ∪ Cs with hC'def
  have hC' : IsClosed C' := isClosed_closure.union hCs
  -- an open set of the disc off the ends and off `W` with values off `C'`
  obtain ⟨O₁, hO₁, hOeq⟩ :=
    continuousOn_iff'.1 (StripDisc.continuousOn_diskExtension (u := u)) C'ᶜ hC'.isOpen_compl
  obtain ⟨z₀, hz₀, hz₀T, hz₀W, hz₀C⟩ := hfree
  obtain ⟨z₁, ⟨⟨hz₁O, hz₁T⟩, hz₁W⟩, hz₁⟩ : ((O₁ ∩ offEnds T ∩ Wᶜ) ∩ ball (0 : ℂ) 1).Nonempty :=
    mem_closure_iff.1 (show z₀ ∈ closure (ball (0 : ℂ) 1) by rwa [closure_ball _ one_ne_zero]) _
      ((hO₁.inter (isOpen_offEnds T)).inter hW.isOpen_compl)
      ⟨⟨(hOeq.subset ⟨hz₀C, hz₀⟩).1, hz₀T⟩, hz₀W⟩
  obtain ⟨R₀, hab⟩ := hcoef.exists_const h J 0
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace S d)
      (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q), J.1 z q (J.1 z q w) = -w :=
    fun z hz q w => (hJn z (hballP hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ q w
  obtain ⟨r, hr, hle⟩ := hξ₀.exists_norm_le
  have hV : ∀ q ∈ openStrip, (q, Punctured.rep ξ₀ q) ∈ V₀ := fun q hq =>
    (h.rep_mem_source hξ₀ hq).2
  obtain ⟨m₀, ψ, Z, hZs, hZ0, hψs, hψI, hψc, hψO, hm, hspan⟩ :=
    exists_polygon_directions_span hp hp' (hJs.mono (prod_mono hballP Subset.rfl)) hsq hf hu.2.2
      (exists_ne_on_ball (exists_ne_of_isWhitneyTriangle htriple hu.1))
      (O := ball (0 : ℂ) 1 ∩ (offEnds T ∩ Wᶜ) ∩ diskExtension u ⁻¹' C'ᶜ)
      ((hf.continuousOn.mono inter_subset_left).isOpen_inter_preimage
        (isOpen_ball.inter ((isOpen_offEnds T).inter hW.isOpen_compl)) hC'.isOpen_compl)
      ⟨z₁, ⟨hz₁, hz₁T, hz₁W⟩,
        (hOeq.superset ⟨hz₁O, ball_subset_closedBall hz₁⟩).1⟩
      (fun z hz => hz.1.1) hC' (fun z hz => hz.2)
      (fun q hq => h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds (hV q hq)))
      (fun q hq => h.isInvertible _ (hV q hq))
      (fun q hq => ((hξ₀.2 q (openStrip_subset_triangleStrip hq)).symm.trans
        (congrFun (stripForm_eq_cornerForm u) q)))
      (h.contDiffOn_rep hξ₀ (contMDiffOn_stripForm_openStrip hf)) ⟨r, hr, hle⟩ hab
      (hfred J x y v u hu Φ Ψ V₀ W₀ ρ R h ξ₀ hξ₀)
  revert hm hspan
  rw [← stripForm_eq_cornerForm u]
  intro hm hspan
  have hψball : ∀ i, tsupport (ψ i) ⊆ puncturedTriangle := fun i z hz => hballP (hψO i hz).1.1
  set Y₀ : Fin m₀ → {Y : TriangleDirection V T //
      (∀ z ∈ W, Y.cutoff z = 0) ∧ ∀ x ∈ Cs, Y.field 0 x = 0} := fun i =>
    ⟨⟨ψ i, Z i, hZs i, fun q hq => hZ0 i q (Or.inl (subset_closure hq)), hψs i, hψI i, hψc i,
        hψball i, fun z _ hend => image_eq_zero_of_notMem_tsupport fun hm =>
          notMem_ends_of_offEnds (hψO i hm).1.2.1 hend⟩,
      fun z hz => image_eq_zero_of_notMem_tsupport fun hm => (hψO i hm).1.2.2 hz,
      fun q hq => hZ0 i q (Or.inr hq)⟩
  obtain ⟨-, h0, hJ, -, -, hder⟩ := triangleDirectionFamily_spec J fun i => (Y₀ i).1
  obtain ⟨R', hsc⟩ := exists_isPuncturedCoeff_directionFamily hcoef h J fun i => (Y₀ i).1
  have hsurj := surjective_fderiv_triangleFamily hp hp' hf h hξ₀ hab
    (ψ' := fun i => (Y₀ i).1.cutoff) (Y' := fun i => (Y₀ i).1.field) (fun i => ⟨i, rfl, rfl⟩)
    hm hspan h0 (congrArg Subtype.val hJ) hsc hder
  set f₀ := puncturedMap (hC := isSpaced_zero) (p := p)
    (triangleLead Φ fun r => (triangleDirectionFamily J (fun i => (Y₀ i).1) r).1)
    (triangleZero Φ fun r => (triangleDirectionFamily J (fun i => (Y₀ i).1) r).1)
  have hopen := Punctured.isOpen_puncturedDomain (d := d) (hC := isSpaced_zero) hp hp' hsc.isOpen ρ
  have hmem₀ : ((0 : EuclideanSpace ℝ (Fin m₀)), ξ₀) ∈ puncturedDomain (p := p)
      (triangleDirectionDomain J fun i => (Y₀ i).1) ρ := ⟨h0, hξ₀.exists_norm_le⟩
  have hι : ContinuousAt (fun ξ : PuncturedSections d isSpaced_zero p =>
      ((0 : EuclideanSpace ℝ (Fin m₀)), ξ)) ξ₀ :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hfd : ContinuousAt (fun ξ => fderiv ℝ f₀ (0, ξ)) ξ₀ :=
    (((Punctured.contDiffOn_puncturedMap hp hp' hsc).continuousOn_fderiv_of_isOpen hopen
      (by simp)).continuousAt (hopen.mem_nhds hmem₀)).comp_of_eq hι rfl
  have := finiteDimensional_ker_slice_triangleDirectionFamily hp hp' hcoef hfred h hu hξ₀
    fun i => (Y₀ i).1
  have := finiteDimensional_ker_of_comp_inr (fderiv ℝ f₀ (0, ξ₀))
  have hO : ∀ᶠ ξ in 𝓝 ξ₀, Function.Surjective (fderiv ℝ f₀ (0, ξ)) :=
    hfd.eventually (eventually_surjective_of_closedComplemented hsurj
      (Submodule.ClosedComplemented.of_finiteDimensional _))
  have hnear := hsec J x y v u hup hu Φ Ψ V₀ W₀ ρ R h ξ₀ hξ₀ _ hO
  rw [nhds_prod_eq] at hnear
  refine ⟨Finset.univ.image Y₀, hnear.curry.self_of_nhds.mono fun w hw hwp hwt => ?_⟩
  obtain ⟨ξ, hξO, hξ, -⟩ := hw hwp hwt
  exact ⟨ξ, hξ, fun {m} Y hY => surjective_fderiv_triangleDirectionFamily_of_subset hp hp' hcoef
    h J (fun i => (hY (Finset.mem_image_of_mem Y₀ (Finset.mem_univ i))).imp fun j hj =>
      congrArg Subtype.val hj) hξ.exists_norm_le hξO⟩

/-- **Regular frozen families are generic.**  With the inputs of generic regularity, when every
triangle has a value off `Cs` and the closure of `V` at a point off the ends and off `W`, the
frozen families all whose triangles in all pieces are regular contain a dense `G_δ` set. -/
theorem exists_isGδ_dense_regular_frozenFamilySpace
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfab : (torus a ∩ torus b).Finite) (hfbc : (torus b ∩ torus c).Finite)
    (hfac : (torus a ∩ torus c).Finite) (htriple : torus a ∩ torus b ∩ torus c = ∅)
    (hW : IsClosed W) (hCs : IsClosed Cs)
    (hcharts : HasTriangleCharts a b c B V g Jab Jbc Jac T p)
    (hcoef : HasTriangleCoefficients a b c B V g Jab Jbc Jac T)
    (hfred : HasTriangleFredholm a b c B V g Jab Jbc Jac T p)
    {pieces : ℕ → TriangleFamilySpace a b c B V g Jab Jbc Jac T →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hmem : ∀ k K, ∀ w ∈ pieces k K, ∃ x y v,
      IsSmoothTriangle (torus a) (torus b) (torus c) K.1 x y v w)
    (hsec : ∀ k, HasNearbySections a b c B V g Jab Jbc Jac T p (pieces k))
    (hcpt : ∀ k, TR.IsSeqCompactFamily (pieces k))
    (hopen : ∀ k, TR.IsRegularityOpen (pieces k) fun K => IsRegularPieceTriangle a b c p K.1)
    (hfree : ∀ k, ∀ K : FrozenFamilySpace a b c B V g Jab Jbc Jac T W Cs, ∀ u ∈ pieces k K.1,
      ∃ z ∈ closedBall (0 : ℂ) 1, z ∈ offEnds T ∧ z ∉ W ∧
        diskExtension u z ∉ closure V ∪ Cs) :
    ∃ G : Set (FrozenFamilySpace a b c B V g Jab Jbc Jac T W Cs), IsGδ G ∧ Dense G ∧
      ∀ K ∈ G, ∀ k, ∀ u ∈ pieces k K.1, IsRegularPieceTriangle a b c p K.1.1 u := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology (SymmetricProductSpace S d) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) _
  have := baireSpace_frozenFamilySpace (Jab := Jab) (Jbc := Jbc) (Jac := Jac) (T := T)
    (W := W) (Cs := Cs) hdab hdbc
  have := firstCountableTopology_frozenFamilySpace (Jab := Jab) (Jbc := Jbc) (Jac := Jac)
    (T := T) (W := W) (Cs := Cs) hdab hdbc
  have hval : Continuous fun K : FrozenFamilySpace a b c B V g Jab Jbc Jac T W Cs => K.1 :=
    continuous_subtype_val
  choose U F hU h0 hF0 hFc hsm hder using
    fun (J : FrozenFamilySpace a b c B V g Jab Jbc Jac T W Cs) {m : ℕ}
      (y : Fin m → {Y : TriangleDirection V T //
        (∀ z ∈ W, Y.cutoff z = 0) ∧ ∀ x ∈ Cs, Y.field 0 x = 0}) =>
      exists_frozenDirectionFamily hdab hdbc J y
  obtain ⟨G, hGδ, hGd, hG⟩ := TR.exists_isGδ_dense_regular
    (pieces := fun k K => pieces k K.1) (Reg := fun K => IsRegularPieceTriangle a b c p K.1.1)
    F (fun J _ y => hF0 J y) (fun J _ y => hFc J y)
    (fun k J J₀ hlim => hcpt k (fun n => (J n).1) J₀.1 ((hval.tendsto J₀).comp hlim))
    (fun k J J₀ hlim => hopen k (fun n => (J n).1) J₀.1 ((hval.tendsto J₀).comp hlim))
    fun k J u hu => by
      obtain ⟨x, y, v, hd⟩ := hmem k J.1 u hu
      obtain ⟨Φ, Ψ, V₀, W₀, ρ, R, h, ξ₀, hξ₀⟩ := hcharts J.1 x y v u hd
      obtain ⟨Ys, hev⟩ := exists_finset_surjective_frozen hp hp' htriple hW hCs hcoef hfred
        (hsec k) h hu hd (hfree k J u hu) hξ₀
      refine ⟨Ys, _, hev.and (eventually_vertices_eq hfab hfbc hfac hd.1),
        fun {m} Y hY w hw => ?_⟩
      obtain ⟨hwp, hsurj, hends⟩ := hw
      obtain ⟨x', y', v', hdw⟩ := hmem k J.1 w hwp
      obtain ⟨rfl, rfl, rfl⟩ := hends x' y' v' hdw.1
      obtain ⟨ξ, hξ, hs⟩ := hsurj hwp hdw
      have hJ0 : (F J Y 0).1 = J.1 := congrArg Subtype.val (hF0 J Y)
      obtain ⟨-, hd0, hdJ, -, -, hdder⟩ := triangleDirectionFamily_spec J.1 fun i => (Y i).1
      obtain ⟨R₁, hc₁⟩ := exists_isPuncturedCoeff_directionFamily hcoef h J.1 fun i => (Y i).1
      obtain ⟨R₂, hc₂⟩ := hcoef x' y' v' Φ Ψ V₀ W₀ ρ R h (U J Y) (fun r => (F J Y r).1)
        (hU J Y) (hsm J Y)
      have hsF : Function.Surjective (fderiv ℝ (puncturedMap
          (triangleLead Φ fun r => (F J Y r).1.1) (triangleZero Φ fun r => (F J Y r).1.1))
            ((0 : EuclideanSpace ℝ (Fin m)), ξ)) := by
        refine surjective_fderiv_puncturedMap_of_covering hp hp' hc₁ hc₂ hd0 (h0 J Y)
          (by rw [hdJ, hJ0]) id (fun r z hz q => ?_) hξ.exists_norm_le (hs Y hY)
        have hzq : (z, extChartAt 𝓘(ℝ, Fin d → ℂ) q q) ∈
            puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) q).target :=
          ⟨⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩,
            mem_extChartAt_target q⟩
        have hself : ∀ K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
            GLUB.flatPath K 0 q =
              coefficients K q ((0 : ℝ), extChartAt 𝓘(ℝ, Fin d → ℂ) q q) :=
          fun K => (coefficients_self K 0 q).symm
        exact ⟨_, (hdder q _ hzq r).congr_of_eventuallyEq (Eventually.of_forall fun t => hself _),
          (hder J Y q _ hzq r).congr_of_eventuallyEq (Eventually.of_forall fun t => hself _)⟩
      obtain ⟨N, hN, δ, hδ, hnull⟩ := isNullSingularAt_of_triangleFamily hp hp' hfab hfbc hfac
        hcoef hfred (hmem k) (hsec k) h (F := fun r => (F J Y r).1) (hU J Y) (h0 J Y)
        (hval.continuousAt.comp (hFc J Y)) (hsm J Y) (hJ0.symm ▸ hwp) (hJ0.symm ▸ hdw) hξ hsF
      exact ⟨N, hN, δ, hδ, hnull⟩
  exact ⟨G, hGδ, hGd, hG⟩

end FloerAnalysis
