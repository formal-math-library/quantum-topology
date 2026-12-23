/-
The torus with the circles of a thin triple is admissible.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Jumps
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.PeriodicSplitting
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.TippedFamily
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ThinDiagram
import Canon.Lemmas.FurtherProofs.NeckTriangles.Loops.Regions

/-!
# Thin triples are admissible

The thin circle turns into the lower one off the disc at the puncture.  So the windings along these
two circles are the same, and every multi-periodic domain of the three circles is one of these two.
Its multiples are bounded above where it is not negative, so it vanishes if it is nowhere negative.

## Main results

* `FurtherProofs.NeckTriangles.homotopic_thinLower`: the two circles are homotopic.
* `FurtherProofs.NeckTriangles.isAdmissible_thinDiagram`: the thin triple is admissible.
-/

open Set Metric Topology Manifold3 HeegaardFloer FloerAnalysis FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis.Stab FloerAnalysis.OneHandle AngleTorus FloerNaturality FloerTheory.TorusTwist

/-- **The thin circle turns into the lower circle** off the disc at the puncture. -/
theorem homotopic_thinLower {X : Type*} [TopologicalSpace X] {g : AngleTorus → X}
    (hg : ContinuousOn g (torusCoordinates.coord 0).sourceᶜ) {h : ℝ} (hh : |h| ≤ 1)
    {γ γ' : C(Circle, X)} (hγ : ∀ t, γ t = g (torusLower t)) (hγ' : ∀ t, γ' t = g (thinLower h t)) :
    γ.Homotopic γ' := by
  have hc : Continuous fun p : unitInterval × Circle => thinLower (p.1 * h) p.2 :=
    AngleTorus.continuous_mk _root_.continuous_snd (Circle.exp.continuous.comp
      (((continuous_subtype_val.comp _root_.continuous_fst).mul continuous_const).mul
        (contDiff_profile.continuous.comp (Complex.continuous_re.comp
          (continuous_subtype_val.comp _root_.continuous_snd)))))
  refine ⟨{ toFun := fun p => g (thinLower (p.1 * h) p.2)
            continuous_toFun := hg.comp_continuous hc fun p =>
              thinLower_notMem_torusCoord_source ?_ p.2
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_ }⟩
  · rw [abs_mul, abs_of_nonneg p.1.2.1]
    exact mul_le_one₀ p.1.2.2 (abs_nonneg _) hh
  · rw [hγ]
    refine congrArg g (Prod.ext rfl ?_)
    show Circle.exp _ = 1
    simp
  · rw [hγ']
    simp

variable {h R : ℝ} {q : Fin 3 → ℂ}

/-- The first two circles of a thin triple have the same windings. -/
theorem windingSpan_thinDiagram (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R) :
    windingSpan (range (range ∘ (thinDiagram h0 h1 hq).curve 0)) =
      windingSpan (range (range ∘ (thinDiagram h0 h1 hq).curve 1)) := by
  have he := fun i => ((thinDiagram h0 h1 hq).curve_isSmoothEmbedding i 0).isEmbedding
  have hh := homotopic_thinLower (g := id) continuousOn_id (abs_le.2 ⟨by linarith, by linarith⟩)
    (γ := ⟨torusLower, (he 0).continuous⟩) (γ' := ⟨thinLower h, (he 1).continuous⟩) (fun _ => rfl)
    fun _ => rfl
  have key : ∀ {γ γ' : C(Circle, AngleTorus)}, IsEmbedding γ → IsEmbedding γ' → γ.Homotopic γ' →
      windingSpan (range (range ∘ fun _ : Fin 1 => γ)) ≤
        windingSpan (range (range ∘ fun _ : Fin 1 => γ')) := by
    intro γ γ' hγ hγ' hhom
    refine Submodule.span_le.2 ?_
    rintro _ ⟨δ, hδ, ⟨_, hr⟩, rfl⟩
    obtain ⟨ε, hε⟩ := exists_degree_eq_smul hδ hγ hr.symm
    rw [hε, LinearMap.ext (Bruschlinsky.degree_eq_of_homotopic hhom)]
    exact Submodule.smul_mem _ _ (degree_mem_windingSpan hγ' ⟨0, rfl⟩)
  exact (key (he 0) (he 1) hh).antisymm (key (he 1) (he 0) hh.symm)

/-- The first two circles of a thin triple meet. -/
theorem nonempty_generator_thinDiagram (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R) :
    Nonempty ((thinDiagram h0 h1 hq).Generator 0 1) :=
  ⟨pointDiffeo.symm (proj (-(Real.pi / 2) : ℝ)),
    mem_torus_iff_pointDiffeo.2 (by
      rw [pointDiffeo.apply_symm_apply]
      exact (proj_mem_thin (h := h) _).1 (by simp)),
    mem_torus_iff_pointDiffeo.2 (by
      rw [pointDiffeo.apply_symm_apply]
      exact (proj_mem_thin _).2.1 (by simp [thinHeight_eq_zero_iff]))⟩

/-- **A thin triple is admissible.** -/
theorem isAdmissible_thinDiagram (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R) :
    (thinDiagram h0 h1 hq).IsAdmissible := by
  set T := thinDiagram h0 h1 hq
  have hmark : ∀ i a, AngleTorus.proj (q a) ∉ range (thinTriple h i) := fun i a =>
    disjoint_left.1 ((thinCircles h0 h1 hq).markDiscs_disjoint i)
      (mem_image_of_mem _ (mem_iUnion.2 ⟨a, mem_closedBall_self
        (mul_nonneg zero_le_two hq.pos.le)⟩))
  have hpt : ∀ i, ∀ y ∈ (torusCoordinates.coord 0).source, y ∉ range (thinTriple h i) := by
    rintro i _ hy ⟨t, rfl⟩
    exact (thinCircles h0 h1 hq).isTorusSystem.notMem i t hy
  have hset : ∀ i, circleSet (T.curve i) = range (thinTriple h i) := fun i =>
    show ⋃ _ : Fin 1, range (thinTriple h i) = _ from iUnion_const _
  refine isAdmissible_of_nonneg fun φ hφ hpos => ?_
  obtain ⟨y⟩ := nonempty_generator_thinDiagram h0 h1 hq
  obtain ⟨P, P', hP, hP', hsum⟩ := exists_add_of_isMultiPeriodicDomain (D := T) (i := 2) (j := 0)
    (l := 1) rfl (by decide) (by decide) (by decide) (by decide)
    (windingSpan_thinDiagram h0 h1 hq) y hφ
  have hoff : ∀ {p}, p ∉ (⋃ i, circleSet (T.curve i)) ↔ ∀ i, p ∉ range (thinTriple h i) :=
    fun {p} => by simp only [hset, mem_iUnion, not_exists]
  have hw := fun i => hpt i _ (torusCoordinates.point_mem 0)
  -- the first part vanishes
  have hP0 : ∀ p ∉ ⋃ i, circleSet (T.curve i), φ p = P' p := fun p hp => by
    rw [hsum p hp, add_eq_right, ← hP.2.1 _ ⟨0, rfl⟩]
    have e : univ \ (circleSet (T.curve 2) ∪ circleSet (T.curve 0)) =
        (range (thinTriple h 0) ∪ range (thinTriple h 2))ᶜ := by
      rw [hset, hset, union_comm, compl_eq_univ_sdiff]
    have hp' := hoff.1 hp
    exact hP.1 _ (e ▸ not_or.2 ⟨hw 0, hw 2⟩) _
      (e ▸ (isPreconnected_compl_thinTriple h (i := 0) (by decide)).subset_connectedComponentIn
        (not_or.2 ⟨hw 0, hw 2⟩) subset_rfl (not_or.2 ⟨hp' 0, hp' 2⟩))
  have hval : ∀ a, φ (proj (q a)) = 0 := fun a => by
    have hφ0 : ∀ b, 0 ≤ P' (proj (q b)) := fun b =>
      hP0 _ (hoff.2 fun i => hmark i b) ▸ hpos _ (hoff.2 fun i => hmark i b)
    obtain ⟨π, c, hπ⟩ := PointedDiagram.exists_isDomain_add_of_isPeriodicDomain
      (D := T.pair 0 1 (by decide)) rfl y.2 (SpinAdmissible.isPeriodicDomain_add hP' hP')
    obtain ⟨μ, hμ, -⟩ := FloerAnalysis.TR.existsUnique_isMaslovIndex (D := T.pair 0 1 (by decide)) π
    have hy : y.1 = SymmetricProductSpace.mk fun _ => pointDiffeo y.1 :=
      pointDiffeo.injective (pointDiffeo_mk _).symm
    have h0' : P' (torusCoordinates.point 0) = 0 := hP'.2.1 _ ⟨0, rfl⟩
    have := (thinDiagram_disc h0 h1 hq (by decide) hy hy π hπ hμ).2 0 (fun b => by
      have := hφ0 b
      push_cast [h0']
      omega) a
    push_cast [h0'] at this
    rw [hP0 _ (hoff.2 fun i => hmark i a)]
    have := hφ0 a
    omega
  intro e he
  have he' := hoff.1 he
  have hcomp : ∀ p ∈ connectedComponentIn (⋃ i, range (thinTriple h i))ᶜ e, φ p = φ e :=
    fun p hp => by
    have hp' : p ∉ ⋃ i, circleSet (T.curve i) := hoff.2 fun i hi =>
      connectedComponentIn_subset _ _ hp (mem_iUnion.2 ⟨i, hi⟩)
    have e : univ \ (circleSet (T.curve 0) ∪ circleSet (T.curve 1)) =
        (range (thinTriple h 0) ∪ range (thinTriple h 1))ᶜ := by
      rw [hset, hset, compl_eq_univ_sdiff]
    rw [hP0 p hp', hP0 _ he]
    exact hP'.1 _ (e ▸ not_or.2 ⟨he' 0, he' 1⟩) _ (e ▸ connectedComponentIn_mono _
      (compl_subset_compl.2 (union_subset (subset_iUnion (fun i => range (thinTriple h i)) 0)
        (subset_iUnion (fun i => range (thinTriple h i)) 1))) hp)
  obtain ⟨p, hp, hpe⟩ | ⟨a, ha⟩ := (thinCircles h0 h1 hq).exists_mem_component e fun h' => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    exact he' i hi
  · rw [← hcomp (torusCoordinates.point 0) ?_]
    · exact (hφ 0).2.1 _ ⟨0, rfl⟩
    · have := (isPreconnected_coord_source torusCoordinates_target).subset_connectedComponentIn hp
        (F := (⋃ i, range (thinTriple h i))ᶜ) (fun y hy h' => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 h'
          exact hpt i y hy hi) (torusCoordinates.point_mem 0)
      exact (connectedComponentIn_eq hpe).symm ▸ this
  · exact (hcomp _ ha).symm.trans (hval a)

end FurtherProofs.NeckTriangles

end
