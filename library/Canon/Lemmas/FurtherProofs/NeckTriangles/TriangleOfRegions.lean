/-
A map of the disc that solves the equations of a triangle in three regions is a triangle.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.CoreLimit

/-!
# A triangle from solutions in three regions

The punctured strip away from the puncture, with the two boundary conditions of each of its two
domains, and the part of the chart at `-1` before some time cover the triangle.  A map of the disc
that solves the equation of a family over the triangle in these regions with finite Dirichlet
integral has limits at the three vertices and is a holomorphic triangle.  If maps of the disc
converge in each region, off finitely many points, to continuous maps, these fit together to one
map of the disc.

## Main results

* `FurtherProofs.NeckTriangles.exists_triangle_of_cornerForm`: the triangle.
* `FurtherProofs.NeckTriangles.exists_map_of_limits`: the limits in the regions fit together.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FamilySpace (Family)

/-- Points near the puncture are not the middle of the other edge. -/
theorem ne_one_zero_of_dist_le {ε : ℝ} (hε1 : ε < 1) {p : ℝ × ℝ} (hd : dist p 0 ≤ ε) :
    p ≠ (1, 0) := fun h => by
  rw [h, Prod.dist_eq] at hd
  norm_num at hd
  linarith

set_option maxHeartbeats 800000 in
/-- **One map.**  Continuous maps on the three regions to which maps of the disc converge there, off
finitely many points, are the forms of one map of the disc. -/
theorem exists_map_of_limits {W : Type*} [NormedAddCommGroup W] {X : Type*} [TopologicalSpace X]
    {e : X → W} (hec : Continuous e) (hinj : Function.Injective e) {f : ℕ → ℂ → X} {c ε : ℝ}
    (hc : 0 < c) {w₁ w₂ w₃ : ℝ × ℝ → X} {B₁ B₂ B₃ : Set (ℝ × ℝ)} (hB₁ : B₁.Finite) (hB₂ : B₂.Finite)
    (hB₃ : B₃.Finite)
    (hw₁ : ContinuousOn w₁ ((lowerDomain ∩ {p | ε < dist p 0}) ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hw₂ : ContinuousOn w₂ ({p | p.2 < -c} ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hw₃ : ContinuousOn w₃ ((upperDomain ∩ {p | ε < dist p 0}) ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hl₁ : ∀ z ∈ ((lowerDomain ∩ {p | ε < dist p 0}) ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B₁,
      Tendsto (fun n => e (cornerForm 1 (f n) z)) atTop (𝓝 (e (w₁ z))))
    (hl₂ : ∀ z ∈ ({p | p.2 < -c} ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B₂,
      Tendsto (fun n => e (cornerForm (-I) (f n) z)) atTop (𝓝 (e (w₂ z))))
    (hl₃ : ∀ z ∈ ((upperDomain ∩ {p | ε < dist p 0}) ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B₃,
      Tendsto (fun n => e (cornerForm 1 (f n) z)) atTop (𝓝 (e (w₃ z)))) :
    ∃ g : ℂ → X,
      EqOn (cornerForm 1 g) w₁ ((lowerDomain ∩ {p | ε < dist p 0}) ∩ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      EqOn (cornerForm (-I) g) w₂ ({p | p.2 < -c} ∩ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      EqOn (cornerForm 1 g) w₃ ((upperDomain ∩ {p | ε < dist p 0}) ∩ Icc (0 : ℝ) 1 ×ˢ univ) := by
  classical
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set D₁ := lowerDomain ∩ {p : ℝ × ℝ | ε < dist p 0} with hD₁
  set D₂ := {p : ℝ × ℝ | p.2 < -c} with hD₂
  set D₃ := upperDomain ∩ {p : ℝ × ℝ | ε < dist p 0} with hD₃
  have hO : IsOpen {p : ℝ × ℝ | ε < dist p 0} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hD₁o : IsOpen D₁ := isOpen_lowerDomain.inter hO
  have hD₂o : IsOpen D₂ := isOpen_lt continuous_snd continuous_const
  have hD₃o : IsOpen D₃ := isOpen_upperDomain.inter hO
  have hD₂c : D₂ ⊆ cornerDomain := fun p (hp : p.2 < -c) => show p.2 < 0 by linarith
  have h31 : EqOn (e ∘ w₃) (e ∘ w₁) ((D₃ ∩ D₁) ∩ S) := by
    refine eqOn_of_tendsto_off_finite (f := fun n => e ∘ cornerForm 1 (f n)) (hD₃o.inter hD₁o)
      (hec.comp_continuousOn (hw₃.mono (inter_subset_inter_left _ inter_subset_left)))
      (hec.comp_continuousOn (hw₁.mono (inter_subset_inter_left _ inter_subset_right)))
      (hB₃.union hB₁) (fun z hz => hl₃ z ⟨⟨hz.1.1.1, hz.1.2⟩, fun h => hz.2 (Or.inl h)⟩)
      (fun z hz => hl₁ z ⟨⟨hz.1.1.2, hz.1.2⟩, fun h => hz.2 (Or.inr h)⟩)
  -- the map of the punctured strip
  set k : ℝ × ℝ → X := fun p =>
    if ε < dist p 0 then (if p ∈ upperDomain then w₃ p else w₁ p) else w₂ (turnCoord I p) with hk
  have hk₃ : EqOn k w₃ (D₃ ∩ S) := fun p hp => by
    have hd : ε < dist p 0 := hp.1.2
    simp only [hk, if_pos hd, if_pos hp.1.1]
  have hk₁ : EqOn k w₁ (D₁ ∩ S) := fun p hp => by
    have hd : ε < dist p 0 := hp.1.2
    by_cases hu : p ∈ upperDomain
    · simp only [hk, if_pos hd, if_pos hu]
      exact hinj (h31 ⟨⟨⟨hu, hp.1.2⟩, hp.1⟩, hp.2⟩)
    · simp only [hk, if_pos hd, if_neg hu]
  have hΨc : ContinuousOn (turnCoord (-I)) (cornerDomain ∩ S) :=
    continuousWithinAt_turnCoord (by simp) inter_subset_right
      fun p hp => (turnCoord_neg_I_spec hp).2.2.2.1
  have hcf : ∀ (g : ℂ → X) {p : ℝ × ℝ},
      p ∈ cornerDomain ∩ S → cornerForm (-I) g p = cornerForm 1 g (turnCoord (-I) p) :=
    fun g p hp => congrArg g (turnCoord_neg_I_spec hp).2.2.1.symm
  have hk₂ : ∀ p ∈ D₂ ∩ S, k (turnCoord (-I) p) = w₂ p := by
    intro p hp
    have hpc : p ∈ cornerDomain ∩ S := ⟨hD₂c hp.1, hp.2⟩
    by_cases hd : ε < dist (turnCoord (-I) p) 0
    swap
    · simp only [hk]
      rw [if_neg hd, (turnCoord_neg_I_spec hpc).2.2.2.2]
    obtain ⟨O, hOo, hOeq⟩ := continuousOn_iff'.1 hΨc _ hO
    have hmem : ∀ {z}, z ∈ (D₂ ∩ O) ∩ S →
        z ∈ cornerDomain ∩ S ∧ ε < dist (turnCoord (-I) z) 0 := fun {z} hz =>
      ⟨⟨hD₂c hz.1.1, hz.2⟩, (hOeq.symm.subset ⟨hz.1.2, hD₂c hz.1.1, hz.2⟩).1⟩
    have hkc : ContinuousOn k ({p | ε < dist p 0} ∩ (S \ {0})) := by
      intro z hz
      rcases mem_upperDomain_or_lowerDomain hz.2.1 hz.2.2 with hu | hl
      · refine ((hw₃ z ⟨⟨hu, hz.1⟩, hz.2.1⟩).congr hk₃
          (hk₃ ⟨⟨hu, hz.1⟩, hz.2.1⟩)).mono_of_mem_nhdsWithin ?_
        exact inter_mem (nhdsWithin_le_nhds (hD₃o.mem_nhds ⟨hu, hz.1⟩))
          (mem_of_superset self_mem_nhdsWithin fun y hy => hy.2.1)
      · refine ((hw₁ z ⟨⟨hl, hz.1⟩, hz.2.1⟩).congr hk₁
          (hk₁ ⟨⟨hl, hz.1⟩, hz.2.1⟩)).mono_of_mem_nhdsWithin ?_
        exact inter_mem (nhdsWithin_le_nhds (hD₁o.mem_nhds ⟨hl, hz.1⟩))
          (mem_of_superset self_mem_nhdsWithin fun y hy => hy.2.1)
    have hfin : {z ∈ (D₂ ∩ O) ∩ S | turnCoord (-I) z ∈ B₁ ∪ B₃}.Finite := by
      refine Set.Finite.of_finite_image ((hB₁.union hB₃).subset ?_) ?_ (f := turnCoord (-I))
      · rintro _ ⟨z, hz, rfl⟩
        exact hz.2
      · intro z hz z' hz' h
        rw [← (turnCoord_neg_I_spec (hmem hz.1).1).2.2.2.2, h,
          (turnCoord_neg_I_spec (hmem hz'.1).1).2.2.2.2]
    refine hinj ((eqOn_of_tendsto_off_finite (g := fun z => e (k (turnCoord (-I) z))) (g' := e ∘ w₂)
      (f := fun n => e ∘ cornerForm (-I) (f n)) (hD₂o.inter hOo)
      (hec.comp_continuousOn (hkc.comp (hΨc.mono fun z hz => (hmem hz).1) fun z hz =>
        ⟨(hmem hz).2, (turnCoord_neg_I_spec (hmem hz).1).1,
          (turnCoord_neg_I_spec (hmem hz).1).2.1⟩))
      (hec.comp_continuousOn (hw₂.mono (inter_subset_inter_left _ inter_subset_left)))
      (hB₂.union hfin) ?_ ?_) ⟨⟨hp.1, (hOeq.subset ⟨hd, hpc⟩).1⟩, hp.2⟩)
    · intro z hz
      obtain ⟨hzc, hzd⟩ := hmem hz.1
      obtain ⟨hzS, hz0, -⟩ := turnCoord_neg_I_spec hzc
      have hzB : turnCoord (-I) z ∉ B₁ ∪ B₃ := fun h => hz.2 (Or.inr ⟨hz.1, h⟩)
      simp only [Function.comp_apply, hcf _ hzc]
      rcases mem_upperDomain_or_lowerDomain hzS hz0 with hu | hl
      · rw [hk₃ ⟨⟨hu, hzd⟩, hzS⟩]
        exact hl₃ _ ⟨⟨⟨hu, hzd⟩, hzS⟩, fun h => hzB (Or.inr h)⟩
      · rw [hk₁ ⟨⟨hl, hzd⟩, hzS⟩]
        exact hl₁ _ ⟨⟨⟨hl, hzd⟩, hzS⟩, fun h => hzB (Or.inl h)⟩
    · exact fun z hz => hl₂ z ⟨⟨hz.1.1.1, hz.1.2⟩, fun h => hz.2 (Or.inl h)⟩
  have hg : EqOn (cornerForm 1 fun z => k (Complex.equivRealProdCLM (stripInv z))) k S :=
    fun p hp => by
      simp only [cornerForm, discChart, one_mul]
      rw [stripInv_stripMap (re_coord_mem hp)]
      simp
  refine ⟨fun z => k (Complex.equivRealProdCLM (stripInv z)), fun p hp => (hg hp.2).trans (hk₁ hp),
    fun p hp => ?_, fun p hp => (hg hp.2).trans (hk₃ hp)⟩
  rw [hcf _ ⟨hD₂c hp.1, hp.2⟩, hg (turnCoord_neg_I_spec ⟨hD₂c hp.1, hp.2⟩).1, hk₂ p hp]

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {T : ℝ} {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)

set_option maxHeartbeats 800000 in
include hij hjl hil hfam he in
/-- **The triangle.**  A map of the disc that solves the equations of the family in the three
regions with finite Dirichlet integral agrees off the vertices with a holomorphic triangle. -/
theorem exists_triangle_of_cornerForm {f : ℂ → SymmetricProductSpace D.Surface D.d} {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hε1 : ε < 1)
    (hεc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ≠ 0 → dist p 0 ≤ ε →
      (turnCoord I p).2 < -c)
    (hs₁ : IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
      (fun p => J (discChart 1 (p.1 + p.2 * I))) (lowerDomain ∩ {p | ε < dist p 0})
      (cornerForm 1 f))
    (hs₂ : IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j))
      (fun p => J (discChart (-I) (p.1 + p.2 * I))) {p | p.2 < -c} (cornerForm (-I) f))
    (hs₃ : IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
      (fun p => J (discChart 1 (p.1 + p.2 * I))) (upperDomain ∩ {p | ε < dist p 0})
      (cornerForm 1 f))
    (hA₁ : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ (lowerDomain ∩ {p | ε < dist p 0}),
      ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm 1 f) z‖ ^ 2) ≠ ⊤)
    (hA₂ : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ {p | p.2 < -c},
      ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm (-I) f) z‖ ^ 2) ≠ ⊤)
    (hA₃ : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ (upperDomain ∩ {p | ε < dist p 0}),
      ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm 1 f) z‖ ^ 2) ≠ ⊤) :
    ∃ (x' : D.Generator i j) (y' : D.Generator j l) (v' : D.Generator i l)
      (c₀ : D.TriClass x' y' v')
      (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c₀ ∧
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ triangleVertices → U z = f z := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hO : IsOpen {p : ℝ × ℝ | ε < dist p 0} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  -- continuity on the punctured strip
  have hfcont : ContinuousOn (cornerForm 1 f) (S \ {0}) := by
    intro p hp
    by_cases hd : ε < dist p 0
    · have hsub : ∀ {U : Set (ℝ × ℝ)}, IsOpen U → p ∈ U →
          U ∩ {p | ε < dist p 0} ∩ S ∈ 𝓝[S \ {0}] p := fun hU hpU =>
        inter_mem (nhdsWithin_le_nhds ((hU.inter hO).mem_nhds ⟨hpU, hd⟩))
          (mem_of_superset self_mem_nhdsWithin fun y hy => hy.1)
      rcases mem_upperDomain_or_lowerDomain hp.1 hp.2 with hu | hl
      · exact (hs₃.contMDiffOn.continuousOn p ⟨⟨hu, hd⟩, hp.1⟩).mono_of_mem_nhdsWithin
          (hsub isOpen_upperDomain hu)
      · exact (hs₁.contMDiffOn.continuousOn p ⟨⟨hl, hd⟩, hp.1⟩).mono_of_mem_nhdsWithin
          (hsub isOpen_lowerDomain hl)
    · set M : Set (ℝ × ℝ) := S \ {0, (1, 0)}
      have hM : ∀ y ∈ M, y ≠ 0 ∧ y ≠ (1, 0) := fun y hy =>
        ⟨fun h => hy.2 (Or.inl h), fun h => hy.2 (Or.inr h)⟩
      have hΦc : ContinuousOn (turnCoord I) M := continuousWithinAt_turnCoord (by simp)
        sdiff_subset fun y hy => (turnCoord_I_spec hy.1 (hM y hy).1 (hM y hy).2).2.2.1
      have hp1 := ne_one_zero_of_dist_le hε1 (not_lt.1 hd)
      have hpM : p ∈ M := ⟨hp.1, fun h => h.elim hp.2 hp1⟩
      obtain ⟨O, hOo, hOeq⟩ := continuousOn_iff'.1 hΦc _ hs₂.isOpen
      have hmaps : MapsTo (turnCoord I) (O ∩ M) ({p | p.2 < -c} ∩ S) := fun y hy =>
        ⟨(hOeq.symm.subset hy).1, (turnCoord_I_spec hy.2.1 (hM y hy.2).1 (hM y hy.2).2).1⟩
      have hpO : p ∈ O ∩ M := hOeq.subset ⟨hεc p hp.1 hp.2 (not_lt.1 hd), hpM⟩
      have heq : EqOn (cornerForm 1 f) (cornerForm (-I) f ∘ turnCoord I) (O ∩ M) := fun y hy =>
        congrArg f (turnCoord_I_spec hy.2.1 (hM y hy.2).1 (hM y hy.2).2).2.1.symm
      refine (((hs₂.contMDiffOn.continuousOn.comp (hΦc.mono inter_subset_right) hmaps) p hpO).congr
        heq (heq hpO)).mono_of_mem_nhdsWithin ?_
      filter_upwards [nhdsWithin_le_nhds (hOo.mem_nhds hpO.1), self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hp1)] with y hyO hy hy1
      exact ⟨hyO, hy.1, fun h => h.elim hy.2 hy1⟩
  -- the three ends
  obtain ⟨F₁, hF₁, hF₁eq⟩ := Δ.exists_structureFamily (K := fun _ : Unit => J) continuous_const
    (fun _ => hfam) hε
  obtain ⟨F₂, hF₂, hF₂eq⟩ := Δ.exists_structureFamily_corner (K := fun _ : Unit => J)
    continuous_const (fun _ => hfam) (half_pos hc)
  have hdist : ∀ {z y : ℝ × ℝ}, y ∈ closedBall z 1 → |y.2 - z.2| ≤ 1 := fun hy =>
    (le_max_right _ _).trans (mem_closedBall.1 hy)
  have hOmem : ∀ {y : ℝ × ℝ}, ε < |y.2| → ε < dist y 0 := fun hy =>
    lt_of_lt_of_le hy (le_trans (by simp) (le_max_right _ _))
  have hwin₁ : ∀ z ∈ S, ε + 2 ≤ -1 * z.2 →
      closedBall z 1 ⊆ lowerDomain ∩ {p | ε < dist p 0} := fun z _ hz y hy => by
    have h := (abs_le.1 (hdist hy)).2
    exact ⟨Or.inr (show y.2 < 0 by linarith), hOmem (by rw [abs_of_neg (by linarith)]; linarith)⟩
  have hwin₃ : ∀ z ∈ S, ε + 2 ≤ 1 * z.2 →
      closedBall z 1 ⊆ upperDomain ∩ {p | ε < dist p 0} := fun z _ hz y hy => by
    have h := (abs_le.1 (hdist hy)).1
    exact ⟨Or.inr (show 0 < y.2 by linarith), hOmem (by rw [abs_of_pos (by linarith)]; linarith)⟩
  have hwin₂ : ∀ z ∈ S, c + 2 ≤ -1 * z.2 → closedBall z 1 ⊆ {p | p.2 < -c} := fun z _ hz y hy => by
    have h := (abs_le.1 (hdist hy)).2
    show y.2 < -c
    linarith
  have hend : ∀ {Tz To : Set (SymmetricProductSpace D.Surface D.d)},
      IsStripTarget (E := Fin D.d → ℂ) Tz To e →
      ∀ {F : Unit → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p},
      IsStructureFamily Tz To F →
      ∀ {r : ℂ} {O : Set (ℝ × ℝ)},
      IsStripSolution Tz To (fun p => J (discChart r (p.1 + p.2 * I))) O (cornerForm r f) →
      (∀ p ∈ O ∩ S, F () p = J (discChart r (p.1 + p.2 * I))) →
      ∀ {σ R : ℝ}, σ = 1 ∨ σ = -1 → (∀ z ∈ S, R ≤ σ * z.2 → closedBall z 1 ⊆ O) →
      ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ O,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm r f) z‖ ^ 2) ≠ ⊤ →
      ∃ p ∈ Tz ∩ To, ∀ ε' > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R',
        dist (e (cornerForm r f z)) (e p) < ε' := by
    intro Tz To hT F hF r O hw hFeq σ R hσ hwin hwA
    have hw' : IsStripSolution Tz To (F ()) O (cornerForm r f) :=
      ⟨hw.isOpen, hw.contMDiffOn, fun z hz => by
        rw [hFeq z ⟨hz.1, Ioo_subset_Icc_self hz.2.1, mem_univ _⟩]
        exact hw.equation z hz, hw.edge_zero, hw.edge_one⟩
    refine hT.exists_end_of_finite hF hw' hσ hwin (ne_top_of_le_ne_top hwA
      (lintegral_mono_set (s := Ioo (0 : ℝ) 1 ×ˢ halfLine σ R)
        (t := Ioo (0 : ℝ) 1 ×ˢ univ ∩ O) fun z hz => ⟨⟨hz.1, mem_univ _⟩, ?_⟩))
    exact hwin z ⟨Ioo_subset_Icc_self hz.1, mem_univ _⟩ hz.2 (mem_closedBall_self zero_le_one)
  obtain ⟨x', hx', hendx⟩ := hend (he i j hij) (hF₁ j i) hs₁ (fun p hp => hF₁eq () p hp.2 hp.1.2)
    (Or.inr rfl) hwin₁ hA₁
  obtain ⟨y', hy', hendy⟩ := hend (he j l hjl) (hF₂ l j) hs₂ (fun p hp => by
    have hpc : p.2 < -c := hp.1
    have hd : ∀ a : ℝ, c / 2 < dist p (a, 0) := fun a => by
      refine lt_of_lt_of_le ?_ (le_max_right (dist p.1 a) (dist p.2 0))
      rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
      linarith
    exact hF₂eq () p hp.2 (hd 0) (hd 1) (by linarith)) (Or.inr rfl) hwin₂ hA₂
  obtain ⟨v', hv', hendv⟩ := hend (he i l hil) (hF₁ l i) hs₃ (fun p hp => hF₁eq () p hp.2 hp.1.2)
    (Or.inl rfl) hwin₃ hA₃
  -- the map of the closed disc
  have hre : ∀ {w : ℂ}, w.re ∈ Icc (0 : ℝ) 1 → (w.re, w.im) ∈ S := fun h => ⟨h, mem_univ _⟩
  have hto : ∀ {α : Type} {F' : Filter α} {h : α → SymmetricProductSpace D.Surface D.d}
      {p : SymmetricProductSpace D.Surface D.d},
      (∀ ε' > 0, ∀ᶠ a in F', dist (e (h a)) (e p) < ε') → Tendsto h F' (𝓝 p) := fun hh => by
    rw [(he i j hij).isClosedEmbedding.isEmbedding.tendsto_nhds_iff]
    exact Metric.tendsto_nhds.2 hh
  set g : ℂ → SymmetricProductSpace D.Surface D.d := fun w => cornerForm 1 f (w.re, w.im) with hg
  have hgx : Tendsto g (comap im atBot ⊓ 𝓟 {w | w.re ∈ Icc (0 : ℝ) 1}) (𝓝 x') :=
    hto fun ε' hε' => by
      obtain ⟨R', hR'⟩ := hendx ε' hε'
      refine mem_inf_of_inter (preimage_mem_comap (Iic_mem_atBot (-R'))) (mem_principal_self _) ?_
      rintro w ⟨hw, hwre⟩
      exact hR' (w.re, w.im) ⟨hwre, show R' ≤ -1 * w.im by linarith [show w.im ≤ -R' from hw]⟩
  have hgv : Tendsto g (comap im atTop ⊓ 𝓟 {w | w.re ∈ Icc (0 : ℝ) 1}) (𝓝 v') :=
    hto fun ε' hε' => by
      obtain ⟨R', hR'⟩ := hendv ε' hε'
      refine mem_inf_of_inter (preimage_mem_comap (Ici_mem_atTop R')) (mem_principal_self _) ?_
      rintro w ⟨hw, hwre⟩
      exact hR' (w.re, w.im) ⟨hwre, show R' ≤ 1 * w.im by linarith [show R' ≤ w.im from hw]⟩
  have hpair : Continuous fun w : ℂ => (w.re, w.im) := continuous_re.prodMk continuous_im
  have hpne : ∀ {w : ℂ}, w ∈ ({w | w.re ∈ Icc (0 : ℝ) 1} \ {0} : Set ℂ) →
      (w.re, w.im) ∈ S \ {0} := fun hw =>
    ⟨hre hw.1, fun h => hw.2 (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))⟩
  have hgy : Tendsto g (𝓝[{w | w.re ∈ Icc (0 : ℝ) 1} \ {0}] 0) (𝓝 y') :=
    hto fun ε' hε' => by
      obtain ⟨R', hR'⟩ := hendy ε' hε'
      have h0 : Tendsto (fun w : ℂ => (w.re, w.im))
          (𝓝[{w | w.re ∈ Icc (0 : ℝ) 1} \ {0}] 0) (𝓝[S \ {0}] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨(hpair.tendsto 0).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun w hw => hpne hw⟩
      filter_upwards [h0.eventually (eventually_turnCoord_I_lt (-R')),
        h0.eventually (eventually_nhdsWithin_of_eventually_nhds
          (closedBall_mem_nhds (0 : ℝ × ℝ) hε)), self_mem_nhdsWithin] with w hw hwε hwS
      obtain ⟨hpS, hp0⟩ := hpne hwS
      obtain ⟨hΦS, hΦeq, -, -⟩ := turnCoord_I_spec hpS hp0 (ne_one_zero_of_dist_le hε1 hwε)
      show dist (e (cornerForm 1 f (w.re, w.im))) (e y') < ε'
      rw [show cornerForm 1 f (w.re, w.im) = cornerForm (-I) f (turnCoord I (w.re, w.im)) from
        congrArg f hΦeq.symm]
      exact hR' _ ⟨hΦS.1, show R' ≤ -1 * (turnCoord I (w.re, w.im)).2 by linarith⟩
  obtain ⟨U, hUx, hUy, hUv, hUf⟩ := exists_continuousMap_of_ends
    (hfcont.comp hpair.continuousOn fun w hw => hpne hw) hgx hgv hgy
  have hU : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ triangleVertices → U z = f z := fun z hz => by
    simp only [triangleVertices, mem_insert_iff, mem_singleton_iff, not_or] at hz
    rw [hUf z hz.1 hz.2.1 hz.2.2]
    show cornerForm 1 f ((stripInv (z : ℂ)).re, (stripInv (z : ℂ)).im) = f z
    simp only [cornerForm, discChart, one_mul, re_add_im]
    rw [stripMap_stripInv_of_ne (mem_closedBall_zero_iff.1 z.2) hz.1 hz.2.2]
  -- the edges
  have hW : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x' y' v' U := by
    have hgen : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ) ∉ triangleVertices →
        (0 ≤ (z : ℂ).re → U z ∈ torus (range ∘ D.curve i)) ∧
        ((z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → U z ∈ torus (range ∘ D.curve j)) ∧
        ((z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im → U z ∈ torus (range ∘ D.curve l)) := by
      intro z hn hv
      rw [hU z hv]
      simp only [triangleVertices, mem_insert_iff, mem_singleton_iff, not_or] at hv
      have hre0 : (z : ℂ).re ≠ 0 := fun h => by
        have h2 : (z : ℂ).im * (z : ℂ).im = 1 := by
          have := Complex.normSq_eq_norm_sq (z : ℂ)
          rw [hn, normSq_apply, h] at this
          simpa using this
        rcases mul_self_eq_one_iff.1 h2 with h' | h'
        · exact hv.2.2 (Complex.ext (by simp [h]) (by simp [h']))
        · exact hv.1 (Complex.ext (by simp [h]) (by simp [h']))
      set p : ℝ × ℝ := ((stripInv z).re, (stripInv z).im) with hp
      have hw := re_stripInv_mem (z := (z : ℂ)) hn.le hv.1 hv.2.2
      have hwz : stripMap (stripInv (z : ℂ)) = z := stripMap_stripInv_of_ne hn.le hv.1 hv.2.2
      have hp0 : p ≠ 0 := fun h => hv.2.1 (by
        rw [← hwz, show stripInv (z : ℂ) = 0 from
          Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h), stripMap_zero_eq])
      have hval : f z = cornerForm 1 f p := by
        simp only [cornerForm, discChart, one_mul, hp, re_add_im, hwz]
      have him : (0 < (z : ℂ).im ↔ 0 < p.2) ∧ ((z : ℂ).im < 0 ↔ p.2 < 0) := by
        rw [← hwz]
        exact ⟨im_stripMap_pos_iff hw, im_stripMap_neg_iff hw⟩
      rcases lt_or_gt_of_ne hre0 with hneg | hpos
      swap
      · refine ⟨fun _ => ?_, fun h => absurd h (not_le.2 hpos), fun h => absurd h (not_le.2 hpos)⟩
        have hs : p.1 = 1 := re_stripInv_eq_one hn hpos
        have hd : ε < dist p 0 := lt_of_lt_of_le hε1
          (le_trans (by simp [hs]) (le_max_left (dist p.1 0) (dist p.2 0)))
        rw [hval, show p = (1, p.2) from Prod.ext hs rfl]
        exact hs₃.edge_one p.2 ⟨Or.inl one_pos, by rw [← hs]; exact hd⟩
      refine ⟨fun h => absurd h (not_le.2 hneg), ?_⟩
      have hs : p.1 = 0 := re_stripInv_eq_zero hn hneg
      have him0 : (z : ℂ).im ≠ 0 := fun h => hv.2.1 (Complex.ext (by
        have := Complex.normSq_eq_norm_sq (z : ℂ)
        rw [hn, normSq_apply, h] at this
        simp only [mul_zero, add_zero, one_pow] at this
        rcases mul_self_eq_one_iff.1 this with h' | h'
        · linarith
        · simp [h']) (by simp [h]))
      by_cases hd : ε < dist p 0
      · refine ⟨fun _ h => ?_, fun _ h => ?_⟩
        · have ht := him.2.1 (lt_of_le_of_ne h him0)
          rw [hval, show p = (0, p.2) from Prod.ext hs rfl]
          exact hs₁.edge_zero p.2 ⟨Or.inr ht, by rw [← hs]; exact hd⟩
        · have ht := him.1.1 (lt_of_le_of_ne h him0.symm)
          rw [hval, show p = (0, p.2) from Prod.ext hs rfl]
          exact hs₃.edge_zero p.2 ⟨Or.inr ht, by rw [← hs]; exact hd⟩
      have hd' := not_lt.1 hd
      have hΦeq := (turnCoord_I_spec (hre hw) hp0 (ne_one_zero_of_dist_le hε1 hd')).2.1
      have hlt := hεc p (hre hw) hp0 hd'
      have hval' : f z = cornerForm (-I) f (turnCoord I p) := hval.trans (congrArg f hΦeq.symm)
      have hΦ1 : (turnCoord I p).1 = (stripInv (I * (z : ℂ))).re := by
        simp [turnCoord, hp, hwz]
      have hIn : ‖I * (z : ℂ)‖ = 1 := by simpa using hn
      refine ⟨fun _ h => ?_, fun _ h => ?_⟩
      · have h1 : (turnCoord I p).1 = 1 := hΦ1.trans (re_stripInv_eq_one hIn (by
          have := lt_of_le_of_ne h him0
          simpa using this))
        rw [hval', show turnCoord I p = (1, (turnCoord I p).2) from Prod.ext h1 rfl]
        exact hs₂.edge_one _ hlt
      · have h1 : (turnCoord I p).1 = 0 := hΦ1.trans (re_stripInv_eq_zero hIn (by
          have := lt_of_le_of_ne h him0.symm
          simpa using this))
        rw [hval', show turnCoord I p = (0, (turnCoord I p).2) from Prod.ext h1 rfl]
        exact hs₂.edge_zero _ hlt
    refine ⟨hUx, hUy, hUv, fun z hn h => ?_, fun z hn h h' => ?_, fun z hn h h' => ?_⟩ <;>
      by_cases hv : (z : ℂ) ∈ triangleVertices
    · rcases hv with h1 | h1 | h1
      · rw [hUx z h1]; exact hx'.2
      · simp [h1] at h; linarith
      · rw [hUv z h1]; exact hv'.2
    · exact (hgen z hn hv).1 h
    · rcases hv with h1 | h1 | h1
      · rw [hUx z h1]; exact hx'.1
      · rw [hUy z h1]; exact hy'.2
      · exact absurd h' (by simp [mem_singleton_iff.1 h1])
    · exact (hgen z hn hv).2.1 h h'
    · rcases hv with h1 | h1 | h1
      · simp [h1] at h'; linarith
      · rw [hUy z h1]; exact hy'.1
      · rw [hUv z h1]; exact hv'.1
    · exact (hgen z hn hv).2.2 h h'
  -- the equation
  have hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p), J z p (J z p w) = -w := fun z hz p w =>
    (hfam.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ p w
  have hin : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ f z ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) f z I =
        J z (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) f z (1 : ℂ)) := by
    intro z hz
    have hn := mem_ball_zero_iff.1 hz
    have hpos := re_stripInv_pos hn
    set p : ℝ × ℝ := ((stripInv z).re, (stripInv z).im) with hp
    by_cases hd : ε < dist p 0
    · exact contMDiffAt_and_equation_of_cornerForm norm_one hJ hs₃ hz (by
        rw [inv_one, one_mul]
        exact ⟨Or.inl hpos, hd⟩)
    · have hlt := hεc p (hre ⟨hpos.le, (re_stripInv_lt_one hn).le⟩)
        (fun h => hpos.ne' (congrArg Prod.fst h)) (not_lt.1 hd)
      refine contMDiffAt_and_equation_of_cornerForm (r := -I) (by simp) hJ hs₂ hz ?_
      have h2 : (turnCoord I p).2 = (stripInv (I * z)).im := by
        simp [turnCoord, hp, stripMap_stripInv hn]
      show (stripInv ((-I)⁻¹ * z)).im < -c
      rw [show ((-I : ℂ))⁻¹ = I by simp [inv_neg], ← h2]
      exact hlt
  have hUball : EqOn (diskExtension U) f (ball 0 1) := fun z hz => by
    rw [diskExtension, dif_pos (ball_subset_closedBall hz)]
    exact hU ⟨z, _⟩ (mem_puncturedTriangle_of_mem_ball hz).2
  have hev : ∀ z ∈ ball (0 : ℂ) 1, diskExtension U =ᶠ[𝓝 z] f := fun z hz =>
    hUball.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  exact ⟨⟨x', hx'.2, hx'.1⟩, ⟨y', hy'.2, hy'.1⟩, ⟨v', hv'.2, hv'.1⟩, Quot.mk _ ⟨U, hW⟩, U,
    ⟨hW, rfl, fun z hz => ((hin z hz).1.congr_of_eventuallyEq (hev z hz)).contMDiffWithinAt,
      fun z hz => by
        rw [(hev z hz).mfderiv_eq, hUball hz]
        exact (hin z hz).2⟩, hU⟩

end FurtherProofs.NeckTriangles

end
