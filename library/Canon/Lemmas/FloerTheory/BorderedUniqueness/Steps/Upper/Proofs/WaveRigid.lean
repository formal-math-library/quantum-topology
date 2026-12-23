/-
Lemmas only: domains that vanish off the windows of thin triangles at two waves vanish.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.LeftIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.SmallWaveIndex

/-!
# Rigidity at two waves

Let the cores of a based diagram be admissible and let every region of the lower circles and the
cores have a point off the bands.  Thin triangles at a small wave and the cores with the vertices
of a thin class have its domain, so they stay in the windows of the tops.  Every region of the wave
and the cores reaches out of these windows, so domains of pairs that vanish outside them are zero,
and then the discs are constant.

## Main results

* `FloerTheory.BorderedUniqueness.forall_eq_of_domain_eq_zero`: discs with domain zero.
* `FloerTheory.BorderedUniqueness.eq_zero_of_loop_core`: non-negative periodic classes of the cores.
* `FloerTheory.BorderedUniqueness.notMem_range_of_thinClass`: thin triangles and windows.
* `FloerTheory.BorderedUniqueness.exists_mem_component_offWindows`: the regions of two waves.
-/

open Set Function Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open Manifold3 SymmetricProductSpace
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave abs_wave_le topPoint topPoint_mem topAngle)
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {D : BasedDiagram}

/-- A disc of two families at the complex structure has a domain, and is constant if it is
zero. -/
theorem forall_eq_of_domain_eq_zero {A B : Fin D.d → Circle → D.Surface}
    (hA : IsDiagramFamily D A) (hB : IsDiagramFamily D B) (hx : Crosses A B)
    {x y : SymmetricProductSpace D.Surface D.d}
    (hxm : x ∈ torus (range ∘ A) ∩ torus (range ∘ B))
    (hym : y ∈ torus (range ∘ A) ∩ torus (range ∘ B))
    {φ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (SymmetricProductSpace D.Surface D.d))
      (torus (range ∘ A)) (torus (range ∘ B)) x y φ) :
    ∃ (f : D.Surface → ℤ) (μ : ℤ), IsDomain (range ∘ A) (range ∘ B) φ f ∧
      IsMaslovIndex (range ∘ A) (range ∘ B) φ μ ∧
      ((∀ q ∈ offCurves (range ∘ A) (range ∘ B), f q = 0) → ∀ z z', u z = u z') := by
  let D' := withCircles hA hB hx
  obtain ⟨P⟩ := FarFloer.Based.nonempty_analyticData D'
  obtain ⟨M, hM⟩ := FarFloer.Based.exists_metric_forall_domain_nonneg_and_energy_le D'
  obtain ⟨f, hf, -, hconst⟩ :=
    (hM P _ P.isPath_complexStructurePath ⟨x, hxm⟩ ⟨y, hym⟩ φ).1 u hu
  obtain ⟨μ, hμ⟩ := (FarFloer.Based.TR.existsUnique_isMaslovIndex (D := D') (x := ⟨x, hxm⟩)
    (y := ⟨y, hym⟩) φ).exists
  exact ⟨f, μ, hf, hμ, fun h z z' =>
    ((hconst fun q hq => h q hq) z).trans ((hconst fun q hq => h q hq) z').symm⟩

/-- A non-negative class of the lower circles and the cores from a tuple to itself that is zero at
the basepoints is zero on an admissible diagram. -/
theorem eq_zero_of_loop_core (hadm : D.IsAdmissible) {e : Fin D.d → Circle → D.Surface}
    (he : IsDiagramFamily D e) (hcore : circleSet e = circleSet D.upper)
    {x : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ e)) x x} {g : D.Surface → ℤ}
    (hg : IsDomain (range ∘ D.lower) (range ∘ e) φ g) (hw : ∀ m, g (D.w m) = 0)
    (hnn : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ e), 0 ≤ g q) :
    ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ e), g q = 0 := by
  have hcl : ∀ {c : Fin D.d → Circle → D.Surface}, IsCurveFamily c → ∀ k,
      IsClosed ((range ∘ c) k) := fun h k => (isCompact_range (h.continuous k)).isClosed
  have hP := hg.isPeriodicDomain_sub_const (hcl D.isCurveFamily_lower)
    (hcl (D.isCurveFamily_of_isSmoothEmbedding he.isSmoothEmbedding he.disjoint))
    (B := range D.w) (n := 0) (by rintro _ ⟨m, rfl⟩; exact hw m)
  have hU : offCurves (range ∘ D.lower) (range ∘ e) =
      univ \ (circleSet D.lower ∪ circleSet D.upper) := by
    rw [← hcore, ← compl_eq_univ_sdiff]
    rfl
  intro q hq
  have h := hadm (fun p => g p - 0) ?_ (fun p hp => by simpa using hnn p (hU ▸ hp)) q (hU ▸ hq)
  · simpa using h
  rw [← hcore]
  exact hP

variable {K : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- Points off the bands are off the waves. -/
theorem notMem_circleSet_bandCurve_of_far (hG : IsBandFamily K G) {w : ℝ × ℝ}
    (hw : |w.1| + |w.2| < 1) {p : D.Surface} (hp : ∀ i (r : ℝ × ℝ), |r.2| < 1 → G i r ≠ p) :
    p ∉ circleSet (bandCurve G w) := fun h => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  obtain ⟨t, rfl⟩ := (hG.range_bandCurve w i).le hi
  exact hp i _ ((abs_wave_le w t).trans_lt hw) rfl

/-- **Thin triangles stay in the windows.**  Thin triangles at a small wave and the cores with the
vertices of a thin class miss the points off the curves and off the windows of the tops. -/
theorem notMem_range_of_thinClass (hG : IsBandFamily K G) (hK : range D.w ⊆ K)
    (hadm : D.IsAdmissible) (hc₀ : IsDiagramFamily D (bandCurve G 0))
    (hcore : circleSet (bandCurve G 0) = circleSet D.upper)
    (hfar : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ bandCurve G 0),
      ∃ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ bandCurve G 0)) p,
        ∀ i (r : ℝ × ℝ), |r.2| < 1 → G i r ≠ q)
    {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) {v v' : ℝ × ℝ} (hor : v = 0 ∨ v' = 0)
    (hv : |v.1| + |v.2| < τ) (hv' : |v'.1| + |v'.2| < τ)
    (hab : Crosses D.lower (bandCurve G v)) (hbc : Crosses (bandCurve G v) (bandCurve G v'))
    (hac : Crosses D.lower (bandCurve G v')) {ε : ℝ} {M : Set D.Surface}
    (hM : ∀ u ∈ M, u ∉ circleSet D.lower ∧ u ∉ circleSet (bandCurve G v) ∧
      u ∉ circleSet (bandCurve G v') ∧ ∀ i (q : ℝ × ℝ), |q.2| < 1 →
        ε - 1 < Real.cos (q.1 - topAngle G v v' i) → G i q ≠ u)
    (hkill : ∀ (P : D.Surface → ℤ) (n : Fin D.d → ℤ),
      (∀ u ∈ offCurves (range ∘ bandCurve G v) (range ∘ bandCurve G v'),
        ∀ u' ∈ connectedComponentIn
          (offCurves (range ∘ bandCurve G v) (range ∘ bandCurve G v')) u, P u' = P u) →
      (∀ u ∈ M, 0 ≤ P u) →
      (∀ p, p ∉ circleSet (bandCurve G v) → p ∉ circleSet (bandCurve G v') →
        (∀ i (q : ℝ × ℝ), |q.2| < τ → G i q ≠ p) → P p = 0) →
      (∀ k t, bandCurve G v k (Circle.exp t) ∉ circleSet (bandCurve G v') →
        HasJump P (bandCurve G v k) t (n k)) → ∀ k, n k = 0)
    {U P : Set D.Surface} (hwU : ∀ m, D.w m ∉ U) {σ : Equiv.Perm (Fin D.d)}
    {xs ys : Fin D.d → D.Surface} {Ψ : Fin D.d → C(closedBall (0 : ℂ) 1, D.Surface)}
    (hΨ : IsThinTriangles U P D.lower (bandCurve G v ∘ σ) (bandCurve G v' ∘ σ) xs
      (fun k => topPoint G v v' (σ k)) ys Ψ)
    {ψ₀ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ bandCurve G v))
      (torus (range ∘ bandCurve G v')) (SymmetricProductSpace.mk xs)
      (SymmetricProductSpace.mk (topPoint G v v')) (SymmetricProductSpace.mk ys)}
    {f₀ : D.Surface → ℤ}
    (hμ₀ : IsTriangleIndex (range ∘ D.lower) (range ∘ bandCurve G v) (range ∘ bandCurve G v') ψ₀ 0)
    (hf₀ : HS.IsTriangleMultiplicities D.lower (bandCurve G v) (bandCurve G v') ψ₀ f₀)
    (hz₀ : ∀ p, p ∉ circleSet D.lower → p ∉ circleSet (bandCurve G v) →
      p ∉ circleSet (bandCurve G v') → (∀ i (q : ℝ × ℝ), |q.2| < 1 →
        ε - 1 < Real.cos (q.1 - topAngle G v v' i) → G i q ≠ p) → f₀ p = 0)
    {q : D.Surface}
    (hq : q ∉ circleSet D.lower ∪ circleSet (bandCurve G v) ∪ circleSet (bandCurve G v'))
    (hqwin : ∀ i (r : ℝ × ℝ), |r.2| < 1 → ε - 1 < Real.cos (r.1 - topAngle G v v' i) → G i r ≠ q) :
    ∀ k, q ∉ range (Ψ k) := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hv1 := hv.trans_le hτ.2
  have hv1' := hv'.trans_le hτ.2
  have ha : IsCurveFamily D.lower := D.isCurveFamily_lower
  have hb := hG.isCurveFamily_bandCurve hv1
  have hc := hG.isCurveFamily_bandCurve hv1'
  have hcl : ∀ {k : Fin D.d → Circle → D.Surface}, IsCurveFamily k → ∀ l,
      IsClosed (range (k l)) := fun h l => (isCompact_range (h.continuous l)).isClosed
  have hσ : ∀ w : ℝ × ℝ, circleSet (bandCurve G w ∘ σ) = circleSet (bandCurve G w) := fun w =>
    σ.surjective.iUnion_comp fun k => range (bandCurve G w k)
  have hσT : ∀ w : ℝ × ℝ, torus (range ∘ (bandCurve G w ∘ σ)) = torus (range ∘ bandCurve G w) :=
    fun w => torus_comp_perm (range ∘ bandCurve G w) σ
  -- the class of the triangles, with its domain
  obtain ⟨hα, hβ, hγ⟩ := hΨ.isCurveFamily
  have hW := hΨ.isWhitneyTriangle_thinPart
  obtain ⟨hsm, hhol⟩ := hΨ.isHolomorphicDisk_thinPart
  obtain ⟨f, hfd, hnn, hmult⟩ := HS.exists_nonneg_isTriangleDomain hα hβ hγ (B := univ)
    (V := univ) (J := fun _ => StandardDisk.smulI 0) isOpen_univ (subset_univ _)
    (fun _ _ _ _ _ => rfl) (fun p hp => ⟨p, mem_connectedComponentIn hp, mem_univ p⟩)
    (ψ := Quot.mk _ ⟨thinPart Ψ, hW⟩) (u := thinPart Ψ) ⟨hW, rfl, hsm, fun z hz => hhol z hz⟩
  set T := (circleSet D.lower ∪ circleSet (bandCurve G v) ∪ circleSet (bandCurve G v'))ᶜ
  have hnnT : ∀ p ∈ T, 0 ≤ f p := fun p hp =>
    hnn p ⟨⟨trivial, fun h => hp (Or.inl (h.imp id fun h => (hσ v).subset h))⟩,
      fun h => hp (Or.inr ((hσ v').subset h))⟩
  suffices hf0 : f q = 0 by
    rintro k ⟨z, rfl⟩
    have hset : (⋃ j, range (D.lower j) ∪ range (bandCurve G v (σ j)) ∪
        range (bandCurve G v' (σ j))) = circleSet D.lower ∪ circleSet (bandCurve G v) ∪
          circleSet (bandCurve G v') := by
      rw [← hσ v, ← hσ v']
      simp only [circleSet, iUnion_union_distrib, comp_apply]
    refine Stab.notMem_points_of_triangle (J := fun _ => StandardDisk.smulI 0) (w := Ψ k z)
      (a := range ∘ D.lower) (b := range ∘ (bandCurve G v ∘ σ))
      (c := range ∘ (bandCurve G v' ∘ σ)) ?_
      ⟨univ, isOpen_univ, fun _ _ => mem_univ _, fun _ _ _ _ _ => rfl⟩ hW hsm
      (fun z hz => hhol z hz) ?_ z (by rw [thinPart_apply]; exact mem_points_mk.2 ⟨k, rfl⟩)
    · simp only [Function.comp_apply, hset]
      exact mem_connectedComponentIn hq
    · exact (hmult _ (fun h => hq (Or.inl (Or.inl h)))
        (fun h => hq (Or.inl (Or.inr ((hσ v).subset h))))
        (fun h => hq (Or.inr ((hσ v').subset h))) 0).2 hf0.symm
  -- it in the order of the bands
  obtain ⟨μ, hμ⟩ := (Polygon.existsUnique_isTriangleIndex hα hβ hγ hΨ.crosses.1 hΨ.crosses.2.1
    hΨ.crosses.2.2 (Quot.mk _ ⟨thinPart Ψ, hW⟩ : TriangleClass (torus (range ∘ D.lower))
      (torus (range ∘ (bandCurve G v ∘ σ))) (torus (range ∘ (bandCurve G v' ∘ σ)))
      (SymmetricProductSpace.mk xs) (SymmetricProductSpace.mk fun k => topPoint G v v' (σ k))
      (SymmetricProductSpace.mk ys))).exists
  obtain ⟨ψ, hμψ, hf⟩ := exists_class_of_reorder σ hμ (f := f) fun p h₁ h₂ h₃ =>
    (hmult p (fun h => (mem_iUnion.1 h).elim h₁) (fun h => (mem_iUnion.1 h).elim h₂)
      (fun h => (mem_iUnion.1 h).elim h₃) _).2 rfl
  revert ψ
  rw [show SymmetricProductSpace.mk (fun k => topPoint G v v' (σ k)) =
    SymmetricProductSpace.mk (topPoint G v v') from Transport.mk_comp_perm (topPoint G v v') σ]
  intro ψ hμψ hf
  have hxs : SymmetricProductSpace.mk xs ∈
      torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G v) := by
    have h := hW.1 ⟨-Complex.I, by simp⟩ rfl
    rw [← hσT v, ← h]
    exact ⟨hW.2.2.2.1 _ (by simp) (by simp), hW.2.2.2.2.1 _ (by simp) (by simp) (by simp)⟩
  have hys : SymmetricProductSpace.mk ys ∈
      torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G v') := by
    have h := hW.2.2.1 ⟨Complex.I, by simp⟩ rfl
    rw [← hσT v', ← h]
    exact ⟨hW.2.2.2.1 _ (by simp) (by simp), hW.2.2.2.2.2 _ (by simp) (by simp) (by simp)⟩
  have hy : SymmetricProductSpace.mk (topPoint G v v') ∈
      torus (range ∘ bandCurve G v) ∩ torus (range ∘ bandCurve G v') :=
    ⟨⟨_, fun k => (topPoint_mem hG _ _ k).1, rfl⟩, ⟨_, fun k => (topPoint_mem hG _ _ k).2, rfl⟩⟩
  have hwfar : ∀ m i (r : ℝ × ℝ), |r.2| < 1 → G i r ≠ D.w m := fun m i r hr h =>
    hG.notMem i r hr (h ▸ hK (mem_range_self m))
  have hoff : ∀ {p}, p ∉ circleSet D.lower → (∀ i (r : ℝ × ℝ), |r.2| < 1 → G i r ≠ p) →
      p ∉ circleSet (bandCurve G v) ∧ p ∉ circleSet (bandCurve G v') := fun _ hp' =>
    ⟨notMem_circleSet_bandCurve_of_far hG hv1 hp',
      notMem_circleSet_bandCurve_of_far hG hv1' hp'⟩
  have hwT : ∀ m, D.w m ∉ circleSet D.lower := fun m h => D.w_notMem m (Or.inl h)
  have hfw : ∀ m, f (D.w m) = 0 := fun m => by
    obtain ⟨h₂, h₃⟩ := hoff (hwT m) (hwfar m)
    refine ((hmult _ (hwT m) (by rwa [hσ]) (by rwa [hσ]) 0).1
      (Stab.isTriangleMultiplicity_zero_of_notMem hW fun z hz => ?_)).symm
    rw [thinPart_apply] at hz
    obtain ⟨k, hk⟩ := mem_points_mk.1 hz
    exact hwU m (hk ▸ hΨ.mem k z)
  -- the difference is a periodic class of the bands
  obtain ⟨g, Pf, n, hfg, hg0, hout, hPk, hPb, hPc⟩ : ∃ (g Pf : D.Surface → ℤ) (n : Fin D.d → ℤ),
      (∀ p, p ∉ circleSet D.lower → p ∉ circleSet (bandCurve G v) →
        p ∉ circleSet (bandCurve G v') → f p = g p + (Pf p + f₀ p)) ∧
      (∀ p, p ∉ circleSet D.lower → p ∉ circleSet (bandCurve G v) →
        p ∉ circleSet (bandCurve G v') → g p = 0) ∧
      (∀ p, p ∉ circleSet (bandCurve G v) → p ∉ circleSet (bandCurve G v') →
        (∀ i (q : ℝ × ℝ), |q.2| < τ → G i q ≠ p) → Pf p = 0) ∧
      (∀ u ∈ offCurves (range ∘ bandCurve G v) (range ∘ bandCurve G v'),
        ∀ u' ∈ connectedComponentIn
          (offCurves (range ∘ bandCurve G v) (range ∘ bandCurve G v')) u, Pf u' = Pf u) ∧
      (∀ k t, bandCurve G v k (Circle.exp t) ∉ circleSet (bandCurve G v') →
        HasJump Pf (bandCurve G v k) t (n k)) ∧
      ∀ k t, bandCurve G v' k (Circle.exp t) ∉ circleSet (bandCurve G v) →
        HasJump Pf (bandCurve G v' k) t (-n k) := by
    -- on the cores the disc is zero
    have key : ∀ {z : SymmetricProductSpace D.Surface D.d}
        {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ bandCurve G 0)) z z}
        {g Pf : D.Surface → ℤ}, IsDomain (range ∘ D.lower) (range ∘ bandCurve G 0) φ g →
        (∀ p, p ∉ circleSet D.lower → p ∉ circleSet (bandCurve G v) →
          p ∉ circleSet (bandCurve G v') → f p = g p + (Pf p + f₀ p)) →
        (∀ p, p ∉ circleSet (bandCurve G v) → p ∉ circleSet (bandCurve G v') →
          (∀ i (q : ℝ × ℝ), |q.2| < τ → G i q ≠ p) → Pf p = 0) →
        ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ bandCurve G 0), g p = 0 := by
      intro z φ g Pf hg hfg hout
      have hgf : ∀ {p}, p ∉ circleSet D.lower → (∀ i (r : ℝ × ℝ), |r.2| < 1 → G i r ≠ p) →
          g p = f p := fun {p} hp hp' => by
        obtain ⟨h₂, h₃⟩ := hoff hp hp'
        have h := hfg p hp h₂ h₃
        rw [hout p h₂ h₃ fun i r hr => hp' i r (hr.trans_le hτ.2),
          hz₀ p hp h₂ h₃ fun i r hr _ => hp' i r hr] at h
        linarith
      refine eq_zero_of_loop_core hadm hc₀ hcore hg
        (fun m => (hgf (hwT m) (hwfar m)).trans (hfw m)) fun p hp => ?_
      obtain ⟨p', hp', hfar'⟩ := hfar p hp
      have hpa : p' ∉ circleSet D.lower := fun h => connectedComponentIn_subset _ _ hp' (Or.inl h)
      rw [← hg.eq_of_mem_connectedComponentIn (hcl ha)
        (hcl (hG.isCurveFamily_bandCurve (by simp))) hp hp', hgf hpa hfar']
      exact hnnT p' fun h => h.elim (fun h => h.elim hpa (hoff hpa hfar').1) (hoff hpa hfar').2
    rcases hor with rfl | rfl
    · obtain ⟨φ, g, Pf, n, hg, -, hfg, hout, hPk, hPb, hPc⟩ := exists_band_difference_third
        (σ := Equiv.refl _) hG hτ hv hv' ha hb hc hab hbc hac rfl rfl hy hxs hxs hys hμ₀ hμψ hf₀ hf
      exact ⟨g, Pf, n, hfg,
        fun p h₁ h₂ _ => key hg hfg hout p fun h => h.elim h₁ h₂, hout, hPk, hPb, hPc⟩
    · obtain ⟨φ, g, Pf, n, hg, -, hfg, hout, hPk, hPb, hPc⟩ := exists_band_difference_second
        (σ := Equiv.refl _) hG hτ hv hv' ha hb hc hab hbc hac rfl rfl hy hxs hys hys hμ₀ hμψ hf₀ hf
      exact ⟨g, Pf, n, hfg,
        fun p h₁ _ h₃ => key hg hfg hout p fun h => h.elim h₁ h₃, hout, hPk, hPb, hPc⟩
  have hfP : ∀ p, p ∉ circleSet D.lower → p ∉ circleSet (bandCurve G v) →
      p ∉ circleSet (bandCurve G v') → f p = Pf p + f₀ p := fun p h₁ h₂ h₃ => by
    rw [hfg p h₁ h₂ h₃, hg0 p h₁ h₂ h₃, zero_add]
  have h₁ := fun h => hq (Or.inl (Or.inl h))
  have h₂ := fun h => hq (Or.inl (Or.inr h))
  have h₃ := fun h => hq (Or.inr h)
  obtain ⟨m, -⟩ := (D.lower_component q h₁).exists
  obtain ⟨hw₂, hw₃⟩ := hoff (hwT m) (hwfar m)
  rw [hfP q h₁ h₂ h₃, hz₀ q h₁ h₂ h₃ hqwin, add_zero]
  refine eq_zero_of_periodic (N := M) hb hc hbc hkill hw₂ hw₃
    (fun i r hr => hwfar m i r (hr.trans_le hτ.2)) (fun u hu => ?_) hout hPk hPb hPc h₂ h₃
  obtain ⟨u₁, u₂, u₃, huw⟩ := hM u hu
  have h := hfP u u₁ u₂ u₃
  rw [hz₀ u u₁ u₂ u₃ huw, add_zero] at h
  exact h ▸ hnnT u fun h' => h'.elim (fun h' => h'.elim u₁ u₂) u₃

/-- **The regions of two waves reach out of the windows.** -/
theorem exists_mem_component_offWindows [CompactSpace D.Surface] (hG : IsBandFamily K G) {ρ : ℝ}
    (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2)) {v v' : ℝ} (hv : |v| < ρ) (hv' : |v'| < ρ) {θ : Fin D.d → ℝ}
    (hθ : ∀ i, Real.sin (θ i) = 0) {ε : ℝ} (hε : 0 < ε) {p : D.Surface}
    (hp : p ∈ offCurves (range ∘ bandCurve G (v, 0)) (range ∘ bandCurve G (v', 0))) :
    ∃ q ∈ connectedComponentIn
        (offCurves (range ∘ bandCurve G (v, 0)) (range ∘ bandCurve G (v', 0))) p,
      q ∈ interior {q | ∀ i (r : ℝ × ℝ), |r.2| < ρ → ε - 1 < Real.cos (r.1 - θ i) →
        G i r ≠ q} := by
  set T := {q | ∀ i (r : ℝ × ℝ), |r.2| < ρ → ε - 1 < Real.cos (r.1 - θ i) → G i r ≠ q}
  set C := offCurves (range ∘ bandCurve G (v, 0)) (range ∘ bandCurve G (v', 0))
  by_cases hband : p ∈ ⋃ i, G i '' (Icc 0 (2 * π) ×ˢ Icc (-ρ) ρ)
  swap
  · refine ⟨p, mem_connectedComponentIn hp, mem_interior.2
      ⟨(⋃ i, G i '' (Icc 0 (2 * π) ×ˢ Icc (-ρ) ρ))ᶜ, fun q' hq' i r hr _ hrq => ?_,
        (isClosed_iUnion_of_finite fun i => ((isCompact_Icc.prod isCompact_Icc).image
          (hG.isBand i).contMDiff.continuous).isClosed).isOpen_compl, hband⟩⟩
    refine hq' (mem_iUnion.2
      ⟨i, (toIcoMod Real.two_pi_pos 0 r.1, r.2), ⟨?_, abs_le.1 hr.le⟩, ?_⟩)
    · have h := toIcoMod_mem_Ico Real.two_pi_pos 0 r.1
      exact ⟨h.1, by linarith [h.2]⟩
    · have hper : Periodic (fun t => G i (t, r.2)) (2 * π) := fun t => (hG.isBand i).periodic t _
      rw [← hrq, toIcoMod, zsmul_eq_mul, hper.sub_int_mul_eq]
  obtain ⟨i, ⟨u, y⟩, ⟨-, hy⟩, rfl⟩ := mem_iUnion.1 hband
  have hρ1 : ρ < 1 := hρ.2.trans_lt (by norm_num)
  have hyρ : |y| ≤ ρ := abs_le.2 hy
  have hw1 : ∀ {w : ℝ}, |w| < ρ → |(w, (0 : ℝ)).1| + |(w, (0 : ℝ)).2| < 1 := fun hw => by
    simpa using hw.trans hρ1
  -- the waves in the band
  have hmeet : ∀ {w : ℝ}, |w| < ρ → ∀ s t : ℝ, |t| < 1 →
      G i (s, t) ∈ circleSet (bandCurve G (w, 0)) → t = w * Real.sin s := by
    intro w hw s t ht h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    obtain ⟨s', hs⟩ := (hG.range_bandCurve _ j).le hj
    have h1 : |wave (w, 0) s'| < 1 := (abs_wave_le _ s').trans_lt (hw1 hw)
    obtain rfl := hG.eq_of_apply_eq j i (s', _) (s, t) h1 ht hs
    obtain ⟨e, k, hk⟩ := (hG.isBand _).injective (s', wave (w, 0) s') (s, t) h1 ht hs
    change wave (w, 0) s' = t at e
    change s' - s = k * (2 * π) at hk
    rw [← e, show s = s' - k * (2 * π) by linarith, Real.sin_sub_int_mul_two_pi]
    simp [wave]
  have hon : ∀ {w : ℝ}, |w| < ρ → ∀ s : ℝ,
      G i (s, w * Real.sin s) ∈ circleSet (bandCurve G (w, 0)) := fun {w} hw s =>
    mem_iUnion.2 ⟨i, (hG.range_bandCurve _ i).ge ⟨s, by simp [wave]⟩⟩
  have hy1 : y ≠ v * Real.sin u := fun h => hp (Or.inl (h ▸ hon hv u))
  have hy2 : y ≠ v' * Real.sin u := fun h => hp (Or.inr (h ▸ hon hv' u))
  have hsin : ∀ {w : ℝ}, |w| < ρ → ∀ s : ℝ, |w * Real.sin s| < ρ := fun hw s => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one s)).trans_lt hw
  -- a connected set off both waves gives a point of its component
  have hconn : ∀ {I : Set ℝ} {γ : ℝ → ℝ × ℝ}, IsPreconnected I → Continuous γ → ∀ t₀ ∈ I,
      γ t₀ = (u, y) → (∀ t ∈ I, |(γ t).2| < 1 ∧ (γ t).2 ≠ v * Real.sin (γ t).1 ∧
        (γ t).2 ≠ v' * Real.sin (γ t).1) →
      ∀ t ∈ I, G i (γ t) ∈ connectedComponentIn C (G i (u, y)) :=
    fun {I γ} hI hγ t₀ ht₀ h0 hav t ht =>
    (hI.image (fun t => G i (γ t))
      ((hG.isBand i).contMDiff.continuous.comp hγ).continuousOn).subset_connectedComponentIn
      ⟨t₀, ht₀, congrArg (G i) h0⟩ (by
        rintro _ ⟨s, hs, rfl⟩ (h | h)
        exacts [(hav s hs).2.1 (hmeet hv _ _ (hav s hs).1 h),
          (hav s hs).2.2 (hmeet hv' _ _ (hav s hs).1 h)])
      ⟨t, ht, rfl⟩
  have hout : ∀ t : ℝ, |t| = 3 / 4 → G i (u, t) ∈ interior T := fun t ht => by
    refine mem_interior.2 ⟨G i '' {r | |r.2| < 1 ∧ ρ < |r.2|}, ?_,
      (hG.isBand i).isOpen_image ((isOpen_lt (continuous_abs.comp continuous_snd)
        continuous_const).inter (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)))
        (fun r hr => hr.1),
      ⟨(u, t), ⟨?_, ?_⟩, rfl⟩⟩
    · rintro _ ⟨r, ⟨hr, hrρ⟩, rfl⟩ j s hs - he
      obtain rfl := hG.eq_of_apply_eq j i s r (hs.trans hρ1) hr he
      obtain ⟨e, -⟩ := (hG.isBand _).injective s r (hs.trans hρ1) hr he
      rw [e] at hs
      exact lt_irrefl _ (hs.trans hrρ)
    · show |t| < 1
      rw [ht]; norm_num
    · show ρ < |t|
      rw [ht]; linarith [hρ.2]
  by_cases hbetween : (v * Real.sin u < y ↔ v' * Real.sin u < y)
  · -- beyond both waves
    obtain ⟨h0, h0'⟩ := abs_lt.1 (hsin hv u)
    obtain ⟨h1, h1'⟩ := abs_lt.1 (hsin hv' u)
    obtain ⟨hy0, hy0'⟩ := abs_le.1 hyρ
    by_cases h : v * Real.sin u < y
    · refine ⟨G i (u, 3 / 4), hconn (I := Icc y (3 / 4)) (γ := fun t => (u, t)) isPreconnected_Icc
        (by fun_prop) y ⟨le_rfl, by linarith [hρ.2]⟩ rfl (fun t ht => ?_) _
        ⟨by linarith [hρ.2], le_rfl⟩, hout _ (by norm_num)⟩
      exact ⟨abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        fun e => by linarith [ht.1, show v * Real.sin u < y from h, show t = _ from e],
        fun e => by linarith [ht.1, hbetween.1 h, show t = _ from e]⟩
    · have hlt : y < v * Real.sin u := lt_of_le_of_ne (not_lt.1 h) hy1
      have hlt' : y < v' * Real.sin u :=
        lt_of_le_of_ne (not_lt.1 fun h' => h (hbetween.2 h')) hy2
      refine ⟨G i (u, -(3 / 4)), hconn (I := Icc (-(3 / 4)) y) (γ := fun t => (u, t))
        isPreconnected_Icc (by fun_prop) y ⟨by linarith [hρ.2], le_rfl⟩ rfl (fun t ht => ?_) _
        ⟨le_rfl, by linarith [hρ.2]⟩, hout _ (by norm_num)⟩
      exact ⟨abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        fun e => by linarith [ht.2, show t = _ from e],
        fun e => by linarith [ht.2, show t = _ from e]⟩
  -- between the waves, towards the opposite angle
  have hs0 : Real.sin u ≠ 0 := fun h => hbetween (by simp [h])
  obtain ⟨w, hw, hyw, hwv, hwv'⟩ : ∃ w : ℝ, |w| < ρ ∧ w * Real.sin u = y ∧ w ≠ v ∧ w ≠ v' := by
    have hcase : (v * Real.sin u < y ∧ y < v' * Real.sin u) ∨
        (v' * Real.sin u < y ∧ y < v * Real.sin u) := by
      rcases lt_or_gt_of_ne hy1 with h | h <;> rcases lt_or_gt_of_ne hy2 with h' | h'
      · exact absurd ⟨fun e => absurd e h.not_gt, fun e => absurd e h'.not_gt⟩ hbetween
      · exact Or.inr ⟨h', h⟩
      · exact Or.inl ⟨h, h'⟩
      · exact absurd ⟨fun _ => h', fun _ => h⟩ hbetween
    have e : y / Real.sin u * Real.sin u = y := div_mul_cancel₀ _ hs0
    refine ⟨y / Real.sin u, ?_, e, fun h => hy1 (h ▸ e).symm, fun h => hy2 (h ▸ e).symm⟩
    rw [abs_div, div_lt_iff₀ (abs_pos.2 hs0)]
    have h1 : |v * Real.sin u| < ρ * |Real.sin u| := by
      rw [abs_mul]; exact mul_lt_mul_of_pos_right hv (abs_pos.2 hs0)
    have h2 : |v' * Real.sin u| < ρ * |Real.sin u| := by
      rw [abs_mul]; exact mul_lt_mul_of_pos_right hv' (abs_pos.2 hs0)
    rw [abs_lt] at h1 h2 ⊢
    rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;> linarith
  -- the interval of angles around `u`
  set k : ℤ := ⌊u / π⌋
  have hlo : (k : ℝ) * π < u := lt_of_le_of_ne ((le_div_iff₀ Real.pi_pos).1 (Int.floor_le _))
    fun h => hs0 (h ▸ Real.sin_int_mul_pi k)
  have hhi : u < ((k : ℝ) + 1) * π := (div_lt_iff₀ Real.pi_pos).1 (Int.lt_floor_add_one _)
  have hne : ∀ s ∈ Ioo ((k : ℝ) * π) (((k : ℝ) + 1) * π), Real.sin s ≠ 0 := by
    rintro s ⟨h1, h2⟩ h
    obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 h
    have a := lt_of_mul_lt_mul_right h1 Real.pi_pos.le
    have b := lt_of_mul_lt_mul_right h2 Real.pi_pos.le
    norm_cast at a b
    omega
  -- one end is opposite to the top
  obtain ⟨s₀, hs₀, hcos⟩ : ∃ s₀ ∈ closure (Ioo ((k : ℝ) * π) (((k : ℝ) + 1) * π)),
      Real.cos (s₀ - θ i) = -1 := by
    have hlt : (k : ℝ) * π < ((k : ℝ) + 1) * π := by linarith [Real.pi_pos]
    rw [closure_Ioo hlt.ne]
    have h1 : Real.cos ((k : ℝ) * π - θ i) ^ 2 = 1 := by
      have h := Real.sin_sq_add_cos_sq ((k : ℝ) * π - θ i)
      rw [Real.sin_sub, Real.sin_int_mul_pi, hθ] at h
      simpa using h
    rcases sq_eq_one_iff.1 h1 with h | h
    · refine ⟨((k : ℝ) + 1) * π, ⟨hlt.le, le_rfl⟩, ?_⟩
      rw [show ((k : ℝ) + 1) * π - θ i = ((k : ℝ) * π - θ i) + π by ring, Real.cos_add_pi, h]
    · exact ⟨(k : ℝ) * π, ⟨le_rfl, hlt.le⟩, h⟩
  obtain ⟨s, hswin, hsI⟩ := mem_closure_iff.1 hs₀ {s | Real.cos (s - θ i) < ε - 1}
    (isOpen_lt (Real.continuous_cos.comp (continuous_id.sub continuous_const)) continuous_const)
    (show Real.cos (s₀ - θ i) < ε - 1 by rw [hcos]; linarith)
  refine ⟨G i (s, w * Real.sin s), hconn (I := Ioo ((k : ℝ) * π) (((k : ℝ) + 1) * π))
    (γ := fun t => (t, w * Real.sin t)) isPreconnected_Ioo (by fun_prop) u ⟨hlo, hhi⟩
    (by rw [hyw]) (fun t ht => ⟨(hsin hw t).trans hρ1,
      fun e => hwv (mul_right_cancel₀ (hne t ht) e),
      fun e => hwv' (mul_right_cancel₀ (hne t ht) e)⟩) s hsI, mem_interior.2 ?_⟩
  refine ⟨G i '' {r | |r.2| < 1 ∧ Real.cos (r.1 - θ i) < ε - 1}, ?_,
    (hG.isBand i).isOpen_image ((isOpen_lt (continuous_abs.comp continuous_snd)
      continuous_const).inter (isOpen_lt (Real.continuous_cos.comp
        (continuous_fst.sub continuous_const)) continuous_const)) (fun r hr => hr.1),
    ⟨(s, w * Real.sin s), ⟨(hsin hw s).trans hρ1, hswin⟩, rfl⟩⟩
  rintro _ ⟨r, ⟨hr, hrc⟩, rfl⟩ j q hq hqc he
  obtain rfl := hG.eq_of_apply_eq j i q r (hq.trans hρ1) hr he
  obtain ⟨-, l, hl⟩ := (hG.isBand _).injective q r (hq.trans hρ1) hr he
  rw [show q.1 - θ j = r.1 - θ j + l * (2 * π) by linarith,
    Real.cos_add_int_mul_two_pi] at hqc
  linarith

end FloerTheory.BorderedUniqueness

end
