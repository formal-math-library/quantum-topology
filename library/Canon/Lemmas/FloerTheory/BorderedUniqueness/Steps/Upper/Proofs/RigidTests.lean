/-
Lemmas only: test points at which the discs of the pairs of a thin left triple are constant.
-/
import Canon.Lemmas.FloerApplications.Based.NICE.CellsIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Proofs.ThinMarks
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.LeftTests
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveRigid

/-!
# Rigid test points of a left triple

Small waves in the left bands of an admissible piece have thin triangles inside the windows of the
tops of bands that every region of the left lower circles and the cores leaves.  Finitely many
points of the left part off the triangles then meet every region outside them, so a disc of one of
the three pairs that is zero there and at the basepoint has domain zero and is constant.

## Main results

* `FloerTheory.BorderedUniqueness.basepoint_mem_component_of_notMem_leftPart`: outside the left part
  there is one region.
* `FloerTheory.BorderedUniqueness.exists_rigidTests`: the test points.
* `FloerTheory.BorderedUniqueness.IsThinTriangles.mono`: more test points off the triangles.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 CurveFamily
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave topPoint topAngle)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower
  isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- Thin triangles stay so for more test points off them. -/
theorem IsThinTriangles.mono {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] [Nonempty S'] {m : ℕ} {U P P' : Set S'} {α β γ : Fin m → Circle → S'}
    {xL yL vL : Fin m → S'} {Ψ : Fin m → C(closedBall (0 : ℂ) 1, S')}
    (h : IsThinTriangles U P α β γ xL yL vL Ψ) (hP : P ⊆ P') (hΨ : ∀ k z, Ψ k z ∉ P') :
    IsThinTriangles U P' α β γ xL yL vL Ψ :=
  { h with
    notMem := hΨ
    eq_thinPart := fun f w hf hW hfP => h.eq_thinPart f w hf hW fun z p hp =>
      ⟨(hfP z p hp).1, fun h' => (hfP z p hp).2 (hP h')⟩ }

/-- Two tuples of one point of the symmetric product with the same circles are equal. -/
private theorem eq_of_mk_eq_mk {S : Type*} [TopologicalSpace S] {d : ℕ} {R : Fin d → Set S}
    (hR : Pairwise (Disjoint on R)) {s t : Fin d → S} (hs : ∀ m, s m ∈ R m) (ht : ∀ m, t m ∈ R m)
    (h : SymmetricProductSpace.mk s = SymmetricProductSpace.mk t) : s = t := by
  obtain ⟨π', hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff t s).1 h.symm
  funext m
  have hm : π' m = m := by_contra fun hne =>
    disjoint_left.1 (hR hne) (ht (π' m)) (show (t ∘ π') m ∈ R m from congrFun hπ m ▸ hs m)
  rw [congrFun hπ m, Function.comp_apply, hm]

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **Outside the left part there is one region** of the left lower circles and any set in the left
core, that of the basepoint. -/
theorem basepoint_mem_component_of_notMem_leftPart (i : Fin 2) {X : Set (GluedSurface L H)}
    (hX : X ⊆ leftCore L H) {p : GluedSurface L H} (hp : p ∉ leftPart L H)
    (hp' : p ∈ (circleSet (leftLower L H i) ∪ X)ᶜ) :
    gluedBasepoint L H ∈ connectedComponentIn (circleSet (leftLower L H i) ∪ X)ᶜ p := by
  refine basepoint_mem_connectedComponentIn_left L H i (ρ := 3 / 16)
    ⟨by norm_num, by norm_num⟩ (disjoint_left.2 ?_) ?_ hp'
  · intro q hq hqR
    obtain ⟨x, hx, rfl⟩ := hX hq
    obtain ⟨y, hy, he⟩ := hqR
    obtain ⟨z, hz, hz1, rfl, rfl⟩ := (left_eq_right_iff L H
      (mem_left_of_notMem L H (by norm_num)
        (notMem_disc_of_ball (show (1 / 4 : ℝ) < 1 / 3 by norm_num) hx))
      (mem_right_of_notMem L H (by norm_num) hy)).1 he.symm
    have h3 : 1 / 3 ≤ ‖z‖ := not_lt.1 fun h => hx ⟨z, mem_ball_zero_iff.2 h, rfl⟩
    refine hy ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
    linarith
  · by_cases hR : p ∈ rightPart L H
    · obtain ⟨y, hy, rfl⟩ := hR
      exact ⟨y, fun h => hy (image_mono (closedBall_subset_closedBall (by norm_num)) h), rfl⟩
    obtain ⟨θ, -, rfl⟩ := exists_neckAt_of_notMem L H hp hR
    rw [neckAt_eq_right_symm L H ⟨by norm_num, by norm_num⟩]
    refine ⟨_, fun h => ?_, rfl⟩
    have hn := norm_neckAt (θ := -θ) (show (0 : ℝ) ≤ 1 / (16 * (1 / 4)) by norm_num)
    rw [symm_mem_disc_iff H (hn.trans_lt (by norm_num)) (by norm_num), hn] at h
    norm_num at h

/-- [F: LEFT-RIGID] **Test points at which the discs of the left pairs are rigid.** -/
theorem exists_rigidTests {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) (hadm : L.IsAdmissible) {U : L.Surface → Set (GluedSurface L H)}
    (hU : ∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (U p) ∧ left L H p ∈ U p)
    (hUd : (L.alphaSet ∩ L.betaSet).Pairwise (Disjoint on U)) :
    ∃ τ > 0, ∀ v v' : ℝ, |v| < τ → |v'| < τ → v ≠ v' → (v = 0 ∨ v' = 0) → ∀ (i : Fin 2)
      {P : Set (GluedSurface L H)} {σ : Equiv.Perm (Fin L.genus)}
      {xs ys : Fin L.genus → GluedSurface L H}
      {Ψ : Fin L.genus → C(closedBall (0 : ℂ) 1, GluedSurface L H)},
    (∀ l, ∃ p ∈ L.alphaSet ∩ L.betaSet, xs l ∈ U p ∧ ys l ∈ U p) →
    IsThinTriangles (leftPart L H) P (leftLower L H i) (bandCurve GB (v, 0) ∘ σ)
      (bandCurve GB (v', 0) ∘ σ) xs (fun l => topPoint GB (v, 0) (v', 0) (σ l)) ys Ψ →
    ∀ {X : Set (GluedSurface L H)}, interior X = ∅ →
    ∃ O : Set (GluedSurface L H), O.Finite ∧ O ⊆ leftPart L H ∧
      (∀ l, Disjoint (range (Ψ l)) O) ∧
      Disjoint O (X ∪ (circleSet (lowerCircle L H) ∪ circleSet (bandCurve GB (v, 0)) ∪
        circleSet (bandCurve GB (v', 0)))) ∧
      ∀ k : Fin 3, ∀ A B : Fin L.genus → Circle → GluedSurface L H,
        (A, B) = (![(leftLower L H i, bandCurve GB (v, 0)),
          (bandCurve GB (v, 0), bandCurve GB (v', 0)),
          (leftLower L H i, bandCurve GB (v', 0))] k :
          (Fin L.genus → Circle → GluedSurface L H) × _) →
        ∀ g g', g ∈ torus (range ∘ A) ∩ torus (range ∘ B) →
          g' ∈ torus (range ∘ A) ∩ torus (range ∘ B) →
        ∀ φ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) g g',
          (∀ q : (leftBased L H i).Surface, q ∈ O ∪ {gluedBasepoint L H} →
            HasClassMultiplicity SymmetricProductSpace.mk (range ∘ A) (range ∘ B)
              (id q : GluedSurface L H) φ 0) →
          ∀ u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
            (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
            (torus (range ∘ A)) (torus (range ∘ B)) g g' φ, ∀ z z', u z = u z' := by
  classical
  have hT := isOfType_gluedSurface L H
  have := hT.compactSpace
  have := hT.connectedSpace
  -- the cores are the left β-circles
  have hcore : ∀ l, range (bandCurve GB 0 l) = range (leftUpper L H l) := hGL.core
  have hemb := (hGL.bands.isCircleSystem_waveGraph (v := 0) (by simp)
    ).isSmoothEmbedding_circleDescent
  have hc₀ : ∀ i, IsDiagramFamily (leftBased L H i) (bandCurve GB 0) := fun i =>
    (isDiagramFamily_upper (leftBased L H i)).of_range_eq hemb hcore
  have hx₀ : ∀ i, CurveFamily.Crosses (leftLower L H i) (bandCurve GB 0) := fun i =>
    FarFloer.Signs.crosses_of_range_eq (leftBased L H i).lower_isSmoothEmbedding
      (leftBased L H i).lower_disjoint (leftBased L H i).upper_isSmoothEmbedding
      (leftBased L H i).upper_disjoint hemb (hc₀ i).disjoint (leftBased L H i).transverse
      (congrArg range (funext hcore))
  have hlower : ∀ i, circleSet (leftLower L H i) ⊆ circleSet (gluedBased L H).lower := fun i => by
    refine iUnion_subset fun k => subset_iUnion_of_subset
      ((lowerIndex L H).symm (lowerPlace L H i (Sum.inl k))) (Eq.subset ?_)
    exact (congrArg range (congrArg (lowerCircle L H) ((lowerIndex L H).apply_symm_apply _))).symm
  have hsub : leftCore L H ⊆ leftPart L H := image_mono fun x hx =>
    notMem_disc_of_ball (show (1 / 4 : ℝ) < 1 / 3 by norm_num) hx
  have hband : ∀ l (q : ℝ × ℝ), |q.2| < 1 → GB l q ∈ interior (leftCore L H) := fun l q hq =>
    notMem_compl_iff.1 (hGL.bands.notMem l q hq)
  choose Q hQ hwit using fun i => FarFloer.Based.exists_isCircleWitness
    (isAdmissible_leftBased L H i hadm)
  -- thin bands
  have hscale : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i : Fin 2,
      (∀ q ∈ Q i, ∀ l (r : ℝ × ℝ), |r.2| < ρ → GB l r ≠ q) ∧
      ∀ p ∈ offCurves (range ∘ leftLower L H i) (range ∘ bandCurve GB 0),
        ∃ q ∈ connectedComponentIn (offCurves (range ∘ leftLower L H i)
          (range ∘ bandCurve GB 0)) p,
          q ∈ interior {q' | ∀ l (r : ℝ × ℝ), |r.2| < ρ → GB l r ≠ q'} :=
    eventually_all.2 fun i => ((hQ i).eventually_all.2 fun q hq =>
      eventually_forall_strip_ne hGL.bands fun h => disjoint_left.1 (hwit i).1 (Or.inr hq)
        (Or.inr ((show circleSet (bandCurve GB 0) = circleSet (leftBased L H i).upper from
          iUnion_congr hcore) ▸ h))).and
      (eventually_forall_region_far hGL.bands (leftBased L H i).isCurveFamily_lower (hx₀ i))
  obtain ⟨ρ, hρQ, hρ⟩ := (hscale.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hρ1 : ρ ≤ 1 := hρ.2.trans (by norm_num)
  set G : Fin L.genus → ℝ × ℝ → GluedSurface L H := fun l q => GB l (q.1, ρ * q.2) with hGdef
  have hsc : ∀ {q : ℝ × ℝ}, |q.2| < 1 → |ρ * q.2| < 1 := fun hq =>
    Surgery.abs_mul_lt hρ.1 hρ1 hq
  have hlt : ∀ {q : ℝ × ℝ}, |q.2| < 1 → |ρ * q.2| < ρ := fun hq => by
    rw [abs_mul, abs_of_pos hρ.1]
    exact mul_lt_of_lt_one_right hρ.1 hq
  have hGK : ∀ i, IsBandFamily (range (leftBased L H i).w ∪ Q i) G := fun i =>
    { isBand := fun l => Surgery.isBand_scale (hGL.bands.isBand l) hρ.1 hρ1
      eq_of_apply_eq := fun l j p q hp hq => hGL.bands.eq_of_apply_eq l j _ _ (hsc hp) (hsc hq)
      notMem := fun l p hp h => h.elim
        (fun ⟨_, hw⟩ => gluedBasepoint_notMem_leftPart
          ((show GB l (p.1, ρ * p.2) = gluedBasepoint L H from hw.symm) ▸
            hsub (interior_subset (hband l (p.1, ρ * p.2) (hsc hp)))))
        fun h => (hρQ i).1 _ h l _ (hlt hp) rfl }
  have hG0 : bandCurve G 0 = bandCurve GB 0 := by
    have h := bandCurve_scale GB hρ.1.ne' 0
    simp only [Prod.fst_zero, Prod.snd_zero, zero_div] at h
    exact h
  have hoff : ∀ i l u, Real.sin u = 0 → G l (u, 0) ∉ circleSet (leftLower L H i) :=
    fun i l u hu h => hGL.off l u hu (hlower i (by simpa [G] using h))
  have hfar : ∀ i, ∀ p ∈ offCurves (range ∘ leftLower L H i) (range ∘ bandCurve G 0),
      ∃ q ∈ connectedComponentIn (offCurves (range ∘ leftLower L H i) (range ∘ bandCurve G 0)) p,
        ∀ l (r : ℝ × ℝ), |r.2| < 1 → G l r ≠ q := fun i p hp => by
    rw [hG0] at hp ⊢
    obtain ⟨q, hq, hqi⟩ := (hρQ i).2 p hp
    exact ⟨q, hq, fun l r hr => interior_subset hqi l (r.1, ρ * r.2) (hlt hr)⟩
  -- the copies of the generators near the given points
  have hinj : InjOn (left L H) (L.alphaSet ∩ L.betaSet) := (left L H).injOn.mono fun p hp => by
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hp.2
    exact mem_piece L H (notMem_disc L (beta_notMem L j s) (ball_subset_ball (by norm_num)))
  have hXsub : ∀ i, circleSet (leftLower L H i) ∩ circleSet (bandCurve G 0) ⊆
      left L H '' (L.alphaSet ∩ L.betaSet) := by
    rintro i q ⟨hA, hB⟩
    rw [hG0, show circleSet (bandCurve GB 0) = circleSet (leftBased L H i).upper from
      iUnion_congr hcore] at hB
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hB
    have hd := notMem_disc L (beta_notMem L j s) (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
    exact ⟨L.beta j s, ⟨(left_mem_leftBased_iff L H i hd).1.1 (.inl hA),
      mem_iUnion.2 ⟨j, s, rfl⟩⟩, rfl⟩
  choose τ₂ hτ₂ εs hεs hshift using fun i => exists_waveShifts (ι := Bool)
    (D := leftBased L H i) (hG0 ▸ hc₀ i) (hG0 ▸ hx₀ i) (hQ i)
    (hG0 ▸ (hwit i).of_range_eq hcore) (hGK i) (hoff i)
    (U := fun r => ⋃ p ∈ {p ∈ L.alphaSet ∩ L.betaSet | left L H p = r}, U p) fun r hr => by
      obtain ⟨p, hp, rfl⟩ := hXsub i hr
      exact Filter.mem_of_superset ((hU p hp).1.mem_nhds (hU p hp).2)
        fun x hx => mem_iUnion₂.2 ⟨p, ⟨hp, rfl⟩, hx⟩
  choose τ₁ hτ₁ hjump using fun i => exists_wave_jump_zero (hGK i)
    (leftBased L H i).isCurveFamily_lower (hoff i)
  refine ⟨ρ * min (min (τ₁ 0) (τ₁ 1)) (min (τ₂ 0) (τ₂ 1)),
    mul_pos hρ.1 (lt_min (lt_min (hτ₁ 0).1 (hτ₁ 1).1) (lt_min (hτ₂ 0) (hτ₂ 1))),
    fun v v' hv hv' hne hor i {P σ xs ys Ψ} hnear hΨ X hX => ?_⟩
  have hsmall : ∀ w : ℝ, |w| < ρ * min (min (τ₁ 0) (τ₁ 1)) (min (τ₂ 0) (τ₂ 1)) →
      |w / ρ| < τ₁ i ∧ |w / ρ| < τ₂ i := fun w hw => by
    have hw' : |w / ρ| < min (min (τ₁ 0) (τ₁ 1)) (min (τ₂ 0) (τ₂ 1)) := by
      rw [abs_div, abs_of_pos hρ.1, div_lt_iff₀' hρ.1]
      exact hw
    simp only [lt_min_iff] at hw'
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw'
    fin_cases i <;> [exact ⟨h1, h3⟩; exact ⟨h2, h4⟩]
  set b : Bool → ℝ := fun k => (cond k v' v) / ρ with hbdef
  have hb : ∀ k, |b k| < τ₁ i ∧ |b k| < τ₂ i := fun k => by
    cases k
    exacts [hsmall v hv, hsmall v' hv']
  obtain ⟨hd, hx, e, hI⟩ := hshift i b fun k => (hb k).2
  have hne' : b false ≠ b true := fun h => hne ((div_left_inj' hρ.1.ne').1 h)
  have hvec : ∀ k, bandCurve G (b k, 0) = bandCurve GB (cond k v' v, 0) := fun k => by
    simpa using bandCurve_scale GB hρ.1.ne' (cond k v' v, 0)
  have htop : topPoint G (b false, 0) (b true, 0) = topPoint GB (v, 0) (v', 0) := by
    simpa [hbdef, hGdef] using topPoint_scale hGL.bands.isBand hρ.1 (v, 0) (v', 0)
  have hgen : ∀ k l, b k ≠ b l → CurveFamily.Crosses (bandCurve G (b k, 0))
      (bandCurve G (b l, 0)) := fun k l h => (hI.generic k l h).1
  obtain ⟨hbc, h3⟩ := hI.generic false true hne'
  have hs : ∀ k, |((b k, 0) : ℝ × ℝ).1| + |((b k, 0) : ℝ × ℝ).2| < τ₁ i := fun k => by
    simpa using (hb k).1
  have hs1 : ∀ k, |((b k, 0) : ℝ × ℝ).1| + |((b k, 0) : ℝ × ℝ).2| < 1 := fun k =>
    (hs k).trans_le (hτ₁ i).2
  have hla : CurveFamily.IsCurveFamily (leftLower L H i) := (leftBased L H i).isCurveFamily_lower
  -- the thin classes of the copies
  have hall : ∀ (g : _) (k l : Bool), b k ≠ b l → ∀ wk wl : ℝ × ℝ, wk = (b k, 0) → wl = (b l, 0) →
      ∃ (ψ : TriangleClass (torus (range ∘ leftLower L H i)) (torus (range ∘ bandCurve G wk))
          (torus (range ∘ bandCurve G wl)) (e k g).1
          (SymmetricProductSpace.mk (topPoint G wk wl)) (e l g).1) (f : GluedSurface L H → ℤ),
      IsTriangleIndex (range ∘ leftLower L H i) (range ∘ bandCurve G wk)
        (range ∘ bandCurve G wl) ψ 0 ∧
      HS.IsTriangleMultiplicities (leftLower L H i) (bandCurve G wk) (bandCurve G wl) ψ f ∧
      ∀ p, p ∉ circleSet (leftLower L H i) → p ∉ circleSet (bandCurve G wk) →
        p ∉ circleSet (bandCurve G wl) → (∀ j (q : ℝ × ℝ), |q.2| < 1 →
          εs i - 1 < Real.cos (q.1 - topAngle G wk wl j) → G j q ≠ p) → f p = 0 := by
    rintro g k l hkl _ _ rfl rfl
    obtain ⟨σg, pg, yg, -, -, -, hey, hreg⟩ := hI.copies g
    obtain ⟨ψ, f, hμ, hf, hz⟩ := exists_thinClass_of_waveRegions (hGK i) (hs1 k) (hs1 l) hla
      (fun m => ((leftBased L H i).lower_isSmoothEmbedding m).contMDiff.comp contMDiff_circleExp)
      (hx k) (hgen k l hkl) (hx l) (hI.generic k l hkl).2 (fun m => hreg k l hkl m)
    rw [hey k, hey l]
    exact ⟨ψ, f, hμ, hf, fun p h₁ h₂ h₃ => (hz p h₁ h₂ h₃).2⟩
  have hv₀ : bandCurve G (b false, 0) = bandCurve GB (v, 0) := hvec false
  have hv₁ : bandCurve G (b true, 0) = bandCurve GB (v', 0) := hvec true
  rw [← hv₀, ← hv₁, ← htop] at hΨ
  rw [← hv₀, ← hv₁]
  -- the vertices are copies of one generator
  have hWl : ∀ l, xs l ∈ range (leftLower L H i l) ∧ ys l ∈ range (leftLower L H i l) := fun l => by
    have hW := hΨ.triangle l
    refine ⟨?_, ?_⟩
    · rw [← hW.1 ⟨-Complex.I, by simp⟩ rfl]
      exact hW.2.2.2.1 _ (by simp) (by simp)
    · rw [← hW.2.2.1 ⟨Complex.I, by simp⟩ rfl]
      exact hW.2.2.2.1 _ (by simp) (by simp)
  have hσT : ∀ w : ℝ × ℝ, torus (range ∘ (bandCurve G w ∘ σ)) = torus (range ∘ bandCurve G w) :=
    fun w => torus_comp_perm (range ∘ bandCurve G w) σ
  have hW := hΨ.isWhitneyTriangle_thinPart
  have hxs : SymmetricProductSpace.mk xs ∈ torus (range ∘ leftLower L H i) ∩
      torus (range ∘ bandCurve G (b false, 0)) := by
    have h1 := hW.1 ⟨-Complex.I, by simp⟩ rfl
    rw [← hσT (b false, 0), ← h1]
    exact ⟨hW.2.2.2.1 _ (by simp) (by simp), hW.2.2.2.2.1 _ (by simp) (by simp) (by simp)⟩
  have hys : SymmetricProductSpace.mk ys ∈ torus (range ∘ leftLower L H i) ∩
      torus (range ∘ bandCurve G (b true, 0)) := by
    have h1 := hW.2.2.1 ⟨Complex.I, by simp⟩ rfl
    rw [← hσT (b true, 0), ← h1]
    exact ⟨hW.2.2.2.1 _ (by simp) (by simp), hW.2.2.2.2.2 _ (by simp) (by simp) (by simp)⟩
  obtain ⟨g₀, hg₀⟩ := (e false).surjective ⟨SymmetricProductSpace.mk xs, hxs⟩
  obtain ⟨g₁, hg₁⟩ := (e true).surjective ⟨SymmetricProductSpace.mk ys, hys⟩
  have hg₀' : (e false g₀).1 = SymmetricProductSpace.mk xs := congrArg Subtype.val hg₀
  have hg₁' : (e true g₁).1 = SymmetricProductSpace.mk ys := congrArg Subtype.val hg₁
  obtain rfl : g₀ = g₁ := by
    obtain ⟨σ₀, p₀, y₀, -, hy₀, hgp₀, hey₀, -⟩ := hI.copies g₀
    obtain ⟨σ₁, p₁, y₁, -, hy₁, hgp₁, hey₁, -⟩ := hI.copies g₁
    have hx' : y₀ false = xs := eq_of_mk_eq_mk (leftBased L H i).lower_disjoint
      (fun m => (hy₀ false m).1.1) (fun m => (hWl m).1) ((hey₀ false).symm.trans hg₀')
    have hy' : y₁ true = ys := eq_of_mk_eq_mk (leftBased L H i).lower_disjoint
      (fun m => (hy₁ true m).1.1) (fun m => (hWl m).2) ((hey₁ true).symm.trans hg₁')
    refine Subtype.ext (hgp₀.trans ((congrArg _ (funext fun m => ?_)).trans hgp₁.symm))
    obtain ⟨p, hp, hxp, hyp⟩ := hnear m
    obtain ⟨q₀, ⟨hq₀, h₀⟩, hxq⟩ := mem_iUnion₂.1 (hx' ▸ (hy₀ false m).2.1)
    obtain ⟨q₁, ⟨hq₁, h₁⟩, hyq⟩ := mem_iUnion₂.1 (hy' ▸ (hy₁ true m).2.1)
    rw [← h₀, ← h₁]
    refine congrArg _ ?_
    rw [hUd.eq hq₀ hp (not_disjoint_iff.2 ⟨_, hxq, hxp⟩),
      hUd.eq hq₁ hp (not_disjoint_iff.2 ⟨_, hyq, hyp⟩)]
  have h₀ := hall g₀ false true hne' _ _ rfl rfl
  rw [hg₀', hg₁'] at h₀
  obtain ⟨ψ₀, f₀, hμ₀, hf₀, hz₀⟩ := h₀
  -- the triangles stay in the windows
  have hK : range (leftBased L H i).w ⊆ range (leftBased L H i).w ∪ Q i := subset_union_left
  have hcore' : circleSet (bandCurve G 0) = circleSet (leftBased L H i).upper := by
    rw [hG0]
    exact iUnion_congr hcore
  have hc₀' : IsDiagramFamily (leftBased L H i) (bandCurve G 0) := hG0 ▸ hc₀ i
  have hx₀' : CurveFamily.Crosses (leftLower L H i) (bandCurve G 0) := hG0 ▸ hx₀ i
  have hzero : ∀ {k}, b k = 0 → ((b k, 0) : ℝ × ℝ) = 0 := fun h => by rw [h]; rfl
  have hor' : b false = 0 ∨ b true = 0 := hor.imp (fun h => by simp [hbdef, h])
    fun h => by simp [hbdef, h]
  obtain ⟨c, hc, hcτ, hcase⟩ : ∃ c : ℝ, c ≠ 0 ∧ |c| < τ₁ i ∧
      ((b false, (0 : ℝ)) = 0 ∧ (b true, (0 : ℝ)) = (c, 0) ∨
        (b false, (0 : ℝ)) = (c, 0) ∧ (b true, (0 : ℝ)) = 0) := by
    rcases hor' with h | h
    · exact ⟨b true, fun h' => hne' (h.trans h'.symm), (hb true).1, Or.inl ⟨hzero h, rfl⟩⟩
    · exact ⟨b false, fun h' => hne' (h'.trans h.symm), (hb false).1, Or.inr ⟨rfl, hzero h⟩⟩
  obtain ⟨M, -, hM, hkill⟩ := hjump i (hεs i) hc hcτ hcase
  have hwin := fun q hq hqwin => notMem_range_of_thinClass (q := q) (D := leftBased L H i) (hGK i)
    hK (isAdmissible_leftBased L H i hadm) hc₀' hcore' (hfar i) (hτ₁ i) (hor'.imp hzero hzero)
    (hs false) (hs true) (hx false) hbc (hx true) (M := M) (ε := εs i)
    (fun u hu => ⟨(hM u hu).1, (hM u hu).2.1, (hM u hu).2.2.1, interior_subset (hM u hu).2.2.2.1⟩)
    hkill (fun m => gluedBasepoint_notMem_leftPart) hΨ hμ₀ hf₀ hz₀ hq hqwin
  -- the test points
  have hclosed : ∀ {c : Fin L.genus → Circle → GluedSurface L H}, IsCurveFamily c →
      IsClosed (circleSet c) := fun h =>
    isClosed_iUnion_of_finite fun j => (isCompact_range (h.continuous j)).isClosed
  have hZ : interior (circleSet (lowerCircle L H) ∪ X) = ∅ := by
    show interior ((⋃ k, range (lowerCircle L H k)) ∪ X) = ∅
    rw [interior_union_isClosed_of_interior_empty
      (isClosed_iUnion_of_finite fun k => (isCompact_range
        ((lowerCircle_spec L H).1 k).isEmbedding.continuous).isClosed) hX]
    exact interior_eq_empty_iff_dense_compl.2 (dense_compl_lower L H)
  have hlb := (hGK i).isCurveFamily_bandCurve (hs1 false)
  have hlc := (hGK i).isCurveFamily_bandCurve (hs1 true)
  obtain ⟨O, hO, hOU, hmeet⟩ := exists_finite_thinMarks hla hlb hlc (hx false) hbc (hx true) h3 hZ
    (isClosed_iUnion_of_finite fun l => (isCompact_range (Ψ l).continuous).isClosed) (leftPart L H)
  refine ⟨O, hO, fun o ho => (hOU ho).1, fun l => disjoint_right.2 fun o ho h =>
    (hOU ho).2 (Or.inl (Or.inr (mem_iUnion.2 ⟨l, h⟩))), disjoint_left.2 fun o ho h => ?_,
    fun k A B hAB g g' hg hg' φ hmult u hu => ?_⟩
  · refine (hOU ho).2 ?_
    rcases h with h | (h | h) | h
    exacts [Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inl (Or.inl h)), Or.inr (Or.inl (Or.inr h)),
      Or.inr (Or.inr h)]
  -- a point off the curves and the windows has a test point or the basepoint in its region
  set C := circleSet (leftLower L H i) ∪ circleSet (bandCurve G (b false, 0)) ∪
    circleSet (bandCurve G (b true, 0))
  have hnear' : ∀ q ∉ C, (∀ j (r : ℝ × ℝ), |r.2| < 1 →
      εs i - 1 < Real.cos (r.1 - topAngle G (b false, 0) (b true, 0) j) → G j r ≠ q) →
      ∃ o ∈ O ∪ {gluedBasepoint L H}, o ∈ connectedComponentIn Cᶜ q := fun q hq hqwin => by
    obtain ⟨o, ho, hoc⟩ := hmeet q fun h => h.elim
      (fun h => (mem_iUnion.1 h).elim (hwin q hq hqwin)) hq
    rcases ho with ho | ho
    · exact ⟨o, Or.inl ho, hoc⟩
    refine ⟨_, Or.inr rfl, ?_⟩
    have hoC : o ∈ Cᶜ := connectedComponentIn_subset _ _ hoc
    rw [connectedComponentIn_eq hoc]
    simp only [C, union_assoc] at hoC ⊢
    refine basepoint_mem_component_of_notMem_leftPart i (union_subset ?_ ?_) ho hoC
    all_goals
      refine iUnion_subset fun l => ?_
      rintro _ h
      obtain ⟨t, rfl⟩ := ((hGK i).range_bandCurve _ l).le h
      exact interior_subset (hband l (t, ρ * _)
        (hsc ((Isotopy.abs_wave_le _ t).trans_lt (hs1 _))))
  -- domains of pairs vanish there
  have hdom : ∀ {A B : Fin L.genus → Circle → GluedSurface L H}, IsCurveFamily A →
      IsCurveFamily B → circleSet A ⊆ C → circleSet B ⊆ C →
      ∀ {g g' : SymmetricProductSpace (GluedSurface L H) L.genus}
        {φ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) g g'}
        {f : GluedSurface L H → ℤ}, IsDomain (range ∘ A) (range ∘ B) φ f →
      (∀ q, q ∈ O ∪ {gluedBasepoint L H} → IsClassMultiplicity (range ∘ A) (range ∘ B) q φ 0) →
      ∀ q ∉ C, (∀ j (r : ℝ × ℝ), |r.2| < 1 →
        εs i - 1 < Real.cos (r.1 - topAngle G (b false, 0) (b true, 0) j) → G j r ≠ q) →
      f q = 0 := by
    intro A B hA' hB' hAC hBC g g' φ f hf hmult q hq hqwin
    obtain ⟨o, ho, hoc⟩ := hnear' q hq hqwin
    have hsub' : Cᶜ ⊆ offCurves (range ∘ A) (range ∘ B) := fun r hr h =>
      h.elim (fun h => hr (hAC h)) fun h => hr (hBC h)
    have ho' := connectedComponentIn_mono q hsub' hoc
    rw [← hf.eq_of_mem_connectedComponentIn
      (fun k => (isCompact_range (hA'.continuous k)).isClosed)
      (fun k => (isCompact_range (hB'.continuous k)).isClosed) (hsub' hq) ho']
    exact (((hf o (connectedComponentIn_subset _ _ ho')) 0).1 (hmult o ho)).symm
  -- the lower circles and either family
  have hlowpair : ∀ k : Bool, ∀ g g', g ∈ torus (range ∘ leftLower L H i) ∩
        torus (range ∘ bandCurve G (b k, 0)) →
      g' ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve G (b k, 0)) →
    ∀ φ : WhitneyClass (torus (range ∘ leftLower L H i))
        (torus (range ∘ bandCurve G (b k, 0))) g g',
      (∀ q, q ∈ O ∪ {gluedBasepoint L H} →
        IsClassMultiplicity (range ∘ leftLower L H i) (range ∘ bandCurve G (b k, 0)) q φ 0) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
        (torus (range ∘ leftLower L H i)) (torus (range ∘ bandCurve G (b k, 0))) g g' φ,
      ∀ z z', u z = u z' := by
    intro k g g' hg hg' φ hmult u hu
    obtain ⟨f, μ, hf, hμ, hconst⟩ := forall_eq_of_domain_eq_zero
      (D := leftBased L H i) (isDiagramFamily_lower (leftBased L H i)) (hd k) (hx k) hg hg' hu
    refine hconst ?_
    have hCk : circleSet (bandCurve G (b k, 0)) ⊆ C := fun q h => by
      cases k
      exacts [Or.inl (Or.inr h), Or.inr h]
    have hff : ∀ q, q ∉ circleSet (leftLower L H i) →
        (∀ j (r : ℝ × ℝ), |r.2| < 1 → G j r ≠ q) → f q = 0 := fun q hq hqfar =>
      hdom hla ((hGK i).isCurveFamily_bandCurve (hs1 k)) (fun r h => Or.inl (Or.inl h)) hCk hf
        hmult q
        (fun h => h.elim (fun h => h.elim hq
          (notMem_circleSet_bandCurve_of_far (hGK i) (hs1 false) hqfar))
          (notMem_circleSet_bandCurve_of_far (hGK i) (hs1 true) hqfar))
        fun j r hr _ => hqfar j r hr
    have hreach : ∀ (g : GluedSurface L H → ℤ)
        {x y : SymmetricProductSpace (GluedSurface L H) L.genus}
        {φ' : WhitneyClass (torus (range ∘ leftLower L H i)) (torus (range ∘ bandCurve G 0)) x y},
        IsDomain (range ∘ leftLower L H i) (range ∘ bandCurve G 0) φ' g →
        (∀ q ∈ offCurves (range ∘ leftLower L H i) (range ∘ bandCurve G 0),
          (∀ j (r : ℝ × ℝ), |r.2| < 1 → G j r ≠ q) → g q = f q) →
        ∀ q ∈ offCurves (range ∘ leftLower L H i) (range ∘ bandCurve G 0), g q = 0 := by
      intro g x y φ' hg hgf q hq
      obtain ⟨q', hq', hfar'⟩ := hfar i q hq
      have hq'o := connectedComponentIn_subset _ _ hq'
      rw [← hg.eq_of_mem_connectedComponentIn
        (fun k => (isCompact_range (hla.continuous k)).isClosed)
        (fun k => (isCompact_range
          (((hGK i).isCurveFamily_bandCurve (by simp)).continuous k)).isClosed) hq hq',
        hgf q' hq'o hfar']
      exact hff q' (fun h => hq'o (Or.inl h)) hfar'
    have hcoreCase : ∀ w : ℝ × ℝ, w = 0 →
        ∀ {x y : SymmetricProductSpace (GluedSurface L H) L.genus}
          {φ' : WhitneyClass (torus (range ∘ leftLower L H i)) (torus (range ∘ bandCurve G w)) x y},
        IsDomain (range ∘ leftLower L H i) (range ∘ bandCurve G w) φ' f →
        ∀ q ∈ offCurves (range ∘ leftLower L H i) (range ∘ bandCurve G w), f q = 0 := by
      rintro _ rfl x y φ' hf'
      exact hreach f hf' fun _ _ _ => rfl
    rcases eq_or_ne (b k) 0 with h | h
    · exact hcoreCase _ (hzero h) hf
    have hl : b (!k) = 0 := by
      cases k
      exacts [hor'.resolve_left h, hor'.resolve_right h]
    have hkl : b k ≠ b (!k) := fun e' => h (e'.trans hl)
    have hcross : ∀ w : ℝ × ℝ, w = (b (!k), 0) →
        CurveFamily.Crosses (bandCurve G (b k, 0)) (bandCurve G w) := by
      rintro _ rfl
      exact hgen k (!k) hkl
    refine eq_zero_of_waveTriangles_of_cores (D := leftBased L H i) (hGK i) hK
      ((hb k).1.trans_le (hτ₁ i).2) hc₀' hx₀' (hd k) (hx k) (hcross 0 (hzero hl).symm)
      (R := fun z y => ∃ g, (e k g).1 = z ∧ (e (!k) g).1 = y) ?_ (fun z hz => ?_) hg hg' hf hμ
      fun x y φ' f' hx' hy' hf' _ hgf => ?_
    · rintro z z' y ⟨x, rfl, hxy⟩ ⟨x', rfl, hxy'⟩
      rw [(e (!k)).injective (Subtype.ext (hxy.trans hxy'.symm))]
    · obtain ⟨x, hxz⟩ := (e k).surjective ⟨z, hz⟩
      have hxz' : (e k x).1 = z := congrArg Subtype.val hxz
      have hmem : ∀ w : ℝ × ℝ, w = (b (!k), 0) → (e (!k) x).1 ∈
          torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve G w) := by
        rintro _ rfl
        exact (e (!k) x).2
      obtain ⟨ψ, f', hμ', hf', hz'⟩ := hall x k (!k) hkl (b k, 0) 0 rfl (hzero hl).symm
      revert ψ
      rw [hxz']
      exact fun ψ hμ' hf' => ⟨_, hmem 0 (hzero hl).symm, ⟨x, hxz', rfl⟩, ψ, f', hμ', hf',
        fun p h₁ h₂ h₃ hp => hz' p h₁ h₂ h₃ fun j q hq _ => hp j q hq⟩
    · have h0 := hreach f' hf' hgf
      exact ⟨congrArg Subtype.val (FarFloer.Based.Cells.eq_of_dartValue_eq_zero
        (D := withCircles (isDiagramFamily_lower (leftBased L H i)) hc₀' hx₀')
        (x := ⟨x, hx'⟩) (y := ⟨y, hy'⟩) hf'
        (funext fun d => h0 _ (Cells.CurvePair.cornerPoint_mem_off _ d))), h0⟩
  fin_cases k <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hAB
  · exact hlowpair false g g' hg hg' φ hmult u hu
  · obtain ⟨f, μ, hf, -, hconst⟩ := forall_eq_of_domain_eq_zero (D := leftBased L H i)
      (hd false) (hd true) hbc hg hg' hu
    refine hconst fun q hq => ?_
    have hC₁ : circleSet (bandCurve G (b false, 0)) ⊆ C := fun r h => Or.inl (Or.inr h)
    have hC₂ : circleSet (bandCurve G (b true, 0)) ⊆ C := fun r h => Or.inr h
    have hρv : ∀ k, |cond k v' v| < ρ := fun k => by
      have h := (hb k).1.trans_le (hτ₁ i).2
      rwa [hbdef, abs_div, abs_of_pos hρ.1, div_lt_one hρ.1] at h
    have hsin : ∀ j, Real.sin (topAngle G (b false, 0) (b true, 0) j) = 0 := fun j => by
      obtain ⟨n, hn⟩ := exists_topAngle_add_pi (G := G) (v := (b false, (0 : ℝ)))
        (v' := (b true, 0)) rfl j
      rw [eq_sub_of_add_eq hn, Real.sin_sub, Real.sin_pi, Real.sin_nat_mul_pi]
      simp
    obtain ⟨q', hq', hq'T⟩ := exists_mem_component_offWindows (D := leftBased L H i) hGL.bands hρ
      (hρv false) (hρv true) (θ := topAngle G (b false, 0) (b true, 0)) hsin (hεs i) (p := q)
      (by rwa [← hvec false, ← hvec true])
    rw [← hvec false, ← hvec true] at hq'
    set C₀ := offCurves (range ∘ bandCurve G (b false, 0)) (range ∘ bandCurve G (b true, 0))
    -- move off the lower circles
    have : LocallyConnectedSpace (GluedSurface L H) := ChartedSpace.locallyConnectedSpace ℂ _
    obtain ⟨q'', ⟨hq''c, hq''T⟩, hq''a⟩ := (dense_compl_iUnion_range hla).inter_open_nonempty _
      ((((hclosed hlb).union (hclosed hlc)).isOpen_compl.connectedComponentIn).inter
        isOpen_interior) ⟨q', hq', hq'T⟩
    rw [← hf.eq_of_mem_connectedComponentIn
      (fun k => (isCompact_range (hlb.continuous k)).isClosed)
      (fun k => (isCompact_range (hlc.continuous k)).isClosed) hq hq''c]
    have hq''o := connectedComponentIn_subset _ _ hq''c
    refine hdom hlb hlc hC₁ hC₂ hf hmult q'' ?_ fun j r hr hcos =>
      interior_subset hq''T j (r.1, ρ * r.2) (hlt hr) hcos
    rintro ((h | h) | h)
    exacts [hq''a h, hq''o (Or.inl h), hq''o (Or.inr h)]
  · exact hlowpair true g g' hg hg' φ hmult u hu

end FloerTheory.BorderedUniqueness

end
