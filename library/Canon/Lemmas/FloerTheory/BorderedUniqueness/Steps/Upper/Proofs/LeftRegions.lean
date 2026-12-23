/-
Lemmas only: small waves in the left bands cross the left lower circles once near each crossing of
the left piece and bound regions at their tops.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandModel
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.LeftGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.WaveShifts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveTop
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Pushed
import Canon.Lemmas.FloerAnalysis.SURG.BandScale

/-!
# Left regions of small waves

A witness of an admissible diagram avoids bands of its upper circles once they are thin enough.
Thinning changes neither the waves, up to their slopes, nor the regions between them, so small
waves of the given bands have the copies of the generators with regions at their tops, and their
triples are admissible.  Every crossing with a small wave is near one of the crossings with the
cores, one near each.  On the capped left piece these are the crossings of the left piece.

## Main results

* `FloerTheory.BorderedUniqueness.exists_waveCrossings`: crossings and regions of small waves.
* `FloerTheory.BorderedUniqueness.exists_leftRegions`: those of the left piece.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBand IsBandFamily IsCircleWitness bandCurve topPoint topAngle
  waveArg wave IsPositiveAt)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap
open FarFloer.Signs (HasWaveRegion)

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Thin

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Thinning keeps the orientation of a band. -/
private theorem isPositiveAt_thin {G : ℝ × ℝ → S} {δ : ℝ} (hδ : 0 < δ) :
    IsPositiveAt (fun p : ℝ × ℝ => G (p.1, δ * p.2)) 0 ↔ IsPositiveAt G 0 := by
  set Γ : ℝ × ℝ → ℂ := fun r => chartAt ℂ (G (0, 0)) (G r)
  set A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 δ hδ.ne'))
  have hA : (fun r : ℝ × ℝ => Γ (r.1, δ * r.2)) = Γ ∘ A := funext fun r => by simp [A, mul_comm]
  simp only [IsPositiveAt, HS.bandArea, mul_zero]
  show (0 : ℝ) < signedArea (fderiv ℝ (fun r : ℝ × ℝ => Γ (r.1, δ * r.2)) (0, 0) (1, 0))
      (fderiv ℝ (fun r : ℝ × ℝ => Γ (r.1, δ * r.2)) (0, 0) (0, 1)) ↔
    0 < signedArea (fderiv ℝ Γ (0, 0) (1, 0)) (fderiv ℝ Γ (0, 0) (0, 1))
  have h1 : A ((1 : ℝ), (0 : ℝ)) = (1, 0) := by simp [A]
  have h2 : A ((0 : ℝ), (1 : ℝ)) = δ • ((0 : ℝ), (1 : ℝ)) := by simp [A]
  have h0 : A ((0 : ℝ), (0 : ℝ)) = (0, 0) := map_zero A
  simp only [hA, ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, h0, h1, h2, map_smul]
  rw [show ∀ u w : ℂ, signedArea u (δ • w) = δ * signedArea u w from fun u w => by
    simp [signedArea]; ring]
  exact mul_pos_iff_of_pos_left hδ

/-- The regions in thinned bands are regions in the given ones. -/
private theorem hasWaveRegion_of_thin {G G' : Fin d → ℝ × ℝ → S} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hG' : ∀ i u y, G' i (u, y) = G i (u, δ * y)) {a : Fin d → Circle → S} {ε v v' : ℝ}
    {k i : Fin d} {x y : S} (h : HasWaveRegion G' a ε (v / δ, 0) (v' / δ, 0) k i x y) :
    HasWaveRegion G a ε (v, 0) (v', 0) k i x y := by
  obtain ⟨K, E, Φ, Ψ, φ, hR, hK, hx, hy, htop⟩ := h
  have hb : ∀ w : ℝ, bandCurve G' (w / δ, 0) = bandCurve G (w, 0) := fun w =>
    funext fun j => congrArg Manifold.circleDescent (funext fun u => by
      show G' j (u, wave (w / δ, 0) u) = G j (u, wave (w, 0) u)
      rw [hG']
      congr 2
      simp only [wave]
      field_simp
      ring)
  have hpos : IsPositiveAt (G' i) 0 ↔ IsPositiveAt (G i) 0 := by
    rw [show G' i = fun p => G i (p.1, δ * p.2) from funext fun p => hG' i p.1 p.2]
    exact isPositiveAt_thin hδ
  have harg : waveArg (v / δ, 0) (v' / δ, 0) = waveArg (v, 0) (v', 0) := by
    have hz : (⟨(((v' / δ, (0 : ℝ))) - (v / δ, 0)).1, -((((v' / δ, (0 : ℝ))) - (v / δ, 0))).2⟩ : ℂ)
        = (δ⁻¹ : ℝ) * ⟨((v', (0 : ℝ)) - (v, 0)).1, -((v', (0 : ℝ)) - (v, 0)).2⟩ :=
      Complex.ext (by simp; ring) (by simp)
    exact (congrArg Complex.arg hz).trans (Complex.arg_real_mul _ (inv_pos.2 hδ))
  have hangle : topAngle G' (v / δ, 0) (v' / δ, 0) i = topAngle G (v, 0) (v', 0) i := by
    classical
    rw [topAngle, topAngle, harg]
    exact congrArg _ (if_congr hpos rfl rfl)
  rw [hb v, hb v'] at hR
  refine ⟨K, E, Φ, Ψ, φ, hR, hK.trans ?_, hx, hy, htop.trans ?_⟩
  · rintro _ ⟨⟨u, w⟩, ⟨hw, hcos⟩, rfl⟩
    exact ⟨(u, δ * w), ⟨Surgery.abs_mul_lt hδ hδ1 hw, by rwa [← hangle]⟩, (hG' i u w).symm⟩
  · simp only [topPoint, hangle, hG']
    congr 2
    simp only [wave]
    field_simp
    ring

end Thin

/-- **Crossings and regions of small waves.** -/
theorem exists_waveCrossings {D : BasedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandFamily (range D.w) G) (hcore : ∀ j, range (bandCurve G 0 j) = range (D.upper j))
    (hadm : D.IsAdmissible) (hoff : ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet D.lower)
    {U : D.Surface → Set D.Surface}
    (hU : ∀ p ∈ circleSet D.lower ∩ circleSet D.upper, U p ∈ 𝓝 p) :
    ∃ τ > 0, ∃ ε : ℝ, ∀ v v' : ℝ, |v| < τ → |v'| < τ → v ≠ v' →
      ∃ (hb : IsDiagramFamily D (bandCurve G (v, 0)))
        (hc : IsDiagramFamily D (bandCurve G (v', 0)))
        (hab : CurveFamily.Crosses D.lower (bandCurve G (v, 0)))
        (hbc : CurveFamily.Crosses (bandCurve G (v, 0)) (bandCurve G (v', 0)))
        (hac : CurveFamily.Crosses D.lower (bandCurve G (v', 0)))
        (h3 : circleSet D.lower ∩ circleSet (bandCurve G (v, 0)) ∩
          circleSet (bandCurve G (v', 0)) = ∅),
        (withTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3).IsAdmissible ∧
        (∀ g : D.Generator, ∃ (σ : Equiv.Perm (Fin D.d)) (p xs ys : Fin D.d → D.Surface),
          g.1 = SymmetricProductSpace.mk p ∧ (∀ m, p m ∈ range (D.lower m)) ∧
            ∀ m, HasWaveRegion G D.lower ε (v, 0) (v', 0) m (σ m) (xs m) (ys m) ∧
              xs m ∈ U (p m) ∧ ys m ∈ U (p m)) ∧
        ∀ w, w = v ∨ w = v' →
          (∀ q ∈ circleSet D.lower ∩ circleSet (bandCurve G (w, 0)),
            ∃ p ∈ circleSet D.lower ∩ circleSet D.upper, q ∈ U p) ∧
          ((circleSet D.lower ∩ circleSet D.upper).Pairwise (Disjoint on U) →
            ∀ p ∈ circleSet D.lower ∩ circleSet D.upper,
              (circleSet D.lower ∩ circleSet (bandCurve G (w, 0)) ∩ U p).Subsingleton) ∧
          ∀ z ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G (w, 0)),
            ∃ (g : D.Generator) (p q : Fin D.d → D.Surface), g.1 = SymmetricProductSpace.mk p ∧
              (∀ m, p m ∈ range (D.lower m)) ∧ z = SymmetricProductSpace.mk q ∧
              ∀ m, q m ∈ U (p m) := by
  classical
  have : Nonempty (Fin D.d) := ⟨⟨0, D.d_pos⟩⟩
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  set c₀ := bandCurve G 0
  have hc₀ : IsDiagramFamily D c₀ := (FarFloer.Based.Isotopy.isDiagramFamily_upper D).of_range_eq
    (hG.isCircleSystem_waveGraph (v := 0) (by simp)).isSmoothEmbedding_circleDescent hcore
  have hx₀ : CurveFamily.Crosses D.lower c₀ := fun i j s t =>
    HS.transverse_of_range_eq (D.lower_isSmoothEmbedding i) (D.upper_isSmoothEmbedding j)
      (hc₀.isSmoothEmbedding j) (hcore j) (fun s t => D.transverse i j s t)
  have hX : circleSet D.lower ∩ circleSet c₀ = circleSet D.lower ∩ circleSet D.upper :=
    congrArg (circleSet D.lower ∩ ·) (iUnion_congr hcore)
  have htor : torus (range ∘ c₀) = torus (range ∘ D.upper) :=
    congrArg torus (funext hcore)
  have hexp : ∀ j u, c₀ j (Circle.exp u) = G j (u, 0) := fun j u => by
    show bandCurve G 0 j (Circle.exp u) = G j (u, 0)
    rw [Finger.bandCurve_exp hG]
    simp [wave]
  -- a witness off thin bands
  obtain ⟨Q, hQ, hwit₀⟩ := exists_isCircleWitness hadm
  have hwit := hwit₀.of_range_eq hcore
  choose δs hδs hδQ using fun j => HS.exists_pos_forall_notMem (hG.isBand j) hQ.isClosed
    fun u h => disjoint_left.1 hwit.1 (Or.inr h) (Or.inr (mem_iUnion.2 ⟨j, _, hexp j u⟩))
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ j, δ ≤ δs j :=
    ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc (0 : ℝ) 1 from Ioc_mem_nhdsGT zero_lt_one).and
      (eventually_all.2 fun j => nhdsWithin_le_nhds (eventually_le_nhds (hδs j)))).exists
  set G' : Fin D.d → ℝ × ℝ → D.Surface := fun j p => G j (p.1, δ * p.2) with hG'def
  have hG' : IsBandFamily (range D.w ∪ Q) G' := by
    refine ⟨fun j => Surgery.isBand_scale (hG.isBand j) hδ.1 hδ.2, fun j k p q hp hq h =>
      hG.eq_of_apply_eq j k _ _ (Surgery.abs_mul_lt hδ.1 hδ.2 hp)
        (Surgery.abs_mul_lt hδ.1 hδ.2 hq) h, fun j p hp h => h.elim
      (hG.notMem j _ (Surgery.abs_mul_lt hδ.1 hδ.2 hp)) (hδQ j _ _ ?_)⟩
    rw [abs_mul, abs_of_pos hδ.1]
    exact (mul_lt_of_lt_one_right hδ.1 hp).trans_le (hδle j)
  have hb : ∀ w : ℝ, bandCurve G' (w, 0) = bandCurve G (δ * w, 0) := fun w =>
    funext fun j => congrArg Manifold.circleDescent (funext fun u =>
      congrArg (fun y => G j (u, y)) (by simp [wave]; ring))
  have hb0 : bandCurve G' 0 = c₀ := funext fun j => congrArg Manifold.circleDescent
    (funext fun u => congrArg (fun y => G j (u, y)) (by simp [wave]))
  obtain ⟨τ₁, hτ₁, ε, -, hshift⟩ := exists_waveShifts (ι := Bool) (D := D) (Q := Q) (G := G')
    (hb0.symm ▸ hc₀) (hb0.symm ▸ hx₀) hQ (hb0.symm ▸ hwit) hG'
    (fun j u hu => by simpa [hG'def] using hoff j u hu) (U := U)
    fun p hp => hU p (by rwa [hb0, hX] at hp)
  -- the crossings with small waves
  have haf := D.isCurveFamily_lower
  have hb₀f := (withCircles (isDiagramFamily_lower D) hc₀ hx₀).isCurveFamily_upper
  obtain ⟨_, _, _, _, _, _, _, _, hfar⟩ :=
    HS.exists_farData haf hb₀f hx₀ finite_empty (empty_subset _)
  obtain ⟨τ₂, hτ₂, htrans⟩ := HS.exists_translate haf hb₀f hx₀ hG.isBand hexp hG.eq_of_apply_eq
    hfar (U := U) fun p hp => hU p (hX.subset hp)
  refine ⟨min (δ * τ₁) τ₂, lt_min (mul_pos hδ.1 hτ₁) hτ₂, ε, fun v v' hv hv' hne => ?_⟩
  set b : Bool → ℝ := fun k => (cond k v' v) / δ with hbdef
  have hbb : ∀ k, bandCurve G' (b k, 0) = bandCurve G (cond k v' v, 0) := fun k => by
    rw [hb, mul_div_cancel₀ _ hδ.1.ne']
  obtain ⟨hd, hx, e, hS⟩ := hshift b fun k => by
    rw [abs_div, abs_of_pos hδ.1, div_lt_iff₀ hδ.1, mul_comm]
    cases k
    exacts [hv.trans_le (min_le_left _ _), hv'.trans_le (min_le_left _ _)]
  have hne' : b false ≠ b true := fun h => hne (by
    simpa [hbdef, hδ.1.ne'] using h)
  obtain ⟨hgen, hemp⟩ := hS.generic false true hne'
  have hadm3 := (hS.matched false true hne' hgen hemp).1
  have tr : ∀ {B C : Fin D.d → Circle → D.Surface}
      (hB : IsDiagramFamily D B) (hC : IsDiagramFamily D C) (hAB : CurveFamily.Crosses D.lower B)
      (hBC : CurveFamily.Crosses B C) (hAC : CurveFamily.Crosses D.lower C)
      (h3 : circleSet D.lower ∩ circleSet B ∩ circleSet C = ∅)
      {B' C' : Fin D.d → Circle → D.Surface} (eB : B = B') (eC : C = C'),
      (withTriple (isDiagramFamily_lower D) hB hC hAB hBC hAC h3).IsAdmissible →
      ∃ (hB' : IsDiagramFamily D B') (hC' : IsDiagramFamily D C')
        (hAB' : CurveFamily.Crosses D.lower B') (hBC' : CurveFamily.Crosses B' C')
        (hAC' : CurveFamily.Crosses D.lower C')
        (h3' : circleSet D.lower ∩ circleSet B' ∩ circleSet C' = ∅),
        (withTriple (isDiagramFamily_lower D) hB' hC' hAB' hBC' hAC' h3').IsAdmissible := by
    intro B C hB hC hAB hBC hAC h3 B' C' eB eC h
    subst eB eC
    exact ⟨hB, hC, hAB, hBC, hAC, h3, h⟩
  obtain ⟨hvD, hv'D, hab, hbc, hac, h3, hadm'⟩ :=
    tr (hd false) (hd true) (hx false) hgen (hx true) hemp (hbb false) (hbb true) hadm3
  refine ⟨hvD, hv'D, hab, hbc, hac, h3, hadm', fun g => ?_, fun w hw => ?_⟩
  · obtain ⟨σ, p, y, hp, hy, hgp, -, hreg⟩ :=
      hS.copies ⟨g.1, g.2.1, by
        show g.1 ∈ torus (range ∘ bandCurve G' 0)
        rw [hb0, htor]
        exact g.2.2⟩
    exact ⟨σ, p, y false, y true, hgp, fun m => (hp m).1, fun m =>
      ⟨hasWaveRegion_of_thin hδ.1 hδ.2 (fun _ _ _ => rfl) (hreg false true hne' m),
        (hy false m).2.1, (hy true m).2.1⟩⟩
  obtain ⟨k, hk, hwτ⟩ : ∃ k : Bool, cond k v' v = w ∧ |w| < τ₂ := by
    rcases hw with rfl | rfl
    exacts [⟨false, rfl, hv.trans_le (min_le_right _ _)⟩,
      ⟨true, rfl, hv'.trans_le (min_le_right _ _)⟩]
  have hwc : IsDiagramFamily D (bandCurve G (w, 0)) ∧
      CurveFamily.Crosses D.lower (bandCurve G (w, 0)) := by
    cases k <;> subst hk <;> [exact ⟨hvD, hab⟩; exact ⟨hv'D, hac⟩]
  obtain ⟨-, T, hT, hTU, -⟩ := htrans (fun _ s => w * Real.sin s)
    (fun _ => Real.differentiable_sin.const_mul _) (fun _ s => by simp [Real.sin_add_two_pi])
    (fun _ s => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one s)).trans_lt hwτ)
    (fun _ s => by
      rw [deriv_const_mul _ (Real.differentiable_sin s), Real.deriv_sin, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one s)).trans_lt hwτ)
    (bandCurve G (w, 0))
    (withCircles (isDiagramFamily_lower D) hwc.1 hwc.2).isCurveFamily_upper
    fun j s => by rw [Finger.bandCurve_exp hG]; simp [wave]
  refine ⟨fun q hq => ?_, fun hdis p hp => ?_, fun z hz => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hT.surjOn hq
    exact ⟨p, hX.subset hp, hTU p hp⟩
  · have hT' : ∀ q ∈ circleSet D.lower ∩ circleSet (bandCurve G (w, 0)) ∩ U p, q = T p := by
      rintro q ⟨hq, hqp⟩
      obtain ⟨p', hp', rfl⟩ := hT.surjOn hq
      refine congrArg T (by_contra fun h => disjoint_left.1
        (hdis (hX.subset hp') hp h) (hTU p' hp') hqp)
    exact fun q hq q' hq' => (hT' q hq).trans (hT' q' hq').symm
  · obtain ⟨g, hg⟩ := (e k).surjective ⟨z, hz.1, by
      show z ∈ torus (range ∘ bandCurve G' (b k, 0))
      rw [hbb, hk]
      exact hz.2⟩
    obtain ⟨σ, p, y, hp, hy, hgp, hey, -⟩ := hS.copies g
    exact ⟨⟨g.1, g.2.1, by
      have h : g.1 ∈ torus (range ∘ bandCurve G' 0) := g.2.2
      exact ((congrArg (fun c => torus (range ∘ c)) hb0).trans htor).subset h⟩, p, y k, hgp,
      fun m => (hp m).1, (congrArg Subtype.val hg).symm.trans (hey k), fun m => (hy k m).2.1⟩

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

/-- **The left triples of small waves**: sets of the crossings, admissibility, the regions at the
left generators, and the crossings near each point. -/
theorem exists_leftRegions {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) (hadm : L.IsAdmissible) :
    ∃ τ > 0, ∃ U : L.Surface → Set (GluedSurface L H),
    (∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (U p) ∧ left L H p ∈ U p ∧
      U p ⊆ interior (leftCore L H)) ∧
    (L.alphaSet ∩ L.betaSet).Pairwise (Disjoint on U) ∧
    ∀ v v' : ℝ, |v| < τ → |v'| < τ → v ≠ v' → (v = 0 ∨ v' = 0) → ∀ i : Fin 2,
      ∃ (hb : IsDiagramFamily (leftBased L H i) (bandCurve GB (v, 0)))
        (hc : IsDiagramFamily (leftBased L H i) (bandCurve GB (v', 0)))
        (hab : CurveFamily.Crosses (leftBased L H i).lower (bandCurve GB (v, 0)))
        (hbc : CurveFamily.Crosses (S := (leftBased L H i).Surface) (bandCurve GB (v, 0))
          (bandCurve GB (v', 0)))
        (hac : CurveFamily.Crosses (leftBased L H i).lower (bandCurve GB (v', 0)))
        (h3 : circleSet (leftBased L H i).lower ∩ circleSet (bandCurve GB (v, 0)) ∩
          circleSet (bandCurve GB (v', 0)) = ∅),
        (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac h3).IsAdmissible ∧
        (∀ x : L.Generator, Fin.rev i ∈ L.occupied x →
          ∃ (ε : ℝ) (σ : Equiv.Perm (Fin L.genus)) (ps : Fin L.genus → L.Surface)
            (xs ys : Fin L.genus → GluedSurface L H), range ps = x.1 ∧ Injective ps ∧
            ∀ l, HasWaveRegion GB (leftLower L H i) ε (v, 0) (v', 0) l (σ l) (xs l) (ys l) ∧
              xs l ∈ U (ps l) ∧ ys l ∈ U (ps l)) ∧
        ∀ w, w = v ∨ w = v' →
          (∀ p ∈ L.alphaSet ∩ L.betaSet, (circleSet (leftLower L H i) ∩
            circleSet (bandCurve GB (w, 0)) ∩ U p).Subsingleton) ∧
          ∀ z ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (w, 0)),
            ∃ x : L.Generator, Fin.rev i ∈ L.occupied x ∧
              ∀ t, SymmetricProductSpace.mk t = z →
                (∀ p ∈ x.1, ∃! k, t k ∈ U p) ∧ ∀ k, ∃ p ∈ x.1, t k ∈ U p := by
  classical
  have hout : ∀ {p}, p ∈ L.betaSet → p ∉ L.endChart.source := fun {p} hp => by
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hp
    exact beta_notMem L j s
  have hcr : L.alphaSet ∩ L.betaSet = crossings L := by
    refine Subset.antisymm (fun p hp => ⟨⟨hp.1, fun h => hout hp.2 ?_⟩, hp.2⟩)
      fun p hp => ⟨hp.1.1, hp.2⟩
    rw [mem_singleton_iff.1 h]
    exact L.endChart_spec.1
  have hfin : (L.alphaSet ∩ L.betaSet).Finite := BorderedFloer.finite_crossings L
  have hsrc : ∀ p ∈ L.alphaSet ∩ L.betaSet, p ∈ (left L H).source := fun p hp =>
    mem_piece L H (notMem_disc L (hout hp.2) (ball_subset_ball (by norm_num)))
  obtain ⟨V, hV, hVd⟩ := (hfin.image (left L H)).t2_separation
  let V' : GluedSurface L H → Set (GluedSurface L H) := fun q => V q ∩ interior (leftCore L H)
  set U : L.Surface → Set (GluedSurface L H) := fun p => V' (left L H p) with hUdef
  have hcoreI : ∀ p ∈ L.betaSet, left L H p ∈ interior (leftCore L H) := fun p hp =>
    left_mem_interior_leftCore L H (notMem_disc L (hout hp) (closedBall_subset_ball (by norm_num)))
  have hU : ∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (U p) ∧ left L H p ∈ U p ∧
      U p ⊆ interior (leftCore L H) := fun p hp =>
    ⟨(hV _).2.inter isOpen_interior, ⟨(hV _).1, hcoreI p hp.2⟩, inter_subset_right⟩
  have hUd : (L.alphaSet ∩ L.betaSet).Pairwise (Disjoint on U) := fun p hp q hq hpq =>
    (hVd ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ fun h => hpq ((left L H).injOn (hsrc p hp) (hsrc q hq) h)).mono
      inter_subset_left inter_subset_left
  have hXsub : ∀ i, circleSet (leftBased L H i).lower ∩ circleSet (leftBased L H i).upper ⊆
      left L H '' (L.alphaSet ∩ L.betaSet) := by
    rintro i q ⟨hA, hB⟩
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hB
    have hd := notMem_disc L (beta_notMem L j s) (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
    exact ⟨L.beta j s, ⟨(left_mem_leftBased_iff L H i hd).1.1 (.inl hA),
      mem_iUnion.2 ⟨j, s, rfl⟩⟩, rfl⟩
  have key := fun i => exists_waveCrossings (D := leftBased L H i) (G := GB)
    ⟨hGL.bands.isBand, hGL.bands.eq_of_apply_eq, fun j p hp h => by
      obtain ⟨k, hm⟩ := h
      exact gluedBasepoint_notMem_leftCore (hm ▸ not_not.1 (hGL.bands.notMem j p hp))⟩
    hGL.core (isAdmissible_leftBased L H i hadm)
    (fun j u hu h => hGL.off j u hu (by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨(lowerIndex L H).symm _, by
        show _ ∈ range (lowerCircle L H (lowerIndex L H _))
        rwa [Equiv.apply_symm_apply]⟩))
    (U := V') fun q hq => by
      obtain ⟨p, hp, rfl⟩ := hXsub i hq
      exact (hU p hp).1.mem_nhds (hU p hp).2.1
  choose τ hτ ε hkey using key
  refine ⟨min (τ 0) (τ 1), lt_min (hτ 0) (hτ 1), U, hU, hUd, fun v v' hv hv' hne _ i => ?_⟩
  have hle : min (τ 0) (τ 1) ≤ τ i := by
    fin_cases i
    exacts [min_le_left _ _, min_le_right _ _]
  obtain ⟨hb, hc, hab, hbc, hac, h3, hA, hreg, hw⟩ :=
    hkey i v v' (hv.trans_le hle) (hv'.trans_le hle) hne
  obtain ⟨E, hE⟩ := exists_leftGenerator_equiv L H i
  -- the tuple of a generator in the left piece
  have htuple : ∀ (g : (leftBased L H i).Generator) (q : Fin L.genus → GluedSurface L H),
      g.1 = SymmetricProductSpace.mk q → (∀ m, q m ∈ range (leftLower L H i m)) →
      ∃ ps : Fin L.genus → L.Surface, range ps = (E g).1.1 ∧ Injective ps ∧
        ∀ m, left L H (ps m) = q m := by
    intro g q hgq hq
    have hr := hE g q hgq.symm
    choose ps hps hpe using fun m => hr.subset (mem_range_self m)
    have hxs : ∀ p ∈ (E g).1.1, p ∈ L.alphaSet ∩ L.betaSet := fun p hp =>
      hcr.symm.subset (generator_subset L _ hp)
    have hinj : Injective ps := fun m n h => by
      by_contra hmn
      exact disjoint_left.1 ((leftBased L H i).lower_disjoint hmn) (hq m)
        (show q m ∈ range (leftLower L H i n) by rw [← hpe m, h, hpe n]; exact hq n)
    refine ⟨ps, Subset.antisymm (range_subset_iff.2 hps) fun p hp => ?_, hinj, hpe⟩
    obtain ⟨m, hm⟩ := hr.superset ⟨p, hp, rfl⟩
    exact ⟨m, (left L H).injOn (hsrc _ (hxs _ (hps m))) (hsrc _ (hxs _ hp))
      ((hpe m).trans hm)⟩
  refine ⟨hb, hc, hab, hbc, hac, h3, hA, fun x hx => ?_, fun w hwv => ?_⟩
  · obtain ⟨σ, q, xs, ys, hgq, hq, hR⟩ := hreg (E.symm ⟨x, hx⟩)
    obtain ⟨ps, hrange, hinj, hpq⟩ := htuple _ q hgq hq
    rw [E.apply_symm_apply] at hrange
    exact ⟨ε i, σ, ps, xs, ys, hrange, hinj, fun l => ⟨(hR l).1,
      by rw [hUdef]; simp only [hpq]; exact (hR l).2.1,
      by rw [hUdef]; simp only [hpq]; exact (hR l).2.2⟩⟩
  obtain ⟨hnear, hsub, hgen⟩ := hw w hwv
  refine ⟨fun p hp => ?_, fun z hz => ?_⟩
  · rintro q ⟨hq, hqU⟩ q' ⟨hq', hq'U⟩
    obtain ⟨r, hr, hqr⟩ := hnear q hq
    obtain ⟨p', hp', rfl⟩ := hXsub i hr
    obtain rfl : p' = p := by_contra fun h => disjoint_left.1 (hUd hp' hp h) hqr hqU
    refine hsub (fun a ha b hb hab => ?_) _ hr ⟨hq, hqU⟩ ⟨hq', hq'U⟩
    obtain ⟨⟨a', ha', rfl⟩, b', hb', rfl⟩ := And.intro (hXsub i ha) (hXsub i hb)
    exact hUd ha' hb' fun h => hab (congrArg _ h)
  · obtain ⟨g, q, y, hgq, hq, rfl, hy⟩ := hgen z hz
    obtain ⟨ps, hrange, hinj, hpq⟩ := htuple g q hgq hq
    refine ⟨(E g).1, (E g).2, fun t ht => ?_⟩
    obtain ⟨π', rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff y t).1 ht.symm
    have hxs : ∀ m, ps m ∈ L.alphaSet ∩ L.betaSet := fun m =>
      hcr.symm.subset (generator_subset L _ (hrange.subset (mem_range_self m)))
    have hmem : ∀ k, y (π' k) ∈ U (ps (π' k)) := fun k => by
      show y (π' k) ∈ V' (left L H (ps (π' k)))
      rw [hpq]
      exact hy _
    refine ⟨fun p hp => ?_, fun k => ⟨_, hrange.subset (mem_range_self _), hmem k⟩⟩
    obtain ⟨m, rfl⟩ := hrange.superset hp
    refine ⟨π'.symm m, by simpa using hmem (π'.symm m), fun k hk => ?_⟩
    exact π'.eq_symm_apply.2 (hinj (by_contra fun h =>
      disjoint_left.1 (hUd (hxs (π' k)) (hxs m) h) (hmem k) hk))

end FloerTheory.BorderedUniqueness

end
