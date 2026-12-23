/-
Variations of solutions of the monopole equations near a flow line.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineCokernel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineDetection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Trace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.DecayingVariation

/-!
# Variations of flow lines

Near a path which is constant far out the equations of trajectories are a map on sections of class
`L²_2`.  Along a regular trajectory its derivative, with gauge fixing, is onto.  The zeros of the
derivative extend their values at time zero to solutions of the linearised equation of the flow
which decay modulo gauge.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.surjective_fderiv_add`: regular trajectories.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_decaysBetween_of_fderiv_eq_zero`: variations.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_decaysBetween_of_fixing_eq_zero`: variations which
  are orthogonal to the gauge directions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology NNReal ENNReal
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs

/-- **Regular restrictions are onto** if nothing is orthogonal to their values. -/
theorem InstantonKnot.IsRegularRestriction.surjective_of_forall {X X' Y Y' : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Y']
    [NormedSpace ℝ Y'] {i : X' →L[ℝ] X} {j : Y' →L[ℝ] Y} {L : X →L[ℝ] Y} {L' : X' →L[ℝ] Y'}
    (h : IsRegularRestriction i j L L') (hL : L.IsFredholm)
    (h0 : ∀ f, (∀ x, ⟪f, j (L' x)⟫ = 0) → f = 0) : Function.Surjective L' := by
  by_contra hne
  obtain ⟨f, hf0, hf, -⟩ := h.exists_orthogonal hL (0 : ℝ →L[ℝ] Y') fun h => hne fun y => by
    obtain ⟨w, hw⟩ := h y
    exact ⟨w.2, by simpa using hw⟩
  exact hf0 (h0 f hf)

namespace MonopoleKnot

open InstantonKnot

/-- The linearised equation of a flow line with a change of gauge is smooth. -/
private theorem isSmoothFamily_pairFlow {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction he u)) (hq : IsSmoothMap q)
    {z κ : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (hκ : IsSmoothFamily κ)
    {c : ℝ → Y → ℝ} (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2) :
    IsSmoothFamily fun t => pairFlow he u q z κ t + orbitDirection he u (z t) (c t) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have h1 := isSmoothFamily_fieldDerivative (isSmoothMap_gradient hn hq) (h := ![κ])
    (fun i => by simpa using hκ) hz
  have h2 (t : ℝ) : (fun i => ![κ] i t) = ![κ t] := funext fun i => by simp
  simp only [h2] at h1
  exact isSmoothFamily_add (isSmoothFamily_add (MonopoleFloer.isSmoothFamily_timeDeriv hκ 1) h1)
    (isSmoothFamily_orbitDirection hn hz hc)

namespace SliceDatum

variable {D : SliceDatum} {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {C : Set (MonopoleFloer.Field D.Slice)} {b z : ℝ → MonopoleFloer.Field D.Slice}
  {x y : MonopoleFloer.Field D.Slice} {u v w : ℝ × D.Slice → PairSpace}
  {J K : D.spinc.pairs.secondJets} {F : D.spinc.pairs.secondJets → D.spinc.targets.jets}
  {B : D.spinc.pairs.secondJets →L[ℝ] D.spinc.targets.jets}

/-- Where there are no obstructions the linearised equations are onto. -/
theorem surjective_fderiv_add (hp : IsTame D.isLocalFrameOn D.field p)
    (hx : IsMonopole D.isLocalFrameOn D.field p x ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame x))
    (hy : IsMonopole D.isLocalFrameOn D.field p y ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame y))
    (hz : IsFlowLine D.isLocalFrameOn D.field p x y z) (h : D.IsGaugedPath b z J v)
    (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b p F)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B)
    {L : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume} (hL : L.IsFredholm)
    (hL' : IsRegularRestriction D.spinc.pairs.toJet D.spinc.targets.jetValue L (fderiv ℝ F J + B))
    (h0 : ∀ k, IsObstruction D.isLocalFrameOn D.field p z k → k = 0) :
    Function.Surjective (fderiv ℝ F J + B) :=
  hL'.surjective_of_forall hL fun f hf => by
    obtain ⟨k, hk, hkf, -⟩ := exists_isObstruction hp hx hy hz h hF hF' hB hf
    exact hkf (h0 k hk)

/-- A square integrable section, in the gauge of a path, is a square integrable path of triples. -/
private theorem memLp_triple {g : ℝ × D.Slice → ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1)
    {c : ℝ → D.Slice → ℝ} {κ : ℝ → MonopoleFloer.Field D.Slice}
    (h : ∀ q, w q = turnPair (g q) (D.pathEquiv (c, κ) q))
    (hw : MemLp w 2 D.metric.cylinder.volume) :
    MemLp (fun q : ℝ × D.Slice => c q.1 q.2) 2
        (frameVolume (InstantonFloer.cylinderFrame D.frame)) ∧
      MemLp (fun q : ℝ × D.Slice => ((κ q.1).1 q.2, (κ q.1).2 q.2)) 2
        (frameVolume (InstantonFloer.cylinderFrame D.frame)) := by
  obtain ⟨U, hU, hUm⟩ := exists_isometry_gauge hg h1
  have h2 : MemLp (fun q : ℝ × D.Slice => (c q.1 q.2, (κ q.1).1 q.2, (κ q.1).2 q.2)) 2
      D.metric.cylinder.volume := by
    refine (extendedValue.symm.toContinuousLinearMap.comp_memLp'
      (memLp_symm_apply (fun s => (hUm s).aestronglyMeasurable) hw)).ae_eq (.of_forall fun q => ?_)
    exact (congrArg (fun s => extendedValue.symm ((U q).symm s)) ((h q).trans (hU c κ q))).trans
      ((congrArg extendedValue.symm ((U q).symm_apply_apply _)).trans
        (extendedValue.symm_apply_apply (c q.1 q.2, (κ q.1).1 q.2, (κ q.1).2 q.2)))
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])).comp_memLp' h2,
    (ContinuousLinearMap.snd ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])).comp_memLp' h2⟩

/-- A path of pairs whose values vanish almost everywhere, in a gauge, is zero. -/
private theorem eq_zero_of_ae {g : ℝ × D.Slice → ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1)
    {k : ℝ → MonopoleFloer.Field D.Slice} (hk : IsSmoothFamily k)
    (h : (0 : ℝ × D.Slice → PairSpace) =ᵐ[D.metric.cylinder.volume]
      fun q => turnPair (g q) (D.pathEquiv (0, k) q)) : k = 0 := by
  have hs : D.spinc.pairs.IsSmooth (D.pathEquiv (0, k)) := isSmooth_path.2 ⟨contMDiff_const, hk⟩
  have h2 := MetricBundle.eqOn_of_ae_eq (F := D.spinc.pairs) (f := 0) isOpen_univ
    (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x)
    (fun x _ => (isSmooth_turnPair hg hs).isSmoothAt x)
    (h.mono fun x hx _ => hx)
  have h3 : D.pathEquiv (0, k) = D.pathEquiv (0, 0) := by
    rw [pathEquiv_zero]
    funext q
    have h4 := h2 (mem_univ q)
    refine norm_eq_zero.1 ((norm_turnPair_apply ⟨g q, mem_sphere_zero_iff_norm.2 (h1 q)⟩
      _).symm.trans (norm_eq_zero.2 h4.symm))
  exact congrArg Prod.snd (D.pathEquiv.injective h3)

/-- Pairs on the cylinder which agree at time zero have the same slice there. -/
private theorem symm_zero_congr (h : ∀ y, v (0, y) = w (0, y)) :
    (D.pathEquiv.symm v).2 0 = (D.pathEquiv.symm w).2 0 := by
  have h1 (y : D.Slice) : (((D.pathEquiv.symm v).2 0).1 y, ((D.pathEquiv.symm v).2 0).2 y) =
      (((D.pathEquiv.symm w).2 0).1 y, ((D.pathEquiv.symm w).2 0).2 y) := by
    obtain ⟨L, hL⟩ := exists_symm_eq (D := D) (0, y)
    exact (hL v).symm.trans ((congrArg L (h y)).trans (hL w))
  exact Prod.ext (funext fun y => congrArg Prod.fst (h1 y))
    (funext fun y => congrArg Prod.snd (h1 y))

/-- The linearised equation of a zero of the derivative, in the gauge of a flow line. -/
private theorem pairFlow_add_orbitDirection_eq_zero (hp : IsTame D.isLocalFrameOn D.field p)
    (hz : IsSmoothFamily z) (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b p F)
    {g : ℝ × D.Slice → ℂ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1)
    (hu : gauge D.metric.cylinder g (D.pathEquiv (0, z)) = D.pathEquiv (0, b) + v)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) {c : ℝ → D.Slice → ℝ}
    {κ : ℝ → MonopoleFloer.Field D.Slice} (hs : D.spinc.pairs.IsSmooth (D.pathEquiv (c, κ)))
    (hK : D.spinc.pairs.IsSecondJet K.1 fun q => turnPair (g q) (D.pathEquiv (c, κ) q))
    (h0 : fderiv ℝ F J K = 0) (t : ℝ) : pairFlow D.isLocalFrameOn D.field p z κ t +
      orbitDirection D.isLocalFrameOn D.field (z t) (c t) = 0 := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  obtain ⟨hc, hκ⟩ := isSmooth_path.1 hs
  have h2 := hF'.ae_jetValue_fderiv hF hp hz hJ hg h1 hu hs hK
  rw [h0, map_zero] at h2
  exact congrFun (eq_zero_of_ae hg h1 (isSmoothFamily_pairFlow hn hp.smooth hz hκ hc)
    ((Lp.coeFn_zero _ _ _).symm.trans h2)) t

/-- Variations of solutions in the gauge of a flow line. -/
private theorem exists_decaysBetween_aux (hp : IsTame D.isLocalFrameOn D.field p)
    (hx : IsMonopole D.isLocalFrameOn D.field p x ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame x))
    (hy : IsMonopole D.isLocalFrameOn D.field p y ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame y))
    (hz : IsFlowLine D.isLocalFrameOn D.field p x y z)
    (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b p F) {g : ℝ × D.Slice → ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1)
    (hu : gauge D.metric.cylinder g (D.pathEquiv (0, z)) = D.pathEquiv (0, b) + v)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) {c : ℝ → D.Slice → ℝ}
    {κ : ℝ → MonopoleFloer.Field D.Slice} (hs : D.spinc.pairs.IsSmooth (D.pathEquiv (c, κ)))
    (hK : D.spinc.pairs.IsSecondJet K.1 fun q => turnPair (g q) (D.pathEquiv (c, κ) q))
    (h0 : fderiv ℝ F J K = 0)
    (hw : MemLp (SpincBundle.fixing D.metric.cylinder (D.pathEquiv (0, b) + v)
      fun q => turnPair (g q) (D.pathEquiv (c, κ) q)) 2 D.metric.cylinder.volume) :
    ∃ h, DecaysBetween D.isLocalFrameOn D.field x y h ∧
      pairFlow D.isLocalFrameOn D.field p z h = 0 ∧ h 0 = κ 0 := by
  obtain ⟨hc, hκ⟩ := isSmooth_path.1 hs
  have h3 := pairFlow_add_orbitDirection_eq_zero hp hz.smooth hF hF' hg h1 hu hJ hs hK h0
  have h4 := memLp_triple hg h1 (fun _ => rfl) ((Lp.memLp _).ae_eq hK.fst.fst_ae_eq)
  rw [← hu] at hw
  have h6 := memLp_triple hg h1 (fixing_gauge_turnPair h1 hs) hw
  exact hz.exists_decaysBetween D.contMDiff_field D.field_ne_zero hp hx hy hc hκ h3 h4.1 h4.2 h6.1

/-- **Variations of solutions which are orthogonal to the gauge directions** extend their values at
time zero to solutions which decay modulo gauge.  If such a solution is a gauge direction, then the
variation is zero. -/
theorem exists_decaysBetween_of_fixing_eq_zero (hp : IsTame D.isLocalFrameOn D.field p)
    (hx : IsMonopole D.isLocalFrameOn D.field p x ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame x))
    (hy : IsMonopole D.isLocalFrameOn D.field p y ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame y))
    (hz : IsFlowLine D.isLocalFrameOn D.field p x y z)
    (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b p F)
    (hu : D.pathEquiv (0, b) + v = D.pathEquiv (0, z)) (hJ : D.spinc.pairs.IsSecondJet J.1 v)
    (hK : D.spinc.pairs.IsSecondJet K.1 w) (h0 : fderiv ℝ F J K = 0)
    (hw : SpincBundle.fixing D.metric.cylinder (D.pathEquiv (0, b) + v) w = 0) :
    ∃ h, DecaysBetween D.isLocalFrameOn D.field x y h ∧
      pairFlow D.isLocalFrameOn D.field p z h = 0 ∧ h 0 = (D.pathEquiv.symm w).2 0 ∧
        ∀ f, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f →
          (∀ t, h t = orbitDirection D.isLocalFrameOn D.field (z t) f) → w = 0 := by
  obtain ⟨⟨c, κ⟩, rfl⟩ := D.pathEquiv.surjective w
  have hs : D.spinc.pairs.IsSmooth (D.pathEquiv (c, κ)) := hK.fst.isSmooth
  obtain ⟨hc, hκ⟩ := isSmooth_path.1 hs
  have h1 (q) : turnPair 1 (D.pathEquiv (c, κ) q) = D.pathEquiv (c, κ) q :=
    WithLp.ofLp_injective 2 (Prod.ext rfl (phase_one _))
  have h2 := pairFlow_add_orbitDirection_eq_zero hp hz.smooth hF hF' (g := fun _ => 1)
    contMDiff_const (fun _ => norm_one) ((gauge_one _).trans hu.symm) hJ hs
    (by simpa only [h1] using hK) h0
  have h3 := memLp_triple (g := fun _ => 1) contMDiff_const (fun _ => norm_one)
    (fun q => (h1 q).symm) ((Lp.memLp _).ae_eq hK.fst.fst_ae_eq)
  rw [hu] at hw
  have h4 : D.pathEquiv (fun t y => deriv (fun t => c t y) t +
      orbitAdjoint D.isLocalFrameOn D.field (z t) (κ t) y, 0) = D.pathEquiv (0, 0) :=
    ((fixing_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero (c' := 0) (z := z)
      (hc.prodMk_space (hκ.1.prodMk_space hκ.2))).symm.trans hw).trans pathEquiv_zero.symm
  have h5 := congrArg Prod.fst (D.pathEquiv.injective h4)
  obtain ⟨h, hh, hh0, hh1, hh2⟩ := hz.exists_decaysBetween_of_orbitAdjoint D.contMDiff_field
    D.field_ne_zero hp hx hy hc hκ h2 (fun t y => congrFun (congrFun h5 t) y) h3.1 h3.2
  refine ⟨h, hh, hh0, hh1.trans (by rw [D.pathEquiv.symm_apply_apply]), fun f hf hd => ?_⟩
  obtain ⟨rfl, rfl⟩ := hh2 f hf hd
  exact pathEquiv_zero

/-- **Variations of solutions** extend their values at time zero to solutions which decay modulo
gauge. -/
theorem exists_decaysBetween_of_fderiv_eq_zero (hp : IsTame D.isLocalFrameOn D.field p)
    (hx : IsMonopole D.isLocalFrameOn D.field p x ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame x))
    (hy : IsMonopole D.isLocalFrameOn D.field p y ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame y))
    (hz : IsFlowLine D.isLocalFrameOn D.field p x y z)
    (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b p F) {g : ℝ × D.Slice → ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1)
    (hg0 : ∀ y, g (0, y) = 1)
    (hu : gauge D.metric.cylinder g (D.pathEquiv (0, z)) = D.pathEquiv (0, b) + v)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hK : D.spinc.pairs.IsSecondJet K.1 w)
    (h0 : fderiv ℝ F J K = 0)
    (hw : MemLp (SpincBundle.fixing D.metric.cylinder (D.pathEquiv (0, b) + v) w) 2
      D.metric.cylinder.volume) :
    ∃ h, DecaysBetween D.isLocalFrameOn D.field x y h ∧
      pairFlow D.isLocalFrameOn D.field p z h = 0 ∧ h 0 = (D.pathEquiv.symm w).2 0 := by
  have hg' (q) : g q ≠ 0 := norm_ne_zero_iff.1 ((h1 q).trans_ne one_ne_zero)
  have hi : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun q => (g q)⁻¹ := fun q =>
    ((contDiffAt_inv ℝ (hg' q)).contMDiffAt).comp q (hg q)
  obtain ⟨⟨c, κ⟩, hcκ⟩ := D.pathEquiv.surjective fun q => turnPair (g q)⁻¹ (w q)
  have hs : D.spinc.pairs.IsSmooth (D.pathEquiv (c, κ)) := by
    rw [hcκ]
    exact isSmooth_turnPair hi hK.fst.isSmooth
  obtain rfl : (fun q => turnPair (g q) (D.pathEquiv (c, κ) q)) = w := funext fun q => by
    rw [hcκ]
    exact turnPair_turnPair_inv ⟨g q, mem_sphere_zero_iff_norm.2 (h1 q)⟩ (w q)
  obtain ⟨h, hh, hh0, hh1⟩ := exists_decaysBetween_aux hp hx hy hz hF hF' hg h1 hu hJ hs hK h0 hw
  refine ⟨h, hh, hh0, hh1.trans ?_⟩
  have h2 := symm_zero_congr (v := D.pathEquiv (c, κ))
    (w := fun q => turnPair (g q) (D.pathEquiv (c, κ) q)) fun y => by
      rw [hg0]
      exact WithLp.ofLp_injective 2 (Prod.ext rfl (phase_one _).symm)
  rwa [D.pathEquiv.symm_apply_apply] at h2

end SliceDatum

end MonopoleKnot

end FurtherProofs
