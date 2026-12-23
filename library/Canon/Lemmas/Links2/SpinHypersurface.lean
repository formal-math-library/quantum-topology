/-
Completions of the frames of a hypersurface are homotopic.
-/
import Canon.Published2.SpinHypersurface
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.Manifold.FrameRotationMap
import Canon.Lemmas.Manifold.FrameVectorHomotopy
import Canon.Lemmas.Manifold.SpinTransport
import Canon.Lemmas.FurtherNotions.SpinSurface.OutwardFrames

/-!
# Frame completions and restricted spin structures

A map of frame bundles that completes the frames of a hypersurface by a normal vector is determined
up to homotopy by the two orientations: neither the vector nor its place among the others matters.
So a spin structure of the ambient manifold has exactly one restriction to the hypersurface.

## Main statements

* `Published2.SpinHypersurface.IsFrameCompletion.homotopic`: two completions of the frames are
  homotopic.
* `Published2.SpinHypersurface.IsRestriction.unique`: there is at most one restriction.
* `Published2.SpinHypersurface.exists_isRestriction`: there is one as soon as the frames have a
  completion.
-/

open scoped Manifold
open Module Manifold

namespace Published2.SpinHypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]
  {oM : Orientation I M} {oW : Orientation J W} {j : M → W}

/-- A continuous vector field along a hypersurface that completes its positive frames to positive
frames, when it is put in the `k`-th place, gives exactly one completion of the frames. -/
theorem existsUnique_isFrameCompletion (hj : ContMDiff I J 1 j)
    (h : finrank ℝ E + 1 = finrank ℝ E') (k : Fin (finrank ℝ E + 1)) {ν : M → TangentBundle J W}
    (hν : Continuous ν)
    (hpos : ∀ p : OrientedFrameBundle oM, IsOrientedFrame oW (j p.1.1, fun i =>
      k.insertNth (α := fun _ => TangentBundle J W) (ν p.1.1) (fun l => tangentMap I J j (p.1.2 l))
        (Fin.cast h.symm i))) :
    ∃! F : C(OrientedFrameBundle oM, OrientedFrameBundle oW),
      IsFrameCompletion j k F ∧ ∀ p, (F p).1.2 (Fin.cast h k) = ν p.1.1 := by
  have hc : ∀ i : Fin (finrank ℝ E + 1), Continuous fun p : OrientedFrameBundle oM =>
      k.insertNth (α := fun _ => TangentBundle J W) (ν p.1.1)
        (fun l => tangentMap I J j (p.1.2 l)) i := by
    refine (Fin.forall_iff_succAbove k).2 ⟨?_, fun l => ?_⟩
    · simp only [Fin.insertNth_apply_same]
      exact hν.comp (continuous_fst.comp continuous_subtype_val)
    · simp only [Fin.insertNth_apply_succAbove]
      exact (hj.continuous_tangentMap le_rfl).comp
        ((continuous_apply l).comp (continuous_snd.comp continuous_subtype_val))
  refine ⟨⟨fun p => ⟨_, hpos p⟩, ?_⟩, ⟨⟨h, fun p => ⟨rfl, fun l => ?_⟩⟩, fun p => ?_⟩, ?_⟩
  · exact ((hj.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_pi fun i => hc _)).subtype_mk _
  · exact Fin.insertNth_apply_succAbove (α := fun _ => TangentBundle J W) k (ν p.1.1)
      (fun l => tangentMap I J j (p.1.2 l)) l
  · exact Fin.insertNth_apply_same (α := fun _ => TangentBundle J W) k (ν p.1.1)
      (fun l => tangentMap I J j (p.1.2 l))
  · rintro F ⟨⟨_, hF⟩, hF'⟩
    refine ContinuousMap.ext fun p => Subtype.ext (Prod.ext (hF p).1 (funext fun i => ?_))
    have key : ∀ i : Fin (finrank ℝ E + 1), (F p).1.2 (Fin.cast h i) =
        k.insertNth (α := fun _ => TangentBundle J W) (ν p.1.1)
          (fun l => tangentMap I J j (p.1.2 l)) i := by
      refine (Fin.forall_iff_succAbove k).2 ⟨?_, fun l => ?_⟩
      · rw [Fin.insertNth_apply_same, hF' p]
      · rw [Fin.insertNth_apply_succAbove, (hF p).2 l]
    exact key (Fin.cast h.symm i)

/-- A completion with the normal vector in the place after `k` can be turned into one with the
opposite vector in the place `k`. -/
theorem IsFrameCompletion.exists_castSucc {k : Fin (finrank ℝ E)}
    {F : C(OrientedFrameBundle oM, OrientedFrameBundle oW)} (hF : IsFrameCompletion j k.succ F)
    (h : finrank ℝ E + 1 = finrank ℝ E') :
    ∃ F' : C(OrientedFrameBundle oM, OrientedFrameBundle oW),
      IsFrameCompletion j k.castSucc F' ∧ F.Homotopic F' ∧ ∀ p,
        (F' p).1.2 (Fin.cast h k.castSucc) =
          ⟨(F p).1.1, -OrientedFrameBundle.vec (F p) (Fin.cast h k.succ)⟩ := by
  obtain ⟨_, hF⟩ := hF
  have hne : Fin.cast h k.castSucc ≠ Fin.cast h k.succ := fun h0 =>
    (Fin.castSucc_lt_succ (i := k)).ne (Fin.cast_injective h h0)
  let R : C(OrientedFrameBundle oM × unitInterval, OrientedFrameBundle oW) :=
    (OrientedFrameBundle.rotationMap _ _ hne).comp
      ⟨fun x => (Circle.exp (-(Real.pi / 2) * x.2), F x.1), by fun_prop⟩
  refine ⟨⟨fun p => R (p, 1), by fun_prop⟩, ⟨h, fun p => ⟨(hF p).1, fun i => ?_⟩⟩,
    ⟨⟨⟨fun x => R (x.2, x.1), by fun_prop⟩, fun p => ?_, fun p => rfl⟩⟩, fun p => ?_⟩
  · refine Eq.trans ?_ ((hF p).2 i)
    rw [← OrientedFrameBundle.totalSpaceMk_vec (F p)]
    change (⟨(F p).1.1, OrientedFrameBundle.rotatedVec (F p) _ _
      (Circle.exp (-(Real.pi / 2) * (1 : ℝ))) _⟩ : TangentBundle J W) = _
    rcases eq_or_ne i k with rfl | hi
    · rw [Fin.succAbove_castSucc_self, Fin.succAbove_succ_self]
      unfold OrientedFrameBundle.rotatedVec
      rw [if_neg hne.symm, if_pos rfl]
      simp [Circle.coe_exp]
    · have h1 : k.castSucc.succAbove i = k.succ.succAbove i := by
        rcases lt_or_gt_of_ne hi with h1 | h1
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 h1),
            Fin.succAbove_of_castSucc_lt _ _ ((Fin.castSucc_lt_castSucc_iff.2 h1).trans
              Fin.castSucc_lt_succ)]
        · rw [Fin.succAbove_of_lt_succ _ _ (Fin.castSucc_lt_succ.trans (Fin.succ_lt_succ_iff.2 h1)),
            Fin.succAbove_of_lt_succ _ _ (Fin.succ_lt_succ_iff.2 h1)]
      unfold OrientedFrameBundle.rotatedVec
      rw [h1, if_neg, if_neg]
      · exact fun h2 => Fin.succAbove_ne _ _ (Fin.cast_injective h h2)
      · exact fun h2 => Fin.succAbove_ne _ _ (h1.trans (Fin.cast_injective h h2))
  · change OrientedFrameBundle.rotationMap _ _ hne (Circle.exp (-(Real.pi / 2) * (0 : ℝ)), F p) = F p
    rw [mul_zero, Circle.exp_zero, OrientedFrameBundle.rotationMap_one]
  · change (⟨(F p).1.1, OrientedFrameBundle.rotatedVec (F p) _ _
      (Circle.exp (-(Real.pi / 2) * (1 : ℝ))) _⟩ : TangentBundle J W) = _
    unfold OrientedFrameBundle.rotatedVec
    rw [if_pos rfl]
    simp [Circle.coe_exp]

/-- A completion of the frames with the vector `v` in the `k`-th place is homotopic to one with the
vector `(-1)^k v` in front. -/
theorem IsFrameCompletion.exists_zero {k : Fin (finrank ℝ E + 1)}
    {F : C(OrientedFrameBundle oM, OrientedFrameBundle oW)} (hF : IsFrameCompletion j k F)
    (h : finrank ℝ E + 1 = finrank ℝ E') :
    ∃ F' : C(OrientedFrameBundle oM, OrientedFrameBundle oW),
      IsFrameCompletion j 0 F' ∧ F.Homotopic F' ∧ ∀ p, (F' p).1.2 (Fin.cast h 0) =
        ⟨(F p).1.1, (-1 : ℝ) ^ (k : ℕ) • OrientedFrameBundle.vec (F p) (Fin.cast h k)⟩ := by
  induction k using Fin.induction generalizing F with
  | zero =>
    refine ⟨F, hF, .refl F, fun p => ?_⟩
    simp [OrientedFrameBundle.totalSpaceMk_vec]
  | succ k ih =>
    obtain ⟨F₁, h₁, hh, hv⟩ := hF.exists_castSucc h
    obtain ⟨F₂, h₂, hh', hv'⟩ := ih h₁
    refine ⟨F₂, h₂, hh.trans hh', fun p => (hv' p).trans ?_⟩
    refine (congrArg (fun t : TangentBundle J W => (⟨t.1, (-1 : ℝ) ^ (k : ℕ) • t.2⟩ : TangentBundle J W))
      ((OrientedFrameBundle.totalSpaceMk_vec _ _).trans (hv p))).trans ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- Any two completions of the frames of an oriented hypersurface are homotopic. -/
theorem IsFrameCompletion.homotopic {k k' : Fin (finrank ℝ E + 1)}
    {F F' : C(OrientedFrameBundle oM, OrientedFrameBundle oW)} (hF : IsFrameCompletion j k F)
    (hF' : IsFrameCompletion j k' F') : F.Homotopic F' := by
  have h := hF.1
  obtain ⟨F₀, ⟨_, h₀⟩, hF₀, -⟩ := hF.exists_zero h
  obtain ⟨F₁, ⟨_, h₁⟩, hF₁, -⟩ := hF'.exists_zero h
  refine (hF₀.trans ?_).trans hF₁.symm
  refine OrientedFrameBundle.homotopic_of_eq_off F₀ F₁ (Fin.cast h 0)
    (fun p => (h₀ p).1.trans (h₁ p).1.symm) fun p i hi => ?_
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (x := Fin.cast h.symm i) (y := 0) fun h0 =>
    hi (by simpa using congrArg (Fin.cast h) h0)
  obtain rfl : i = Fin.cast h ((0 : Fin (finrank ℝ E + 1)).succAbove l) := by rw [hl]; rfl
  exact ((h₀ p).2 l).trans ((h₁ p).2 l).symm

variable [ConnectedSpace M] [ConnectedSpace W] {p₀ : OrientedFrameBundle oM}
  {q₀ : OrientedFrameBundle oW} {σ σ' : SpinStructureB oM p₀} {τ : SpinStructureB oW q₀}

/-- The restriction of a spin structure can be read along every completion of the frames. -/
theorem IsRestriction.apply_eq (h : IsRestriction σ j τ) {k : Fin (finrank ℝ E + 1)}
    {F : C(OrientedFrameBundle oM, OrientedFrameBundle oW)} (hF : IsFrameCompletion j k F)
    {γ : C(Circle, OrientedFrameBundle oM)} {g : FundamentalGroup (OrientedFrameBundle oM) p₀}
    {g' : FundamentalGroup (OrientedFrameBundle oW) q₀} (hg : FundamentalGroup.RepresentsLoop g γ)
    (hg' : FundamentalGroup.RepresentsLoop g' (F.comp γ)) : σ.1 g = τ.1 g' := by
  obtain ⟨k', F', hF', h⟩ := h
  exact h γ g g' hg (hg'.of_homotopic ((hF.homotopic hF').comp (.refl γ)))

/-- A spin structure has at most one restriction to an oriented hypersurface. -/
theorem IsRestriction.unique (h : IsRestriction σ j τ) (h' : IsRestriction σ' j τ) : σ = σ' := by
  obtain ⟨k, F, hF, -⟩ := id h
  refine Subtype.ext (MonoidHom.ext fun g => ?_)
  obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_representsLoop_self g
  have : PathConnectedSpace (OrientedFrameBundle oW) := ⟨⟨q₀⟩, OrientedFrameBundle.joined⟩
  obtain ⟨g', hg'⟩ := FundamentalGroup.exists_representsLoop q₀ (F.comp γ)
  exact (h.apply_eq hF hγ hg').trans (h'.apply_eq hF hγ hg').symm

/-- If the frames of an oriented hypersurface have a completion, every spin structure of the ambient
manifold has a restriction to the hypersurface. -/
theorem exists_isRestriction {k : Fin (finrank ℝ E + 1)}
    {F : C(OrientedFrameBundle oM, OrientedFrameBundle oW)} (hF : IsFrameCompletion j k F)
    (p₀ : OrientedFrameBundle oM) (τ : SpinStructureB oW q₀) :
    ∃ σ : SpinStructureB oM p₀, IsRestriction σ j τ := by
  obtain ⟨F, ⟨hd, hF⟩, -⟩ := hF.exists_zero hF.1
  have hF' : ∀ p, (F p).1.1 = j p.1.1 ∧ ∀ i, (F p).1.2 (Fin.cast hd i.succ) =
      ⟨j p.1.1, mfderiv I J j p.1.1 (OrientedFrameBundle.vec p i)⟩ := fun p =>
    ⟨(hF p).1, fun i => ((hF p).2 i).trans (by
      rw [← OrientedFrameBundle.totalSpaceMk_vec p i]
      rfl)⟩
  obtain ⟨δ⟩ := OrientedFrameBundle.joined q₀ (F p₀)
  refine ⟨⟨(τ.transport δ).1.comp (FundamentalGroup.map F p₀), fun p i l hil g hg => ?_⟩,
    0, F, ⟨hd, hF⟩, fun γ g g' hg hg' => ?_⟩
  · have hne : Fin.cast hd i.succ ≠ Fin.cast hd l.succ := fun h0 =>
      hil (Fin.succ_injective _ (Fin.cast_injective hd h0))
    exact (τ.transport δ).2 _ _ _ hne _ ((hg.map F).of_homotopic
      (FurtherNotions.SpinSurface.homotopic_comp_rotationLoop hF' p hil hne))
  · exact FundamentalGroup.RepresentsLoop.map_eq τ.1
      ((FundamentalGroup.representsLoop_mulEquivOfPath_iff δ.symm).2 (hg.map F)) hg'

end Published2.SpinHypersurface
