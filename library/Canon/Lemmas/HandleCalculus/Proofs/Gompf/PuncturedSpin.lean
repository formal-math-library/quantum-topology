/-
The spin structure of a closed three-manifold with a punctured collar.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.PuncturedCollar
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.LevelFrames
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.TwoBalls
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Good
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Topology.ConvexPuncture

/-!
# Spin structures from punctured collars

A class on the frames over a collar of a closed three-manifold less one point which is one on the
turns extends over the missing line of the product of the three-manifold and an interval.  The
frames completed by the descending vector then give a spin structure of the three-manifold.

## Main results

* `HandleCalculus.Gompf.exists_isTurnOdd_extend`: classes over sets with simply connected overlap.
* `HandleCalculus.Gompf.IsPuncturedCollar.exists_spinStructure`: the spin structure.
-/

open Set Function Filter Topology Module Canon
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- Two classes odd on turns over open sets with simply connected overlap agree there and give one
over the union, with the values of the first. -/
theorem exists_isTurnOdd_extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 4) {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] {o : Manifold.Orientation I X} {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : IsSimplyConnected (A ∩ B)) {u : singularHomology 1 ↥(framesOn o A) →+ ZMod 2}
    {v : singularHomology 1 ↥(framesOn o B) →+ ZMod 2} (hu : IsTurnOdd u) (hv : IsTurnOdd v) :
    ∃ w : singularHomology 1 ↥(framesOn o (A ∪ B)) →+ ZMod 2, IsTurnOdd w ∧
      ∀ γ γ', (∀ θ, (γ' θ).1 = (γ θ).1) → w (closedCurveClass γ') = u (closedCurveClass γ) := by
  have : SimplyConnectedSpace ↥(A ∩ B) := hAB
  obtain ⟨x, hx⟩ := hAB.nonempty
  obtain ⟨p, hp⟩ := Manifold.OrientedFrameBundle.exists_proj_eq o (by rw [hE]; norm_num) x
  let p₀ : ↥(framesOn o (A ∩ B)) := ⟨Manifold.OrientedFrameBundle.otherHomeomorph hE p, by
    show Canon.PositiveFrames.foot o.toOther 4 _ ∈ A ∩ B
    rw [← proj_otherHomeomorph_symm hE, Homeomorph.symm_apply_apply]
    rwa [show Manifold.OrientedFrameBundle.proj p = x from hp]⟩
  have h := (hu.restrictHom inter_subset_left).eq_of_subsingleton hE p₀
    (fun δ => addMonoidHom_ext_closedCurveClass fun γ => by
      rw [closedCurveClass_eq_zero, map_zero, map_zero]) (hv.restrictHom inter_subset_right)
  obtain ⟨w, hw, hwu, -⟩ := exists_isTurnOdd_union hE hA hB p₀ hu hv fun γ => by
    have := DFunLike.congr_fun h (closedCurveClass γ)
    rwa [restrictHom_closedCurveClass, restrictHom_closedCurveClass] at this
  refine ⟨w, hw, fun γ γ' h => ?_⟩
  rw [← hwu, restrictHom_closedCurveClass]
  congr 2
  exact ContinuousMap.ext fun θ => Subtype.ext (h θ)

variable {M : ClosedFour} {L : BordismB.ClosedOrientedManifold 3}
  {i : EuclideanSpace ℝ (Fin 3) → L.carrier} {b : ℝ × L.carrier → M.carrier} {δ : ℝ}

/-- Space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The product of the line and space has dimension four. -/
private theorem hE : finrank ℝ (ℝ × R3) = 4 := by simp

/-- A chart is pushed into itself off its centre. -/
private theorem exists_pushOff (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i) (hij : Injective i) :
    ∃ f : L.carrier → L.carrier, ∀ y ∈ range i, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f y ∧
      L.orientation.PreservesAt L.orientation f y ∧ f y ≠ i 0 := by
  obtain ⟨σ, hσ, hd, ho⟩ := exists_sign_preserves L.orientation hi
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let j : R3 → L.carrier := fun v => i (σ • v)
  have hj : Injective j := fun v w h => by
    have := congrArg (σ • ·) (hij h)
    simpa only [smul_smul, hσσ, one_smul] using this
  let c : R3 := EuclideanSpace.single 0 1
  let s : R3 → R3 := fun v => c + squash 1 v
  have hs : ∀ v, s v ≠ 0 := fun v h => by
    have h1 : ‖squash 1 v‖ = 1 := by
      rw [show squash 1 v = -c from (neg_eq_of_add_eq_zero_right h).symm, norm_neg]
      simp [c]
    exact (norm_squash_lt one_pos v).ne h1
  have hsq : ContDiff ℝ ∞ (squash 1 : R3 → R3) :=
    (isLocalDiffeomorph_squash (E := R3) one_pos).contMDiff.contDiff
  have hsd : ContMDiff (𝓡 3) (𝓡 3) ∞ s := (contDiff_const.add hsq).contMDiff
  have hso : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) s :=
    fun v => Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 <| by
      rw [show fderiv ℝ s v = fderiv ℝ (squash 1) v from fderiv_const_add c]
      exact Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1 (preserves_squash one_pos v)
  have hinv : invFun j ∘ j = id := invFun_comp hj
  have hji : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFun j) (j v) := fun v =>
    Manifold.isLocalDiffeomorphAt_of_comp_right (hd v) (hinv ▸
      (Diffeomorph.refl (𝓡 3) R3 ∞).isLocalDiffeomorph v)
  refine ⟨j ∘ s ∘ invFun j, ?_⟩
  rintro _ ⟨v', rfl⟩
  obtain ⟨v, rfl⟩ : ∃ v, σ • v = v' := ⟨σ • v', by rw [smul_smul, hσσ, one_smul]⟩
  have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (j ∘ s ∘ invFun j) (j v) :=
    (hd.contMDiff.comp hsd).contMDiffAt.comp _ (hji v).contMDiffAt
  refine ⟨hc, ?_, fun h => ?_⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_right (j := j) (w := v) (ho v) ?_
      (hc.mdifferentiableAt (by simp)) (hd.contMDiff.mdifferentiableAt (by simp))
    have := (ho (s v)).comp (hso v) (hd.contMDiff.mdifferentiableAt (by simp))
      (hsd.mdifferentiableAt (by simp))
    rwa [show (j ∘ s ∘ invFun j) ∘ j = j ∘ s by rw [comp_assoc, comp_assoc, hinv, comp_id]]
  · have h0 : σ • s (invFun j (j v)) = 0 := hij h
    rcases smul_eq_zero.1 h0 with h1 | h1
    · simp [h1] at hσσ
    · exact hs _ h1

/-- A class odd on turns over the slab less the line of a point extends over the slab. -/
private theorem exists_extend (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i) (hij : Injective i)
    (hδ : 0 < δ)
    {u : singularHomology 1 ↥(framesOn (Manifold.lineOrientation.prod L.orientation)
      {p : ℝ × L.carrier | |p.1| < δ ∧ p.2 ≠ i 0}) →+ ZMod 2} (hu : IsTurnOdd u) :
    ∃ v : singularHomology 1 ↥(framesOn (Manifold.lineOrientation.prod L.orientation)
      {p : ℝ × L.carrier | |p.1| < δ}) →+ ZMod 2, IsTurnOdd v ∧
      ∀ γ γ', (∀ θ, (γ' θ).1 = (γ θ).1) → v (closedCurveClass γ') = u (closedCurveClass γ) := by
  let o := Manifold.lineOrientation.prod L.orientation
  obtain ⟨f, hf⟩ := exists_pushOff hi hij
  let A : Set (ℝ × L.carrier) := {p | |p.1| < δ ∧ p.2 ≠ i 0}
  let B : Set (ℝ × L.carrier) := {p | |p.1| < δ ∧ p.2 ∈ range i}
  have hI : IsOpen {p : ℝ × L.carrier | |p.1| < δ} := isOpen_lt (by fun_prop) continuous_const
  have hA : IsOpen A := hI.inter (isOpen_compl_singleton.preimage continuous_snd)
  have hB : IsOpen B := hI.inter (hi.isOpen_range.preimage continuous_snd)
  -- the class over the chart
  have hv := hu.pull hB (g := Prod.map id f)
    (fun p hp => ((contMDiffAt_id.prodMap (hf _ hp.2).1).of_le (by simp)).contMDiffWithinAt)
    (fun p hp => (Manifold.lineOrientation.preservesAt_id p.1).prodMap (hf _ hp.2).2.1
      mdifferentiableAt_id ((hf _ hp.2).1.mdifferentiableAt (by simp)))
    fun p hp => ⟨hp.1, (hf _ hp.2).2.2⟩
  -- the overlap
  have he : IsOpenEmbedding (Prod.map id i : ℝ × R3 → ℝ × L.carrier) :=
    IsOpenEmbedding.id.prodMap
      (.of_continuous_injective_isOpenMap hi.contMDiff.continuous hij hi.isOpenMap)
  have hAB : A ∩ B = Prod.map id i '' (Ioo (-δ) δ ×ˢ {0}ᶜ) := by
    ext ⟨t, y⟩
    constructor
    · rintro ⟨⟨ht, hy⟩, -, a, rfl⟩
      exact ⟨(t, a), ⟨abs_lt.1 ht, fun h => hy (congrArg i h)⟩, rfl⟩
    · rintro ⟨⟨s, a⟩, ⟨hs, ha⟩, h⟩
      rw [← h]
      exact ⟨⟨abs_lt.2 hs, fun h => ha (hij h)⟩, abs_lt.2 hs, a, rfl⟩
  have hs : IsSimplyConnected (A ∩ B) := by
    rw [hAB, he.isEmbedding.isSimplyConnected_image]
    have h1 : SimplyConnectedSpace ↥(Ioo (-δ) δ) :=
      have := (convex_Ioo (-δ) δ).contractibleSpace ⟨0, by simpa, hδ⟩
      inferInstance
    have h2 : SimplyConnectedSpace ↥({0}ᶜ : Set R3) := by
      have := convex_univ.isSimplyConnected_diff_singleton (E := R3)
        (by rw [finrank_euclideanSpace_fin]; norm_num) isOpen_univ (mem_univ 0)
      rwa [← compl_eq_univ_sdiff] at this
    have := SimplyConnectedSpace.prod (X := ↥(Ioo (-δ) δ)) (Y := ↥({0}ᶜ : Set R3))
    exact (Homeomorph.Set.prod _ _).toHomotopyEquiv.simplyConnectedSpace
  have hun : A ∪ B = {p | |p.1| < δ} := by
    ext p
    by_cases h : p.2 = i 0
    · exact ⟨fun hp => hp.elim And.left And.left, fun hp => Or.inr ⟨hp, 0, h.symm⟩⟩
    · exact ⟨fun hp => hp.elim And.left And.left, fun hp => Or.inl ⟨hp, h⟩⟩
  rw [← hun]
  exact exists_isTurnOdd_extend hE hA hB hs hu hv

/-- **The spin structure of a punctured collar.**  A class on the frames over the collar which is
one on the turns gives a spin structure of the closed three-manifold: its value on the frames of
the level completed by the descending vector. -/
theorem IsPuncturedCollar.exists_spinStructure (hb : IsPuncturedCollar b (i 0) δ)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i) (hij : Injective i) {S : Set M.carrier}
    (hS : ∀ p : ℝ × L.carrier, |p.1| < δ → p.2 ≠ i 0 → b p ∈ S)
    {w : singularHomology 1 ↥(framesOn M.orientation S) →+ ZMod 2} (hw : IsTurnOdd w) :
    ∃ s : ManifoldSpinStructure L.orientation.toOther 3,
      ∀ γ : C(Circle, PositiveFrames L.orientation.toOther 3),
        (∀ θ, PositiveFrames.foot L.orientation.toOther 3 (γ θ) ≠ i 0) →
        ∃ Λ : C(Circle, ↥(framesOn M.orientation S)),
          (∀ θ (k : Fin 3), (Λ θ).1.1 k.castSucc =
            tangentMap (𝓡 3) (𝓡∂ 4) (fun y => b (0, y)) ((γ θ).1 k)) ∧
          (∀ θ, (Λ θ).1.1 3 = tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 4)
            (fun t : ℝ => b (t, PositiveFrames.foot L.orientation.toOther 3 (γ θ)))
            ⟨(0 : ℝ), (-1 : ℝ)⟩) ∧
          w (closedCurveClass Λ) = s.monodromy (closedCurveClass γ) := by
  let o := Manifold.lineOrientation.prod L.orientation
  let A : Set (ℝ × L.carrier) := {p | |p.1| < δ ∧ p.2 ≠ i 0}
  have hA : IsOpen A := (isOpen_lt (f := fun p : ℝ × L.carrier => |p.1|) (by fun_prop)
    continuous_const).inter (isOpen_compl_singleton.preimage continuous_snd)
  have hd : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) 1 b A := fun p hp =>
    ((hb.isLocalDiffeomorphAt p hp.1 hp.2).contMDiffAt.of_le (by simp)).contMDiffWithinAt
  have ho : ∀ p ∈ A, o.PreservesAt M.orientation b p := fun p hp => hb.preservesAt p hp.1 hp.2
  have hm : MapsTo b A S := fun p hp => hS p hp.1 hp.2
  obtain ⟨v, hv, hvw⟩ := exists_extend hi hij hb.pos (hw.pull hA hd ho hm)
  have h0 : |(0 : ℝ)| < δ := by simpa using hb.pos
  have hmem : ∀ e, liftFrame e ∈ framesOn o {p : ℝ × L.carrier | |p.1| < δ} := fun e => h0
  let Φ : C(PositiveFrames L.orientation.toOther 3,
      ↥(framesOn o {p : ℝ × L.carrier | |p.1| < δ})) :=
    ⟨fun e => ⟨liftFrame e, hmem e⟩, liftFrame.continuous.subtype_mk hmem⟩
  have hs : ∀ γ, (v.comp (singularHomologyMap 1 Φ)) (closedCurveClass γ) =
      v (closedCurveClass (Φ.comp γ)) := fun γ => by
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  refine ⟨⟨finrank_euclideanSpace_fin, v.comp (singularHomologyMap 1 Φ), fun γ hγ =>
    (hs γ).trans (hv _ (isPlaneTurn_liftFrame hγ))⟩, fun γ hγ => ?_⟩
  have hγA : ∀ θ, liftFrame (γ θ) ∈ framesOn o A := fun θ => ⟨h0, hγ θ⟩
  let γ₄ : C(Circle, ↥(framesOn o A)) :=
    ⟨fun θ => ⟨liftFrame (γ θ), hγA θ⟩, (liftFrame.continuous.comp γ.continuous).subtype_mk hγA⟩
  have hbd : ∀ θ, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) b
      (0, PositiveFrames.foot L.orientation.toOther 3 (γ θ)) := fun θ =>
    (hb.isLocalDiffeomorphAt _ h0 (hγ θ)).mdifferentiableAt (by simp)
  refine ⟨(pushOn b hA hd ho hm).comp γ₄, fun θ => tangentMap_liftFrame_castSucc (γ θ) (hbd θ),
    fun θ => tangentMap_liftFrame_last (γ θ) (hbd θ), ?_⟩
  rw [hs, hvw γ₄ (Φ.comp γ) fun θ => rfl, AddMonoidHom.comp_apply,
    singularHomologyMap_closedCurveClass]

end HandleCalculus.Gompf
