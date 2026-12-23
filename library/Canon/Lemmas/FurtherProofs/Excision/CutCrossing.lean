/-
The orbifolds before and after an excision along tori.
-/
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherProofs.Excision.PositiveFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Given
import Canon.Lemmas.FurtherProofs.Orbifold.ExistsLift
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FieldFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsomorphismLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Basic
import Canon.Lemmas.FurtherProofs.SingularDetection.TorusCrossing
import Canon.Lemmas.FurtherProofs.TightWeb.TurnedCollar

/-!
# The orbifolds before and after an excision

An excision along tori cuts the orbifold before the excision along two tori and glues it again
crosswise.  The result is the orbifold after the excision.

## Main results

* `FarTopology.Excision.isPositive_collar`: collars keep the orientation.
* `FarTopology.Excision.TorusExcision.exists_isFrameCrossing`: **the excision is a crossing.**
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Join FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision

attribute [local instance] plainSpace

variable {X X' : TwistedLink}
  {T : FurtherProofs.InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2}
  {p : PositiveAtlas X.orientation X.link} {p' : PositiveAtlas X'.orientation X'.link}
  (g : BifoldMetric p.atlas) (hp : ∀ i, Convex ℝ (p.atlas.domain i)) (g' : BifoldMetric p'.atlas)
  (hp' : ∀ i, Convex ℝ (p'.atlas.domain i)) {κ : ℝ → ℝ}

/-- The derivative of the coordinates of the torus. -/
private theorem mfderiv_torusCoord (q v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) torusCoord q v =
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (fun z => (Circle.exp z.1, Circle.exp z.2))
        (q 0, q 1) (v 0, v 1) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), v 2) := by
  let P (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  let f : ℝ × ℝ → Circle × Circle := fun z => (Circle.exp z.1, Circle.exp z.2)
  have he : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp :=
    (contMDiff_circleExp (m := ∞)).mdifferentiable (by simp)
  have hf : MDifferentiable 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) f :=
    (he.comp differentiable_fst.mdifferentiable).prodMk
      (he.comp differentiable_snd.mdifferentiable)
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ((P 0).prod (P 1)) q :=
    ((P 0).prod (P 1)).differentiableAt.mdifferentiableAt
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (P 2) q := (P 2).differentiableAt.mdifferentiableAt
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ]
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ => L v)
      (mfderiv_prodMk ((hf _).comp q h1) h2)).trans ?_
  rw [mfderiv_comp q (hf _) h1, mfderiv_eq_fderiv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.fderiv]
  rfl

/-- The frames of the torus and the line are positive in a positive collar. -/
private theorem frameSign_collar (hT : ∀ z : ℝ × ℝ, ∃ A : Matrix (Fin 2) (Fin 2) ℝ, 0 < A.det ∧
      ∀ i, mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (fun z => (Circle.exp z.1, Circle.exp z.2)) z
        (![((1 : ℝ), (0 : ℝ)), (0, 1)] i) =
          ∑ j, A i j • T.frame j (Circle.exp z.1, Circle.exp z.2))
    {c : TorusLine → X.Y} (hc : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)
    (hc' : IsPositiveCollar X c) (hκ : Differentiable ℝ κ) (hκ' : ∀ x, 0 < deriv κ x)
    (q : ℝ × Circle × Circle) : Manifold.frameSign (X.orientation.toFun (c (q.2, κ q.1))) (fun k =>
      mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) (𝓡 3) (fun q => c (q.2, κ q.1)) q
        (T.cylinder.frame (Fin.cast finrank_euclideanSpace_fin k) q)) = 1 := by
  obtain ⟨s, ⟨z₁, z₂⟩⟩ := q
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z₁
  obtain ⟨b, rfl⟩ := Circle.exp_surjective z₂
  obtain ⟨A, hA, hA'⟩ := hT (a, b)
  let z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, κ s]
  have hd := hc.mdifferentiable (by simp)
  obtain ⟨L, hL⟩ : ∃ L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ →L[ℝ]
      EuclideanSpace ℝ (Fin 3), L = mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) c
        ((Circle.exp a, Circle.exp b), κ s) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
    G = mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (fun z => (Circle.exp z.1, Circle.exp z.2))
      (a, b) := ⟨_, rfl⟩
  have h1 (v : EuclideanSpace ℝ (Fin 3)) : mfderiv (𝓡 3) (𝓡 3) (c ∘ torusCoord) z v =
      L (G (v 0, v 1), v 2) := by
    rw [mfderiv_comp z (hd _) (isLocalDiffeomorph_torusCoord.mdifferentiable (by simp) z), hL, hG]
    exact congrArg (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) c _) (mfderiv_torusCoord z v)
  have h2 (v : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
      mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) (𝓡 3) (fun q => c (q.2, κ q.1))
        (s, Circle.exp a, Circle.exp b) v = L (v.2, v.1 * deriv κ s) := by
    have h3 := (hκ s).mdifferentiableAt
    have h4 : MDifferentiableAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, ℝ)
        (κ ∘ Prod.fst : ℝ × Circle × Circle → ℝ) (s, Circle.exp a, Circle.exp b) :=
      h3.comp (s, Circle.exp a, Circle.exp b) mdifferentiableAt_fst
    rw [show (fun q : ℝ × Circle × Circle => c (q.2, κ q.1)) = c ∘ fun q => (q.2, (κ ∘ Prod.fst) q)
      from rfl, mfderiv_comp (I' := ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) _ (hd _)
        (mdifferentiableAt_snd.prodMk h4), mfderiv_prodMk mdifferentiableAt_snd h4,
      mfderiv_comp _ h3 mdifferentiableAt_fst, mfderiv_fst, mfderiv_snd, mfderiv_eq_fderiv, hL]
    exact congrArg (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) c _)
      (Prod.ext rfl (fderiv_eq_smul_deriv _))
  let w (j : Fin 2) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    T.frame j (Circle.exp a, Circle.exp b)
  have h3 (l : Fin 2) : G (![((1 : ℝ), (0 : ℝ)), (0, 1)] l) = ∑ j, A l j • w j := hG ▸ hA' l
  let R : Matrix (Fin 3) (Fin 3) ℝ :=
    !![0, 0, deriv κ s; A⁻¹ 0 0, A⁻¹ 0 1, 0; A⁻¹ 1 0, A⁻¹ 1 1, 0]
  have hR : R.det = deriv κ s * A⁻¹.det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_two]
    simp [R]
    ring
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hR
  have h4 := FurtherProofs.InstantonKnot.frameSign_sum_smul (hc' z)
    (R := R.submatrix (finCongr finrank_euclideanSpace_fin) (finCongr finrank_euclideanSpace_fin))
      (by rw [Matrix.det_submatrix_equiv_self, hR]; exact mul_pos (hκ' s) (inv_pos.2 hA))
  refine Eq.trans (congrArg _ (funext fun k => ?_)) h4
  refine (h2 _).trans (Eq.trans ?_ ((finCongr finrank_euclideanSpace_fin).sum_comp fun l =>
    R (Fin.cast finrank_euclideanSpace_fin k) l • mfderiv (𝓡 3) (𝓡 3) (c ∘ torusCoord) z
      (EuclideanSpace.single l (1 : ℝ))).symm)
  generalize Fin.cast finrank_euclideanSpace_fin k = m
  have h5 (j : Fin 2) : A⁻¹ j 0 • G (1, 0) + A⁻¹ j 1 • G (0, 1) = w j := by
    have h6 := FurtherProofs.InstantonKnot.sum_mul_smul A⁻¹ A w j
    rw [Matrix.nonsing_inv_mul A hA.ne'.isUnit, Fin.sum_univ_two fun l => A⁻¹ j l • _, ← h3,
      ← h3] at h6
    refine h6.symm.trans ?_
    simp [Matrix.one_apply]
  have h6 (r t u : ℝ) (x y v : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) :
      L (r • x + t • y + u • v) = r • L x + t • L y + u • L v := by simp
  rw [Fin.sum_univ_three, h1, h1, h1]
  refine Eq.trans (congrArg L (Eq.symm ?_)) (h6 _ _ _ _ _ _)
  have h7 : G (0, 0) = 0 := map_zero G
  fin_cases m
  · refine Eq.trans (b := (0, 1 * deriv κ s)) ?_ rfl
    simp [R, h7]
  · refine Eq.trans (b := (w 0, 0 * deriv κ s)) ?_ rfl
    simp [R, h7, ← h5]
  · refine Eq.trans (b := (w 1, 0 * deriv κ s)) ?_ rfl
    simp [R, h7, ← h5]

/-- **Positive collars** keep the orientation, if the frame `T` of the torus is positive. -/
theorem isPositive_collar (hT : ∀ z : ℝ × ℝ, ∃ A : Matrix (Fin 2) (Fin 2) ℝ, 0 < A.det ∧ ∀ i,
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (fun z => (Circle.exp z.1, Circle.exp z.2)) z
        (![((1 : ℝ), (0 : ℝ)), (0, 1)] i) =
          ∑ j, A i j • T.frame j (Circle.exp z.1, Circle.exp z.2))
    {F : Finset (Circle × Circle)} {c : Fin 2 → TorusLine → X.Y} (hc : IsCollarPair X F c)
    (hκ : ContDiff ℝ ∞ κ) (hκ' : ∀ x, 0 < deriv κ x) {i : Fin 2}
    {u : OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold p.atlas)}
    (hu : ∀ q, u q = c i (q.2, κ q.1)) :
    (plainFrame T).cylinder.IsPositive (metricFrame g p.isOriented hp) u := by
  have hu' : (u : ℝ × Circle × Circle → X.Y) =
      c i ∘ FurtherProofs.TightWeb.turnCollar κ false ∘ Prod.swap := funext hu
  have h2 : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) (𝓡 3) ∞ u := fun q => by
    rw [hu']
    exact ((Diffeomorph.prodComm 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) _ _ ∞).isLocalDiffeomorph q).comp _ _
      ((FurtherProofs.TightWeb.isLocalDiffeomorph_turnCollar hκ hκ' false _).comp _ _
        (hc.isLocalDiffeomorph i _))
  refine (p.isOver_metricFrame g hp).isPositive_of_frameSign (fun y hy =>
    (isLocalDiffeomorphAt_proj hy).mdifferentiableAt (by simp)) (fun q hq => ?_)
      finrank_euclideanSpace_fin fun q _ _ => ?_
  · have h1 (q) : (OrbifoldSpace.lift (u q) : Over p.atlas) ∈ OrbifoldSpace.regular := by
      refine (lift_mem_regular_iff_notMem _).2 fun h => ?_
      rw [hu] at h
      exact disjoint_left.1 (hc.1 i).2.2.2.1 (mem_range_self _) h
    obtain ⟨Φ, hΦ, hΦ'⟩ := isLocalDiffeomorphAt_proj (h1 q)
    have h3 : u q ∈ Φ.target := (hΦ' hΦ).symm.trans (OrbifoldSpace.proj_lift (u q)) ▸
      Φ.map_source hΦ
    refine OrbifoldSpace.exists_isLift hq (φ := Φ.symm ∘ u)
      ((h2 _).comp _ _ ⟨Φ.symm, h3, fun _ _ => rfl⟩) ?_
    filter_upwards [(u.continuousAt hq).eventually_mem (Φ.open_target.mem_nhds h3)] with y hy
    have h4 : OrbifoldSpace.proj (Φ.symm (u y)) = u y :=
      (hΦ' (Φ.map_target hy)).trans (Φ.right_inv hy)
    exact ⟨h4, iff_of_true (OrbifoldSpace.lift_mem_regular_iff.1 (h4 ▸ h1 y)) ⟨trivial, trivial⟩⟩
  · have h1 := frameSign_collar hT (hc.1 i).2.1 (hc.1 i).2.2.1 (hκ.differentiable (by simp)) hκ' q
    rwa [← funext hu, ← hu q] at h1

/-- **An excision along tori is a crossing** of the orbifolds. -/
theorem TorusExcision.exists_isFrameCrossing (D : TorusExcision X X')
    {u : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold p.atlas)}
    {v : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold p'.atlas)} (hu : IsPair u)
    (hv : IsPair v) (hκ : StrictMono κ) (hκ₀ : κ 0 = 0)
    (hDu : ∀ b q, u b q = D.collar (if b then 0 else 1) (q.2, κ q.1))
    (hDv : ∀ b q, v b q = D.collar' (if b then 0 else 1) (q.2, κ q.1))
    (hTu : ∀ b, (plainFrame T).cylinder.IsPositive (metricFrame g p.isOriented hp) (u b))
    (hTv : ∀ b, (plainFrame T).cylinder.IsPositive (metricFrame g' p'.isOriented hp') (v b))
    {h : ℝ → X.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.Y}
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X.Y => h q.1 q.2)
    (h0 : ∀ y, h 0 y = y) (hhu : ∀ b q, h 1 (u b q) = u b q)
    (hD : ∀ y ∉ D.symm.tori, p'.atlas.IsIsoAt p.atlas (fun y => h 1 (D.uncut y)) y) :
    ∃ Ψ : Bifold p.atlas ≃ Bifold p'.atlas, (∀ y ∉ D.tori, Ψ (h 1 y) = D.cut y) ∧
      IsFrameCrossing (plainFrame T) (metricFrame g p.isOriented hp)
        (metricFrame g' p'.isOriented hp') u v Ψ := by
  let Φ : X.Y ≃ X'.Y := (h 1).symm.toEquiv.trans
    ⟨D.reglue, D.symm.reglue, D.symm_reglue_reglue, D.symm.symm_reglue_reglue⟩
  have hΦ (y) (hy : y ∉ D.tori) : Φ (h 1 y) = D.cut y := by
    show D.reglue ((h 1).symm (h 1 y)) = _
    rw [(h 1).symm_apply_apply, D.reglue_of_notMem hy]
  have hΦu (b q) : Φ (u b q) = D.reglue (D.collar (if b then 0 else 1) (q.2, κ q.1)) :=
    congrArg D.reglue (((h 1).toEquiv.symm_apply_eq.2 (hhu b q).symm).trans (hDu b q))
  refine ⟨Φ, hΦ, hu, hv, fun b x s hx => ?_, fun b x s hx => ?_, hTu, hTv, fun y hy => ?_⟩
  · exact (hΦu b (x, s)).trans ((D.reglue_of_nonpos _ _ (hκ₀ ▸ hκ.monotone hx)).trans
      (hDv b (x, s)).symm)
  · refine (hΦu b (x, s)).trans ((D.reglue_of_pos _ _ (hκ₀ ▸ hκ hx)).trans ?_)
    refine Eq.trans ?_ (hDv (!b) (x, s)).symm
    cases b <;> rfl
  -- the inverse off the tori
  · let c : OpenPartialHomeomorph X'.Y X.Y :=
      { toFun := D.uncut
        invFun := D.cut
        source := D.symm.toriᶜ
        target := D.toriᶜ
        map_source' := D.mapsTo_uncut
        map_target' := D.mapsTo_cut
        left_inv' := D.cut_uncut
        right_inv' := D.uncut_cut
        open_source := D.isCollarPair'.isClosed_coreTori.isOpen_compl
        open_target := D.isCollarPair.isClosed_coreTori.isOpen_compl
        continuousOn_toFun := D.contMDiffOn_uncut.continuousOn
        continuousOn_invFun := D.contMDiffOn_cut.continuousOn }
    have h0' (y) (hy : y ∉ D.symm.tori) : MDifferentiableAt (𝓡 3) (𝓡 3) (h 1 ∘ D.uncut) y ∧
        X'.orientation.PreservesAt X.orientation (h 1 ∘ D.uncut) y := by
      have h3 := (D.contMDiffOn_uncut.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt
        (by simp)
      have h4 := (h 1).mdifferentiable (by simp) (D.uncut y)
      exact ⟨h4.comp y h3, (Manifold.Orientation.preserves_of_diffeomorph_family X.orientation h hh
        (Diffeomorph.ext h0) 1 _).comp (D.preserves_uncut y hy) h4 h3⟩
    let j : OpenPartialHomeomorph (Bifold p'.atlas) (Bifold p.atlas) :=
      c.trans (h 1).toHomeomorph.toOpenPartialHomeomorph
    have h1 {z : Bifold p'.atlas} (hz : z ∈ j.source) : z ∉ D.symm.tori := hz.1
    have h2 : (metricFrame g' p'.isOriented hp').IsPositive (metricFrame g p.isOriented hp) j := by
      refine (p'.isOver_metricFrame g' hp').isPositive_of_isLift (p.isOver_metricFrame g hp)
        (fun y hy => (isLocalDiffeomorphAt_proj hy).mdifferentiableAt (by simp))
        (fun y hy => (isLocalDiffeomorphAt_proj hy).mdifferentiableAt (by simp))
        (fun z _ hz => ?_) fun z hz => exists_isLift_of_isIsoAt hz (hD z (h1 hz))
      exact h0' _ (h1 hz)
    have hyj : y ∈ j.symm.source := by
      refine ⟨mem_univ _, fun h3 => ?_⟩
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 h3
      have h4 : u (decide (i = 0)) (0, s) = (h 1).symm y := by
        refine (hDu _ _).trans (Eq.trans ?_ hs)
        rw [hκ₀]
        fin_cases i <;> rfl
      exact hy _ _ ((hhu _ _).symm.trans ((congrArg (h 1) h4).trans ((h 1).apply_symm_apply y)))
    refine ⟨j.symm, hyj, ?_, h2.symm⟩
    filter_upwards [j.symm.open_source.mem_nhds hyj] with z hz
    exact (D.reglue_of_notMem hz.2).symm

end FarTopology.Excision
