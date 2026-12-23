/-
The two pieces of the bifold of a standard excision cobordism.
-/
import Canon.Lemmas.FurtherProofs.Excision.CobordismEnds
import Canon.Lemmas.FurtherProofs.Excision.Proofs.DoubleParts
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Orientation
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Half
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsomorphismLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ManifoldLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Basic

/-!
# The pieces of the bifold of a standard cobordism

The bifold of a standard excision cobordism consists of the product of the line and the bifold
before the excision, without the tori, and of a product of the torus and the plane.  The pieces keep
the orientations.

## Main result

* `FarTopology.Excision.CobordismData.exists_pieces`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Join FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.CobordismData

attribute [local instance] plainSpace

variable {X X' : TwistedLink} {D : TorusExcision X X'} {S : D.StandardCobordism}
  [LindelofSpace S.W] {φ : AddSubgroup (signClasses X.Y)} {φ' : AddSubgroup (signClasses X'.Y)}
  {φ₄ : AddSubgroup (signClasses S.W)} {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'}

/-- The product of the line and the bifold before the excision, without the tori. -/
private theorem exists_body (E : CobordismData a b S.left S.right S.surface S.curve φ₄)
    [Nonempty X.Y] {G : (ℝ × X.Y) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × X.Y)}
    {V : Set X.Y} (hDV : D.tori ⊆ V) (hG : ∀ q, q.1 < -2 ∨ q.2 ∈ V → G q = q)
    (hGE : ∀ q, q.2 ∉ D.tori →
      (GaugeAnalysis.WebProductCylinder.atlas a.atlas).IsIsoAt E.atlas (fun q => S.body (G.symm q)) q) :
    ∃ j : OpenPartialHomeomorph (ℝ × Bifold a.atlas) (Bifold E.atlas),
      j.source = {q : ℝ × X.Y | q.2 ∉ D.tori} ∧ j.target = S.body '' (univ ×ˢ D.toriᶜ) ∧
        (∀ q, j q = S.body (G.symm q)) ∧
          (metricFrame a.metric a.bifold.isOriented E.convex_left).cylinder.IsPositive
            (metricFrame E.metric E.isOriented E.isConvex) j := by
  have hD : IsOpen D.toriᶜ := (isClosed_tori D).isOpen_compl
  have h0 {q : ℝ × X.Y} : (G q).2 ∈ D.tori ↔ q.2 ∈ D.tori := by
    refine ⟨fun h => ?_, fun h => (hG q (.inr (hDV h))).symm ▸ h⟩
    have h1 : G q = q := G.injective (hG _ (.inr (hDV h)))
    rwa [h1] at h
  have h1 {q : ℝ × X.Y} (hq : q.2 ∉ D.tori) : (G.symm q).2 ∉ D.tori := by
    rwa [← h0, G.apply_symm_apply]
  have h2 {q : ℝ × X.Y} (hq : q.2 ∉ D.tori) :
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (fun q => S.body (G.symm q)) q :=
    (G.symm.isLocalDiffeomorph q).comp (g := S.body) _ _
      (S.isLocalDiffeomorphOn_body ⟨G.symm q, mem_univ _, h1 hq⟩)
  have : Nonempty (Bifold a.atlas) := ‹Nonempty X.Y›
  obtain ⟨j, hj, hj'⟩ := MetricBundle.exists_openPartialHomeomorph (X' := ℝ × Bifold a.atlas)
    (X := Bifold E.atlas) (U := {q : ℝ × X.Y | q.2 ∉ D.tori})
    (f := fun q : ℝ × X.Y => S.body (G.symm q)) (hD.preimage continuous_snd)
    (fun p hp q hq e => G.symm.injective (S.injOn_body ⟨mem_univ _, h1 hp⟩ ⟨mem_univ _, h1 hq⟩ e))
    fun q hq => by
      obtain ⟨Φ, h3, h4⟩ := h2 hq
      exact ⟨Φ.toOpenPartialHomeomorph, h3,
        eventually_of_mem (Φ.open_source.mem_nhds h3) fun x hx => (h4 hx).symm⟩
  refine ⟨j, hj, ?_, hj', .of_forall fun q hq => ?_⟩
  · rw [← j.image_source_eq_target, hj]
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨G.symm q, ⟨mem_univ _, h1 hq⟩, (hj' q).symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨G q, mt h0.1 hq.2, (hj' _).trans (congrArg S.body (G.symm_apply_apply q))⟩
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.Y
  have hqD : q.2 ∉ D.tori := hj.le hq
  let U : Set X.Y := connectedComponentIn D.toriᶜ q.2
  have hU : IsOpen (univ ×ˢ U : Set (ℝ × Bifold a.atlas)) :=
    isOpen_univ.prod hD.connectedComponentIn
  have hs : (j.restrOpen _ hU).source = univ ×ˢ U := inter_eq_right.2 fun p hp =>
    hj.ge (show p.2 ∈ D.toriᶜ from connectedComponentIn_subset _ _ hp.2)
  refine ⟨j.restrOpen _ hU, ⟨hq, mem_univ _, mem_connectedComponentIn hqD⟩, .rfl,
    MetricFrame.isPositive_of_isPreconnected (s := {q | q.1 < -2}) (fun p hp => ?_) ?_
      (isOpen_lt continuous_fst continuous_const) ?_ (.of_forall fun p hp => ?_)⟩
  · obtain ⟨e, he⟩ := exists_isLift_of_isIsoAt_atlas (hp.1 : p ∈ j.source)
      ((hGE p (hj.le hp.1)).congr (.of_forall hj'))
    exact ⟨j, e, he, .rfl⟩
  · rw [hs]
    exact isPreconnected_univ.prod isPreconnected_connectedComponentIn
  · rw [hs]
    exact ⟨(-3, q.2), ⟨mem_univ _, mem_connectedComponentIn hqD⟩, by norm_num⟩
  · have hp' : p.1 < -2 := hp.2
    refine ⟨E.leftEnd.isPiece.map, ⟨hp'.trans (by norm_num), mem_univ _⟩, ?_,
      (E.leftEnd.isPiece.isIsometry E.isOriented E.isConvex a.bifold.isOriented
        E.convex_left).isPositive⟩
    have h3 : IsOpen {q : ℝ × X.Y | q.1 < -2 ∧ q.2 ∉ D.tori} :=
      (isOpen_lt continuous_fst continuous_const).inter (hD.preimage continuous_snd)
    filter_upwards [h3.mem_nhds ⟨hp', hj.le hp.1.1⟩] with q hq
    refine (left_of_off S q.1 hq.2).trans ((congrArg S.body ?_).trans (hj' q).symm)
    exact (G.symm_apply_apply q).symm.trans (congrArg G.symm (hG q (.inl hq.1)))

/-- The product of the torus and the plane. -/
private def planeTorus : (ℝ × ℝ × Circle × Circle) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod
    ((𝓡 1).prod (𝓡 1))), ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)⟯ ((Circle × Circle) × ℂ) where
  toFun p := (p.2.2, ⟨p.1, p.2.1⟩)
  invFun q := (q.2.re, q.2.im, q.1)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (contMDiff_snd.comp contMDiff_snd).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)))
  contMDiff_invFun := (Complex.reCLM.contDiff.contMDiff.comp contMDiff_snd).prodMk
    ((Complex.imCLM.contDiff.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)

/-- An open part of the product of the torus and the plane. -/
private theorem exists_neck (A : BifoldAtlas 4 (𝓡 4) S.W S.surface)
    {U : Set (ℝ × ℝ × Circle × Circle)} (hU : IsOpen U) :
    ∃ k : OpenPartialHomeomorph (ℝ × ℝ × Circle × Circle) (Bifold A),
      k.source = U ∧ (∀ p, k p = S.neck (planeTorus p)) ∧
        ∀ p ∈ k.source, OrbifoldSpace.IsLocalDiffeomorphAt
          (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1)))) 𝓘(ℝ, Coord 4) k p := by
  have h1 (p) : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1)))) (𝓡 4) ∞
      (S.neck ∘ planeTorus) p :=
    (planeTorus.isLocalDiffeomorph p).comp (g := S.neck) _ _ (S.isLocalDiffeomorph_neck _)
  obtain ⟨k, hk, hk'⟩ := MetricBundle.exists_openPartialHomeomorph (X := Bifold A) hU
    (f := S.neck ∘ planeTorus) (S.injective_neck.comp planeTorus.injective).injOn fun p _ => by
      obtain ⟨Φ, h3, h4⟩ := h1 p
      exact ⟨Φ.toOpenPartialHomeomorph, h3,
        eventually_of_mem (Φ.open_source.mem_nhds h3) fun x hx => (h4 hx).symm⟩
  refine ⟨k, hk, hk', fun p hp => ?_⟩
  have h2 : (OrbifoldSpace.lift p : OrbifoldSpace.Cover
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1)))) (ℝ × ℝ × Circle × Circle)) ∈
        OrbifoldSpace.regular := ⟨trivial, trivial, trivial⟩
  obtain ⟨e, he⟩ := exists_isLift_of_notMem hp (hk' p ▸ S.neck_notMem_surface _) h2
    (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (h1 p) (.of_forall fun q => (hk' q).symm))
  exact ⟨k, e, he, .rfl⟩

private theorem isPreconnected_setOf_abs_im_sq_lt {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected {z : ℂ | |(z ^ 2).im| < ε} := by
  have h : StarConvex ℝ 0 {z : ℂ | |(z ^ 2).im| < ε} := by
    refine starConvex_zero_iff.2 fun z hz t ht ht' => ?_
    rw [mem_ofPred_eq, smul_pow, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht ht')).trans_lt hz
  exact (h.isPathConnected (by simpa using hε)).isConnected.isPreconnected

/-- **The pieces of the bifold of a standard cobordism.** -/
theorem exists_pieces (E : CobordismData a b S.left S.right S.surface S.curve φ₄)
    {T : MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2}
    {u : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold a.atlas)} (hu : IsPair u)
    (hD : ∀ b q, u b q = D.collar (if b then 0 else 1) (q.2, q.1))
    (hT : ∀ b, T.cylinder.IsPositive (metricFrame a.metric a.bifold.isOriented E.convex_left) (u b))
    {G : (ℝ × X.Y) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × X.Y)} {V : Set X.Y}
    (hDV : D.tori ⊆ V) (hG : ∀ q, q.1 < -2 ∨ q.2 ∈ V → G q = q)
    (hGE : ∀ q, q.2 ∉ D.tori →
      (GaugeAnalysis.WebProductCylinder.atlas a.atlas).IsIsoAt E.atlas (fun q => S.body (G.symm q)) q)
    {ε : ℝ} (hε : 0 < ε) (hεV : ∀ b q, |q.1| < ε → u b q ∈ V) :
    ∃ (j : OpenPartialHomeomorph (ℝ × Bifold a.atlas) (Bifold E.atlas))
      (k : OpenPartialHomeomorph (ℝ × ℝ × Circle × Circle) (Bifold E.atlas)),
      j.source = {q | ∀ b s, u b (0, s) ≠ q.2} ∧
        k.source = {p | |(square (toPlane p)).re| < ε} ∧
        (∀ p ∈ k.source, (square (toPlane p)).re ≠ 0 →
          k p = j (tube (u (decide (0 < (toPlane p).re))) (planeMap square p))) ∧
        j.targetᶜ = k '' {p | (square (toPlane p)).re = 0} ∧
        (metricFrame a.metric a.bifold.isOriented E.convex_left).cylinder.IsPositive
          (metricFrame E.metric E.isOriented E.isConvex) j ∧
        T.cylinder.cylinder.IsPositive (metricFrame E.metric E.isOriented E.isConvex) k ∧
        (∀ q ∈ j.source, j q = S.body (G.symm q)) ∧
        ∀ p ∈ k.source, k p = S.neck (p.2.2, ⟨p.1, p.2.1⟩) := by
  have : Nonempty X.Y := ⟨u true (0, 1)⟩
  have hre (p : ℝ × ℝ × Circle × Circle) :
      ((planeTorus p).2 ^ 2).im = (square (toPlane p)).re := by
    rw [re_square, sq]
    show p.1 * p.2.1 + p.2.1 * p.1 = 2 * (p.2.1 * p.1)
    ring
  have him (p : ℝ × ℝ × Circle × Circle) :
      ((planeTorus p).2 ^ 2).re = (square (toPlane p)).im := by
    rw [im_square, sq]
    show p.1 * p.1 - p.2.1 * p.2.1 = p.1 ^ 2 - p.2.1 ^ 2
    ring
  obtain ⟨j, hj, hjt, hj', hjT⟩ := exists_body E hDV hG hGE
  obtain ⟨k, hk, hk', hkl⟩ := exists_neck E.atlas (U := {p | |(square (toPlane p)).re| < ε})
    (isOpen_lt ((Complex.continuous_re.comp (by unfold square; fun_prop : Continuous square)).comp
      continuous_toPlane).abs continuous_const)
  have hjk : ∀ p ∈ k.source, (square (toPlane p)).re ≠ 0 →
      k p = j (tube (u (decide (0 < (toPlane p).re))) (planeMap square p)) := by
    intro p hp hp0
    set q := tube (u (decide (0 < (toPlane p).re))) (planeMap square p) with hq
    have h1 : G q = q := hG q (.inr (hεV _ _ (hk.le hp)))
    have h2 : G.symm q = q := (congrArg G.symm h1).symm.trans (G.symm_apply_apply q)
    rw [hk', hj', h2]
    refine (S.neck_eq p.2.2 (planeTorus p).2 (by rwa [hre])).trans (congrArg S.body ?_)
    refine Prod.ext (him p) (Eq.trans ?_ (hD _ _).symm)
    rw [hre]
    simp only [decide_eq_true_eq]
    rfl
  refine ⟨j, k, hj.trans (Set.ext fun q => ⟨fun h b s hs => ?_, fun h hq => ?_⟩), hk, hjk, ?_, hjT,
    ?_, fun q _ => hj' q, fun p _ => hk' p⟩
  · exact h (mem_iUnion.2 ⟨if b then 0 else 1, s, (hD b (0, s)).symm.trans hs⟩)
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hq
    refine h (decide (i = 0)) s ((hD _ _).trans (Eq.trans ?_ hs))
    fin_cases i <;> rfl
  · rw [hjt]
    refine Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨q, rfl⟩ := (S.cover.ge (mem_univ x)).resolve_left hx
      refine ⟨planeTorus.symm q, by_contra fun h => hx ?_,
        (hk' _).trans (congrArg S.neck (planeTorus.apply_symm_apply q))⟩
      have h1 : (q.2 ^ 2).im ≠ 0 := fun h1 => h ((hre _).symm.trans h1)
      rw [S.neck_eq q.1 q.2 h1]
      exact mem_image_of_mem _ ⟨mem_univ _, D.isCollarPair.notMem_coreTori _ _ h1⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hk' p ▸ S.neck_notMem _ _ ((hre p).trans hp)
  · have hs : k.source = planeTorus.toHomeomorph ⁻¹' (univ ×ˢ {z | |(z ^ 2).im| < ε}) := by
      rw [hk]
      ext p
      rw [mem_ofPred_eq, ← hre]
      exact (and_iff_right (mem_univ _)).symm
    refine MetricFrame.isPositive_of_isPreconnected hkl (hs ▸
      planeTorus.toHomeomorph.isPreconnected_preimage.2 (isPreconnected_univ.prod
        (isPreconnected_setOf_abs_im_sq_lt hε))) (s := {p | 0 < p.1 ∧ 0 < p.2.1})
          ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const
            continuous_snd.fst)) ?_ (.of_forall fun p hp => ?_)
    · refine ⟨(1, ε / 4, 1), hk.ge ?_, one_pos, by positivity⟩
      rw [mem_ofPred_eq, re_square]
      show |2 * (ε / 4 * 1)| < ε
      rw [abs_of_pos (by positivity)]
      linarith
    · have h1 {q : ℝ × ℝ × Circle × Circle} (hq : 0 < q.1 ∧ 0 < q.2.1) :
          (square (toPlane q)).re ≠ 0 :=
        (re_square _).trans_ne (mul_pos two_pos (mul_pos hq.2 hq.1)).ne'
      have h2 : deriv square (toPlane p) = _ :=
        ((hasDerivAt_pow 2 (toPlane p)).const_mul (-Complex.I)).deriv
      have h3 : toPlane p ≠ 0 := fun h => hp.2.2.ne' (congrArg Complex.re h)
      obtain ⟨c, hc, hc', h4⟩ := (MetricBundle.trivial T ℝ).agreesAt_planeMap_of_analyticAt
        (f := square) (p := p) (by unfold square; fun_prop) (by rw [h2]; simp [h3])
      refine ⟨(c.trans (tube (u true))).trans j, ⟨⟨hc, mem_univ _, hu.mem_source true _⟩, hj.ge ?_⟩,
        ?_, (h4.isPositive.trans ((hT true).prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id
          (by simp))).trans hjT⟩
      · have h5 : (c p).2.1 ≠ 0 := hc'.self_of_nhds ▸ h1 hp.2
        show u true (c p).2 ∉ D.tori
        rw [hD]
        exact D.isCollarPair.notMem_coreTori _ _ h5
      · filter_upwards [hc', (k.restrOpen _ _).open_source.mem_nhds hp] with q hq hqk
        refine (congrArg (fun z => j (tube (u true) z)) hq).trans ?_
        have h5 := hjk q hqk.1 (h1 hqk.2)
        rw [decide_eq_true (show 0 < (toPlane q).re from hqk.2.2)] at h5
        exact h5.symm

end FarTopology.Excision.CobordismData
