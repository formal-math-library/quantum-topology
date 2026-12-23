/-
Bundles of quaternion algebras which are locally those of bifold bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Official.GluedBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsoMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsoOff

/-!
# Changed bifold bundles

A bundle of quaternion algebras over the orbifold of a bifold which is near each point that of a
bifold bundle is the bundle of another bifold bundle.  Off a closed set both are the same if the
bundle of quaternion algebras is that of the first one there.

## Main results

* `FurtherProofs.Orbifold.Official.exists_isBundleMap_zero`: the shift of the connections can be
  made zero by another connection.
* `FurtherProofs.Orbifold.Official.exists_isIsoOff`: local isomorphisms and one off a closed set
  give a changed bifold bundle.
-/

open scoped Manifold Quaternion
open Set InstantonWeb GaugeAnalysis
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot (formMap formMap_formMap)
open FurtherProofs.InstantonKnot.Official (imTurn imTurn_quaternionTurn quaternionTurn_mul
  quaternionTurn_mul_apply quaternionTurn_one)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}

/-- Automorphisms satisfy the cocycle law if their isomorphisms of the fibres do. -/
private theorem mul_eq_of_turn {P : BifoldBundle A} {O O' O'' : Set (Bifold A)}
    {θ θ' θ'' : FrameZeroForm A} (hθ : IsIsoOver P P O θ) (hθ' : IsIsoOver P P O' θ')
    (hθ'' : IsIsoOver P P O'' θ'') {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x)
    (h : A.chart i x ∈ O) (h' : A.chart i x ∈ O') (h'' : A.chart i x ∈ O'')
    (e : (turn θ' (A.chart i x)).trans (turn θ (A.chart i x)) = turn θ'' (A.chart i x)) :
    θ i x * θ' i x = θ'' i x := by
  have hc := isRegularPoint_chosen hx
  have hcx := chart_chosen i x
  have h1 := hθ.isRotation hc.1 (hcx ▸ h)
  have h2 := hθ'.isRotation hc.1 (hcx ▸ h')
  have h3 : θ (chosen i x).index (chosen i x).coord * θ' (chosen i x).index (chosen i x).coord =
      θ'' (chosen i x).index (chosen i x).coord := by
    rw [← imTurn_quaternionTurn (isRotation_mul h1 h2),
      ← imTurn_quaternionTurn (hθ''.isRotation hc.1 (hcx ▸ h''))]
    exact congrArg (fun U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => imTurn U)
      ((LinearIsometryEquiv.ext (quaternionTurn_mul_apply h1 h2)).trans e)
  have h4 := P.isRotation _ _ _ _ hc hx hcx
  refine isRightRegular_of_mul_eq_one (Marking.isRotation_iff_isRot.1 h4).self_mul_star ?_
  dsimp only
  rw [mul_assoc, ← hθ'.transition_mul hc hx hcx (hcx ▸ h'), ← mul_assoc,
    ← hθ.transition_mul hc hx hcx (hcx ▸ h), mul_assoc, h3,
    hθ''.transition_mul hc hx hcx (hcx ▸ h'')]

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
  {T : MetricFrame 𝓘(ℝ, Coord n) (Bifold A) n} {F : QuaternionBundle T} {K : Set M}
  {V₀ : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Bifold A → Matrix (Fin n) (Fin n) ℝ}
  {b₀ : Bifold A → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **The reference connection** of a bundle which is that of a bifold bundle. -/
theorem exists_isBundleMap_zero (hT : T.IsPositive (metricFrame g ho hA) (.refl (Bifold A)))
    (h : F.IsBundleMap (quaternionBundle g ho hA hB) (.refl (Bifold A)) V₀ C b₀) :
    ∃ (B' : FrameOneForm A) (hB' : P.IsConnection B'),
      F.IsBundleMap (quaternionBundle g ho hA hB') (.refl (Bifold A)) V₀ C 0 := by
  have h1 := h.symm hT
  have h2 : (quaternionBundle g ho hA hB).IsConnection
      fun p => -formMap (C p)⁻¹ (V₀ p : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b₀ p) :=
    ⟨MetricBundle.isSmooth_iff.2 fun p => h1.isSmoothAt_shift (mem_univ p), h1.re_eq_zero⟩
  have h3 := isConnection_add hB (isOneForm_ofForm g ho hA hB h2.1)
  have h4 := h.trans (isBundleMap_turn g ho hA hB h3 (BifoldConnection.isBundleIso_refl _) h3
    (BifoldConnection.carries_refl _))
  refine ⟨_, h3, ?_⟩
  rw [add_sub_cancel_left, toForm_ofForm g hA P h2.2] at h4
  convert h4 using 1
  · simp
  · exact funext fun p => LinearIsometryEquiv.ext fun v => (quaternionTurn_one (V₀ p v)).symm
  · simp
  · funext p
    rw [map_neg, formMap_formMap, OpenPartialHomeomorph.refl_apply, id,
      Matrix.mul_nonsing_inv _ (h.det_pos hT (mem_univ p)).ne'.isUnit]
    simp

/-- **Bundles which are locally those of bifold bundles** are bundles of bifold bundles. -/
theorem exists_isIsoOff (hT : T.IsPositive (metricFrame g ho hA) (.refl (Bifold A)))
    (hK : IsClosed (K : Set (Bifold A)))
    (hF : F.IsBundleMap (quaternionBundle g ho hA hB) (.ofSet Kᶜ hK.isOpen_compl) V₀ C b₀)
    (h : ∀ p : Bifold A, ∃ (O : Set (Bifold A)) (hO : IsOpen O) (U : _) (b : _), p ∈ O ∧
      F.IsBundleMap (quaternionBundle g ho hA hB) (.ofSet O hO) U C b) :
    ∃ (Q : BifoldBundle A) (B' : FrameOneForm A) (hB' : Q.IsConnection B') (τ : FrameZeroForm A)
      (U : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), IsIsoOff P Q K τ ∧
        (∀ p ∉ K, U p = (V₀ p).trans (turn τ p)) ∧
        F.IsBundleMap (quaternionBundle g ho hA hB') (.refl (Bifold A)) U C 0 := by
  classical
  choose O hO V b hp hV using h
  -- the pieces: the complement of `K` and neighbourhoods of all points
  let N (k : Option (Bifold A)) : Set (Bifold A) := k.elim Kᶜ O
  let R (k : Option (Bifold A)) : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := k.elim V₀ V
  have hN : ∀ k, IsOpen (N k)
    | none => hK.isOpen_compl
    | some p => hO p
  have hR : ∀ k, ∃ c, F.IsBundleMap (quaternionBundle g ho hA hB) (.ofSet (N k) (hN k)) (R k)
      C c
    | none => ⟨b₀, hF⟩
    | some p => ⟨b p, hV p⟩
  choose c hc using hR
  -- the automorphisms over the overlaps
  have h1 (k l : Option (Bifold A)) : ∃ τ, IsIsoOver P P (N k ∩ N l) τ ∧ ∀ p : Bifold A,
      p ∈ N k ∩ N l → (lift p : Over A) ∈ regular → turn τ p = (R l p).symm.trans (R k p) :=
    exists_isIsoOver g ho hA hB hB (fun p q q' => by
        refine (congrArg (R k p) ((R l p).injective ?_)).trans ((hc k).map_mul p _ _)
        simp [(hc l).map_mul]) (fun _ _ => rfl) ((hc l).isCovered.symm.trans (hc k).isCovered)
          ((hN k).inter (hN l)) fun p hp => ⟨hp.2, hp.1⟩
  choose θ hθ hθR using h1
  have hθc : IsCocycle P N θ := ⟨hθ, fun {k l m i x} hx hk hl hm => by
    have h2 : (lift (A.chart i x : Bifold A) : Over A) ∈ regular :=
      mem_regular_iff.2 (isRegularPoint_chosen hx).2
    refine mul_eq_of_turn (hθ k l) (hθ l m) (hθ k m) hx ⟨hk, hl⟩ ⟨hl, hm⟩ ⟨hk, hm⟩ ?_
    rw [hθR k l _ ⟨hk, hl⟩ h2, hθR l m _ ⟨hl, hm⟩ h2, hθR k m _ ⟨hk, hm⟩ h2]
    exact LinearIsometryEquiv.ext fun v => congrArg _ ((R l _).symm_apply_apply _)⟩
  obtain ⟨Q, B', σ, hB', hσ, hσθ, hσ1⟩ :=
    hθc.exists_bundle hN (fun p => ⟨some p, hp p⟩) hA hB none
  -- the isomorphisms
  let a (p : Bifold A) : Option (Bifold A) := if p ∈ K then some p else none
  have ha (p : Bifold A) : p ∈ N (a p) := by
    by_cases hpK : p ∈ K
    · simp only [a, if_pos hpK]
      exact hp p
    · simp only [a, if_neg hpK]
      exact hpK
  let U (p : Bifold A) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (R (a p) p).trans (turn (σ (a p)) p)
  have hU {p : Bifold A} {k : Option (Bifold A)} (hk : p ∈ N k) (hr : (lift p : Over A) ∈ regular) :
      (R k p).trans (turn (σ k) p) = U p := by
    have h2 : A.chart (Over.index (lift p : Over A)) (Over.coord (lift p : Over A)) = p :=
      (chart_coord _).trans (proj_lift p)
    have h3 := hσθ (a p) k _ _ (Over.coord_mem (lift p : Over A)) (h2.symm ▸ ha p) (h2.symm ▸ hk)
    refine LinearIsometryEquiv.ext fun v => ?_
    have h4 := quaternionTurn_mul_apply ((hσ (a p)).isRotation (Over.coord_mem (lift p : Over A))
      (h2.symm ▸ ha p)) ((hθ (a p) k).isRotation (Over.coord_mem (lift p : Over A))
        (h2.symm ▸ ⟨ha p, hk⟩)) (R k p v)
    rw [← h3] at h4
    exact h4.trans (congrArg (turn (σ (a p)) p) ((DFunLike.congr_fun
      (hθR _ k p ⟨ha p, hk⟩ hr) _).trans (congrArg (R (a p) p) ((R k p).symm_apply_apply v))))
  have h2 (p : Bifold A) : ∃ e W, F.toMetricBundle.IsCoveredLift
      (quaternionBundle g ho hA hB').toMetricBundle (.refl (Bifold A)) U p e W ∧
        T.cover.derivMatrix (metricFrame g ho hA).cover e (lift p) = C p := by
    obtain ⟨e, W, D, c', he⟩ := (hc (a p)).exists_lift (ha p)
    obtain ⟨s, hs, W', he'⟩ := (hσ (a p)).exists_isCoveredLift g ho hA hB hB' (hN _) (ha p)
    have h4 : F.toMetricBundle.IsCoveredLift (quaternionBundle g ho hA hB).toMetricBundle
        (.ofSet (N (a p)) (hN _)) (R (a p)) p e W :=
      ⟨he.toIsLift, he.isBundleMap.isCovered, fun hy hy' => (he.apply_eq hy hy').1⟩
    have h5 := h4.trans he'
    refine ⟨_, _, ⟨h5.toIsLift.congr fun _ _ => ⟨mem_univ _, rfl⟩, h5.isCovered,
      fun {y} hy hy' => (h5.apply_eq hy hy').trans ?_⟩, he.derivMatrix_eq⟩
    obtain rfl | hr := hy'
    · rw [proj_lift]
      rfl
    · exact hU (h5.proj_mem_source hy).1 (lift_mem_regular_iff.2 hr)
  have h3 (p : Bifold A) (q q' : ℍ[ℝ]) : U p (q * q') = U p q * U p q' :=
    (congrArg (turn (σ (a p)) p) ((hc _).map_mul p q q')).trans (quaternionTurn_mul _ _ _)
  obtain ⟨b', hb'⟩ := QuaternionBundle.exists_isBundleMap_of_derivMatrix hT h3 fun p _ => h2 p
  obtain ⟨B'', hB'', h4⟩ := exists_isBundleMap_zero g ho hA hB' hT hb'
  refine ⟨Q, B'', hB'', σ none, U, ⟨fun i => (hσ none).contDiffOn i,
    fun i x hx hxK => (hσ none).isRotation hx hxK,
    fun i j x y hx hy e hxK => (hσ none).transition_mul hx hy e hxK, fun i hi => hσ1 i fun x hx =>
      disjoint_left.1 hi (mem_image_of_mem _ hx)⟩, fun p hpK => ?_, h4⟩
  have h5 : a p = none := if_neg hpK
  show (R (a p) p).trans (turn (σ (a p)) p) = _
  rw [h5]
  rfl

end FurtherProofs.Orbifold.Official
