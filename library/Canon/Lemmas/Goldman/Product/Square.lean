/-
The pairing cochain of a crossing potential and a cut function on a small square at a crossing.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.Goldman.Product.CoverPairing
import Canon.Lemmas.Goldman.Product.PointSupport
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# The local value of the pairing cochain

At a simple point `y = β t` of an immersed closed curve let `D` be a closed set which near `y` is
contained in the zero set of a function whose derivative does not vanish on the velocity of `β`.
On a small square around `y`, whose sides avoid `β` or `D` alternately, the pairing cochain of a
crossing potential and of a function that is locally constant off `D` has as value the pairing of
the weight at `y` with the change of the second function along `β` at `y`.

* `Goldman.exists_frame_basis`: two vectors as a basis, with the sign of their orientation.
* `Goldman.eventually_eq_zero_of_mem_range`: the curve misses a double cone at a simple point.
* `Goldman.exists_localCycle_pairingCochain_eq`: the square and its value.
-/

open Set Filter Topology MulOpposite CategoryTheory Simplicial Module
open AlgebraicTopology hiding planeDet
open scoped Manifold ContDiff Real
open Diagram (planeDet)

noncomputable section

namespace Goldman

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- Two independent vectors at a point are a basis of the tangent plane, of the orientation sign
times the sign of their determinant. -/
theorem exists_frame_basis (o : Manifold.Orientation (𝓡 2) S) (p : S)
    {u w : EuclideanSpace ℝ (Fin 2)} (h : planeDet u w ≠ 0) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) p),
      (∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))),
        b i = ![u, w] (Fin.cast finrank_euclideanSpace_fin i)) ∧
      (b.orientation = o.toFun p ∧
          (orientSign o p : ℤ) * (SignType.sign (planeDet u w) : ℤ) = 1 ∨
        b.orientation = -o.toFun p ∧
          (orientSign o p : ℤ) * (SignType.sign (planeDet u w) : ℤ) = -1) := by
  classical
  set e := ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm) with he
  have hω : (Manifold.Orientation.euclidean 2).toFun 0 = e.orientation :=
    (Basis.orientation_reindex _ _).symm
  have hdet : e.det (fun i => ![u, w] (Fin.cast finrank_euclideanSpace_fin i)) = planeDet u w := by
    rw [he, Basis.det_reindex, Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix, planeDet]
    ring
  obtain ⟨hli, hsp⟩ := (e.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 (hdet ▸ h))
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Basis.mk hli hsp.ge
  have hb : ⇑b = fun i => ![u, w] (Fin.cast finrank_euclideanSpace_fin i) := Basis.coe_mk _ _
  have heq : b.orientation = e.orientation ↔ 0 < planeDet u w := by
    rw [eq_comm, e.orientation_eq_iff_det_pos, hb, hdet]
  refine ⟨b, fun i => congrFun hb i, ?_⟩
  have hcases : ∀ a : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))), a = e.orientation ∨ a = -e.orientation :=
    fun a => _root_.Orientation.eq_or_eq_neg a e.orientation (by simp)
  have hsgn : (orientSign o p : ℤ) =
      if o.toFun p = e.orientation then 1 else -1 := by
    rw [← hω, orientSign]
    split_ifs <;> first | rfl | contradiction
  have key : ∀ a : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))),
      b.orientation = a ∧
          (if a = e.orientation then (1 : ℤ) else -1) *
            (SignType.sign (planeDet u w) : ℤ) = 1 ∨
        b.orientation = -a ∧
          (if a = e.orientation then (1 : ℤ) else -1) *
            (SignType.sign (planeDet u w) : ℤ) = -1 := by
    intro a
    have hne : -e.orientation ≠ e.orientation := fun h' =>
      Module.Ray.ne_neg_self e.orientation h'.symm
    rcases h.lt_or_gt with hneg | hpos
    · have hb' : b.orientation = -e.orientation :=
        (hcases _).resolve_left fun h' => (heq.1 h').not_gt hneg
      rw [sign_neg hneg, hb']
      rcases hcases a with rfl | rfl
      · exact Or.inr ⟨rfl, by rw [if_pos rfl]; rfl⟩
      · exact Or.inl ⟨rfl, by rw [if_neg hne]; rfl⟩
    · rw [sign_pos hpos, heq.2 hpos]
      rcases hcases a with rfl | rfl
      · exact Or.inl ⟨rfl, by rw [if_pos rfl]; rfl⟩
      · exact Or.inr ⟨(@neg_neg (Module.Ray ℝ _) _ e.orientation).symm, by rw [if_neg hne]; rfl⟩
  rw [hsgn]
  exact key (o.toFun p)

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- A function locally constant off `C` is constant on the image of a convex set that avoids
`C`. -/
theorem apply_eq_of_convex {Y X V : Type*} [TopologicalSpace X] {q : X → Y} {C : Set Y}
    {P : X → V} (hP : ∀ z, q z ∉ C → ∀ᶠ z' in 𝓝 z, P z' = P z) {G : ℝ × ℝ → X}
    (hG : Continuous G) {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hoff : ∀ a ∈ K, q (G a) ∉ C)
    {a b : ℝ × ℝ} (ha : a ∈ K) (hb : b ∈ K) : P (G a) = P (G b) := by
  have : PreconnectedSpace K := Subtype.preconnectedSpace hK.isPreconnected
  have hloc : IsLocallyConstant fun z : K => P (G z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun z => (hG.comp continuous_subtype_val).continuousAt.eventually
      (hP (G z) (hoff z z.2))
  exact hloc.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- A function locally constant off `C` is constant on the part in a box of each of the two cones
around the second axis, if the map to `C` misses these cones. -/
theorem apply_eq_of_cone {Y X V : Type*} [TopologicalSpace X] {q : X → Y} {C : Set Y}
    {P : X → V} (hP : ∀ z, q z ∉ C → ∀ᶠ z' in 𝓝 z, P z' = P z) {G : ℝ × ℝ → X}
    (hG : Continuous G) {R : ℝ}
    (hoff : ∀ a ∈ Metric.closedBall (0 : ℝ × ℝ) R, |a.1| ≤ 2 * |a.2| → a ≠ 0 → q (G a) ∉ C)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a b : ℝ × ℝ} (ha : a ∈ Metric.closedBall 0 R)
    (hb : b ∈ Metric.closedBall 0 R) (hane : a ≠ 0) (hbne : b ≠ 0)
    (hac : |a.1| ≤ 2 * (σ * a.2)) (hbc : |b.1| ≤ 2 * (σ * b.2)) : P (G a) = P (G b) := by
  let K : Set (ℝ × ℝ) :=
    Metric.closedBall 0 R ∩ ({c | c.1 ≤ 2 * (σ * c.2)} ∩ {c | -c.1 ≤ 2 * (σ * c.2)}) ∩
      {c | 0 < σ * c.2}
  have hK : Convex ℝ K := by
    refine ((convex_closedBall _ _).inter (Convex.inter ?_ ?_)).inter ?_
    · have := (convex_halfSpace_le (𝕜 := ℝ) (f := fun c : ℝ × ℝ => c.1 - 2 * (σ * c.2))
        ⟨fun c d => by simp only [Prod.fst_add, Prod.snd_add]; ring,
          fun r c => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩ 0)
      simpa only [sub_nonpos] using this
    · have := (convex_halfSpace_le (𝕜 := ℝ) (f := fun c : ℝ × ℝ => -c.1 - 2 * (σ * c.2))
        ⟨fun c d => by simp only [Prod.fst_add, Prod.snd_add]; ring,
          fun r c => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩ 0)
      simpa only [sub_nonpos] using this
    · exact convex_halfSpace_gt ⟨fun c d => by simp only [Prod.snd_add]; ring,
        fun r c => by simp only [Prod.smul_snd, smul_eq_mul]; ring⟩ 0
  have hmem : ∀ c ∈ Metric.closedBall (0 : ℝ × ℝ) R, c ≠ 0 → |c.1| ≤ 2 * (σ * c.2) → c ∈ K :=
    fun c hc hcne hcc => ⟨⟨hc, (abs_le.1 hcc).2,
      show -c.1 ≤ 2 * (σ * c.2) by linarith [(abs_le.1 hcc).1]⟩, by
      show 0 < σ * c.2
      refine lt_of_le_of_ne (by linarith [abs_nonneg c.1]) fun h0 => hcne ?_
      rw [← h0, mul_zero] at hcc
      exact Prod.ext (abs_eq_zero.1 (le_antisymm hcc (abs_nonneg _)))
        ((mul_eq_zero.1 h0.symm).resolve_left (by rcases hσ with rfl | rfl <;> norm_num))⟩
  refine apply_eq_of_convex hP hG hK (fun c ⟨⟨hc, h1, h2⟩, h3⟩ => ?_) (hmem a ha hane hac)
    (hmem b hb hbne hbc)
  refine hoff c hc ?_ fun h => ?_
  · rw [show |c.2| = |σ * c.2| by rcases hσ with rfl | rfl <;> simp,
      abs_of_pos (show 0 < σ * c.2 from h3)]
    exact abs_le.2 ⟨by linarith [show -c.1 ≤ 2 * (σ * c.2) from h2], h1⟩
  · rw [h] at h3
    simp at h3

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- The point over which the lift of a path ends. -/
theorem mk_trans_eq_of_lift [LocallyPathConnectedSpace S] [PathConnectedSpace S] {x a b : S}
    (hX : SemilocallySimplyConnected S) (p : Path a b)
    (c : Path.Homotopic.Quotient x a) {f : unitInterval → UniversalCover S x} (hf : Continuous f)
    (h0 : f 0 = ⟨a, c⟩) (hproj : ∀ τ, (f τ).1 = p τ) :
    (⟨b, c.trans (Path.Homotopic.Quotient.mk p)⟩ : UniversalCover S x) = f 1 := by
  have hfun : (fun τ : unitInterval => prefixLift p c τ) = f :=
    (UniversalCover.isCoveringMap_proj hX).eq_of_comp_eq
      ((continuous_prefixLift p c).comp continuous_subtype_val) hf
      (funext fun τ => by
        show p.extend τ = (f τ).1
        rw [hproj, Path.extend_extends'])
      (0 : unitInterval)
      (((congrArg (prefixLift p c) Icc.coe_zero).trans (prefixLift_zero p c)).trans h0.symm)
  rw [← congrFun hfun 1, Icc.coe_one, prefixLift_one]

variable [T2Space S]

omit [T2Space S] in
/-- In affine coordinates with the velocity as first vector the curve is tangent to the first
axis. -/
theorem eventually_norm_curveCoordinates_le (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (t : Circle)
    {n : EuclideanSpace ℝ (Fin 2)} (h : planeDet (circleVelocity β t) n ≠ 0) :
    ∀ᶠ u : ℝ in 𝓝 0, ‖(planeCoordinates (circleVelocity β t) n h).symm
        (chartAt (EuclideanSpace ℝ (Fin 2)) (β t) (β (t * Circle.exp u)) -
          chartAt (EuclideanSpace ℝ (Fin 2)) (β t) (β t)) - u • ((1, 0) : ℝ × ℝ)‖ ≤
      1 / 8 * |u| := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) (β t)
  set K := planeCoordinates (circleVelocity β t) n h
  have hb : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ fun u : ℝ => β (t * Circle.exp u) :=
    β.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)
  have h1 := hasDerivAt_chart_comp (p := β t) (hb.mdifferentiableAt (by simp) (x := (0 : ℝ)))
    (show β (t * Circle.exp 0) ∈ φ.source by simp [φ])
  rw [pathVelocity_mul_circleExp] at h1
  simp only [Circle.exp_zero, mul_one] at h1
  rw [tangentCoordChange_self (mem_extChartAt_source (β t))] at h1
  have h2 := (K.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (h1.sub_const (φ (β t)))
  have h3 : K.symm (circleVelocity β t) = (1, 0) := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    simp [K, planeCoordinates]
  rw [ContinuousLinearEquiv.coe_coe, h3] at h2
  filter_upwards [(hasDerivAt_iff_isLittleO_nhds_zero.1 h2).bound
    (show (0 : ℝ) < 1 / 8 by norm_num)] with u hu
  simpa using hu

/-- Near a simple point the curve meets the double cone around a transversal line only there. -/
theorem eventually_eq_zero_of_mem_range (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (t : Circle)
    (hsimple : ∀ t', β t' = β t → t' = t) {n : EuclideanSpace ℝ (Fin 2)}
    (h : planeDet (circleVelocity β t) n ≠ 0) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      (chartAt (EuclideanSpace ℝ (Fin 2)) (β t)).symm
          (chartAt (EuclideanSpace ℝ (Fin 2)) (β t) (β t) +
            planeCoordinates (circleVelocity β t) n h x) ∈ range β →
        |x.1| ≤ 2 * |x.2| → x = 0 := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) (β t) with hφ
  set K := planeCoordinates (circleVelocity β t) n h with hK
  set Z : ℝ → ℝ × ℝ := fun u => K.symm (φ (β (t * Circle.exp u)) - φ (β t)) with hZ
  have hZ0 : Z 0 = 0 := by simp [hZ]
  have hsmall : ∀ᶠ u in 𝓝 (0 : ℝ), ‖Z u - u • ((1, 0) : ℝ × ℝ)‖ ≤ 1 / 8 * |u| :=
    eventually_norm_curveCoordinates_le β t h
  obtain ⟨N, hN, hNsub⟩ : ∃ N, N ∈ 𝓝 t ∧
      ∀ t' ∈ N, ∃ u, ‖Z u - u • ((1, 0) : ℝ × ℝ)‖ ≤ 1 / 8 * |u| ∧ t' = t * Circle.exp u :=
    ⟨(fun u : ℝ => t * Circle.exp u) '' {u | ‖Z u - u • ((1, 0) : ℝ × ℝ)‖ ≤ 1 / 8 * |u|},
      (map_mul_circleExp_nhds t) ▸ image_mem_map hsmall,
      fun t' ⟨u, hu, e⟩ => ⟨u, hu, e.symm⟩⟩
  have hclosed : IsClosed (β '' (interior N)ᶜ) :=
    (isOpen_interior.isClosed_compl.isCompact.image β.contMDiff.continuous).isClosed
  have hy : β t ∉ β '' (interior N)ᶜ := by
    rintro ⟨t', ht', e⟩
    exact ht' (hsimple t' e ▸ mem_interior_iff_mem_nhds.2 hN)
  have hlim : ContinuousAt (fun x : ℝ × ℝ => φ (β t) + K x) 0 := by fun_prop
  have h0 : φ (β t) + K 0 = φ (β t) := by simp
  have hlim' : ContinuousAt (fun x : ℝ × ℝ => φ.symm (φ (β t) + K x)) 0 :=
    ContinuousAt.comp' (by rw [h0]; exact φ.continuousAt_symm (φ.map_source (by simp [hφ]))) hlim
  filter_upwards [hlim.eventually (φ.open_target.mem_nhds
      (by simpa only [map_zero, add_zero] using φ.map_source (mem_chart_source _ (β t)))),
    hlim'.eventually (hclosed.isOpen_compl.mem_nhds (by
      simpa only [map_zero, add_zero, φ.left_inv (mem_chart_source _ (β t)), mem_compl_iff]
        using hy))] with x hxt hx ⟨t', ht'⟩ hcone
  obtain ⟨u, hu, rfl⟩ := hNsub t' (interior_subset (not_not.1 fun hn => hx ⟨t', hn, ht'⟩))
  have hx' : x = Z u := by
    simp only [hZ, ht', φ.right_inv hxt, add_sub_cancel_left,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [← hx'] at hu
  have h1 : |x.1 - u| ≤ 1 / 8 * |u| := le_trans (le_of_eq (by simp)) ((norm_fst_le _).trans hu)
  have h2 : |x.2| ≤ 1 / 8 * |u| := le_trans (le_of_eq (by simp)) ((norm_snd_le _).trans hu)
  have h3 : |u| ≤ |x.1| + |x.1 - u| := by
    have := abs_sub x.1 (x.1 - u)
    rwa [sub_sub_cancel] at this
  have : u = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg u))
  rw [hx', this, hZ0]

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- Near a point of the zero set of a function the zero set misses the double cone around a line
on which the derivative is not zero. -/
theorem eventually_eq_zero_of_apply_eq_zero {ψ : S → ℝ} {y : S}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (hψ : ψ y = 0)
    (hL : HasFDerivAt (fun a => ψ ((chartAt (EuclideanSpace ℝ (Fin 2)) y).symm a)) L
      (chartAt (EuclideanSpace ℝ (Fin 2)) y y))
    {e n : EuclideanSpace ℝ (Fin 2)} (h : planeDet e n ≠ 0) (he : L e ≠ 0) (hn : L n = 0) :
    ∀ᶠ a : ℝ × ℝ in 𝓝 0,
      ψ ((chartAt (EuclideanSpace ℝ (Fin 2)) y).symm
          (chartAt (EuclideanSpace ℝ (Fin 2)) y y + planeCoordinates e n h a)) = 0 →
        |a.2| ≤ 2 * |a.1| → a = 0 := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) y
  set K := planeCoordinates e n h
  have hd : HasFDerivAt (fun a : ℝ × ℝ => ψ (φ.symm (φ y + K a)))
      (L.comp (K : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) 0 :=
    HasFDerivAt.comp (0 : ℝ × ℝ) (g := fun a => ψ (φ.symm a)) (by simpa using hL)
      ((K : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.const_add (φ y))
  have hb := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hd).bound
    (show 0 < |L e| / 4 by positivity)
  filter_upwards [hb] with a ha hzero hcone
  rw [zero_add, hzero, map_zero K, add_zero, φ.left_inv (mem_chart_source _ y), hψ,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    show K a = a.1 • e + a.2 • n from rfl, map_add, map_smul, map_smul, hn, smul_zero, add_zero,
    smul_eq_mul, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs, abs_mul] at ha
  have hnorm : ‖a‖ ≤ 2 * |a.1| := by
    rw [Prod.norm_def]
    exact max_le (by rw [Real.norm_eq_abs]; linarith [abs_nonneg a.1])
      (by rw [Real.norm_eq_abs]; exact hcone)
  have hpos : 0 < |L e| := abs_pos.2 he
  have h1 : |a.1| * |L e| ≤ |L e| / 4 * (2 * |a.1|) :=
    ha.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  have h2 : |a.1| = 0 := le_antisymm (by nlinarith) (abs_nonneg _)
  exact Prod.ext (abs_eq_zero.1 h2)
    (abs_eq_zero.1 (le_antisymm (by rw [h2, mul_zero] at hcone; exact hcone) (abs_nonneg _)))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- A point of a segment lies in a convex set with its ends. -/
theorem toMap_seg_mem {G : C(ℝ × ℝ, S)} {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) {C : Set S}
    (hC : ∀ a ∈ K, G a ∈ C) {A A' : ℝ × ℝ} (hA : A ∈ K) (hA' : A' ∈ K)
    (z : stdSimplex ℝ (Fin 2)) : SingularSimplex.toMap (SingularSimplex.seg G A A') z ∈ C := by
  rw [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
    ContinuousMap.comp_apply, SingularSimplex.affine_pair]
  exact hC _ (hK hA hA' (by linarith [stdSimplex.le_one z 1]) (stdSimplex.zero_le z 1) (by ring))

omit [T2Space S] in
/-- **The square chain.**  The square with the corners `(-s,-s)`, `(-s,s)`, `(2s,s)`, `(2s,-s)`
in affine coordinates at `y`, with the sign of its orientation, represents the orientation at
`y`, and its boundary consists of the four sides. -/
theorem isLocalCycleAt_square (o : Manifold.Orientation (𝓡 2) S) {y : S}
    {e n : EuclideanSpace ℝ (Fin 2)} (h : planeDet e n ≠ 0) {R s : ℝ} (hs : 0 < s)
    (hsR : 2 * s ≤ R) {G : C(ℝ × ℝ, S)} (hG0 : G 0 = y)
    (hinj : ∀ a ∈ Metric.closedBall (0 : ℝ × ℝ) R, G a = y → a = 0)
    (hchart : ∀ᶠ a in 𝓝 (0 : ℝ × ℝ), chartAt (EuclideanSpace ℝ (Fin 2)) y (G a) =
      chartAt (EuclideanSpace ℝ (Fin 2)) y y + planeCoordinates e n h a) :
    let c : ℤ := (orientSign o y : ℤ) * (SignType.sign (planeDet n e) : ℤ)
    Manifold.IsLocalCycleAt o
        (Finsupp.single (SingularSimplex.tri G (-s, -s) (-s, s) (2 * s, s)) c +
          Finsupp.single (SingularSimplex.tri G (-s, -s) (2 * s, s) (2 * s, -s)) c) y ∧
      ∀ σ ∈ (singularChainBoundary S 2
          (Finsupp.single (SingularSimplex.tri G (-s, -s) (-s, s) (2 * s, s)) c +
            Finsupp.single (SingularSimplex.tri G (-s, -s) (2 * s, s) (2 * s, -s)) c)).support,
        σ = SingularSimplex.seg G (-s, s) (2 * s, s) ∨
          σ = SingularSimplex.seg G (-s, -s) (-s, s) ∨
          σ = SingularSimplex.seg G (2 * s, s) (2 * s, -s) ∨
          σ = SingularSimplex.seg G (-s, -s) (2 * s, -s) := by
  intro c
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  set K := planeCoordinates e n h
  have hKx : ∀ a : ℝ × ℝ, K a = a.1 • e + a.2 • n := fun _ => rfl
  set τ₁ := SingularSimplex.tri G (-s, -s) (-s, s) (2 * s, s) with hτ₁
  set τ₂ := SingularSimplex.tri G (-s, -s) (2 * s, s) (2 * s, -s) with hτ₂
  have hR : 0 < R := lt_of_lt_of_le (by linarith) hsR
  have hin : ∀ r σ : ℝ, |r| ≤ 2 * s → |σ| ≤ 2 * s → (r, σ) ∈ Metric.closedBall (0 : ℝ × ℝ) R :=
    fun r σ h1 h2 => by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le (h1.trans hsR) (h2.trans hsR)
  have habs : |(-s)| ≤ 2 * s ∧ |s| ≤ 2 * s ∧ abs (2 * s) ≤ 2 * s := by
    rw [abs_neg, abs_of_pos hs, abs_of_pos (by linarith : (0 : ℝ) < 2 * s)]
    exact ⟨by linarith, by linarith, le_rfl⟩
  have hmem : ∀ (A : Fin 3 → ℝ × ℝ), (∀ i, A i ∈ Metric.closedBall (0 : ℝ × ℝ) R) →
      ∀ τ : stdSimplex ℝ (Fin 3), SingularSimplex.affine A τ ∈ Metric.closedBall (0 : ℝ × ℝ) R :=
    fun A hA τ => (convex_closedBall _ _).sum_mem (fun i _ => τ.2.1 i) τ.2.2 fun i _ => hA i
  constructor
  · have ha : ∀ i, ![((-s, -s) : ℝ × ℝ), (-s, s), (2 * s, s)] i ∈
        Metric.closedBall (0 : ℝ × ℝ) R := fun i => by
      fin_cases i
      exacts [hin _ _ habs.1 habs.1, hin _ _ habs.1 habs.2.1, hin _ _ habs.2.2 habs.2.1]
    let t₀ : stdSimplex ℝ (Fin 3) := ⟨![1 / 2, 1 / 6, 1 / 3], fun i => by
      fin_cases i <;> norm_num, by
        rw [Fin.sum_univ_three]
        show (1 / 2 : ℝ) + 1 / 6 + 1 / 3 = 1
        norm_num⟩
    have hdet2 : planeDet (K ((-s, s) - (-s, -s))) (K ((2 * s, s) - (-s, -s))) =
        6 * s ^ 2 * planeDet n e := by
      simp only [planeDet, hKx, Prod.fst_sub, Prod.snd_sub, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have hne : planeDet n e ≠ 0 := fun h0 => h (by simp only [planeDet] at h0 ⊢; linarith)
    obtain ⟨b, hb, hbo⟩ := exists_frame_basis o y (u := K ((-s, s) - (-s, -s)))
      (w := K ((2 * s, s) - (-s, -s))) (by rw [hdet2]; exact mul_ne_zero (by positivity) hne)
    rw [hdet2, sign_mul, sign_pos (show (0 : ℝ) < 6 * s ^ 2 by positivity), one_mul] at hbo
    have hloc := Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq (o := o)
      finrank_euclideanSpace_fin G.continuous.continuousOn (Metric.closedBall_mem_nhds _ hR)
      (p := (0 : ℝ × ℝ)) hG0 BoundarylessManifold.isInteriorPoint hinj K
      (((K : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.const_add
        (chartAt (EuclideanSpace ℝ (Fin 2)) y y)).congr_of_eventuallyEq hchart)
      ![((-s, -s) : ℝ × ℝ), (-s, s), (2 * s, s)] (hmem _ ha) t₀
      (fun i => by
        show (0 : ℝ) < (![1 / 2, 1 / 6, 1 / 3] : Fin 3 → ℝ) i
        fin_cases i <;> norm_num)
      (by
        rw [SingularSimplex.affine_apply]
        refine (Fin.sum_univ_three _).trans ?_
        show (1 / 2 : ℝ) • ((-s, -s) : ℝ × ℝ) + (1 / 6 : ℝ) • ((-s, s) : ℝ × ℝ) +
          (1 / 3 : ℝ) • ((2 * s, s) : ℝ × ℝ) = 0
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero]
        constructor <;> ring)
      b (fun i l hil => by
        rw [hb i]
        obtain ⟨j, rfl⟩ : ∃ j : Fin 2, Fin.cast finrank_euclideanSpace_fin.symm j = i :=
          ⟨Fin.cast finrank_euclideanSpace_fin i, rfl⟩
        obtain rfl : l = j.succ := Fin.ext (by simpa using hil)
        fin_cases j <;> rfl)
      c hbo
    have heq : affineSimplexOn G.continuous.continuousOn
        ![((-s, -s) : ℝ × ℝ), (-s, s), (2 * s, s)] (hmem _ ha) = τ₁ := by
      refine SingularSimplex.ext_toMap fun z => ?_
      rw [affineSimplexOn, hτ₁, SingularSimplex.tri, SingularSimplex.affineSimplex,
        SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofMap]
      rfl
    rw [heq] at hloc
    refine hloc.of_homologousRel ⟨0, Finsupp.single τ₂ c, ?_, by rw [map_zero]; abel⟩
    refine (mem_singularChainsIn_iff _).2 fun σ hσ z => ?_
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hσ)
    rw [hτ₂, SingularSimplex.tri, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
      mem_compl_iff, mem_singleton_iff, ContinuousMap.comp_apply]
    intro hz
    have h0 := hinj _ (hmem ![((-s, -s) : ℝ × ℝ), (2 * s, s), (2 * s, -s)] (fun i => by
      fin_cases i
      exacts [hin _ _ habs.1 habs.1, hin _ _ habs.2.2 habs.2.1, hin _ _ habs.2.2 habs.1]) z) hz
    rw [SingularSimplex.affine_apply] at h0
    replace h0 := (Fin.sum_univ_three _).symm.trans h0
    have h00 : z 0 • ((-s, -s) : ℝ × ℝ) + z 1 • ((2 * s, s) : ℝ × ℝ) +
        z 2 • ((2 * s, -s) : ℝ × ℝ) = 0 := h0
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero] at h00
    have hz1 : z 0 + z 1 + z 2 = 1 := by
      have := stdSimplex.sum_eq_one z
      rwa [Fin.sum_univ_three] at this
    have hz2 := stdSimplex.zero_le z 2
    have e1 : (-z 0 + 2 * z 1 + 2 * z 2) * s = 0 := by linear_combination h00.1
    have e2 : (-z 0 + z 1 - z 2) * s = 0 := by linear_combination h00.2
    have e1' := (mul_eq_zero.1 e1).resolve_right hs.ne'
    have e2' := (mul_eq_zero.1 e2).resolve_right hs.ne'
    linarith
  · have hbd : singularChainBoundary S 2 (Finsupp.single τ₁ c + Finsupp.single τ₂ c) =
        Finsupp.single (SingularSimplex.seg G (-s, s) (2 * s, s)) c +
          Finsupp.single (SingularSimplex.seg G (-s, -s) (-s, s)) c +
          Finsupp.single (SingularSimplex.seg G (2 * s, s) (2 * s, -s)) c -
          Finsupp.single (SingularSimplex.seg G (-s, -s) (2 * s, -s)) c := by
      have htri : ∀ A A' A'' : ℝ × ℝ,
          singularChainBoundary S 2 (Finsupp.single (SingularSimplex.tri G A A' A'') c) =
            Finsupp.single (SingularSimplex.seg G A' A'') c -
              Finsupp.single (SingularSimplex.seg G A A'') c +
              Finsupp.single (SingularSimplex.seg G A A') c := fun A A' A'' => by
        refine (singularChainBoundary_single_succ 1 _ c).trans ((Fin.sum_univ_three _).trans ?_)
        rw [SingularSimplex.δ_zero_tri, SingularSimplex.δ_one_tri, SingularSimplex.δ_two_tri,
          Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq, one_smul,
          neg_one_smul, sub_eq_add_neg, one_smul]
      rw [map_add, hτ₁, hτ₂, htri, htri]
      abel
    intro σ hσ
    rw [hbd] at hσ
    by_contra hne
    simp only [not_or] at hne
    exact Finsupp.mem_support_iff.1 hσ (by simp [Ne.symm hne.1, Ne.symm hne.2.1,
      Ne.symm hne.2.2.1, Ne.symm hne.2.2.2])

variable [PathConnectedSpace S] {x : S} {k : Type} [CommRing k] {V : Type*} [AddCommGroup V]
  [Module k V] {ρ : Representation k (FundamentalGroup S x)ᵐᵒᵖ V} {B : LinearMap.BilinForm k V}

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- The pairing cochain on a triangle read through a map that lifts to the universal cover. -/
theorem pairingCochain_tri (q : ∀ y, Path x y) {P H : UniversalCover S x → V}
    {w v : (FundamentalGroup S x)ᵐᵒᵖ → V} (hB : ∀ δ a b, B (ρ δ a) (ρ δ b) = B a b)
    (hP : ∀ δ z, P (deckMap (loopClassOf δ) z) = w δ + ρ δ (P z))
    (hH : ∀ δ z, H (deckMap (loopClassOf δ) z) = v δ + ρ δ (H z))
    {G : C(ℝ × ℝ, S)} {G' : ℝ × ℝ → UniversalCover S x} (hG' : Continuous G')
    (hGp : ∀ a, (G' a).1 = G a) (A₁ A₂ A₃ : ℝ × ℝ) :
    pairingCochain ρ B q P H (SingularSimplex.tri G A₁ A₂ A₃) =
      B (P (G' A₂) - P (G' A₁)) (H (G' A₃) - H (G' A₂)) := by
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hX := ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) S
  let pth : ∀ A A' : ℝ × ℝ, Path (G' A).1 (G' A').1 := fun A A' =>
    ⟨⟨fun τ => G ((1 - (τ : ℝ)) • A + (τ : ℝ) • A'), by fun_prop⟩,
      by simp [hGp], by simp [hGp]⟩
  have hpth : ∀ (A A' : ℝ × ℝ) τ, pth A A' τ =
      Hurewicz.simplexPath (SingularSimplex.seg G A A') τ := fun A A' τ => by
    show G ((1 - (τ : ℝ)) • A + (τ : ℝ) • A') =
      SingularSimplex.toMap (SingularSimplex.seg G A A') (stdSimplexHomeomorphUnitInterval.symm τ)
    rw [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
      ContinuousMap.comp_apply, SingularSimplex.affine_pair]
    rfl
  have hend : ∀ (A A' : ℝ × ℝ) (d : Path.Homotopic.Quotient x (G' A).1),
      (⟨(G' A).1, d⟩ : UniversalCover S x) = G' A → (⟨(G' A').1,
        d.trans (Path.Homotopic.Quotient.mk (pth A A'))⟩ : UniversalCover S x) = G' A' := by
    intro A A' d hd
    refine (mk_trans_eq_of_lift hX (pth A A') d
      (f := fun τ => G' ((1 - (τ : ℝ)) • A + (τ : ℝ) • A')) (by fun_prop)
      (by rw [hd]; simp) fun τ => hGp _).trans ?_
    simp only [Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
    rfl
  rw [pairingCochain_eq_of_lift q hB hP hH _ (G' A₁).2 (pth A₁ A₂) (pth A₂ A₃)
    (fun τ => by rw [SingularSimplex.δ_two_tri]; exact hpth _ _ τ)
    (fun τ => by rw [SingularSimplex.δ_zero_tri]; exact hpth _ _ τ),
    hend A₁ A₂ _ rfl, hend A₂ A₃ _ (hend A₁ A₂ _ rfl)]
  rfl

/-- **The local value.**  On a small square at a simple point of `β` where `D` crosses `β`
transversally, the pairing cochain has the value of the weight paired with the jump of `H` along
the curve. -/
theorem exists_localCycle_pairingCochain_eq (q : ∀ y, Path x y)
    (o : Manifold.Orientation (𝓡 2) S) {β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    {E : (FundamentalGroup S x)ᵐᵒᵖ → V} {P H : UniversalCover S x → V}
    {w v : (FundamentalGroup S x)ᵐᵒᵖ → V} (hB : ∀ δ a b, B (ρ δ a) (ρ δ b) = B a b)
    (hP : ∀ δ z, P (deckMap (loopClassOf δ) z) = w δ + ρ δ (P z))
    (hH : ∀ δ z, H (deckMap (loopClassOf δ) z) = v δ + ρ δ (H z))
    (hpot : IsPotentialOn o UniversalCover.proj β (crossingWeight β E) univ P)
    {D : Set S} (hHD : ∀ z : UniversalCover S x, z.1 ∉ D → ∀ᶠ z' in 𝓝 z, H z' = H z)
    {t : Circle} (hsimple : ∀ t', β t' = β t → t' = t) {ψ : S → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (hψ : ψ (β t) = 0)
    (hDψ : ∀ᶠ y in 𝓝 (β t), y ∈ D → ψ y = 0)
    (hL : HasFDerivAt (fun a => ψ ((chartAt (EuclideanSpace ℝ (Fin 2)) (β t)).symm a)) L
      (chartAt (EuclideanSpace ℝ (Fin 2)) (β t) (β t)))
    (hLv : L (circleVelocity β t) ≠ 0) {g : ℝ → UniversalCover S x} (hgc : ContinuousAt g 0)
    (hgp : ∀ᶠ u in 𝓝 0, (g u).1 = β (t * Circle.exp u)) {Δ : V}
    (hΔ : ∀ᶠ a in 𝓝[<] 0, ∀ᶠ b in 𝓝[>] 0, H (g b) - H (g a) = Δ)
    {W : Set S} (hW : W ∈ 𝓝 (β t)) :
    ∃ Q : singularChain S 2, Manifold.IsLocalCycleAt o Q (β t) ∧
      Q ∈ singularChainsIn S W 2 ∧
      (∀ e ∈ (singularChainBoundary S 2 Q).support,
        (∀ s, SingularSimplex.toMap e s ∈ (range β)ᶜ) ∨ ∀ s, SingularSimplex.toMap e s ∈ Dᶜ) ∧
      Finsupp.linearCombination ℤ (pairingCochain ρ B q P H) Q =
        B (crossingWeight β E (g 0) t) Δ := by
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hX := ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) S
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) (β t) with hφ
  set e := circleVelocity β t with he
  set n : EuclideanSpace ℝ (Fin 2) := !₂[-L (EuclideanSpace.single 1 1),
    L (EuclideanSpace.single 0 1)] with hn
  have hsum : ∀ a : EuclideanSpace ℝ (Fin 2), L a = a 0 * L (EuclideanSpace.single 0 1) +
      a 1 * L (EuclideanSpace.single 1 1) := fun a => by
    have ha : a = a 0 • EuclideanSpace.single 0 1 + a 1 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [ha]
    simp
  have hLn : L n = 0 := by
    rw [hsum]
    simp [hn]
    ring
  have hdet : planeDet e n ≠ 0 := by
    have : planeDet e n = L e := by
      rw [hsum e]
      simp [planeDet, hn]
    rwa [this]
  set K := planeCoordinates e n hdet with hK
  have hKx : ∀ a : ℝ × ℝ, K a = a.1 • e + a.2 • n := fun _ => rfl
  set G₀ : ℝ × ℝ → S := fun a => φ.symm (φ (β t) + K a) with hG₀
  have hyφ : β t ∈ φ.source := mem_chart_source _ _
  have hG₀0 : G₀ 0 = β t := by simp [hG₀, φ.left_inv hyφ]
  have hlim : ContinuousAt (fun a : ℝ × ℝ => φ (β t) + K a) 0 := by fun_prop
  have htgt : ∀ᶠ a in 𝓝 (0 : ℝ × ℝ), φ (β t) + K a ∈ φ.target :=
    hlim.eventually (φ.open_target.mem_nhds (by simpa using φ.map_source hyφ))
  have hG₀c : ContinuousAt G₀ 0 :=
    ContinuousAt.comp' (by simpa using φ.continuousAt_symm (φ.map_source hyφ)) hlim
  -- the sheet through `g 0`
  obtain ⟨hs, hg0s, hhs⟩ :=
    (UniversalCover.isCoveringMap_proj (x₀ := x) hX).isLocalHomeomorph (g 0)
  have hg01 : (g 0).1 = β t := by simpa using hgp.self_of_nhds
  have hhs0 : hs (g 0) = β t := (congrFun hhs _).symm.trans hg01
  -- `D` avoids the double cone around `e`
  have hDcone : ∀ᶠ a in 𝓝 (0 : ℝ × ℝ), G₀ a ∈ D → |a.2| ≤ 2 * |a.1| → a = 0 := by
    filter_upwards [eventually_eq_zero_of_apply_eq_zero hψ hL hdet hLv hLn,
      hG₀c.eventually (hG₀0 ▸ hDψ)] with a ha haD hmem hcone
    exact ha (haD hmem) hcone
  obtain ⟨R, hR, hbox⟩ := (Metric.nhds_basis_closedBall.eventually_iff).1
    (htgt.and ((hG₀c.eventually (Filter.eventually_mem_set.2 (hG₀0.symm ▸ hW))).and
      ((hG₀c.eventually (hG₀0.symm ▸ hs.open_target.mem_nhds (hhs0 ▸ hs.map_source hg0s))).and
        ((eventually_eq_zero_of_mem_range β t hsimple hdet).and hDcone))))
  -- the coordinates extended to the plane
  let cl : ℝ × ℝ → ℝ × ℝ := fun a =>
    ((projIcc (-R) R (by linarith) a.1 : ℝ), (projIcc (-R) R (by linarith) a.2 : ℝ))
  have hcl : ∀ a, cl a ∈ Metric.closedBall (0 : ℝ × ℝ) R := fun a => by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (abs_le.2 (projIcc (-R) R (by linarith) a.1).2)
      (abs_le.2 (projIcc (-R) R (by linarith) a.2).2)
  have hcle : ∀ a ∈ Metric.closedBall (0 : ℝ × ℝ) R, cl a = a := fun a ha => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_le, abs_le] at ha
    exact Prod.ext (by simp [cl, projIcc_of_mem _ (show a.1 ∈ Icc (-R) R from ha.1)])
      (by simp [cl, projIcc_of_mem _ (show a.2 ∈ Icc (-R) R from ha.2)])
  let G : C(ℝ × ℝ, S) := ⟨fun a => G₀ (cl a), by
    refine φ.continuousOn_symm.comp_continuous ?_ fun a => (hbox (hcl a)).1
    exact continuous_const.add (K.continuous.comp
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))))⟩
  have hGW : ∀ a, G a ∈ W := fun a => (hbox (hcl a)).2.1
  let G' : ℝ × ℝ → UniversalCover S x := fun a => hs.symm (G a)
  have hG'c : Continuous G' :=
    hs.continuousOn_symm.comp_continuous G.continuous fun a => (hbox (hcl a)).2.2.1
  have hG'p : ∀ a, (G' a).1 = G a := fun a =>
    (congrFun hhs (G' a)).trans (hs.right_inv (hbox (hcl a)).2.2.1)
  have hball : Metric.closedBall (0 : ℝ × ℝ) R ∈ 𝓝 0 := Metric.closedBall_mem_nhds _ hR
  have hGe : ∀ a ∈ Metric.closedBall (0 : ℝ × ℝ) R, G a = G₀ a := fun a ha =>
    congrArg G₀ (hcle a ha)
  have hG0 : G 0 = β t := (hGe 0 (Metric.mem_closedBall_self hR.le)).trans hG₀0
  have hG'0 : G' 0 = g 0 := by
    show hs.symm (G 0) = g 0
    rw [hG0, ← hhs0, hs.left_inv hg0s]
  have hinj : ∀ a ∈ Metric.closedBall (0 : ℝ × ℝ) R, G a = β t → a = 0 := fun a ha hay => by
    rw [hGe a ha] at hay
    have h1 := congrArg φ hay
    rw [hG₀, φ.right_inv (hbox ha).1, add_eq_left] at h1
    exact K.injective (h1.trans (map_zero K).symm)
  -- the cones in the box avoid `β` and `D`
  have hC : ∀ a ∈ Metric.closedBall (0 : ℝ × ℝ) R, |a.1| ≤ 2 * |a.2| → a ≠ 0 →
      G a ∉ range β := fun a ha hc hne hmem =>
    hne ((hbox ha).2.2.2.1 (by rw [hGe a ha] at hmem; exact hmem) hc)
  have hD : ∀ a ∈ Metric.closedBall (0 : ℝ × ℝ) R, |a.2| ≤ 2 * |a.1| → a ≠ 0 →
      G a ∉ D := fun a ha hc hne hmem =>
    hne ((hbox ha).2.2.2.2 (by rw [hGe a ha] at hmem; exact hmem) hc)
  have hPloc : ∀ z : UniversalCover S x, z.1 ∉ range β → ∀ᶠ z' in 𝓝 z, P z' = P z :=
    fun z hz => hpot.eventually_eq z (mem_univ _) hz
  have hPcone : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ a ∈ Metric.closedBall (0 : ℝ × ℝ) R,
      ∀ b ∈ Metric.closedBall (0 : ℝ × ℝ) R, a ≠ 0 → b ≠ 0 → |a.1| ≤ 2 * (σ * a.2) →
        |b.1| ≤ 2 * (σ * b.2) → P (G' a) = P (G' b) := fun σ hσ a ha b hb =>
    apply_eq_of_cone (q := fun z : UniversalCover S x => z.1) hPloc hG'c
      (fun c hc h1 h2 => (hG'p c).symm ▸ hC c hc h1 h2) hσ ha hb
  have hHcone : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ a ∈ Metric.closedBall (0 : ℝ × ℝ) R,
      ∀ b ∈ Metric.closedBall (0 : ℝ × ℝ) R, a ≠ 0 → b ≠ 0 → |a.2| ≤ 2 * (σ * a.1) →
        |b.2| ≤ 2 * (σ * b.1) → H (G' a) = H (G' b) := by
    have hswap : ∀ a : ℝ × ℝ, a.swap ∈ Metric.closedBall (0 : ℝ × ℝ) R ↔
        a ∈ Metric.closedBall (0 : ℝ × ℝ) R := fun a => by
      simp only [mem_closedBall_zero_iff, Prod.norm_def, Prod.fst_swap, Prod.snd_swap, max_comm]
    intro σ hσ a ha b hb hane hbne hac hbc
    exact apply_eq_of_cone (q := fun z : UniversalCover S x => z.1) (G := fun c => G' c.swap)
      (a := a.swap) (b := b.swap) hHD (hG'c.comp continuous_swap)
      (fun c hc h1 h2 => (hG'p c.swap).symm ▸ hD c.swap ((hswap c).2 hc) h1
        fun h => h2 (Prod.swap_injective h))
      hσ ((hswap a).2 ha) ((hswap b).2 hb) (fun h => hane (Prod.swap_injective h))
      (fun h => hbne (Prod.swap_injective h)) hac hbc
  -- the corners
  set s : ℝ := R / 4 with hs4
  have hs0 : 0 < s := by positivity
  have hin : ∀ r σ : ℝ, |r| ≤ 2 * s → |σ| ≤ 2 * s → (r, σ) ∈ Metric.closedBall (0 : ℝ × ℝ) R :=
    fun r σ hr hσ => by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le (hr.trans (by linarith)) (hσ.trans (by linarith))
  have habs : |(-s)| ≤ 2 * s ∧ |s| ≤ 2 * s ∧ abs (2 * s) ≤ 2 * s := by
    rw [abs_neg, abs_of_pos hs0, abs_of_pos (by linarith : (0 : ℝ) < 2 * s)]
    exact ⟨by linarith, by linarith, le_rfl⟩
  set pa : ℝ × ℝ := (-s, -s) with hpa
  set pb : ℝ × ℝ := (-s, s) with hpb
  set pc : ℝ × ℝ := (2 * s, s) with hpc
  set pd : ℝ × ℝ := (2 * s, -s) with hpd
  have hain : pa ∈ Metric.closedBall (0 : ℝ × ℝ) R := hin _ _ habs.1 habs.1
  have hbin : pb ∈ Metric.closedBall (0 : ℝ × ℝ) R := hin _ _ habs.1 habs.2.1
  have hcin : pc ∈ Metric.closedBall (0 : ℝ × ℝ) R := hin _ _ habs.2.2 habs.2.1
  have hdin : pd ∈ Metric.closedBall (0 : ℝ × ℝ) R := hin _ _ habs.2.2 habs.1
  -- the jump of `P` across the curve
  set η := crossingWeight β E (g 0) t with hη
  set cs := crossingSign o β t n with hcs
  have hgn : ContinuousAt (fun σ : ℝ => G' (0, σ)) 0 := by fun_prop
  have hline : (fun σ : ℝ => G₀ (0, σ)) =ᶠ[𝓝 0]
      fun σ => (G' (0, σ)).1 := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (show Metric.closedBall (0 : ℝ × ℝ) R ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) from hball)] with σ hσ
    rw [hG'p]
    exact (hGe _ hσ).symm
  have hmd : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (fun σ : ℝ => G₀ (0, σ)) 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ φ.symm
        (φ (β t) + K (0, 0)) :=
      ((contMDiffOn_chart_symm (I := 𝓡 2)).contMDiffAt
        (φ.open_target.mem_nhds (by
          simpa only [Prod.mk_zero_zero, map_zero, add_zero] using φ.map_source hyφ)))
    exact (h1.comp 0 ((contDiff_const.add (K.contDiff.comp
      (contDiff_const.prodMk contDiff_id))).contMDiff 0)).mdifferentiableAt (by simp)
  have hvel : pathVelocity (𝓡 2) (fun σ : ℝ => G₀ (0, σ)) 0 = n := by
    have h1 := hasDerivAt_chart_comp (p := β t) hmd (by
      show G₀ ((0 : ℝ), (0 : ℝ)) ∈ φ.source
      rw [show G₀ ((0 : ℝ), (0 : ℝ)) = β t from hG₀0]; exact hyφ)
    rw [show G₀ ((0 : ℝ), (0 : ℝ)) = β t from hG₀0,
      tangentCoordChange_self (mem_extChartAt_source (β t))] at h1
    have h2 : HasDerivAt (fun σ : ℝ => φ (G₀ (0, σ))) n 0 := by
      refine (((hasDerivAt_id (0 : ℝ)).smul_const n).const_add (φ (β t))).congr_of_eventuallyEq ?_
        |>.congr_deriv (by simp)
      filter_upwards [(Continuous.prodMk continuous_const continuous_id).continuousAt.eventually
        (show ∀ᶠ a in 𝓝 ((0 : ℝ), (0 : ℝ)), φ (β t) + K a ∈ φ.target from htgt)] with σ hσ
      simp only [id_eq] at hσ ⊢
      show φ (φ.symm (φ (β t) + K (0, σ))) = _
      rw [φ.right_inv hσ, hKx]
      simp
    exact h1.unique h2
  have hpn : pathVelocity (𝓡 2) ((UniversalCover.proj : UniversalCover S x → S) ∘
      fun σ : ℝ => G' (0, σ)) 0 = n := (pathVelocity_congr hline.symm).trans hvel
  have hproj0 : (G' ((0 : ℝ), (0 : ℝ))).1 = β t := by rw [hG'p]; exact hG0
  have hpre : β ⁻¹' {(G' ((0 : ℝ), (0 : ℝ))).1} = {t} := by
    ext t'
    simp only [hproj0, mem_preimage, mem_singleton_iff]
    exact ⟨hsimple t', fun h => h ▸ rfl⟩
  have htr : IsTransverseAt UniversalCover.proj β (fun σ : ℝ => G' (0, σ)) 0 := by
    refine ⟨hmd.congr_of_eventuallyEq hline.symm, fun t' ht' => ?_⟩
    rw [hpn, hsimple t' (ht'.trans hproj0)]
    intro h0
    apply hdet
    simp only [planeDet, ← he] at h0 ⊢
    linarith
  have hjump : crossingJump o UniversalCover.proj β (crossingWeight β E)
      (fun σ : ℝ => G' (0, σ)) 0 = cs • η := by
    show (∑ᶠ t' ∈ β ⁻¹' {(G' ((0 : ℝ), (0 : ℝ))).1}, _) = _
    rw [hpre, finsum_mem_singleton, hpn, hη, hcs]
    exact congrArg (fun z => _ • crossingWeight β E z t) hG'0
  have hPab : P (G' pb) - P (G' pa) = cs • η := by
    have hj := hpot.jump (fun σ : ℝ => G' (0, σ)) 0 (mem_univ _) hgn
      ⟨t, hproj0.symm⟩ htr
    rw [hjump] at hj
    have hnear : ∀ᶠ σ in 𝓝 (0 : ℝ), ((0 : ℝ), σ) ∈ Metric.closedBall (0 : ℝ × ℝ) R :=
      (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually_mem hball
    obtain ⟨σ, hσ, hσn, hσneg⟩ := (hj.and ((hnear.filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin)).exists
    obtain ⟨τ, hτ, hτn, hτpos⟩ := (hσ.and ((hnear.filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin)).exists
    rw [hPcone 1 (Or.inl rfl) pb hbin (0, τ) hτn (by simp [pb, hs0.ne'])
        (by simp [(ne_of_gt (show 0 < τ from hτpos))])
        (by simp only [pb, one_mul, abs_neg, abs_of_pos hs0]; linarith)
        (by simp only [one_mul, abs_zero]; linarith [show (0 : ℝ) < τ from hτpos]),
      hPcone (-1) (Or.inr rfl) pa hain (0, σ) hσn (by simp [pa, hs0.ne'])
        (by simp [(ne_of_lt (show σ < 0 from hσneg))])
        (by simp only [pa, mul_neg, one_mul, neg_mul, neg_neg, abs_neg, abs_of_pos hs0]; linarith)
        (by simp only [abs_zero, neg_mul, one_mul]; linarith [show σ < (0 : ℝ) from hσneg])]
    exact hτ
  -- the jump of `H` along the curve
  have hHbc : H (G' pc) - H (G' pb) = Δ := by
    set Z : ℝ → ℝ × ℝ := fun u => K.symm (φ (β (t * Circle.exp u)) - φ (β t)) with hZ
    have hbc : Continuous fun u : ℝ => β (t * Circle.exp u) :=
      β.contMDiff.continuous.comp (continuous_const.mul Circle.exp.continuous)
    have hsrc : β (t * Circle.exp 0) ∈ φ.source := by simpa using hyφ
    have hZc : ContinuousAt Z 0 :=
      K.symm.continuous.continuousAt.comp'
        ((ContinuousAt.comp (f := fun u : ℝ => β (t * Circle.exp u)) (φ.continuousAt hsrc)
          hbc.continuousAt).sub continuousAt_const)
    have hZe : ∀ᶠ u in 𝓝 (0 : ℝ), Z u ∈ Metric.closedBall (0 : ℝ × ℝ) R ∧
        g u = G' (Z u) ∧ ‖Z u - u • ((1, 0) : ℝ × ℝ)‖ ≤ 1 / 8 * |u| := by
      filter_upwards [hgp, hgc.eventually (hs.open_source.mem_nhds hg0s),
        hZc.eventually_mem (by simpa [hZ] using hball),
        hbc.continuousAt.eventually (φ.open_source.mem_nhds hsrc),
        eventually_norm_curveCoordinates_le β t hdet] with u hu hus huR huφ hu8
      refine ⟨huR, ?_, hu8⟩
      show g u = hs.symm (G (Z u))
      rw [hGe _ huR, show G₀ (Z u) = β (t * Circle.exp u) by
        simp only [hG₀, hZ, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel,
          φ.left_inv huφ], ← hu,
        show (g u).1 = hs (g u) from congrFun hhs (g u), hs.left_inv hus]
    obtain ⟨u, hu, ⟨huR, hug, hu8⟩, huneg⟩ := (hΔ.and ((hZe.filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin)).exists
    obtain ⟨u', hu', ⟨hu'R, hu'g, hu'8⟩, hu'pos⟩ :=
      (hu.and ((hZe.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    replace huneg : u < 0 := huneg
    replace hu'pos : 0 < u' := hu'pos
    rw [hug, hu'g] at hu'
    have hbound : ∀ {z : ℝ × ℝ} {r : ℝ}, ‖z - r • ((1, 0) : ℝ × ℝ)‖ ≤ 1 / 8 * |r| →
        |z.1 - r| ≤ 1 / 8 * |r| ∧ |z.2| ≤ 1 / 8 * |r| := fun h =>
      ⟨le_trans (le_of_eq (by simp)) ((norm_fst_le _).trans h),
        le_trans (le_of_eq (by simp)) ((norm_snd_le _).trans h)⟩
    obtain ⟨h1, h2⟩ := hbound hu8
    obtain ⟨h1', h2'⟩ := hbound hu'8
    rw [abs_of_neg huneg] at h1 h2
    rw [abs_of_pos hu'pos] at h1' h2'
    rw [abs_le] at h1 h1'
    rw [hHcone 1 (Or.inl rfl) pc hcin (Z u') hu'R (by simp [pc, hs0.ne'])
        (fun h => by rw [h] at h1'; simp only [Prod.fst_zero] at h1'; linarith)
        (by simp only [pc, one_mul, abs_of_pos hs0]; linarith)
        (by simp only [one_mul]; linarith),
      hHcone (-1) (Or.inr rfl) pb hbin (Z u) huR (by simp [pb, hs0.ne'])
        (fun h => by rw [h] at h1; simp only [Prod.fst_zero] at h1; linarith)
        (by simp only [pb, mul_neg, neg_mul, one_mul, neg_neg, abs_of_pos hs0]; linarith)
        (by simp only [neg_mul, one_mul]; linarith)]
    exact hu'
  have hHcd : H (G' pd) - H (G' pc) = 0 :=
    sub_eq_zero.2 (hHcone 1 (Or.inl rfl) pd hdin pc hcin (by simp [pd, hs0.ne'])
      (by simp [pc, hs0.ne']) (by simp [pd, abs_of_pos hs0]; linarith)
      (by simp [pc, abs_of_pos hs0]; linarith))
  -- the chain
  have hcs2 : cs * cs = 1 := by
    rw [hcs, crossingSign]
    have h0 : planeDet n (circleVelocity β t) ≠ 0 := fun h0 => hdet (by
      simp only [planeDet, ← he] at h0 ⊢; linarith)
    rcases Int.units_eq_one_or (orientSign o (β t)) with h | h <;>
      rcases h0.lt_or_gt with h' | h' <;> simp [h, sign_neg, sign_pos, h']
  have hchart : ∀ᶠ a in 𝓝 (0 : ℝ × ℝ), φ (G a) = φ (β t) + K a := by
    filter_upwards [hball] with a ha
    rw [hGe a ha]
    exact φ.right_inv (hbox ha).1
  obtain ⟨hloc, hsides⟩ := isLocalCycleAt_square o hdet hs0 (by linarith) hG0 hinj hchart
  refine ⟨_, hloc, ?_, fun σ hσ => ?_, ?_⟩
  · refine (mem_singularChainsIn_iff _).2 fun σ hσ z => ?_
    classical
    rcases Finset.mem_union.1 (Finsupp.support_add hσ) with h | h <;>
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset h) <;>
      simp only [SingularSimplex.tri, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
        ContinuousMap.comp_apply] <;>
      exact hGW _
  · have hCset : ∀ σ' : ℝ, |σ'| = s → ∀ a ∈ Icc (-s) (2 * s) ×ˢ ({σ'} : Set ℝ),
        G a ∈ (range β)ᶜ := by
      rintro σ' hσ' a ⟨⟨h1, h2⟩, h3 : a.2 = σ'⟩
      refine hC a (hin _ _ (abs_le.2 ⟨by linarith, h2⟩) (by rw [h3, hσ']; linarith))
        (by rw [h3, hσ', abs_le]; exact ⟨by linarith, by linarith⟩) fun h0 => ?_
      rw [h0] at h3
      rw [← h3, Prod.snd_zero, abs_zero] at hσ'
      linarith
    have hDset : ∀ r : ℝ, (r = -s ∨ r = 2 * s) → ∀ a ∈ ({r} : Set ℝ) ×ˢ Icc (-s) s,
        G a ∈ Dᶜ := by
      rintro r hr a ⟨h3 : a.1 = r, h1, h2⟩
      have h4 : s ≤ |a.1| ∧ |a.1| ≤ 2 * s := by
        rcases hr with rfl | rfl
        · rw [h3, abs_neg, abs_of_pos hs0]; exact ⟨le_rfl, by linarith⟩
        · rw [h3, abs_of_pos (by linarith : (0 : ℝ) < 2 * s)]; exact ⟨by linarith, le_rfl⟩
      refine hD a (hin _ _ h4.2 (abs_le.2 ⟨by linarith, by linarith⟩))
        ((abs_le.2 ⟨h1, h2⟩).trans (by linarith [h4.1])) fun h0 => ?_
      rw [h0, Prod.fst_zero, abs_zero] at h4
      linarith
    rcases hsides σ hσ with rfl | rfl | rfl | rfl
    · refine Or.inl fun z => toMap_seg_mem ((convex_Icc _ _).prod (convex_singleton _))
        (hCset s (abs_of_pos hs0)) ?_ ?_ z <;>
        simp <;> linarith
    · refine Or.inr fun z => toMap_seg_mem ((convex_singleton _).prod (convex_Icc _ _))
        (hDset (-s) (Or.inl rfl)) ?_ ?_ z <;>
        simp <;> linarith
    · refine Or.inr fun z => toMap_seg_mem ((convex_singleton _).prod (convex_Icc _ _))
        (hDset (2 * s) (Or.inr rfl)) ?_ ?_ z <;>
        simp <;> linarith
    · refine Or.inl fun z => toMap_seg_mem ((convex_Icc _ _).prod (convex_singleton _))
        (hCset (-s) (by rw [abs_neg, abs_of_pos hs0])) ?_ ?_ z <;>
        simp <;> linarith
  · rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      pairingCochain_tri q hB hP hH hG'c hG'p, pairingCochain_tri q hB hP hH hG'c hG'p,
      hPab, hHbc, hHcd, map_zero, smul_zero, add_zero, map_zsmul, LinearMap.smul_apply,
      ← mul_smul, show (orientSign o (β t) : ℤ) * (SignType.sign (planeDet n e) : ℤ) * cs = 1
        from hcs2, one_smul]

end Goldman

end
