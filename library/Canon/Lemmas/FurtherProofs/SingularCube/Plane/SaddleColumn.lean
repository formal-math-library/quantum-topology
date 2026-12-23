/-
The column over the plane in which the loop beside a diagram meets its arc.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Beside
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.HalfTube
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.StrandGraph

/-!
# The column of a saddle

A chart may show the loop beside a diagram and an arc of the diagram as the two strands of a saddle.
The surface under the diagram can be moved so that this saddle lies in a column from the arc to the
loop.

## Main results

* `FurtherProofs.SingularCube.IsSaddlePlane.exists_isColumn`: the column of a saddle.
* `FurtherProofs.SingularCube.IsPlaneBase.exists_height_eq`: the height of the surface.
* `FurtherProofs.SingularCube.PlanarCube.IsLoopBall.exists_isColumn`: the column at the loop.
-/

open Set Function Diagram Metric Manifold
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-- The picture `1` of a crossing, over the plane. -/
theorem eq_chartHeight_iff (q : EuclideanSpace ℝ (Fin 3)) :
    q 0 = chartHeight (q 1, q 2) ∧ chartLevel (-1) (q 1, q 2) = 0 ↔
      q 0 = q 1 ∧ q 2 = pictureHeight (q 1) ∨ q 0 = -q 1 ∧ q 2 = -pictureHeight (q 1) := by
  have h := turnEquation_one_eq_zero_iff 0 q
  rw [InstantonFloer.CubeExample.saddleTime_of_le (by norm_num)] at h
  exact h.symm.trans (mem_longArcs_iff _)

variable {β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {H : EuclideanSpace ℝ (Fin 2) → ℝ} {e : ℂ → ℝ × ℝ}

/-- The plane of a saddle is small. -/
private theorem IsSaddlePlane.apply_mem (he : IsSaddlePlane e) (z : ℂ) :
    e z ∈ closedBall (0 : ℝ × ℝ) 2 := by
  have h1 := he.sq_add_sq_lt z
  refine mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨?_, ?_⟩) <;>
    refine abs_le_of_sq_le_sq ?_ two_pos.le
  · nlinarith [sq_nonneg (e z).2]
  · nlinarith [sq_nonneg (e z).1]

/-- **The column of a saddle** stands on a graph which runs under the saddle. -/
theorem IsSaddlePlane.exists_isColumn (he : IsSaddlePlane e) (hβ : IsColumnChart β)
    (hH : ContDiff ℝ ∞ H) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hsh : ∀ r s x y, β !₂[r + s, x, y] 2 = β !₂[r, x, y] 2 + a * s)
    (hβH : ∀ p ∈ closedBall (0 : ℝ × ℝ) 2, H (planeChart β p) =
      β !₂[chartHeight p - θ * ((p.2 / pictureHeight p.1 + 1) / 2), p.1, p.2] 2)
    {A L₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : ∀ p ∈ closedBall (0 : ℝ × ℝ) 2, ∀ q ∈ A, vertProj q ≠ planeChart β p)
    (hL₁ : ∀ q, β q ∈ L₁ ↔ q 0 = q 1 ∧ q 2 = pictureHeight (q 1)) {α : ℂ → ℂ}
    (hα : ∀ z, α z = shadow (β !₂[0, (e z).1, (e z).2])) :
    ∃ l, IsColumn A L₁ (overGraph H) (range α)
        (α '' {z | (e z).2 = -pictureHeight (e z).1}) l ∧
      (∀ p, ∃ u, l p = overGraph H (α p.1, u) ∧ (0 < u ↔ 0 < p.2) ∧
        (p.2 ≤ 0 → -(a * θ / 3) < u ∧ l (p.1, 0) = overGraph H (α p.1, 0))) ∧
      ∀ p, ∃ r, columnBand l p = β !₂[r, (e p.1).1, (e p.1).2] ∧
        (r = chartHeight (e p.1) ↔ p.2 = 0) := by
  obtain ⟨τ, hτ, hτ', hτ0, hτ1, hτ3, hτe⟩ := he.exists_time
  have hτm : StrictMono τ := strictMono_of_deriv_pos hτ'
  set ρ := Complex.orthonormalBasisOneI.repr
  have hα' (z) : α z = ρ.symm (planeChart β (e z)) := hα z
  have hαc : ContDiff ℝ ∞ α := (funext hα' : α = _) ▸
    ρ.symm.contDiff.comp (hβ.contDiff_planeChart.comp he.contDiff)
  let l (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) := overGraph H (α p.1, a * θ * τ p.2)
  have hl (p : ℂ × ℝ) : l p =
      β !₂[chartHeight (e p.1) + θ * (τ p.2 - τ p.1.re), (e p.1).1, (e p.1).2] := by
    have h1 : vertProj (l p) = planeChart β (e p.1) :=
      (vertProj_overGraph _).trans ((congrArg ρ (hα' p.1)).trans (ρ.apply_symm_apply _))
    have h2 : ((e p.1).2 / pictureHeight (e p.1).1 + 1) / 2 = τ p.1.re := by
      rw [hτe, mul_div_cancel_right₀ _ (pictureHeight_pos _).ne']
      ring
    refine eq_of_vertProj_eq_of_apply_two_eq (by rw [h1, hβ.vertProj_apply]; rfl) ?_
    refine (overGraph_apply_two _).trans ?_
    change H (vertProj (l p)) + a * θ * τ p.2 = _
    rw [h1, hβH _ (he.apply_mem _), h2, mul_assoc, ← hsh]
    ring_nf
  refine ⟨l, ⟨⟨fun p => ?_, ?_, ?_⟩, fun p => ?_,
      ⟨α, rfl, congrArg _ (ext fun z => ?_), fun z => ?_⟩, fun {p z} h => ?_⟩,
    fun p => ⟨a * θ * τ p.2, rfl, ?_, fun hp => ⟨?_, ?_⟩⟩, fun p => ⟨_, hl _, ?_⟩⟩
  · obtain ⟨B, hB, -⟩ := hβ.exists_hasStrictFDerivAt_planeChart (e p.1)
    have h1 := (hB.hasFDerivAt.comp p.1 (he.contDiff.differentiable (by simp) p.1).hasFDerivAt)
    have h1 : HasFDerivAt α _ p.1 := (ρ.symm.toContinuousLinearEquiv.hasFDerivAt.comp p.1
      h1).congr_of_eventuallyEq (.of_forall hα')
    have h2 := ((hτ.differentiable (by simp) p.2).hasDerivAt.const_mul (a * θ)).hasFDerivAt
    have h3 : a * θ * deriv τ p.2 ≠ 0 := (mul_pos (mul_pos ha hθ) (hτ' p.2)).ne'
    have h4 : Bijective (ContinuousLinearMap.toSpanSingleton ℝ (a * θ * deriv τ p.2)) :=
      ⟨fun x y hxy => mul_right_cancel₀ h3 hxy, fun y => ⟨y / _, div_mul_cancel₀ y h3⟩⟩
    refine (isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun p => ?_)
      (h1.prodMap p h2) ?_).comp _ _ (isLocalDiffeomorph_overGraph hH _)
    · exact ((hαc.comp contDiff_fst).prodMk (contDiff_const.mul (hτ.comp contDiff_snd))).contDiffAt
    · exact (ρ.symm.bijective.comp (B.bijective.comp (he.bijective_fderiv p.1))).prodMap h4
  · exact fun p q h => by
      have h1 := Prod.ext_iff.1 (injective_overGraph h)
      have h2 : α p.1 = α q.1 := h1.1
      rw [hα', hα'] at h2
      exact Prod.ext (he.injective (hβ.injective_planeChart (ρ.symm.injective h2)))
        (hτm.injective (mul_left_cancel₀ (mul_pos ha hθ).ne' h1.2))
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ hp
    refine hA _ (he.apply_mem p.1) _ hp ?_
    rw [hl, hβ.vertProj_apply]
    rfl
  · rw [hl, hL₁]
    show chartHeight (e p.1) + θ * (τ p.2 - τ p.1.re) = (e p.1).1 ∧
      (e p.1).2 = pictureHeight (e p.1).1 ↔ _
    have h1 : (e p.1).2 = pictureHeight (e p.1).1 ↔ p.1.re = 1 := by
      rw [hτe, mul_eq_right₀ (pictureHeight_pos _).ne', ← hτm.injective.eq_iff (a := p.1.re),
        hτ1]
      constructor <;> intro h <;> linarith
    rw [and_comm, h1]
    refine and_congr_right fun h2 => ?_
    have h3 : (e p.1).1 = chartHeight (e p.1) :=
      ((eq_chartHeight_iff !₂[(e p.1).1, (e p.1).1, (e p.1).2]).2 (.inl ⟨rfl, h1.2 h2⟩)).1
    rw [← h3, add_eq_left, mul_eq_zero, or_iff_right hθ.ne', sub_eq_zero, h2, hτm.injective.eq_iff]
  · show z.re = 0 ↔ (e z).2 = -pictureHeight (e z).1
    rw [hτe, neg_eq_neg_one_mul, mul_right_cancel_iff_of_pos (pictureHeight_pos _),
      ← hτm.injective.eq_iff (a := z.re), hτ0]
    constructor <;> intro h <;> linarith
  · show overGraph H (α z, a * θ * τ 0) = _
    rw [hτ0, mul_zero]
  · have h1 : a * θ * τ p.2 = 0 := congrArg Prod.snd (injective_overGraph h)
    exact hτm.injective (((mul_eq_zero.1 h1).resolve_left (mul_pos ha hθ).ne').trans hτ0.symm)
  · rw [mul_pos_iff_of_pos_left (mul_pos ha hθ)]
    exact (iff_of_eq (by rw [hτ0])).trans (hτm.lt_iff_lt (a := 0))
  · have h1 := mul_lt_mul_of_pos_left (hτ3 p.2) (mul_pos ha hθ)
    linarith
  · show overGraph H (α p.1, a * θ * τ 0) = _
    rw [hτ0, mul_zero]
  · rw [add_eq_left, mul_eq_zero, or_iff_right hθ.ne', sub_eq_zero, hτm.injective.eq_iff,
      add_eq_left]

section Height

variable {n : ℕ} {ι : Type*} {D : PlaneDiagram n}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {c : EuclideanSpace ℝ (Fin 2) → Bool}
  {φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {σ : ι → ℝ}
  {U H : EuclideanSpace ℝ (Fin 2) → ℝ} {β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The height can be prescribed** over a part of the plane. -/
theorem IsPlaneBase.exists_height_eq (h : IsColouredSystem D K c φ σ)
    (hU : IsPlaneBase D K c φ σ U H) (hβ : IsColumnChart β)
    (hd : ∀ i, Disjoint (range β) (range (φ i))) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hK : ∀ q, β q ∈ K.carrier → q 0 = F (q 1, q 2)) {N : Set (EuclideanSpace ℝ (Fin 2))}
    (hN : IsOpen N) (hβN : planeChart β '' closedBall 0 2 ⊆ N) :
    ∃ H', IsPlaneBase D K c φ σ U H' ∧
      (∀ p ∈ closedBall (0 : ℝ × ℝ) 2, H' (planeChart β p) = β !₂[F p, p.1, p.2] 2) ∧
      (∀ x, x ∉ N ∨ x ∉ range (planeChart β) → H' x = H x) ∧
      ∀ p, H' (planeChart β p) ≤ max (H (planeChart β p)) (β !₂[F p, p.1, p.2] 2) := by
  have hP := hβ.contDiff_planeChart
  have hPi := hβ.injective_planeChart
  obtain ⟨L, hL, h2L, hLN⟩ := exists_compact_between (isCompact_closedBall (0 : ℝ × ℝ) 2)
    (hN.preimage hP.continuous) (image_subset_iff.1 hβN)
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ × ℝ) (n := ⊤)
    isClosed_closedBall h2L
  -- the change of the height
  let G (p : ℝ × ℝ) : ℝ := β !₂[F p, p.1, p.2] 2
  let f (p : ℝ × ℝ) : ℝ := χ p * (G p - H (planeChart β p))
  have hf0 {p} (hp : p ∉ L) : f p = 0 := by simp only [f, hχ0 p hp, zero_mul]
  have hf : ContDiff ℝ ∞ f := by
    refine χ.contMDiff.contDiff.mul (ContDiff.sub ?_ (hU.contDiff_height.comp hP))
    refine (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
      (hβ.isOrientedBall.1.contDiff.comp (contDiff_euclidean.2 fun k => ?_))
    fin_cases k
    exacts [hF, contDiff_fst, contDiff_snd]
  have hfc : HasCompactSupport f := .intro hL fun p hp => hf0 hp
  have hE (p) : extend (planeChart β) f 0 (planeChart β p) = f p := hPi.extend_apply _ _ _
  have hoff {x} (hx : x ∉ planeChart β '' L) : H x + extend (planeChart β) f 0 x = H x := by
    refine add_eq_left.2 ?_
    by_cases h1 : x ∈ range (planeChart β)
    · obtain ⟨p, rfl⟩ := h1
      exact (hE p).trans (hf0 fun h1 => hx ⟨p, h1, rfl⟩)
    · exact extend_apply' _ _ _ h1
  have hLc : IsCompact (planeChart β '' L) := hL.image hP.continuous
  obtain ⟨R, e, he, hR⟩ := hU.exists_far
  obtain ⟨R', -, hR'⟩ := hLc.isBounded.subset_ball_lt 0 0
  refine ⟨fun x => H x + extend (planeChart β) f 0 x, { hU with
    contDiff_height := hU.contDiff_height.add
      (contDiff_extend_zero hβ.isLocalDiffeomorph_planeChart hPi hf hfc)
    height_planeChart := fun i p hp => (hoff ?_).trans (hU.height_planeChart i p hp)
    height_apply := fun j s hs => ?_
    exists_far := ⟨max R R', e, he, fun x hx => ⟨(hR x ((le_max_left _ _).trans hx)).1,
      (hoff fun h1 => ?_).trans (hR x ((le_max_left _ _).trans hx)).2⟩⟩ }, fun p hp => ?_,
    fun x hx => hoff ?_, fun p => ?_⟩
  · rintro ⟨q, -, hq⟩
    obtain ⟨r, hr⟩ := (h.isChartSystem.isCrossingChart i).exists_eq_apply hq
    exact disjoint_left.1 (hd i) ⟨_, rfl⟩ ⟨_, hr.symm⟩
  · refine (add_eq_left.2 ?_).trans (hU.height_apply j s hs)
    by_cases h1 : D j s ∈ range (planeChart β)
    · obtain ⟨p, hp⟩ := h1
      obtain ⟨r, hr⟩ := hβ.exists_eq_apply ((h.isProjectionOf.1 j s).symm.trans hp.symm)
      have h2 : r = F p := hK _ (mem_of_eq_of_mem hr.symm (mem_iUnion_of_mem j (mem_range_self s)))
      have h3 : G p = H (planeChart β p) := by
        rw [hp, hU.height_apply j s hs, hr, h2]
      rw [← hp, hE]
      simp only [f, h3, sub_self, mul_zero]
    · exact extend_apply' _ _ _ h1
  · exact (mem_ball_zero_iff.1 (hR' h1)).not_ge ((le_max_right _ _).trans hx)
  · beta_reduce
    rw [hE]
    simp only [f, hχ1.self_of_nhdsSet p hp, one_mul, add_sub_cancel]
    rfl
  · rintro ⟨p, hp, rfl⟩
    exact hx.elim (fun h1 => h1 (hLN hp)) fun h1 => h1 (mem_range_self p)
  · obtain ⟨h1, h2⟩ := hχ p
    beta_reduce
    rw [hE]
    change H _ + χ p * (G p - H _) ≤ max _ (G p)
    nlinarith [le_max_left (H (planeChart β p)) (G p), le_max_right (H (planeChart β p)) (G p)]

end Height

/-- **The column at the loop.**  The height of the surface under a diagram can be chosen so that
the saddle at the loop is a band in a column. -/
theorem PlanarCube.IsLoopBall.exists_isColumn {P : PD}
    {C : PlanarCube P.addLoop (Sum.inr (Fin.last _))} {p : P.mirror.Edge}
    {β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hβ : C.IsLoopBall p β)
    {L₁ : Set (EuclideanSpace ℝ (Fin 3))} {m : ℕ}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {D : PlaneDiagram m}
    {c : EuclideanSpace ℝ (Fin 2) → Bool} {σ : P.Crossing → ℝ}
    (h : IsColouredSystem D K c C.chart σ) (hL₁ : ∀ v, C.circle v (Sum.inr (Fin.last _)) = L₁)
    (hL : ∀ v : P.Crossing → ZMod 3, (C.link v).carrier = smoothing K C.chart v ∪ L₁)
    (hD : ∀ q ∈ L₁, ∀ j s, D j s ≠ vertProj q) {U H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : IsPlaneBase D K c C.chart σ U H) {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : IsCompact Q)
    (hQβ : ∀ q ∈ Q, vertProj q ∉ planeChart β '' closedBall 0 2) {δ : ℝ} (hδ : 0 < δ)
    (hδQ : ∀ q ∈ L₁ ∪ Q, δ ≤ q 2 - H (vertProj q)) :
    ∃ (H' : EuclideanSpace ℝ (Fin 2) → ℝ) (V : Set ℂ) (l : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPlaneBase D K c C.chart σ U H' ∧ (∀ q ∈ L₁ ∪ Q, δ ≤ q 2 - H' (vertProj q)) ∧ IsOpen V ∧
      (∀ z ∈ V, Complex.orthonormalBasisOneI.repr z ∈ planeChart β '' closedBall 0 2 ∧
        (U (Complex.orthonormalBasisOneI.repr z) = 0 →
          ∀ v, z ∈ shadow '' C.circle v (Sum.map id Fin.castSucc p))) ∧
      IsColumn Q L₁ (overGraph H') V {z ∈ V | U (Complex.orthonormalBasisOneI.repr z) = 0} l ∧
      (∀ p, ∃ v ∈ V, ∃ u, l p = overGraph H' (v, u) ∧ (0 < u ↔ 0 < p.2) ∧
        (p.2 ≤ 0 → -(δ / 3) < u ∧ l (p.1, 0) = overGraph H' (v, 0))) ∧ IsSaddleBand β l := by
  obtain ⟨a, ha, hsh⟩ := hβ.exists_shift
  have hsh (r s x y : ℝ) : β !₂[r + s, x, y] 2 = β !₂[r, x, y] 2 + a * s := by
    have h1 : (!₂[r + s, x, y] : EuclideanSpace ℝ (Fin 3)) =
        !₂[r, x, y] + s • EuclideanSpace.single 0 1 := by
      ext k
      fin_cases k <;> simp
    rw [h1, hsh]
    simp
  have hmL (q) : β q ∈ L₁ ↔ q 0 = q 1 ∧ q 2 = pictureHeight (q 1) := hL₁ 0 ▸ hβ.mem_loop_iff 0 q
  have hDK {x} (hx : x ∈ K.carrier) : ∃ j s, D j s = vertProj x := by
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    exact ⟨j, s, h.isProjectionOf.1 j s⟩
  have hmK (q) : β q ∈ K.carrier ↔ q 0 = -q 1 ∧ q 2 = -pictureHeight (q 1) := by
    have h0 : (C.link fun _ => 2).carrier = K.carrier ∪ L₁ :=
      (hL fun _ => 2).trans (congrArg (· ∪ L₁) h.isChartSystem.isBallSystem.smoothing_self)
    have h1 : β q ∈ K.carrier ∪ L₁ ↔ _ := (Set.ext_iff.1 h0 _).symm.trans (hβ.mem_iff _ q)
    rw [← hmL] at h1
    constructor
    · refine fun h2 => (h1.1 (.inl h2)).resolve_left fun h3 => ?_
      obtain ⟨j, s, h4⟩ := hDK h2
      exact hD _ h3 j s h4
    · refine fun h2 => (h1.2 (.inr h2)).resolve_right fun h3 => ?_
      have h4 := ((hmL q).1 h3).2
      linarith [pictureHeight_pos (q 1), h2.2]
  let F (p : ℝ × ℝ) : ℝ := chartHeight p - δ / a * ((p.2 / pictureHeight p.1 + 1) / 2)
  have hF : ContDiff ℝ ∞ F := contDiff_chartHeight.sub (contDiff_const.mul (((contDiff_snd.div
    (contDiff_pictureHeight.comp contDiff_fst) fun p => (pictureHeight_pos p.1).ne').add
      contDiff_const).div_const 2))
  have hFK (q) (hq : β q ∈ K.carrier) : q 0 = F (q 1, q 2) := by
    have h1 := (hmK q).1 hq
    have h2 := ((eq_chartHeight_iff q).2 (.inr h1)).1
    simp only [F]
    rw [← h2, h1.2, neg_div, div_self (pictureHeight_pos _).ne']
    ring
  have hN : planeChart β '' closedBall 0 2 ⊆ (vertProjL '' Q)ᶜ := fun x hx ⟨q, hq, h1⟩ =>
    hQβ q hq (vertProjL_apply q ▸ h1 ▸ hx)
  obtain ⟨H', hU', hH', hHN, hHle⟩ := hU.exists_height_eq h hβ.toIsColumnChart hβ.disjoint_range hF
    hFK (hQ.image vertProjL.continuous).isClosed.isOpen_compl hN
  obtain ⟨e, he⟩ := exists_isSaddlePlane
  let α (z : ℂ) : ℂ := shadow (β !₂[0, (e z).1, (e z).2])
  obtain ⟨l, hl, hlH, hlβ⟩ := he.exists_isColumn hβ.toIsColumnChart hU'.contDiff_height ha
    (div_pos hδ ha) hsh hH' (A := Q) (L₁ := L₁) (fun p hp q hq h1 => hQβ q hq ⟨p, hp, h1.symm⟩) hmL
    (α := α) fun z => rfl
  rw [mul_div_cancel₀ _ ha.ne'] at hlH
  -- the diagram in the chart
  have hU0 (p : ℝ × ℝ) : U (planeChart β p) = 0 ↔ p.2 = -pictureHeight p.1 := by
    obtain ⟨b, hb, h1⟩ := hU.exists_colourSign (planeChart β p)
    constructor
    · intro h2
      obtain ⟨j, s, hjs⟩ : ∃ j s, D j s = planeChart β p := by
        by_contra! h3
        rw [h1, colourSign_of_forall_ne h3] at h2
        split_ifs at h2 <;> linarith
      obtain ⟨r, hr⟩ := hβ.exists_eq_apply ((h.isProjectionOf.1 j s).symm.trans hjs)
      exact ((hmK _).1 (mem_of_eq_of_mem hr.symm (mem_iUnion_of_mem j (mem_range_self s)))).2
    · intro h2
      obtain ⟨j, s, hjs⟩ := hDK ((hmK !₂[-p.1, p.1, p.2]).2 ⟨rfl, h2⟩)
      rw [hβ.vertProj_apply] at hjs
      exact h1.trans (mul_eq_zero_of_right _ ((congrArg _ hjs).symm.trans (colourSign_apply j s)))
  have hα (z) : Complex.orthonormalBasisOneI.repr (α z) = planeChart β (e z) :=
    Complex.orthonormalBasisOneI.repr.apply_symm_apply _
  have hS : α '' {z | (e z).2 = -pictureHeight (e z).1} =
      {z ∈ range α | U (Complex.orthonormalBasisOneI.repr z) = 0} := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mem_range_self z, by rwa [hα, hU0]⟩
    · rintro ⟨⟨z, rfl⟩, hz⟩
      exact ⟨z, by rwa [hα, hU0] at hz, rfl⟩
  obtain ⟨_, -, -, hα', hαV, -⟩ := IsColumn.exists_continuous (U := ∅)
    { hl with disjoint := disjoint_empty _ }
    ⟨isLocalDiffeomorph_overGraph hU'.contDiff_height, injective_overGraph, disjoint_empty _⟩
  have hV : ∀ z ∈ range α, Complex.orthonormalBasisOneI.repr z ∈ planeChart β '' closedBall 0 2 ∧
      (U (Complex.orthonormalBasisOneI.repr z) = 0 →
        ∀ v, z ∈ shadow '' C.circle v (Sum.map id Fin.castSucc p)) := by
    rintro _ ⟨z, rfl⟩
    rw [hα, hU0]
    exact ⟨mem_image_of_mem _ (he.apply_mem z), fun h1 v =>
      ⟨_, hβ.mem_arc v (e z).1, hβ.shadow_eq_iff.2 ⟨rfl, h1.symm⟩⟩⟩
  refine ⟨H', range α, l, hU', fun q hq => ?_, hαV ▸ hα', hV, hS ▸ hl,
    fun p => ⟨_, mem_range_self p.1, hlH p⟩, e, he, hlβ⟩
  have h1 := hδQ q hq
  by_cases h2 : vertProj q ∈ range (planeChart β)
  · rcases hq with hq | hq
    · obtain ⟨p, hp⟩ := h2
      obtain ⟨r, rfl⟩ := hβ.exists_eq_apply hp.symm
      have h3 := (hmL _).1 hq
      have h4 : r = chartHeight p := ((eq_chartHeight_iff !₂[r, p.1, p.2]).2 (.inl h3)).1
      have h5 : p.2 = pictureHeight p.1 := h3.2
      have h6 : F p = r + -(δ / a) := by
        simp only [F]
        rw [h5, div_self (pictureHeight_pos _).ne', ← h4]
        ring
      have h7 := hHle p
      rw [h6, hsh, mul_neg, mul_div_cancel₀ _ ha.ne', le_max_iff] at h7
      rw [← hp] at h1 ⊢
      rcases h7 with h7 | h7 <;> linarith
    · rwa [hHN _ (.inl fun h3 => h3 ⟨q, hq, vertProjL_apply q⟩)]
  · rwa [hHN _ (.inr h2)]

end FurtherProofs.SingularCube
