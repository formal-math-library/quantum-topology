/-
Discs with holes with the opposite orientation of the surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.OppositePoints
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SubDisc

/-!
# Reflected discs with holes

The reflection of the disc turns the covering of the product of a surface and a disc with holes into
that for the opposite orientation of the surface, and the complex structure into the opposite one.
So a surface which is visible remains visible if its orientation is changed.

## Main definitions

* `FurtherProofs.PropertyP.TwistedSpace.negField`: the opposite complex structure.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_conjDisc`
* `FurtherProofs.PropertyP.SurfaceNeck.IsDiscVisible.neg_normal`
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Function Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {G : Type*} [Group G] [MulAction G M] {s : M → ℍ[ℝ]}

/-- The opposite of a complex structure. -/
theorem IsComplexField.neg (h : IsComplexField he G s) : IsComplexField he G fun x => -s x := by
  have h1 (i) (x) : frameDeriv e i (fun x => -s x) x = -frameDeriv e i s x :=
    congrArg (fun L => L (e i x)) (mfderiv_neg (f := s))
  have h2 (q : ℍ[ℝ]) : formLeft (-q) = -formLeft q :=
    isBoundedLinearMap_formLeft.toIsLinearMap.map_neg q
  have h3 : leftCommutator he (fun x => -s x) = -leftCommutator he s := funext fun x => by
    simp only [leftCommutator, h1, h2, Pi.neg_apply, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.neg_comp, Finset.sum_neg_distrib]
    abel
  obtain ⟨C, hC⟩ := h.exists_bound
  exact ⟨h.contMDiff.neg, fun x => by rw [neg_mul_neg, h.mul_self], fun g x => by rw [h.smul],
    ⟨C, fun i x => by rw [h1, norm_neg]; exact hC i x⟩, h3 ▸ h.hasCompactSupport.neg⟩

end Field

/-- The twisted space with the opposite complex structure. -/
def TwistedSpace.negField (X : TwistedSpace) : TwistedSpace where
  __ := X
  complexField x := -X.complexField x
  isComplexField := X.isComplexField.neg

/-- The frame with the opposite normal parts. -/
theorem IsStableFrame.neg_normal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R]
    [ChartedSpace H R] [IsManifold J ∞ R] {n : Fin 3 → R → ℝ}
    {u : Fin 3 → (r : R) → TangentSpace J r} (h : IsStableFrame J n u) :
    IsStableFrame J (-n) u where
  contMDiff_normal i := (h.contMDiff_normal i).neg
  contMDiff_tangent := h.contMDiff_tangent
  sum_mul_self r := by simpa using h.sum_mul_self r
  sum_smul r := by simpa using h.sum_smul r
  eq_zero r c h1 h2 := h.eq_zero r c (by simpa using h1) h2
  exists_eq := h.exists_eq

/-- The complex structure for the opposite normal parts. -/
theorem normalField_neg {R : Type*} (n : Fin 3 → R → ℝ) (r : R) :
    normalField (-n) r = -normalField n r :=
  Quaternion.ext _ _ neg_zero.symm rfl rfl rfl

/-- The same map carries the opposite complex structures to each other. -/
theorem Piece.CarriesField.neg {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {f : X → Y}
    {s : X → ℍ[ℝ]} {s' : Y → ℍ[ℝ]} (h : CarriesField f s s') :
    CarriesField f (fun x => -s x) fun y => -s' y := by
  obtain ⟨T, hT, hs⟩ := h
  refine ⟨T, hT, fun x => (congrArg Neg.neg (hs x)).trans ?_⟩
  rw [mul_neg, neg_mul]

namespace SurfaceNeck

variable (K : SurfaceNeck) {m : ℕ} (c : Fin m → ℝ)

/-- **The reflected disc**: it gives the covering for the frame with the opposite normal parts. -/
theorem exists_conjDisc : ∃ κ : (K.reframe K.isStableFrame.neg_normal).disc c → K.disc c,
    Piece.IsPart κ ∧ Surjective κ ∧ Piece.CarriesField κ
      (fun x => normalField (-K.normal)
        ((K.reframe K.isStableFrame.neg_normal).discBase c x).2)
      (fun x => -normalField K.normal (K.discBase c x).2) ∧
    ∀ x, K.discBase c (κ x) = (conj ((K.reframe K.isStableFrame.neg_normal).discBase c x).1,
      ((K.reframe K.isStableFrame.neg_normal).discBase c x).2) := by
  let K' := K.reframe K.isStableFrame.neg_normal
  let g : ℂ × K' → ℂ × K := fun p => (conj p.1, p.2)
  let P : ℂ → ℂ := fun z => ∏ i, (z - c i)
  let r : Fin 2 → ℂ × K' → ℂ := ![fun p => conj (P p.1) / ‖P p.1‖, fun _ => 1]
  have hP (p) (hp : p ∈ K'.discRegion c) : P p.1 ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (hp.2 i)
  have hPc (z) : P (conj z) = conj (P z) := by simp [P, map_prod]
  have hg : MapsTo g (K'.discRegion c) (K.discRegion c) := fun p hp =>
    ⟨(Complex.norm_conj _).trans_lt hp.1, fun i h => hp.2 i
      ((Complex.conj_conj p.1).symm.trans ((congrArg conj h).trans (Complex.conj_ofReal _)))⟩
  have hr : ∀ i, ∀ p ∈ K'.discRegion c, K.discLabel c i (g p) = r i p ^ 2 * K'.discLabel c i p := by
    refine Fin.forall_fin_two.2 ⟨fun p hp => ?_, fun p _ => ?_⟩
    · have h1 : (‖P p.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hP p hp))
      show K.left p.2 * P (conj p.1) = (conj (P p.1) / ‖P p.1‖) ^ 2 * (K.left p.2 * P p.1)
      rw [hPc, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 h1)]
      linear_combination K.left p.2 * conj (P p.1) * -Complex.conj_mul' (P p.1)
    · show K.right p.2 = 1 ^ 2 * K.right p.2
      rw [one_pow, one_mul]
  have hgs : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ g :=
    (Complex.conjCLE.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hPs : Continuous P := by fun_prop
  have hrc : ∀ i, ContinuousOn (r i) (K'.discRegion c) := by
    refine Fin.forall_fin_two.2 ⟨?_, continuousOn_const⟩
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hP p hp))
  have hB (i) (p : ℂ × K') : mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) g p
      (stableFrame planeFrame K'.normal K'.tangent i p) =
        stableFrame planeFrame K.normal K.tangent i (g p) := by
    have h1 := mfderiv_prodMap (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (I' := 𝓡 2) (J' := 𝓡 2) (p := p)
      (Complex.conjCLE.differentiableAt.mdifferentiableAt (x := p.1))
      (mdifferentiableAt_id (x := p.2))
    rw [mfderiv_eq_fderiv, Complex.conjCLE.fderiv, mfderiv_id] at h1
    refine (congrArg (fun L => L (stableFrame planeFrame K'.normal K'.tangent i p)) h1).trans ?_
    refine Fin.cases (Prod.ext ?_ rfl) (fun i => Prod.ext ?_ rfl) i
    · exact map_one conj
    · show conj (-K.normal i p.2 • Complex.I) = K.normal i p.2 • Complex.I
      simp
  refine ⟨IsLabelling.map (K'.isLabelling_disc c) finrank_neck K'.isLocalFrameOn
    (K.isLabelling_disc c) finrank_neck K.isLocalFrameOn hg hr,
    IsLabelling.isPart_map hg hr hgs.contMDiffOn hrc (fun p _ q _ h =>
      Prod.ext ((starRingEnd ℂ).injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2)
      fun p _ => ⟨1, by simp, fun i => by simp [hB, Matrix.one_apply]⟩, ?_,
    IsLabelling.carriesField_map hg hr hgs.contMDiffOn hrc (u := fun _ => 1) (v := fun _ => 1)
      (P := fun _ => 1) contMDiffOn_const contMDiffOn_const (fun _ _ => contMDiffOn_const)
      (fun _ _ => norm_one) (fun _ _ => norm_one) (fun _ _ _ => by simp) (fun _ _ => rfl)
      (fun i p _ => by simp [hB, Matrix.one_apply]) (s := fun p => normalField K'.normal p.2)
      (s' := fun p => -normalField K.normal p.2) fun p _ => ?_, IsLabelling.base_map hg hr⟩
  · refine range_eq_univ.1 ((IsLabelling.range_map hg hr).trans (eq_univ_of_forall fun y => ?_))
    obtain ⟨h1, h2⟩ := IsLabelling.base_mem y
    exact ⟨(conj (K.discBase c y).1, (K.discBase c y).2), ⟨(Complex.norm_conj _).trans_lt h1,
      fun i h => h2 i ((Complex.conj_conj _).symm.trans ((congrArg conj h).trans
        (Complex.conj_ofReal _)))⟩, Prod.ext (Complex.conj_conj _) rfl⟩
  · show -normalField K.normal p.2 = star (1 : ℍ[ℝ]) * normalField (-K.normal) p.2 * 1
    rw [star_one, one_mul, mul_one]
    exact (normalField_neg K.normal p.2).symm

variable {K c}

/-- **The opposite orientation of the surface**: the surface remains visible. -/
theorem IsDiscVisible.neg_normal {n : Counting} (hn : IsInvariant n) (hc1 : ∀ i, |c i| < 1) {α : ℝ}
    (hV : K.IsDiscVisible c n α) :
    (K.reframe K.isStableFrame.neg_normal).IsDiscVisible c n α := by
  obtain ⟨X, j, hj, l, hX, hl, hlj, hg⟩ := hV
  let K' := K.reframe K.isStableFrame.neg_normal
  have hjp := hj.isPart
  obtain ⟨κ, hκ, hκs, hκf, hκb⟩ := K.exists_conjDisc c
  -- the maps to the plane
  let C : X.toPiece → ℂ := extend j (K.discPlane c) 0
  have hC : IsPlaneMap C (j '' univ) _ := (K.isPlaneMap_discPlane c).map hjp
  have hC' : extend (j ∘ κ) (K'.discPlane c) 0 = fun x => conj (C x) := funext fun y => by
    by_cases hy : ∃ x, j x = y
    · obtain ⟨x, rfl⟩ := hy
      obtain ⟨x, rfl⟩ := hκs x
      refine ((hjp.comp hκ).injective.extend_apply _ _ x).trans (congrArg conj ?_)
      refine Eq.trans ?_ (hjp.injective.extend_apply (K.discPlane c) 0 (κ x)).symm
      rw [discPlane, hκb, Complex.conj_conj]
    · have h1 : C y = 0 := extend_apply' _ _ _ hy
      rw [h1, map_zero]
      exact extend_apply' _ _ _ fun ⟨x, hx⟩ => hy ⟨κ x, hx⟩
  have hκr : (j ∘ κ) '' univ = j '' univ := by rw [image_univ, image_univ, hκs.range_comp]
  -- a disc which meets the diameter
  obtain ⟨R, hR, hR1, hcR⟩ : ∃ R, 0 < R ∧ R < 1 ∧ ∀ i, |c i| < R := by
    have h1 : ∀ᶠ R in 𝓝[<] (1 : ℝ), ∀ i, |c i| < R := eventually_all.2 fun i =>
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (hc1 i))
    have h2 : ∀ᶠ R in 𝓝[<] (1 : ℝ), 0 < R :=
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)
    obtain ⟨R, h3, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨R, h4, h5, h3⟩
  let z₀ : ℝ := (1 + R) / 2
  let ρ : ℝ := (1 - R) / 2
  have hρ : 0 < ρ := half_pos (sub_pos.2 hR1)
  have hD : Metric.ball (z₀ : ℂ) ρ ⊆ {z | ‖z‖ < 1 ∧ ∀ i, z ≠ c i} := fun z hz => by
    rw [mem_ball_iff_norm] at hz
    refine ⟨?_, fun i h => ?_⟩
    · have h1 := norm_le_norm_add_norm_sub' z z₀
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
      refine h1.trans_lt ((add_lt_add_right hz _).trans_eq ?_)
      show (1 + R) / 2 + (1 - R) / 2 = 1
      ring
    · rw [h, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
      have h1 := (le_abs_self (c i)).trans_lt (hcR i)
      have h2 : z₀ - ρ = R := by
        show (1 + R) / 2 - (1 - R) / 2 = R
        ring
      linarith [hz.1]
  -- half of the disc
  let U : Set ℂ := {z | ‖z‖ < 1 ∧ z.im < 0}
  have hU0 : U = Metric.ball 0 1 ∩ {z | z.im < 0} := by
    ext z
    simp [U]
  have hU : Convex ℝ U := hU0 ▸ (convex_ball _ _).inter (convex_halfSpace_im_lt 0)
  have hUo : IsOpen U := hU0 ▸ Metric.isOpen_ball.inter
    (isOpen_lt Complex.continuous_im continuous_const)
  have hUD : U ⊆ {z | ‖z‖ < 1 ∧ ∀ i, z ≠ c i} := fun z hz => ⟨hz.1, fun i h => hz.2.ne (by
    rw [h, Complex.ofReal_im])⟩
  have hUz : (U ∩ Metric.ball (z₀ : ℂ) ρ).Infinite := by
    have h1 : (z₀ : ℂ) - (ρ / 2 : ℝ) * Complex.I ∈ Metric.ball (z₀ : ℂ) ρ := by
      rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (half_pos hρ).le]
      exact half_lt_self hρ
    refine infinite_of_mem_nhds _ ((hUo.inter Metric.isOpen_ball).mem_nhds
      ⟨⟨(hD h1).1, ?_⟩, h1⟩)
    simpa using hρ
  have hUD' : ∀ z ∈ U, conj z ∈ {z : ℂ | ‖z‖ < 1 ∧ ∀ i, z ≠ c i} := fun z hz =>
    ⟨(Complex.norm_conj z).trans_lt hz.1, fun i h => hz.2.ne (by
      rw [← Complex.conj_conj z, h, Complex.conj_ofReal, Complex.ofReal_im])⟩
  have hslot (i) : -(slotTime i * Complex.I) ∈ U :=
    ⟨(slotTime_mem_disc c i).1, by simpa using (slotTime_mem i).1⟩
  -- the numbers
  have hlj' : ∀ p ∈ l, Disjoint p.zeros (range (j ∘ κ)) := fun p hp =>
    (hlj p hp).mono_right (range_comp_subset_range _ _)
  have hsep {K : SurfaceNeck} {j : K.disc c → X.toPiece} (hj : Piece.IsPart j)
      (hlj : ∀ p ∈ l, Disjoint p.zeros (range j)) (k : ℕ) : IsSeparated (discPlaces hj k ++ l) :=
    List.pairwise_append.2 ⟨isSeparated_discPlaces hj k, hl, fun p hp p' hp' => by
      obtain ⟨i, hi⟩ := exists_isPoint_of_mem_discPlaces hj hp
      rw [hi.zeros_eq]
      exact (hlj p' hp').symm.mono_left fun x hx => image_subset_range _ _ hx.1⟩
  have h1 (k) : n X (discPlaces (K := K') (hjp.comp hκ) k ++ l) =
      (-1) ^ k * n X (discPlaces hjp k ++ l) := by
    have h2 := hn.number_conj hX hC hρ hD hU hUD hUz hU hUD' (by rwa [Complex.conj_ofReal])
      (m := discPlaces hjp k) (m' := discPlaces (K := K') (hjp.comp hκ) k) (by simp [discPlaces])
      (fun p hp => ?_) (fun p hp => ?_) (hsep hjp hlj k) (hsep (K := K') (hjp.comp hκ) hlj' k)
      fun p hp => (hlj p hp).mono_right (image_subset_range _ _)
    · rw [h2]
      simp [discPlaces]
    · obtain ⟨i, hi⟩ := exists_isPoint_of_mem_discPlaces hjp hp
      exact ⟨_, hslot i, hi⟩
    · obtain ⟨i, hi⟩ := exists_isPoint_of_mem_discPlaces (K := K') (hjp.comp hκ) hp
      rw [hC', hκr] at hi
      exact ⟨_, hslot i, hi⟩
  -- the opposite complex structure
  obtain ⟨ε, hε⟩ := hn.part (X := X) (Y := X.negField) (f := id) hX Piece.IsPart.id surjective_id
    ⟨∅, isCompact_empty, fun x _ => ⟨1, one_mem _, fun i =>
      (Piece.IsEmbedding.id (X := X.toPiece).mfderiv_frame i x).trans (by
        show X.toPiece.frame i x = ∑ j, (1 : Matrix (Fin 4) (Fin 4) ℝ) i j • X.toPiece.frame j x
        simp [Matrix.one_apply])⟩⟩
  have h2 (k) : n X.negField (discPlaces (K := K') (hjp.comp hκ) k ++ l) =
      ε * n X (discPlaces (K := K') (hjp.comp hκ) k ++ l) :=
    hε _ _ (hsep (K := K') (hjp.comp hκ) hlj' k) (List.forall₂_same.2 fun p _ =>
      ⟨(image_id _).symm, fun _ _ => rfl⟩)
  have h3 (k) : ‖(n X.negField (discPlaces (K := K') (hjp.comp hκ) k ++ l) : ℂ)‖ =
      ‖(n X (discPlaces hjp k ++ l) : ℂ)‖ := by
    rw [h2, h1, ← mul_assoc, Int.cast_mul, norm_mul]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  refine ⟨X.negField, j ∘ κ, ⟨hjp.comp hκ, ?_⟩, l, hX, hl, hlj', ?_⟩
  · exact hj.carriesField.neg.comp hκf hjp hκ
  · exact fun s hs hsα h => hg s hs hsα (Asymptotics.isBigO_norm_left.1
      ((Asymptotics.isBigO_norm_left.2 h).congr_left h3))

end SurfaceNeck

end FurtherProofs.PropertyP
