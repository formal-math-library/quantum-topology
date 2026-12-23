/-
Segments along a link carried to segments along another link.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.FloerLinks.Adapted.RimSides
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RestingColumn
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Path
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingLinks
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CarriedPoints

/-!
# Segments carried along

A map of space over one of the plane that takes the points of a link over a part of the plane
forwards onto those of a second link, keeping the order of heights, takes segments that run along
the first there to segments that run along the second.  Links that agree over the part and the
motion of a column from one slice to a later one are cases.

## Main results

* `FloerLinks.Adapted.RunsAlong.exists_map`: the transfer.
* `FloerLinks.Adapted.RunsAlong.exists_agreesOn`: to a link that agrees over the part.
* `FloerLinks.Adapted.RunsAlong.exists_moved`: to the slice at the end of a motion.
* `FloerLinks.Adapted.crossesRim_slice`: the slices of a column cross its rim.
* `FloerLinks.Adapted.exists_planeIsotopy_planeMap`: the motion of the plane is an isotopy.
-/

open Set Filter Topology GlFoam FoamCat
open AffineMap (lineMap)
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Adapted

variable {L L' : Canon.Link} {D : DrawnDiagram} {S : Fin D.numEdges → Prop}
  {h : ℝ × ℝ → ℝ × ℝ} {R R' Ω : Set (ℝ × ℝ)}
  {comp : Fin D.numEdges → Fin L.numComponents} {u : Fin D.numEdges → ℝ → ℝ}

/-- Segments that run along a link run, with the map of the plane, along a link onto which a map
of space over it takes the first forwards, keeping the order of heights. -/
theorem RunsAlong.exists_map [Nonempty (Fin L'.numComponents)]
    (hrun : RunsAlong D S (Knot.Link.ofPeriodOne L (Equiv.refl _)) h R comp u)
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {φ : ℝ × ℝ → ℝ × ℝ}
    (hψ : Continuous ψ) (hφ : ∀ x, planeProj (ψ x) = φ (planeProj x))
    (hΩ : ∀ e, S e → ∀ s ∈ Icc (0 : ℝ) 1, h (lineMap (D.tail e) (D.head e) s) ∈ Ω)
    (hmem : ∀ x ∈ L.image, planeProj x ∈ Ω → ψ x ∈ L'.image)
    (hfwd : ∀ i s, L.shadow i s ∈ Ω → ∀ j t, L'.curve j t = ψ (L.curve i s) →
      ∃ a : ℝ, 0 < a ∧ HasDerivAt (fun v => ψ (L.curve i v)) (a • deriv (L'.curve j) t) s)
    (honto : ∀ y ∈ L'.image, planeProj y ∈ R' → ∃ x ∈ L.image, planeProj x ∈ R ∧ ψ x = y)
    (hup : ∀ x ∈ L.image, ∀ y ∈ L.image, planeProj x = planeProj y → planeProj x ∈ Ω →
      x 2 < y 2 → ψ x 2 < ψ y 2) :
    ∃ comp' u', RunsAlong D S (Knot.Link.ofPeriodOne L' (Equiv.refl _)) (fun x => φ (h x)) R'
      comp' u' := by
  obtain ⟨hu, hnext, hcov, hover⟩ := hrun
  have hπ : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
  have key : ∀ e, ∃ (j : Fin L'.numComponents) (v : ℝ → ℝ), S e →
      ContinuousOn v (Icc 0 1) ∧ StrictMonoOn v (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        Knot.Link.ofPeriodOne L' (Equiv.refl _) j (v s) =
          ψ (Knot.Link.ofPeriodOne L (Equiv.refl _) (comp e) (u e s)) := by
    intro e
    by_cases he : S e
    swap
    · exact ⟨Classical.arbitrary _, id, fun h => absurd h he⟩
    obtain ⟨huc, hum, hup'⟩ := hu e he
    set w : ℝ → ℝ := fun s => (2 * Real.pi)⁻¹ * u e s with hw
    have hwm : MonotoneOn w (Icc 0 1) := fun a ha b hb hab =>
      mul_le_mul_of_nonneg_left (hum.monotoneOn ha hb hab) hπ.le
    have hwc : ContinuousOn w (Icc 0 1) := continuousOn_const.mul huc
    have hmap : ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ Icc (w 0) (w 1) := fun s hs =>
      ⟨hwm (left_mem_Icc.2 zero_le_one) hs hs.1, hwm hs (right_mem_Icc.2 zero_le_one) hs.2⟩
    have hθ : ∀ θ ∈ Icc (w 0) (w 1),
        L.curve (comp e) θ ∈ L.image ∧ L.shadow (comp e) θ ∈ Ω := fun θ hθ => by
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one hwc hθ
      refine ⟨mem_iUnion.2 ⟨comp e, w s, rfl⟩, ?_⟩
      show planeProj (Knot.Link.ofPeriodOne L (Equiv.refl _) (comp e) (u e s)) ∈ Ω
      rw [hup' s hs]
      exact hΩ e he s hs
    have h01 : w 0 ∈ Icc (w 0) (w 1) := hmap 0 (left_mem_Icc.2 zero_le_one)
    obtain ⟨j, t, hjt⟩ := mem_iUnion.1 (hmem _ (hθ _ h01).1 (hθ _ h01).2)
    obtain ⟨v, hvc, -, hv⟩ := L'.exists_lift (γ := fun θ => ψ (L.curve (comp e) θ)) h01
      (hψ.comp (L.smooth (comp e)).continuous).continuousOn
      (fun θ h => hmem _ (hθ θ h).1 (hθ θ h).2) hjt
    have hvm : StrictMonoOn v (Icc (w 0) (w 1)) := Canon.Link.strictMonoOn_lift hvc hv
      fun θ h => by
        obtain ⟨a, ha, hd⟩ := hfwd _ _ (hθ θ (Ioo_subset_Icc_self h)).2 j (v θ)
          (hv θ (Ioo_subset_Icc_self h))
        exact ⟨a, ha, hd⟩
    refine ⟨j, fun s => 2 * Real.pi * v (w s), fun _ => ⟨?_, fun a ha b hb hab => ?_,
      fun s hs => ?_⟩⟩
    · exact continuousOn_const.mul (hvc.comp hwc hmap)
    · exact mul_lt_mul_of_pos_left (hvm (hmap a ha) (hmap b hb)
        (mul_lt_mul_of_pos_left (hum ha hb hab) hπ)) (by positivity)
    · simp only [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply]
      rw [inv_mul_cancel_left₀ (by positivity)]
      exact hv _ (hmap s hs)
  choose comp' u' hu' using key
  refine ⟨comp', u', fun e he => ⟨(hu' e he).1, (hu' e he).2.1, fun s hs => ?_⟩,
    fun e e' he he' hee => ?_, fun i θ hR => ?_, fun x hxo hxu s hs s' hs' heq => ?_⟩
  · rw [(hu' e he).2.2 s hs, hφ, (hu e he).2.2 s hs]
  · rw [(hu' e' he').2.2 0 (left_mem_Icc.2 zero_le_one),
      (hu' e he).2.2 1 (right_mem_Icc.2 zero_le_one), hnext e e' he he' hee]
  · obtain ⟨x, hx, hxR, hxy⟩ := honto _ (mem_iUnion.2 ⟨i, (2 * Real.pi)⁻¹ * θ, rfl⟩) hR
    obtain ⟨i₀, θ₀, rfl⟩ := mem_iUnion.1 hx
    have hθ₀ : Knot.Link.ofPeriodOne L (Equiv.refl _) i₀ (2 * Real.pi * θ₀) = L.curve i₀ θ₀ := by
      rw [Knot.Link.ofPeriodOne_apply, inv_mul_cancel_left₀ (by positivity), Equiv.refl_apply]
    obtain ⟨e, he, s, hs, hes⟩ := hcov i₀ (2 * Real.pi * θ₀) (hθ₀.symm ▸ hxR)
    refine ⟨e, he, s, hs, ?_⟩
    rw [(hu' e he).2.2 s hs, ← hes, hθ₀, hxy]
    rfl
  · have hlt := hover x hxo hxu s hs s' hs' heq
    rw [(hu' _ hxo).2.2 s hs, (hu' _ hxu).2.2 s' hs']
    have hsh : planeProj (Knot.Link.ofPeriodOne L (Equiv.refl _) (comp (D.underEdge x))
        (u (D.underEdge x) s')) = planeProj (Knot.Link.ofPeriodOne L (Equiv.refl _)
        (comp (D.overEdge x)) (u (D.overEdge x) s)) := by
      rw [(hu _ hxu).2.2 s' hs', (hu _ hxo).2.2 s hs, heq]
    have hΩu : planeProj (Knot.Link.ofPeriodOne L (Equiv.refl _) (comp (D.underEdge x))
        (u (D.underEdge x) s')) ∈ Ω := by
      rw [(hu _ hxu).2.2 s' hs']
      exact hΩ _ hxu s' hs'
    exact hup _ (mem_iUnion.2 ⟨_, _, rfl⟩) _ (mem_iUnion.2 ⟨_, _, rfl⟩) hsh hΩu hlt

/-- Segments that run along a link over a part run along every link that agrees with it there. -/
theorem RunsAlong.exists_agreesOn [Nonempty (Fin L'.numComponents)]
    (hrun : RunsAlong D S (Knot.Link.ofPeriodOne L (Equiv.refl _)) h Ω comp u)
    (hΩ : ∀ e, S e → ∀ s ∈ Icc (0 : ℝ) 1, h (lineMap (D.tail e) (D.head e) s) ∈ Ω)
    (hag : L.AgreesOn L' Ω) :
    ∃ comp' u', RunsAlong D S (Knot.Link.ofPeriodOne L' (Equiv.refl _)) h Ω comp' u' :=
  hrun.exists_map (ψ := id) (φ := id) continuous_id (fun _ => rfl) hΩ
    (fun x hx hxΩ => (hag.mem_iff x hxΩ).2 hx)
    (fun i s hs j t hjt => by
      obtain ⟨a, ha, hd⟩ := hag.exists_pos_smul i s hs j t hjt
      exact ⟨a, ha, hd ▸ ((L.smooth i).differentiable (by simp) s).hasDerivAt⟩)
    (fun y hy hyΩ => ⟨y, (hag.mem_iff y hyΩ).1 hy, hyΩ, rfl⟩) fun _ _ _ _ _ _ hlt => hlt

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c c₀ : ℝ × ℝ} {r ρ a b : ℝ}

/-- Segments that run along a slice over a part of the plane outside the disc of a motion that
keeps the part run, moved with it, along the slice at its last time. -/
theorem RunsAlong.exists_moved_over [Nonempty (Fin L'.numComponents)]
    (hrun : RunsAlong D S (Knot.Link.ofPeriodOne L (Equiv.refl _)) h Ω comp u)
    (hΩ : ∀ e, S e → ∀ s ∈ Icc (0 : ℝ) 1, h (lineMap (D.tail e) (D.head e) s) ∈ Ω)
    (M : T.ColumnMotion c r c₀ ρ a b) (hsub : ∀ P ∈ Ω, P ∉ Canon.openRoundDisc c r)
    (hkeep : ∀ P, M.planeMap P ∈ Ω ↔ P ∈ Ω) (hab : a < b) (hL : T.IsSliceAt a L)
    (hL' : T.IsSliceAt b L') :
    ∃ comp' u', RunsAlong D S (Knot.Link.ofPeriodOne L' (Equiv.refl _))
      (fun x => M.planeMap (h x)) Ω comp' u' := by
  refine hrun.exists_map (ψ := M.spaceMap) M.spaceMap.continuous
    (fun x => M.spaceMap_shadow x) hΩ
    (fun x hx hxΩ => (M.spaceMap_mem_image_iff hab hL hL' (.inl (hsub _ hxΩ))).2 hx)
    (fun i s hs j t hjt => ?_) (fun y hy hyΩ => ?_) fun x hx y hy hxy hxΩ hlt => ?_
  · obtain ⟨k, hk, hv⟩ := M.exists_forward hab hL hL' (.inl (hsub _ hs)) hjt
    refine ⟨k, hk, ?_⟩
    have hd := M.hasDerivAt_spaceMap_curve (L := L) i s
    rwa [hv, Prod.smul_fst] at hd
  · obtain ⟨x, rfl⟩ := M.spaceMap.surjective y
    have hxΩ : planeProj x ∈ Ω := by
      rw [show planeProj (M.spaceMap x) = _ from M.spaceMap_shadow x] at hyΩ
      exact (hkeep _).1 hyΩ
    exact ⟨x, (M.spaceMap_mem_image_iff hab hL hL' (.inl (hsub _ hxΩ))).1 hy, hxΩ, rfl⟩
  · -- the two paths stay over one point and apart, so their heights keep their order
    by_contra hge
    have hc : ContinuousOn (fun σ => M.spaceAt σ y 2 - M.spaceAt σ x 2) (Icc a b) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (M.continuous_spaceAt y)).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          (M.continuous_spaceAt x))).continuousOn
    obtain ⟨σ, -, hσ⟩ := intermediate_value_Icc' hab.le hc (show (0 : ℝ) ∈ Icc _ _ from
      ⟨by rw [M.spaceAt_end]; exact sub_nonpos.2 (not_lt.1 hge),
        by rw [M.spaceAt_start]; exact sub_nonneg.2 hlt.le⟩)
    have hpl : ((M.spaceAt σ x 0, M.spaceAt σ x 1) : ℝ × ℝ) =
        (M.spaceAt σ y 0, M.spaceAt σ y 1) := by
      rw [M.spaceAt_shadow, M.spaceAt_shadow]
      exact congrArg (M.planeAt σ) hxy
    have he : M.spaceAt σ x = M.spaceAt σ y := by
      ext k
      fin_cases k
      exacts [congrArg Prod.fst hpl, congrArg Prod.snd hpl, (sub_eq_zero.1 hσ).symm]
    exact hlt.ne (congrArg (fun z => z 2) (M.spaceAt_injective σ he))

/-- Segments that run along a slice outside the disc of a motion run, moved with it, along the
slice at its last time. -/
theorem RunsAlong.exists_moved [Nonempty (Fin L'.numComponents)]
    (hrun : RunsAlong D S (Knot.Link.ofPeriodOne L (Equiv.refl _)) h
      (Canon.openRoundDisc c r)ᶜ comp u)
    (hΩ : ∀ e, S e → ∀ s ∈ Icc (0 : ℝ) 1,
      h (lineMap (D.tail e) (D.head e) s) ∉ Canon.openRoundDisc c r)
    (M : T.ColumnMotion c r c₀ ρ a b) (hab : a < b) (hL : T.IsSliceAt a L)
    (hL' : T.IsSliceAt b L') :
    ∃ comp' u', RunsAlong D S (Knot.Link.ofPeriodOne L' (Equiv.refl _))
      (fun x => M.planeMap (h x)) (Canon.openRoundDisc c r)ᶜ comp' u' :=
  hrun.exists_moved_over hΩ M (fun _ hP => hP)
    (fun _ => not_congr (M.planeMap_mem_openRoundDisc_iff _)) hab hL hL'

/-- A slice crosses a circle that the surface crosses transversally, at no two points over one,
during an interval around its time. -/
theorem crossesRim_of_rim (hr : 0 < r)
    (htrans : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      ∀ v ∈ Canon.tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (hinj : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 ∈ Icc a b →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 → p.2 = q.2 →
        Canon.shadowPoint p = Canon.shadowPoint q → p = q)
    {τ : ℝ} (hτ : τ ∈ Icc a b) (hL : T.IsSliceAt τ L) :
    CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r where
  radius_pos := hr
  transverse i θ h0 := by
    simp only [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply] at h0 ⊢
    set s := (2 * Real.pi)⁻¹ * θ
    have hshadow : HasDerivAt (L.shadow i)
        (deriv (L.curve i) s 0, deriv (L.curve i) s 1) s := by
      have hd := ((L.smooth i).differentiable (by simp) s).hasDerivAt
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd)
    have hne : L.radialSpeed c i s ≠ 0 := fun hrad => by
      obtain ⟨w, -, hpos⟩ := hL.2 i s
      rw [Canon.Link.radialSpeed, hshadow.deriv] at hrad
      exact L.deriv_ne_zero i s (congrArg Prod.fst (htrans (L.curve i s, τ)
        (hL.1.superset (mem_iUnion.2 ⟨i, s, rfl⟩)) hτ h0 _
        (Canon.LinkCobordism.mem_tangentSpan_of_isPositiveFrame T hpos).2 rfl hrad))
    have hd : HasDerivAt (fun t => L.shadow i ((2 * Real.pi)⁻¹ * t))
        ((2 * Real.pi)⁻¹ • deriv (L.shadow i) s) θ :=
      ((L.contDiff_shadow i).differentiable (by simp) s).hasDerivAt.scomp θ
        (((hasDerivAt_id θ).const_mul (2 * Real.pi)⁻¹).congr_deriv (mul_one _))
    have h₁ : HasDerivAt (fun t => (L.shadow i ((2 * Real.pi)⁻¹ * t)).1)
        ((2 * Real.pi)⁻¹ * (deriv (L.shadow i) s).1) θ := hd.fst
    have h₂ : HasDerivAt (fun t => (L.shadow i ((2 * Real.pi)⁻¹ * t)).2)
        ((2 * Real.pi)⁻¹ * (deriv (L.shadow i) s).2) θ := hd.snd
    have hg : HasDerivAt (fun t => ((L.shadow i ((2 * Real.pi)⁻¹ * t)).1 - c.1) ^ 2 +
        ((L.shadow i ((2 * Real.pi)⁻¹ * t)).2 - c.2) ^ 2)
        ((2 * Real.pi)⁻¹ * 2 * L.radialSpeed c i s) θ := by
      refine (((h₁.sub_const c.1).fun_pow 2).add
        ((h₂.sub_const c.2).fun_pow 2)).congr_deriv ?_
      simp only [Canon.Link.radialSpeed]
      push_cast
      ring
    rw [show deriv (fun t => (L.curve i ((2 * Real.pi)⁻¹ * t) 0 - c.1) ^ 2 +
      (L.curve i ((2 * Real.pi)⁻¹ * t) 1 - c.2) ^ 2) θ = _ from hg.deriv]
    exact mul_ne_zero (by positivity) hne
  injective i j s t hst hrim := by
    have hm : ∀ i v, ((Knot.Link.ofPeriodOne L (Equiv.refl _) i v, τ) : Canon.SpaceTime) ∈
        T.carrier := fun i v => hL.1.superset (mem_iUnion.2 ⟨_, _, rfl⟩)
    exact congrArg Prod.fst (hinj _ (hm i s) _ (hm j t) hτ
      (sub_eq_zero.1 ((MorseFlat.mem_frontier_iff_discFun hr.ne').1 hrim)) rfl hst)

/-- The slices of a column cross its rim transversally, one point over each point of it. -/
theorem crossesRim_slice (hcol : T.IsColumn c r a b) {τ : ℝ} (hτ : τ ∈ Icc a b)
    (hL : T.IsSliceAt τ L) : CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r :=
  crossesRim_of_rim hcol.radius_pos hcol.rim_transverse hcol.rim_injective hτ hL

/-- The motion of the plane ends an isotopy. -/
theorem exists_planeIsotopy_planeMap (M : T.ColumnMotion c r c₀ ρ a b) :
    ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = M.planeMap x := by
  have hinv : ∀ τ (P : ℝ × ℝ),
      (M.planeFlow (-τ) ((M.planeFlow τ (P, a)).1, a + τ)).1 = P := fun τ P => by
    rw [show ((M.planeFlow τ (P, a)).1, a + τ) = M.planeFlow τ (P, a) from
      Prod.ext rfl (by rw [M.planeFlow_time]), ← M.planeFlow_add, neg_add_cancel,
      M.planeFlow_zero]
  have hinv' : ∀ τ (P : ℝ × ℝ),
      (M.planeFlow τ ((M.planeFlow (-τ) (P, a + τ)).1, a)).1 = P := fun τ P => by
    rw [show ((M.planeFlow (-τ) (P, a + τ)).1, a) = M.planeFlow (-τ) (P, a + τ) from
      Prod.ext rfl (by rw [M.planeFlow_time]; ring), ← M.planeFlow_add, add_neg_cancel,
      M.planeFlow_zero]
  have hc := M.continuous_planeFlow
  refine ⟨⟨fun v => ⟨⟨fun P => (M.planeFlow (v * (b - a)) (P, a)).1,
      fun P => (M.planeFlow (-(v * (b - a))) (P, a + v * (b - a))).1, hinv _, hinv' _⟩,
      (hc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst,
      (hc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst⟩,
    (hc.comp ((continuous_fst.mul continuous_const).prodMk
      (continuous_snd.prodMk continuous_const))).fst, fun P => ?_⟩, fun P => ?_⟩
  · show (M.planeFlow (0 * (b - a)) (P, a)).1 = P
    rw [zero_mul, M.planeFlow_zero]
  · show (M.planeFlow (1 * (b - a)) (P, a)).1 = (M.planeFlow (b - a) (P, a)).1
    rw [one_mul]

end FloerLinks.Adapted

end
