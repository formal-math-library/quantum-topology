/-
Ends of a piece which are filled by another piece.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PartFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Restrict
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.UnitExtension

/-!
# Filled ends

A piece `V` may have torus ends and other ends.  The other ends are filled by a piece `W` if `W` is,
off a compact set, a part of `V` which goes out along these ends.

## Main definitions

* `FurtherProofs.PropertyP.Piece.IsFilling m τ`: the ends of `V` are filled by means of the map
  `m`.

## Main results

* `FurtherProofs.PropertyP.Piece.IsFilling.exists_unit_pair`: unit functions on the common part
  come from unit functions on both pieces.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

namespace Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {V W : Piece G q} {U : Opens W}
  {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U}

/-- The piece `W` fills the ends of the piece `V` which are not torus ends: off a compact set it is
a part of `V`, and this part goes out along these ends. -/
structure IsFilling (m : W.restrict U hU → V) (τ : V → ℝ) : Prop where
  isPart : IsPart m
  isCompact_compl : IsCompact (U : Set W)ᶜ
  eventually_notMem {P : Set V} : IsCompact P → ∀ᶠ x in 𝓝ˢ (U : Set W)ᶜ, ∀ h : x ∈ U, m ⟨x, h⟩ ∉ P
  eventually_le : ∀ᶠ x in 𝓝ˢ (U : Set W)ᶜ, ∀ h : x ∈ U, τ (m ⟨x, h⟩) ≤ 0
  isCompact {O : Set W} (r : ℝ) : IsOpen O → (U : Set W)ᶜ ⊆ O →
    IsCompact {y | τ y ≤ r ∧ ∀ (x : W) (h : x ∈ U), x ∈ O → m ⟨x, h⟩ ≠ y}

/-- Compact subsets of an open subset. -/
theorem isCompact_restrict {Q O : Set W} (hQ : IsCompact Q) (hO : IsOpen O)
    (hUO : (U : Set W)ᶜ ⊆ O) :
    IsCompact {x : W.restrict U hU | Subtype.val (p := (· ∈ U)) x ∈ Q \ O} := by
  have h1 : (Subtype.val : U → W) '' {x | (x : W) ∈ Q \ O} = Q \ O := by
    refine subset_antisymm ?_ fun x hx => ⟨⟨x, not_not.1 fun h => hx.2 (hUO h)⟩, hx, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  exact Topology.IsInducing.subtypeVal.isCompact_iff.2 ((congrArg IsCompact h1).mpr (hQ.diff hO))

namespace IsFilling

variable {m : W.restrict U hU → V} {τ : V → ℝ} (hm : IsFilling m τ)
include hm

/-- The images of compact subsets of `W` are closed. -/
theorem isClosed_image {Q : Set W} (hQ : IsCompact Q) :
    IsClosed (m '' {x | Subtype.val (p := (· ∈ U)) x ∈ Q}) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := V) (𝓡 4)
  refine isClosed_of_closure_subset fun y hy => ?_
  obtain ⟨P, hP, hPy⟩ := exists_compact_mem_nhds y
  obtain ⟨O, hO, hUO, hOP⟩ := mem_nhdsSet_iff_exists.1 (hm.eventually_notMem hP)
  obtain ⟨x, hx, rfl⟩ := ((isCompact_restrict hQ hO hUO).image
    hm.isPart.contMDiff.continuous).isClosed.closure_subset (mem_closure_iff_nhds.2 fun N hN => by
      obtain ⟨_, hz, x, hx, rfl⟩ := mem_closure_iff_nhds.1 hy _ (inter_mem hN hPy)
      exact ⟨m x, hz.1, x, ⟨hx, fun h => hOP h x.2 hz.2⟩, rfl⟩)
  exact ⟨x, hx.1, rfl⟩

/-- The torus ends lie far out. -/
theorem exists_time_le (hτ : Continuous τ) {Q : Set W} (hQ : IsCompact Q) :
    ∃ b, ∀ x (hx : x ∈ U), x ∈ Q → τ (m ⟨x, hx⟩) ≤ b := by
  obtain ⟨O, hO, hUO, hOP⟩ := mem_nhdsSet_iff_exists.1 hm.eventually_le
  obtain ⟨b, hb⟩ := ((isCompact_restrict (hU := hU) hQ hO hUO).image
    (hτ.comp hm.isPart.contMDiff.continuous)).bddAbove
  refine ⟨max b 0, fun x hx hxQ => ?_⟩
  by_cases hxO : x ∈ O
  · exact (hOP hxO hx).trans (le_max_right _ _)
  · exact (hb ⟨⟨x, hx⟩, ⟨hxQ, hxO⟩, rfl⟩).trans (le_max_left _ _)

omit hm in
/-- Functions on an open subset, continued by any function. -/
theorem contMDiffAt_dite {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {J : ModelWithCorners ℝ F H} {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q]
    [DecidablePred (· ∈ U)] {f : W.restrict U hU → Q} (hf : ContMDiff (𝓡 4) J ∞ f) (c : W → Q)
    {x : W} (hx : x ∈ U) :
    ContMDiffAt (𝓡 4) J ∞ (fun x => if h : x ∈ U then f ⟨x, h⟩ else c x) x := by
  refine (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).1 ((hf ⟨x, hx⟩).congr_of_eventuallyEq
    (Eventually.of_forall fun y => ?_))
  exact dif_pos y.2

/-- **Unit functions on the common part** come from unit functions on both pieces, if from each
point which is filled in one comes to a torus end.  The function on `V` does not depend on the time
far out. -/
theorem exists_unit_pair [Finite G] {κ : Type*} [Finite κ] {Φ : κ → TorusEnd V.frame G}
    (h : IsTorusTime τ Φ) (hd : ∀ z ∉ U, ∃ (y : W) (hy : y ∈ U), Joined z y ∧
      ∀ t, ∃ x, t < τ x ∧ Joined (m ⟨y, hy⟩) x) {u : W.restrict U hU → ℍ[ℝ]}
    (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hu1 : ∀ x, ‖u x‖ = 1)
    (huG : ∀ (g : G) x, u (g • x) = u x) :
    ∃ (g : W → ℍ[ℝ]) (w : V → ℍ[ℝ]) (r : ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ x, ‖g x‖ = 1) ∧
      (∀ (a : G) x, g (a • x) = g x) ∧ ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ (∀ x, ‖w x‖ = 1) ∧
      (∀ (a : G) x, w (a • x) = w x) ∧ (∀ x (hx : x ∈ U), g x = u ⟨x, hx⟩ * w (m ⟨x, hx⟩)) ∧
      ∀ k t t' y, r < t → r < t' → w ((Φ k).toFun (t, y)) = w ((Φ k).toFun (t', y)) := by
  classical
  have hUc : ∀ (a : G) (x : W), a • x ∈ U ↔ x ∈ U := fun a x => ⟨fun hx => by
    simpa using hU a⁻¹ _ hx, hU a x⟩
  have hZG : ∀ (a : G), ∀ x ∈ (U : Set W)ᶜ, a • x ∈ (U : Set W)ᶜ := fun a x hx h =>
    hx ((hUc a x).1 h)
  -- the points from which one comes to a torus end
  let D : Set V := {x | ∀ t, ∃ y, t < τ y ∧ Joined x y}
  let D' : Set W := {x | ∃ h : x ∈ U, m ⟨x, h⟩ ∈ D}
  let G₀ : Set W := {x | ∃ y ∈ D', Joined x y}
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) V
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) W
  have hgV (a : G) : Continuous fun x : V => a • x := (V.isTwist.contMDiff_smul a).continuous
  have hgW (a : G) : Continuous fun x : W => a • x := (W.isTwist.contMDiff_smul a).continuous
  have hD : IsOpen D := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [(IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x)] with y hy t
    obtain ⟨z, hz, hxz⟩ := hx t
    exact ⟨z, hz, (show Joined x y from hy).symm.trans hxz⟩
  have hDG : ∀ (a : G), ∀ x ∈ D, a • x ∈ D := fun a x hx t => by
    obtain ⟨z, hz, hxz⟩ := hx t
    exact ⟨a • z, hz.trans_eq (h.smul a z).symm, hxz.map (hgV a)⟩
  have hD' : IsOpen D' := by
    have h1 : D' = Subtype.val '' ((fun x : U => m x) ⁻¹' D) := by
      ext x
      exact ⟨fun ⟨h, hx⟩ => ⟨⟨x, h⟩, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.2, hy⟩⟩
    rw [h1]
    exact U.isOpen.isOpenMap_subtype_val _ (hD.preimage hm.isPart.contMDiff.continuous)
  have hD'G : ∀ (a : G), ∀ x ∈ D', a • x ∈ D' := fun a x hx => ⟨hU a x hx.1,
    (hm.isPart.map_smul a ⟨x, hx.1⟩).symm ▸ hDG a _ hx.2⟩
  have hG₀ : IsOpen G₀ := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [(IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x)] with y hy
    obtain ⟨z, hz, hxz⟩ := hx
    exact ⟨z, hz, (show Joined x y from hy).symm.trans hxz⟩
  have hG₀G : ∀ (a : G), ∀ x ∈ G₀, a • x ∈ G₀ := fun a x ⟨y, hy, hxy⟩ =>
    ⟨a • y, hD'G a y hy, hxy.map (hgW a)⟩
  -- a function with finitely many zeros, which are filled in
  obtain ⟨χ, L, hχ, hχG, hL, -, hLG₀, hχL, hχZ⟩ := W.isTwist.exists_cutoff hm.isCompact_compl hZG
    hG₀ (fun z hz => by
      obtain ⟨y, hy, hzy, hyD⟩ := hd z hz
      exact ⟨y, ⟨hy, hyD⟩, hzy⟩) hG₀G
  let v : W → ℍ[ℝ] := fun x => if h : x ∈ U then u ⟨x, h⟩ else 1
  have hv : ∀ x (hx : x ∈ U), v x = u ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hvs : ∀ x ∈ U, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ v x := fun x hx => contMDiffAt_dite hu _ hx
  have hv1 : ∀ x, ‖v x‖ = 1 := fun x => by
    by_cases hx : x ∈ U
    · exact (congrArg norm (hv x hx)).trans (hu1 _)
    · simp [v, hx]
  have hvG : ∀ (a : G) x, v (a • x) = v x := fun a x => by
    by_cases hx : x ∈ U
    · rw [hv x hx, hv _ (hU a x hx)]
      exact huG a ⟨x, hx⟩
    · simp [v, hx, hUc]
  have ht : IsTwist W.frame fun _ : G => (1 : ℍ[ℝ]) := ⟨W.isTwist.contMDiff_smul,
    W.isTwist.eq_one_of_smul_eq, W.isTwist.mfderiv_smul, fun _ => norm_one,
      fun _ _ => Or.inl (one_mul 1).symm⟩
  let f₀ : W → ℍ[ℝ] := fun x => (1 - χ x) • v x
  have hf₀ : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ f₀ := fun x => by
    by_cases hx : x ∈ U
    · exact (contMDiffAt_const.sub (hχ x)).smul (hvs x hx)
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [hχZ.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp [f₀, hy]
  have hf₀G : ∀ (a : G) x, f₀ (a • x) = f₀ x := fun a x => by simp only [f₀, hχG, hvG]
  have hf₀L : ∀ x ∉ L, f₀ x = v x := fun x hx => by simp [f₀, hχL x hx]
  obtain ⟨f, hf, hfG, hfO, hfr⟩ := ht.exists_isRegularAt (by simp) (K := {x | f₀ x = 0})
    (O := {x | ‖f₀ x‖ < 1}) (hL.of_isClosed_subset (isClosed_singleton.preimage hf₀.continuous)
      fun x (hx : f₀ x = 0) => not_not.1 fun h1 => by
        have h2 := hv1 x
        rw [← hf₀L x h1, hx, norm_zero] at h2
        exact zero_ne_one h2) (isOpen_lt hf₀.continuous.norm continuous_const)
    (fun x (hx : f₀ x = 0) => by simp [hx]) (fun a x hx => by simpa [hf₀G] using hx) hf₀
    (fun a x => by simp [hf₀G]) fun x hx h0 => (hx h0).elim
  have hfL : ∀ x ∉ L, f x = v x := fun x hx => by
    rw [hfO x (by simp [hf₀L x hx, hv1]), hf₀L x hx]
  have hfG' : ∀ (a : G) x, f (a • x) = f x := fun a x => by simpa using hfG a x
  have hfL0 : ∀ x ∉ L, f x ≠ 0 := fun x hx h0 => by
    have h2 := hv1 x
    rw [← hfL x hx, h0, norm_zero] at h2
    exact zero_ne_one h2
  have hf0 := finite_setOf_eq_zero hf hfr hL hfL0
  -- the zeros are moved into the common part
  obtain ⟨Ψ, hΨ, -, hΨ0⟩ := W.isTwist.exists_isOrbitMotion_of_joinedIn (by simp) isCompact_empty
    (by simp) hD' hf0 (fun a x (hx : f x = 0) => (hfG' a x).trans hx) fun x hx => by
      obtain ⟨y, hy, hxy⟩ := hLG₀ (not_not.1 fun h1 => hfL0 x h1 hx)
      exact ⟨y, hy, by rwa [compl_empty, joinedIn_univ]⟩
  let f₂ : W → ℍ[ℝ] := fun x => f (Ψ.symm x)
  have hf₂ : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ f₂ := hf.comp Ψ.symm.contMDiff
  have hf₂G : ∀ (a : G) x, f₂ (a • x) = f₂ x := fun a x => by
    simp only [f₂, hΨ.symm.apply_smul, hfG']
  have hf₂0 : ∀ x, f₂ x = 0 → x ∈ D' := fun x hx => by
    obtain ⟨a, ha⟩ := hΨ0 _ hx
    rw [Ψ.apply_symm_apply] at ha
    simpa using hD'G a⁻¹ _ ha
  obtain ⟨L₂, hL₂, hΨL⟩ := hΨ.symm.exists_isCompact
  have hf₂L : ∀ x ∉ L ∪ L₂, f₂ x = v x := fun x hx => by
    rw [mem_union, not_or] at hx
    simp only [f₂, hΨL x hx.2, hfL x hx.1]
  -- the function on the other piece
  let k₀ : V → ℍ[ℝ] := Function.extend m (fun x => star (u x) * f₂ x.1) fun _ => 1
  have hk₀m : ∀ x (hx : x ∈ U), k₀ (m ⟨x, hx⟩) = star (v x) * f₂ x := fun x hx => by
    rw [hv x hx]
    exact hm.isPart.injective.extend_apply _ _ _
  have hk₁ : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x : W.restrict U hU => star (u x) * f₂ x.1 :=
    contDiff_mul.comp_contMDiff ((conjugation.contDiff.comp_contMDiff hu).prodMk_space
      (hf₂.comp contMDiff_subtype_val))
  have hk₀ : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ k₀ :=
    hm.isPart.contMDiff_extend_of_isClosed hk₁ contMDiff_const (hm.isClosed_image (hL.union hL₂))
      fun x hx => by
        have h1 : f₂ x.1 = u x := (hf₂L x.1 hx).trans (hv x.1 x.2)
        rw [h1, star_mul_self_of_norm_eq_one (hu1 x)]
  have hk₀G : ∀ (a : G) y, k₀ (a • y) = k₀ y := fun a y => by
    by_cases hy : ∃ x, m x = y
    · obtain ⟨x, rfl⟩ := hy
      have h1 := hk₀m _ (hU a x.1 x.2)
      rw [hvG, hf₂G] at h1
      exact (congrArg k₀ (hm.isPart.map_smul a x)).symm.trans (h1.trans (hk₀m x.1 x.2).symm)
    · rw [show k₀ y = 1 from Function.extend_apply' _ _ _ hy]
      exact Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hy ⟨a⁻¹ • x, by
        rw [hm.isPart.map_smul, hx, inv_smul_smul]⟩
  have hk₀0 : ∀ y, k₀ y = 0 → y ∈ D ∧ ∃ (x : W) (hx : x ∈ U), f₂ x = 0 ∧ m ⟨x, hx⟩ = y :=
    fun y hy => by
      by_cases h1 : ∃ x, m x = y
      · obtain ⟨x, rfl⟩ := h1
        have h2 := (hk₀m x.1 x.2).symm.trans hy
        have h3 : f₂ x.1 = 0 := (mul_eq_zero.1 h2).resolve_left fun h4 => by
          have h5 := hv1 x.1
          rw [star_eq_zero.1 h4, norm_zero] at h5
          exact zero_ne_one h5
        exact ⟨(hf₂0 _ h3).2, x.1, x.2, h3, rfl⟩
      · exact (one_ne_zero ((Function.extend_apply' _ _ _ h1).symm.trans hy)).elim
  have hk₀f : {y | k₀ y = 0}.Finite := by
    have h1 : {x : W | f₂ x = 0}.Finite := (hf0.image Ψ).subset fun x hx =>
      ⟨Ψ.symm x, hx, Ψ.apply_symm_apply x⟩
    refine ((h1.preimage (f := (Subtype.val : U → W)) Subtype.val_injective.injOn).image m).subset
      fun y hy => ?_
    obtain ⟨-, x, hx, h2, h3⟩ := hk₀0 y hy
    exact ⟨⟨x, hx⟩, h2, h3⟩
  -- its zeros are moved far out
  obtain ⟨Θ, hΘ, -, hΘ0⟩ := V.isTwist.exists_isOrbitMotion_of_joinedIn (by simp) isCompact_empty
    (by simp) (O := {x | 3 < τ x}) (isOpen_lt continuous_const h.contMDiff.continuous) hk₀f
    (fun a x (hx : k₀ x = 0) => (hk₀G a x).trans hx) fun x hx => by
      obtain ⟨y, hy, hxy⟩ := (hk₀0 x hx).1 3
      exact ⟨y, hy, by rwa [compl_empty, joinedIn_univ]⟩
  have hne : ∀ x, τ x < 3 → k₀ (Θ.symm x) ≠ 0 := fun x hx h0 => by
    obtain ⟨a, ha⟩ := hΘ0 _ h0
    have ha : 3 < τ (a • Θ (Θ.symm x)) := ha
    rw [h.smul, Θ.apply_symm_apply] at ha
    exact lt_asymm hx ha
  have hnorm : ∀ {M : Piece G q} {k : M → ℍ[ℝ]} {x : M}, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ k x →
      k x ≠ 0 → ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => ‖k x‖⁻¹ • k x) x := fun hk h0 =>
    ContMDiffAt.smul
      (((contDiffAt_norm ℝ h0).contMDiffAt.comp _ hk).inv₀ (norm_ne_zero_iff.2 h0)) hk
  have hnorm1 : ∀ {a : ℍ[ℝ]}, a ≠ 0 → ‖‖a‖⁻¹ • a‖ = 1 := fun h0 => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  obtain ⟨w, hw, hwG, hwb, hwv, hwt⟩ := h.exists_stopped V.isLocalFrameOn le_rfl (c := 1)
    (v := fun x => ‖k₀ (Θ.symm x)‖⁻¹ • k₀ (Θ.symm x)) (fun x hx => by
      refine hnorm ((hk₀ _).comp x (Θ.symm.contMDiff x)) (hne x (by linarith)))
    fun a x => by simp only [hΘ.symm.apply_smul, hk₀G]
  have hw1 : ∀ x, ‖w x‖ = 1 := fun x => by
    obtain ⟨y, hy, hxy⟩ := hwv x
    rw [hxy, hnorm1 (hne y (by linarith))]
  obtain ⟨L₃, hL₃, hΘL⟩ := hΘ.symm.exists_isCompact
  let g : W → ℍ[ℝ] := fun x => if h : x ∈ U then u ⟨x, h⟩ * w (m ⟨x, h⟩) else ‖f₂ x‖⁻¹ • f₂ x
  have hg : ∀ x (hx : x ∈ U), g x = u ⟨x, hx⟩ * w (m ⟨x, hx⟩) := fun x hx => dif_pos hx
  have hg' : ∀ᶠ x in 𝓝ˢ (U : Set W)ᶜ, g x = ‖f₂ x‖⁻¹ • f₂ x := by
    filter_upwards [hm.eventually_notMem hL₃, hm.eventually_le] with x h1 h2
    by_cases hx : x ∈ U
    · have h3 : w (m ⟨x, hx⟩) = ‖f₂ x‖⁻¹ • (star (v x) * f₂ x) := by
        rw [hwb _ (by linarith [h2 hx]), hΘL _ (h1 hx), hk₀m, norm_mul, norm_star, hv1, one_mul]
      rw [hg x hx, h3, ← hv x hx, mul_smul_comm, ← mul_assoc, self_mul_star_of_norm_eq_one (hv1 x),
        one_mul]
    · exact dif_neg hx
  refine ⟨g, w, 3, fun x => ?_, fun x => ?_, fun a x => ?_, hw, hw1, hwG, hg, fun k t t' y ht ht' =>
    hwt k t t' y (by linarith) (by linarith)⟩
  · by_cases hx : x ∈ U
    · exact contMDiffAt_dite (f := fun x => u x * w (m x)) (contDiff_mul.comp_contMDiff
        (hu.prodMk_space (hw.comp hm.isPart.contMDiff))) _ hx
    · exact (hnorm (hf₂ x) fun h0 => hx (hf₂0 x h0).1).congr_of_eventuallyEq
        (hg'.filter_mono (nhds_le_nhdsSet hx))
  · by_cases hx : x ∈ U
    · rw [hg x hx, norm_mul, hw1, mul_one]
      exact hu1 _
    · rw [show g x = _ from dif_neg hx, hnorm1 fun h0 => hx (hf₂0 x h0).1]
  · by_cases hx : x ∈ U
    · rw [hg x hx, hg _ (hU a x hx)]
      exact congrArg₂ (· * ·) (huG a ⟨x, hx⟩) ((congrArg w (hm.isPart.map_smul a ⟨x, hx⟩)).trans
        (hwG a _))
    · rw [show g x = _ from dif_neg hx, show g (a • x) = _ from dif_neg fun h1 => hx
        ((hUc a x).1 h1), hf₂G]

end IsFilling

end Piece

end FurtherProofs.PropertyP
