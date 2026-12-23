import Canon.Lemmas.Analysis.HalfSpaceInverse
import Canon.Lemmas.Analysis.ParametricInverse
import Canon.Lemmas.HigherFusion.Ribbon.Bun.ChartRestrictions

/-!
# Changes of coordinates of families of manifolds with walls

If two spaces over the `0`-simplex have the same conically smooth structure, then the changes of
coordinates between them are smooth on either side of a wall.  If they are also smooth across the
walls in one direction, then they are in the other direction.  So a structure that is smooth across
the walls is known from the conically smooth one and from one inclusion.

## Main results

* `HigherFusion.SmoothSpace.IsChart.exists_change`: changes of coordinates are smooth.
* `HigherFusion.SmoothSpace.eq_of_bend_eq`: the uniqueness of the structure.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.SmoothSpace

variable {P : ParameterSpace} {X Z : SmoothSpace P 0} {e e' : Prop} {m m' : Set ℝ × Set ℝ}
  {O O' : Set (P.Places 0)} {t t' : P.Places 0 → Fin 3 → ℝ}
  {κ κ' : (Fin 3 → ℝ) × P.Point → P.Places 0} {x : P.Places 0}

/-- A space with more smooth maps has fewer open sets. -/
theorem IsOpen.mono (hO : Z.IsOpen O) (h : ∀ k, X.smooth 0 k ⊆ Z.smooth 0 k) : X.IsOpen O :=
  fun j k c hc => by
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact hO 0 k c (h k hc)

/-- Open sets are open for the conically smooth structure. -/
theorem IsOpen.bend (hO : X.IsOpen O) : X.bend.IsOpen O :=
  fun j k c hc => hO j k c hc.1

variable [FiniteDimensional ℝ P.Vec]

/-- **Changes of coordinates** are smooth, on either side of the wall if the first coordinates are
those of a conically smooth structure. -/
theorem IsChart.exists_change (h : X.IsChart e m O t κ) (h' : Z.IsChart e' m' O' t' κ')
    (hXZ : ∀ k, X.smooth 0 k ⊆ Z.smooth 0 k) (hx : x ∈ O) (hx' : x ∈ O') {D : Set ℝ}
    (hD : D ⊆ m.1) (hs : e → m.2.Nonempty → ∃ s : ℤˣ, ∀ r ∈ D, 0 ≤ ((s : ℤ) : ℝ) * r) :
    ∃ N : Set ((Fin 3 → ℝ) × P.Vec), _root_.IsOpen N ∧ (t x, P.vec x.1.1) ∈ N ∧
      (∀ z ∈ N, z.1 2 ∈ m.1 → κ (z.1, P.retract z.2) ∈ O ∩ O' ∧
        t (κ (z.1, P.retract z.2)) = z.1 ∧ (κ (z.1, P.retract z.2)).1.1 = P.retract z.2) ∧
      ContDiffOn ℝ ∞ (fun z => t' (κ (z.1, P.retract z.2))) (N ∩ {z | z.1 2 ∈ D}) := by
  have hr : Tendsto (fun z : (Fin 3 → ℝ) × P.Vec => (z.1, P.retract z.2)) (𝓝 (t x, P.vec x.1.1))
      (𝓝 (t x, x.1.1)) := by
    have := (continuous_fst.prodMk (P.continuous_retract.comp continuous_snd)).tendsto
      (t x, P.vec x.1.1)
    rwa [Function.comp_apply, P.retract_vec] at this
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 (hr.eventually ((h.right_inv x hx).and
    (h.eventually_mem hx (h'.isOpen.mono hXZ) hx')))
  refine ⟨N, hNo, hxN, fun z hz hm => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := hN z hz
    exact ⟨⟨(h₁ hm).1, h₂ hm⟩, (h₁ hm).2⟩
  -- the points with these coordinates are the image of a smooth map
  let S : Set ((Fin 3 → ℝ) × P.Vec) := N ∩ {z | z.1 2 ∈ D}
  let κ₀ (z : (Fin 3 → ℝ) × P.Vec) : P.Places 0 := κ (z.1, P.retract z.2)
  have hS z (hz : z ∈ S) : κ₀ z ∈ O ∩ O' ∧ t (κ₀ z) = z.1 ∧ (κ₀ z).1.1 = P.retract z.2 :=
    ⟨⟨((hN z hz.1).1 (hD hz.2)).1, (hN z hz.1).2 (hD hz.2)⟩, ((hN z hz.1).1 (hD hz.2)).2⟩
  have E : (Fin (Module.finrank ℝ ((Fin 3 → ℝ) × P.Vec)) → ℝ) ≃L[ℝ] (Fin 3 → ℝ) × P.Vec :=
    (ContinuousLinearEquiv.ofFinrankEq (by simp)).symm
  let c : Plot P (0 : Fin 1) _ := ⟨E ⁻¹' S, fun v => ⟨(P.retract (E v).2, 0), fun i => i.elim0⟩,
    fun v => (κ₀ (E v)).2, ((P.contDiff_vec_retract.comp (contDiff_snd.comp E.contDiff)).prodMk
      contDiff_const).contDiffOn⟩
  have hp v (hv : v ∈ c.domain) : c.point v = κ₀ (E v) :=
    Prod.ext (Prod.ext (hS _ hv).2.2.symm (Subsingleton.elim _ _)) rfl
  have hc : c ∈ X.smooth 0 _ := by
    refine (h.mem_smooth _ c fun v hv => hp v hv ▸ (hS _ hv).1.1).2
      ⟨(contDiff_fst.comp E.contDiff).contDiffOn.congr fun v hv => hp v hv ▸ (hS _ hv).2.1,
        fun he hm v _ => (hs he hm).imp fun s hs => ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [hp w hw, (hS _ hw).2.1]
    exact hs _ hw.2
  have hE {z} (hz : z ∈ S) : E.symm z ∈ c.domain ∧ c.point (E.symm z) = κ₀ z := by
    have hz' : E.symm z ∈ c.domain := (congrArg (· ∈ S) (E.apply_symm_apply z)).mpr hz
    exact ⟨hz', (hp _ hz').trans (congrArg κ₀ (E.apply_symm_apply z))⟩
  exact (((h'.mem_smooth _ c fun v hv => hp v hv ▸ (hS _ hv).1.2).1 (hXZ _ hc)).1.comp
    E.symm.contDiff.contDiffOn fun z hz => (hE hz).1).congr fun z hz => congrArg t' (hE hz).2.symm

/-- Across a wall with two sides the changes of coordinates have a smooth inverse. -/
theorem IsChart.exists_inverse_change (h : X.IsChart False (univ, {0}) O t κ)
    (h' : Z.IsChart False (univ, {0}) O' t' κ') (hXZ : ∀ k, X.smooth 0 k ⊆ Z.smooth 0 k)
    (hb : X.bend = Z.bend) (hx : x ∈ O) (hx' : x ∈ O') (h0 : t' x 2 = 0) :
    ∃ S : (Fin 3 → ℝ) × P.Vec → Fin 3 → ℝ,
      (∀ᶠ w in 𝓝 (t' x, P.vec x.1.1), ContDiffAt ℝ ∞ S w) ∧
        ∀ᶠ z in 𝓝 (t x, P.vec x.1.1), S (t' (κ (z.1, P.retract z.2)), z.2) = z.1 := by
  have hm : ((univ, {0}) : Set ℝ × Set ℝ) ∈ wallModels := .inr (.inl rfl)
  obtain ⟨N, hNo, hxN, -, hΦ⟩ := h.exists_change h' hXZ hx hx' subset_rfl False.elim
  obtain ⟨N', hNo', hxN', hN', hT⟩ := (h'.bend hm).exists_change (h.bend hm)
    (fun _ => hb.symm ▸ subset_rfl) hx' hx (D := Ici 0) (subset_univ _) fun _ _ => ⟨1, by simp⟩
  let Φ (z : (Fin 3 → ℝ) × P.Vec) : Fin 3 → ℝ := t' (κ (z.1, P.retract z.2))
  let T (w : (Fin 3 → ℝ) × P.Vec) : Fin 3 → ℝ := t (κ' (w.1, P.retract w.2))
  have hΦx : Φ (t x, P.vec x.1.1) = t' x := congrArg t'
    ((congrArg (fun p => κ (t x, p)) (P.retract_vec _)).trans (h.left_inv x hx).2)
  have hTx : T (t' x, P.vec x.1.1) = t x := congrArg t
    ((congrArg (fun p => κ' (t' x, p)) (P.retract_vec _)).trans (h'.left_inv x hx').2)
  have hΦ' : ∀ᶠ z in 𝓝 (t x, P.vec x.1.1), ContDiffAt ℝ ∞ Φ z := by
    filter_upwards [hNo.mem_nhds hxN] with z hz
    exact (hΦ z ⟨hz, mem_univ _⟩).contDiffAt (inter_mem (hNo.mem_nhds hz) univ_mem)
  have hΦT : ∀ w ∈ N', Φ (T w, w.2) = w.1 := fun w hw => by
    obtain ⟨h₁, h₂, h₃⟩ := hN' w hw (mem_univ _)
    exact (congrArg t' ((congrArg (fun p => κ (T w, p)) h₃.symm).trans
      (h.left_inv _ h₁.2).2)).trans h₂
  have hbij : Function.Bijective fun a => fderiv ℝ Φ (t x, P.vec x.1.1) (a, 0) := by
    have hN₀ := nhdsWithin_le_nhds (s := {w | 0 ≤ w.1 2}) (hNo'.mem_nhds hxN')
    rw [← hTx]
    refine bijective_fderiv_of_rightInverse (w₀ := (t' x, P.vec x.1.1)) (ℓ := LinearMap.proj 2) h0
      ?_ (((hT _ ⟨hxN', h0.ge⟩).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (inter_mem hN₀ self_mem_nhdsWithin)) (by filter_upwards [hN₀] using hΦT)
    rw [hTx]
    exact hΦ'.self_of_nhds.differentiableAt (by simp)
  have := FiniteDimensional.complete ℝ P.Vec
  obtain ⟨S, hS, -, hSΦ⟩ := exists_contDiffAt_inverse_fst hΦ' hbij
  exact ⟨S, hΦx ▸ hS, hSΦ⟩

/-- **A structure that is smooth across the walls is known from the conically smooth one and from
one inclusion.** -/
theorem eq_of_bend_eq
    (hX : ∀ x ∈ X.space, ∃ m ∈ wallModels, ∃ O t κ, x ∈ O ∧ X.IsChart False m O t κ)
    (hZ : ∀ x ∈ Z.space, ∃ m ∈ wallModels, ∃ O t κ, x ∈ O ∧ Z.IsChart False m O t κ)
    (h : X.bend = Z.bend) (hXZ : ∀ k, X.smooth 0 k ⊆ Z.smooth 0 k) : X = Z := by
  have hw : X.wall = Z.wall := (congrArg wall h :)
  refine SmoothSpace.ext (congrArg space h :) hw (funext fun j => funext fun k => ?_)
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  refine (hXZ k).antisymm fun c hc => X.mem_smooth 0 k c fun v hv => ?_
  -- it is enough that the part of `c` on a neighbourhood of `v` is smooth for `X`
  let r (U : Set (Fin k → ℝ)) : Plot P (0 : Fin 1) k :=
    ⟨c.domain ∩ U, c.base, c.place, c.contDiffOn.mono inter_subset_left⟩
  suffices ∃ U ∈ 𝓝[c.domain] v, r U ∈ X.smooth 0 k by
    obtain ⟨U, hU, hr⟩ := this
    refine ⟨_, hr, ?_⟩
    filter_upwards [hU, self_mem_nhdsWithin] with w hw hwc using ⟨⟨hwc, hw⟩, rfl, rfl⟩
  obtain ⟨m', hm', O', t', κ', hxO', h'⟩ := hZ _ (Z.mem_space 0 k c hc v hv)
  have hb' : X.bend.IsChart True m' O' t' κ' := h ▸ h'.bend hm'
  have hO' : {w | c.point w ∈ O'} ∈ 𝓝[c.domain] v := h'.isOpen 0 k c hc v hv hxO'
  have ht' : ContDiffOn ℝ ∞ (fun w => t' (c.point w)) (c.domain ∩ {w | c.point w ∈ O'}) :=
    fun w hw => (h'.contDiffWithinAt hc hw.1 hw.2).mono inter_subset_left
  by_cases H : ∃ s : ℤˣ, ∀ᶠ w in 𝓝[c.domain] v,
      m'.2.Nonempty → 0 ≤ ((s : ℤ) : ℝ) * t' (c.point w) 2
  · -- the coordinates stay on one side of the wall
    obtain ⟨s, hs⟩ := H
    refine ⟨_, inter_mem hO' hs, And.left ((hb'.mem_smooth k (r _) fun w hw => hw.2.1).2
      ⟨ht'.mono fun w hw => ⟨hw.1, hw.2.1⟩, fun _ hm w _ => ⟨s, ?_⟩⟩)⟩
    filter_upwards [self_mem_nhdsWithin] with w hw using hw.2.2 hm
  -- the point lies in a wall with two sides
  obtain ⟨rfl, h0⟩ : m' = (univ, {0}) ∧ t' (c.point v) 2 = 0 := by
    refine ⟨?_, by_contra fun h0 => ?_⟩
    · have H (s : ℤˣ) (hs : ∀ r ∈ m'.1, m'.2.Nonempty → 0 ≤ ((s : ℤ) : ℝ) * r) : False :=
        H ⟨s, by filter_upwards [hO'] with w hw using hs _ (h'.left_inv _ hw).1⟩
      rcases hm' with rfl | rfl | rfl | rfl | rfl
      · exact (H 1 fun r _ h => absurd h Set.not_nonempty_empty).elim
      · rfl
      · exact (H 1 fun r hr _ => by simpa using hr).elim
      · exact (H (-1) fun r hr _ => by simpa using hr).elim
      · exact (H 1 fun r hr _ => by simpa using (mem_singleton_iff.1 hr).ge).elim
    · obtain ⟨s, hs⟩ : ∃ s : ℤˣ, 0 < ((s : ℤ) : ℝ) * t' (c.point v) 2 := by
        rcases lt_or_gt_of_ne h0 with h | h
        · exact ⟨-1, by simpa using h⟩
        · exact ⟨1, by simpa using h⟩
      have hc₂ : Continuous fun y : Fin 3 → ℝ => ((s : ℤ) : ℝ) * y 2 := by fun_prop
      exact H ⟨s, ((hc₂.continuousAt.comp_continuousWithinAt (h'.contDiffWithinAt hc hv
        hxO').continuousWithinAt).eventually (lt_mem_nhds hs)).mono fun w hw _ => le_of_lt hw⟩
  have hx := hw.symm.subset ((h'.mem_wall _ hxO').2 h0)
  obtain ⟨m, hm, O, t, κ, hxO, h''⟩ := hX _ (X.wall_subset hx)
  obtain rfl := (h''.bend hm).eq_of_mem_wall hm hxO hx hb' hxO'
  obtain ⟨S, hS, hSt⟩ := h''.exists_inverse_change h' hXZ h hxO hxO' h0
  obtain ⟨M, hM, hMo, hxM⟩ := eventually_nhds_iff.1 hSt
  obtain ⟨M', hM', hMo', hxM'⟩ := eventually_nhds_iff.1 hS
  have hP : Continuous fun z : (Fin 3 → ℝ) × P.Point => (z.1, P.vec z.2) :=
    continuous_fst.prodMk (P.continuous_vec.comp continuous_snd)
  let W : Set (P.Places 0) := O ∩ {y | (t y, P.vec y.1.1) ∈ M}
  let W' : Set (P.Places 0) := O' ∩ {y | (t' y, P.vec y.1.1) ∈ M'}
  have hW : X.IsOpen W := h''.isOpen_inter_preimage (hMo.preimage hP)
  have hW : Z.IsOpen W := isOpen_bend hZ (h ▸ hW.bend)
  have hW' : Z.IsOpen W' := h'.isOpen_inter_preimage (hMo'.preimage hP)
  let U : Set (Fin k → ℝ) := {w | c.point w ∈ W} ∩ {w | c.point w ∈ W'}
  have e : ∀ w ∈ c.domain ∩ U, t (c.point w) = S (t' (c.point w), P.vec (c.base w).1.1) := by
    intro w hw
    have h₁ := hM _ hw.2.1.2
    rw [P.retract_vec, (h''.left_inv _ hw.2.1.1).2] at h₁
    exact h₁.symm
  have hS' : ContDiffOn ℝ ∞ S M' := fun y hy => (hM' y hy).contDiffWithinAt
  have ht : ContDiffOn ℝ ∞ (fun w => t (c.point w)) (c.domain ∩ U) :=
    (hS'.comp ((ht'.mono fun w hw => ⟨hw.1, hw.2.2.1⟩).prodMk ((contDiff_fst.comp_contDiffOn
      c.contDiffOn).mono inter_subset_left)) fun w hw => hw.2.2.2).congr e
  exact ⟨U, inter_mem (hW 0 k c hc v hv ⟨hxO, hxM⟩) (hW' 0 k c hc v hv ⟨hxO', hxM'⟩),
    (h''.mem_smooth k (r U) fun w hw => hw.2.1.1).2 ⟨ht, False.elim⟩⟩

end HigherFusion.SmoothSpace

end
