/-
Weights on the ends of a four-orbifold, automorphisms of the bundle and families of perturbations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Weight
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerLines
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Static

/-!
# Weights in families of data

A weight on the ends of a four-orbifold is a function of the slices of the connection.  If this
function commutes with automorphisms of the bundles over the slices then the weight commutes with
the automorphisms whose slices they are.  Multiples of a weight are added to given perturbations.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.slice_carry`: **slices of moved connections**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.slice_mem`: slices of automorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsWeight.mem_commutingData`: weights commute with
  automorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsWeight.exists_family`: multiples of a weight.
-/

open scoped Manifold ContDiff ENNReal Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap formMap_one_apply)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

section Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {W : F.Ends N ε} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {b : M → FormSpace} {k : κ} {t : ℝ}
  {c : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The reference connection over regular points of a slice. -/
private theorem shift_map_of_regular (h : F.IsTurn F U b) (ht : 0 < ε k * t)
    (hu : (N k).bundle.IsTurn (N k).bundle (fun y => U ((W.endAt k).map (t, y))) c)
    {y : (N k).Slice} (hy : OrbifoldSpace.lift y ∈
      (OrbifoldSpace.regular : Set (OrbifoldSpace.Cover J (N k).Slice))) (j : Fin 3) :
    b ((W.endAt k).map (t, y)) j.succ = c y j := by
  have hp (y : (N k).Slice) : (t, y) ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map _).2 ht
  have hid := (W.endAt k).isIdentification
  refine sub_eq_zero.1 (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun v => ?_)
  · rw [Quaternion.re_sub, h.isBundleMap.re_eq_zero, hu.isBundleMap.re_eq_zero, sub_zero]
  -- a section of the slice with the value `v` after the isomorphism
  obtain ⟨φ, hφ, h1⟩ := (N k).bundle.exists_read_eventuallyEq hy
    ((N k).frame.cover.mem_source_index _)
    ((N k).bundle.cover.turn ((N k).frame.cover.index (OrbifoldSpace.lift y)) (OrbifoldSpace.lift y)
      (U ((W.endAt k).map (t, y)) v))
  have h2 : φ y = U ((W.endAt k).map (t, y)) v := by
    have h3 := ((N k).bundle.cover.turn _ _).injective h1.self_of_nhds
    rwa [Function.comp_apply, OrbifoldSpace.proj_lift] at h3
  let f : M → ℍ[ℝ] := fun z => φ ((W.endAt k).map.symm z).2
  have h3 {q : ℝ × (N k).Slice} (hq : q ∈ (W.endAt k).map.source) :
      f ((W.endAt k).map q) = φ q.2 := congrArg (fun p => φ p.2) ((W.endAt k).map.left_inv hq)
  have h4 : (N k).bundle.toMetricBundle.cylinder.IsSmooth fun p => φ p.2 :=
    fun l => (hφ l).comp contMDiff_snd.contMDiffOn fun _ hp => hp
  have hf : F.IsSmoothAt f ((W.endAt k).map (t, y)) :=
    (hid.isSmoothAt_comp_iff (hp y)).1 ((h4.isSmoothAt _).congr_of_eventuallyEq <| by
      filter_upwards [(W.endAt k).map.open_source.mem_nhds (hp y)] with q hq using h3 hq)
  have h5 {g : M → ℍ[ℝ]} (hg : F.IsSmoothAt g ((W.endAt k).map (t, y))) :
      F.deriv j.succ g ((W.endAt k).map (t, y)) =
        (N k).bundle.deriv j (fun z => g ((W.endAt k).map (t, z))) y :=
    (hid.deriv_comp (hp y) hg.isDiffAt j.succ).symm.trans (MetricBundle.cylinder_deriv_succ
      ((hid.isSmoothAt_comp_iff (hp y)).2 hg).isDiffAt j)
  have h6 : F.deriv j.succ (fun z => (U z).symm (f z)) ((W.endAt k).map (t, y)) =
      (U ((W.endAt k).map (t, y))).symm (F.deriv j.succ f ((W.endAt k).map (t, y))) -
        ⁅b ((W.endAt k).map (t, y)) j.succ, v⁆ :=
    (h.isBundleMap.deriv_comp (x := (W.endAt k).map (t, y)) j.succ trivial hf.isDiffAt).trans
      (by simp [Matrix.one_apply, h3 (hp y), h2])
  have h7 : (N k).bundle.deriv j (fun z => (U ((W.endAt k).map (t, z))).symm (φ z)) y =
      (U ((W.endAt k).map (t, y))).symm ((N k).bundle.deriv j φ y) - ⁅c y j, v⁆ :=
    (hu.isBundleMap.deriv_comp (x := y) j trivial (hφ.isDiffAt y)).trans
      (by simp [Matrix.one_apply, h2])
  have h8 : F.IsSmoothAt (fun z => (U z).symm (f z)) ((W.endAt k).map (t, y)) :=
    h.isBundleMap.isSmoothAt_comp (x := (W.endAt k).map (t, y)) trivial hf
  rw [h5 h8, h5 hf] at h6
  simp only [h3 (hp _)] at h6
  rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, ← Ring.lie_def, ← Ring.lie_def]
  exact sub_eq_zero.2 (sub_right_inj.1 (h6.symm.trans h7))

/-- The reference connection on the slices. -/
private theorem shift_map (h : F.IsTurn F U b) (ht : 0 < ε k * t)
    (hu : (N k).bundle.IsTurn (N k).bundle (fun y => U ((W.endAt k).map (t, y))) c)
    (y : (N k).Slice) : (W.toEnd k).slice b t y = c y := by
  let f : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := (W.toEnd k).slice b t
  have h1 : (N k).bundle.IsConnection f := (W.toEnd k).isConnection_slice
    ⟨MetricBundle.isSmooth_iff.2 fun x => h.isBundleMap.isSmoothAt_shift trivial,
      h.isBundleMap.re_eq_zero⟩ ht
  have h2 : (N k).bundle.forms.IsSmooth c :=
    MetricBundle.isSmooth_iff.2 fun z => hu.isBundleMap.isSmoothAt_shift trivial
  have h3 := OrbifoldSpace.eq_of_eventually_regular (h1.1.isSmoothAt y).continuousAt
    (h2.isSmoothAt y).continuousAt (.of_forall fun w hr => ?_)
  · simpa only [Function.comp_apply, OrbifoldSpace.proj_lift] using
      ((N k).bundle.forms.cover.turn _ _).injective h3
  · exact congrArg _ (PiLp.ext fun j => shift_map_of_regular h ht hu
      (OrbifoldSpace.lift_mem_regular_iff.2 hr) j)

/-- **The slices of moved connections** are the moved slices. -/
theorem slice_carry (h : F.IsTurn F U b) (ht : 0 < ε k * t)
    (hu : (N k).bundle.IsTurn (N k).bundle (fun y => U ((W.endAt k).map (t, y))) c)
    (A : M → FormSpace) :
    (W.toEnd k).slice (h.carry A) t = hu.carry ((W.toEnd k).slice A t) := by
  refine funext fun y => PiLp.ext fun i => ?_
  have h1 : b ((W.endAt k).map (t, y)) i.succ = c y i :=
    congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) (shift_map h ht hu y)
  exact congrArg₂ (· + ·) ((formMap_one_apply _ (A ((W.endAt k).map (t, y))) i.succ).trans
    (formMap_one_apply (U ((W.endAt k).map (t, y))).symm ((W.toEnd k).slice A t y) i).symm) h1

/-- **All slices of the automorphisms** are in the groups. -/
theorem slice_mem (hG : (N k).bundle.innerAutomorphisms ≤ G k) (hU : U ∈ W.symmetries G)
    (ht : 0 < ε k * t) : (fun y => U ((W.endAt k).map (t, y))) ∈ G k := by
  obtain ⟨hU, r, hr⟩ := hU
  have h1 : ε k * (ε k * (max r 0 + 1)) = max r 0 + 1 := by
    rw [← mul_assoc, W.sign_mul_self, one_mul]
  have h2 := slice_mul_inv_mem_innerAutomorphisms (A := LinearMap.mul ℝ ℝ (ε k) ⁻¹' Ioi 0)
    ⟨(W.endAt k).isIdentification.toIsIdentification.isPositive,
      (W.endAt k).isIdentification.isCovered⟩ hU (isOpen_Ioi.preimage (by fun_prop))
    ((convex_Ioi _).linear_preimage _).ordConnected
    (fun p hp => ((W.endAt k).mem_source_map p).2 hp.1) ht
    (show 0 < ε k * (ε k * (max r 0 + 1)) by rw [h1]; positivity)
  have h3 := mul_mem (hG h2)
    (hr k (ε k * (max r 0 + 1)) (by rw [h1]; linarith [le_max_left r 0]))
  rwa [inv_mul_cancel_right] at h3

end Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {W : F.Ends N ε}
  {τ : ∀ k, ℝ → ((N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →
      (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {q : Perturbation F} {R R' : ℝ}

namespace IsWeight

variable (h : W.IsWeight τ q R R')
include h

/-- **Weights commute with automorphisms** if the functions of the slices do. -/
theorem mem_commutingData [J.Boundaryless] {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (hG' : ∀ k, G k ≤ (N k).bundle.automorphisms) (hτ : ∀ k, ∀ u ∈ G k, ∀ c,
      ∀ h : (N k).bundle.IsTurn (N k).bundle u c, ∀ t, h.Keeps (τ k t)) (g : T.Stretch) :
    (g, q.toFun) ∈ F.commutingData (W.symmetries G) := by
  intro U hU b hb A hA x
  show q.toFun _ x = formMap 1 _ (q.toFun A x)
  rcases le_or_gt (W.time x) 0 with hx | hx
  · have h1 (B : M → FormSpace) : q.toFun B x = 0 :=
      q.eq_zero fun h1 => (h.pos.trans_le (h.mem_Icc h1).1).not_ge hx
    rw [h1, h1, map_zero]
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
  have ht : 0 < ε k * p.1 := ((W.endAt k).mem_source_map _).1 hp
  have hu := slice_mem (hG k) hU ht
  obtain ⟨c, hc⟩ := (N k).bundle.exists_isTurn (hG' k hu)
  have h1 := hτ k _ hu c hc p.1 _ ((W.toEnd k).isConnection_slice hA ht) p.2
  refine (h.apply_map (hb.isConnection_carry.2 hA) k ht p.2).trans
    (.trans ?_ (congrArg (formMap 1 _) (h.apply_map hA k ht p.2)).symm)
  rw [slice_carry hb ht hc A, h1]
  refine PiLp.ext fun i => .trans ?_ (formMap_one_apply (U ((W.endAt k).map p)).symm _ i).symm
  exact Fin.cases (map_zero (U ((W.endAt k).map p)).symm).symm
    (fun i => formMap_one_apply (U ((W.endAt k).map p)).symm _ i) i

/-- **Multiples of a weight** are added to given data. -/
theorem exists_family [T2Space M] {Q : Family F Unit} (hQ : Q.IsCylindrical W) :
    ∃ P : Family F ℝ, P.IsCylindrical W ∧ (∀ l, P.metric l = Q.metric ()) ∧
      (∀ l A, F.IsConnection A → P.term l A = Q.term () A + l • q.toFun A) ∧
        ∀ C, Q.IsWithin C → {x | R ≤ W.time x} ⊆ C → P.IsWithin C := by
  obtain ⟨q', hq's, hq'm, hq', hq'C⟩ := h.isWithin.exists_forall_isWithin
    (isClosed_le continuous_const W.isEndSystem.contMDiff.continuous)
  obtain ⟨L, hL, hqL⟩ := h.hasCompactDomain
  obtain ⟨r, hr, hr'⟩ := hQ.exists_isLocalOver
  have h0 {f g : M → ℝ≥0∞} {x : M} (hfg : f x = g x) : {x | R ≤ W.time x}.indicator f x =
      {x | R ≤ W.time x}.indicator g x := by simp only [indicator, hfg]
  let P : Family F ℝ :=
    { metric := fun _ => Q.metric ()
      isSmoothFamily_metric := MetricFrame.isSmoothFamily_const _
      core := Q.core ∪ {x | W.time x ≤ R'}
      isCompact_core := Q.isCompact_core.union (W.isEndSystem.isCompact_le R')
      metric_eq_one := fun _ x hx => Q.metric_eq_one () fun h => hx (.inl h)
      fixedTerm := Q.fixedTerm
      Index := Option Q.Index
      localTerm := fun m => m.elim q' Q.localTerm
      hasCompactDomain := by
        rintro (_ | m)
        · refine ⟨L, hL, fun f g hfg => ?_⟩
          show q'.majorant.toFun f = q'.majorant.toFun g
          rw [hq'm, hq'm, hqL _ _ fun x hx => h0 (hfg hx)]
        · exact Q.hasCompactDomain m
      support_subset := by
        rintro (_ | m)
        · exact fun x hx => .inr (h.mem_Icc (hq's ▸ hx)).2
        · exact (Q.support_subset m).trans subset_union_left
      coefficient := fun m l => m.elim l fun m => Q.coefficient m ()
      contDiff_coefficient := by
        rintro (_ | m)
        · exact contDiff_id
        · exact contDiff_const }
  refine ⟨P, ⟨fun _ => hQ.isStraight (), hQ.isAdapted, r, hr, ?_⟩, fun _ => rfl, fun l A hA => ?_,
    fun C hC hRC => ⟨hC.fixedTerm, ?_⟩⟩
  · rintro (_ | m)
    · intro f g x hfg
      show q'.majorant.toFun f x = q'.majorant.toFun g x
      rw [hq'm, hq'm]
      exact h0 (h.isLocalOver _ _ x fun y hy => h0 (hfg y (congrArg (max r) hy)))
    · exact hr' m
  · funext x
    show _ + ∑ m : Option Q.Index, _ = _ + _ + l • q.toFun A x
    rw [Fintype.sum_option, ← hq' A hA, add_assoc, add_comm (∑ m, _)]
    rfl
  · rintro (_ | m)
    · exact hq'C C hRC
    · exact hC.localTerm m

end IsWeight

end FurtherProofs.Orbifold.QuaternionBundle.Ends
