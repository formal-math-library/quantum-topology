/-
Circle-valued maps of surfaces extend over manifolds with an end.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bordism.OpenSurgery.Proofs.CircleCut
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Filling.Proofs.Existence

/-!
# Maps of surfaces to the circle extend over manifolds with an end

A closed oriented surface with a smooth map to the circle has a filling.  A continuous map is
homotopic to a smooth one, and the homotopy can be run in the collar, so every continuous map of
a closed oriented surface to the circle extends over an open 3-manifold with the surface as end.

## Main results

* `BordismB.isEndExtendable_circle`: the extension.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherProofs.RationalSurgery.BordismB

open _root_.BordismB
open FurtherProofs.RationalSurgery

/-- **Every map of a closed oriented surface to the circle extends over a manifold with the
surface as end.** -/
theorem isEndExtendable_circle (F : ClosedOrientedManifold 2) (u : C(F.carrier, Circle)) :
    IsEndExtendable u := by
  classical
  obtain ⟨u₀, hu₀, ⟨H⟩⟩ := u.exists_contMDiff_circle_homotopic (I := 𝓡 2)
  obtain ⟨C⟩ := Knot.CassonGordon.CircleFilling.nonempty F.orientation (u := u₀) hu₀
  -- the time of the homotopy, `0` from `1` on and `1` up to `0`
  let θ : ℝ → unitInterval := fun t => projIcc 0 1 zero_le_one t
  have hθ : ∀ t : ℝ, 1 ≤ t → θ t = 1 := fun t ht => projIcc_of_right_le _ ht
  have hθ0 : ∀ t : ℝ, t ≤ 0 → θ t = 0 := fun t ht => projIcc_of_le_left _ ht
  -- the extension, which follows the homotopy on the collar
  let v : C.space → Circle := fun x =>
    extend C.collar (fun q : ℝ × F.carrier => H.symm (θ q.1, q.2)) C.map x
  have hvc : ∀ q, v (C.collar q) = H.symm (θ q.1, q.2) := fun q =>
    C.isOpenEmbedding_collar.injective.extend_apply _ _ q
  have hvout : ∀ x, x ∉ C.collar '' (Ici 0 ×ˢ univ) → v x = C.map x := by
    intro x hx
    by_cases hx' : x ∈ range C.collar
    · obtain ⟨q, rfl⟩ := hx'
      have hq : q.1 < 0 := not_le.1 fun h => hx ⟨q, ⟨h, mem_univ _⟩, rfl⟩
      rw [hvc, hθ0 _ hq.le, C.map_collar]
      exact H.symm.apply_zero _
    · exact extend_apply' _ _ _ fun ⟨q, hq⟩ => hx' ⟨q, hq⟩
  have hv : Continuous v := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ range C.collar
    · obtain ⟨q, rfl⟩ := hx
      refine (C.isOpenEmbedding_collar.continuousAt_iff (x := q)).1 ?_
      rw [show v ∘ C.collar = fun q : ℝ × F.carrier => H.symm (θ q.1, q.2) from funext hvc]
      exact (H.symm.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
        continuous_snd)).continuousAt
    · refine C.contMDiff_map.continuous.continuousAt.congr ?_
      filter_upwards [(C.isClosed_collar 0).isOpen_compl.mem_nhds
        (show x ∉ C.collar '' (Ici 0 ×ˢ univ) from fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩)] with y hy
      exact (hvout y hy).symm
  -- the end, parametrised by the times from `1` on
  let e : ℝ × F.carrier → C.space := fun p => C.collar (Real.exp p.1 + 1, p.2)
  have hs : ∀ t : ℝ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => Real.exp t + 1) t ∧
      Manifold.lineOrientation.PreservesAt Manifold.lineOrientation
        (fun t => Real.exp t + 1) t := fun t => by
    refine ⟨?_, Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
      ((Real.hasDerivAt_exp t).add_const 1) (Real.exp_pos t) _⟩
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => (Real.contDiff_exp.add contDiff_const).contMDiff y) ?_
    rw [mfderiv_eq_fderiv, ((Real.hasDerivAt_exp t).add_const 1).hasFDerivAt.fderiv]
    have hb : Bijective fun u : ℝ => u * Real.exp t :=
      ⟨fun _ _ h => mul_right_cancel₀ (Real.exp_ne_zero t) h,
        fun u => ⟨u / _, div_mul_cancel₀ u (Real.exp_ne_zero t)⟩⟩
    exact hb
  have hsd : ∀ p : ℝ × F.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2))
      (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (Prod.map (fun t => Real.exp t + 1) id) p := fun p =>
    (hs p.1).1.prodMap ((Diffeomorph.refl (𝓡 2) F.carrier ∞).isLocalDiffeomorph p.2)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 + 1))) C.space := C.chartedSpace
  have : IsManifold (𝓡 (2 + 1)) ∞ C.space := C.isManifold
  refine ⟨C.space, inferInstance, C.chartedSpace, C.isManifold, inferInstance, ?_, C.orientation,
    e, ⟨v, hv⟩, fun p q h => ?_, fun p => ?_, fun p => ?_, fun a => ?_, ?_, fun p => ?_⟩
  · have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) C.space
    exact sigmaCompactSpace_of_locallyCompact_secondCountable
  · have h' := C.isOpenEmbedding_collar.injective h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    exact Prod.ext (Real.exp_injective (add_right_cancel h1)) h2
  · exact IsLocalDiffeomorphAt.comp (𝓡 3) C.space (hsd p) (C.isLocalDiffeomorph_collar _)
  · refine Manifold.Orientation.PreservesAt.comp (g := C.collar)
      (f := Prod.map (fun t => Real.exp t + 1) id)
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 C.preserves_collar _)
      ((hs p.1).2.prodMap (Manifold.Orientation.preservesAt_id F.orientation p.2)
        ((hs p.1).1.mdifferentiableAt (by simp)) mdifferentiableAt_id)
      ((C.isLocalDiffeomorph_collar _).mdifferentiableAt (by simp))
      ((hsd p).mdifferentiableAt (by simp))
  · have : e '' {p | a ≤ p.1} = C.collar '' (Ici (Real.exp a + 1) ×ˢ univ) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, ⟨add_le_add (Real.exp_le_exp.2 hp) le_rfl, mem_univ _⟩, rfl⟩
      · rintro ⟨⟨s, y⟩, ⟨hs', -⟩, rfl⟩
        have hs0 : Real.exp a ≤ s - 1 := le_sub_iff_add_le.2 hs'
        have hpos : 0 < s - 1 := (Real.exp_pos a).trans_le hs0
        refine ⟨(Real.log (s - 1), y), (Real.le_log_iff_exp_le hpos).2 hs0, ?_⟩
        show C.collar (Real.exp (Real.log (s - 1)) + 1, y) = C.collar (s, y)
        rw [Real.exp_log hpos, sub_add_cancel]
    rw [this]
    exact C.isClosed_collar _
  · have : e '' {p | 0 < p.1} = C.collar '' (Ioi 2 ×ˢ univ) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨_, ⟨?_, mem_univ _⟩, rfl⟩
        show (2 : ℝ) < Real.exp p.1 + 1
        linarith [Real.one_lt_exp_iff.2 (show (0 : ℝ) < p.1 from hp)]
      · rintro ⟨⟨s, y⟩, ⟨hs', -⟩, rfl⟩
        have h1 : (2 : ℝ) < s := hs'
        refine ⟨(Real.log (s - 1), y), Real.log_pos (by linarith), ?_⟩
        show C.collar (Real.exp (Real.log (s - 1)) + 1, y) = C.collar (s, y)
        rw [Real.exp_log (by linarith), sub_add_cancel]
    rw [this]
    exact C.isCompact_core 2
  · show v (C.collar _) = u p.2
    rw [hvc, hθ _ (by linarith [Real.exp_pos p.1])]
    exact H.symm.apply_one _

end FurtherProofs.RationalSurgery.BordismB
