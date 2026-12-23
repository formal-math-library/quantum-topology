/-
The relative Chern number of a holomorphic curve by its critical points and the turns at its ends.
-/
import Canon.Lemmas.EmbeddedContact.Index.ChernNumber
import Canon.Lemmas.FloerApplications.Taubes.Frames.ContactWedge
import Canon.Lemmas.FloerApplications.Taubes.Regularity.EndFrames
import Canon.Lemmas.FloerApplications.Taubes.Regularity.TangentPlanes
import Canon.Lemmas.FloerApplications.Taubes.Surface.FieldTurns
import Canon.Lemmas.FloerApplications.Taubes.Surface.SmoothField

/-!
# The relative Chern number by critical points

A section along a holomorphic curve that is nowhere tangent to it and the derivative of the curve
along a vector field without zeros make a section of the contact planes.  It vanishes at the
critical points of the curve alone, with their multiplicities, and its turns at the punctures are
those of the section and of the vector field.

## Main result

* `FarFloer.Taubes.IsTransverseFrame.exists_eq_sum_sub`
-/

universe u

open BorderedFloer.Strips.Adjunction Complex EmbeddedContact Filter HeegaardFloer Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ}
  {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- The normal part of a vector at a point where the tangent plane of the curve is the complex line
of `t`. -/
theorem normalPart_eq_sub (hα : IsContactForm o α) {z : v.Domain}
    (hz : v.IsHolomorphicAt α J.1 z) {t : ℝ × Space} {c : ℂ} (hc : c ≠ 0)
    (h : curveDeriv v z 1 = complexLine α J.1 (v.map z).2 t c) (w : ℝ × Space) :
    normalPart α J.1 v z w =
      w - complexLine α J.1 (v.map z).2 t (quotientMap α J.1 (v.map z).2 t w) := by
  rw [normalPart_apply hα J.2 hz one_ne_zero, h, quotientMap_complexLine_left hα J.2,
    complexLine_complexLine hα J.2, mul_comm, mul_inv_cancel_left₀ hc]

/-- **The relative Chern number of a curve** with a transverse section. -/
theorem IsTransverseFrame.exists_eq_sum_sub [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hv : IsTransverseFrame α J.1 v σ l e X T A)
    {ψ : (x : M) → TangentSpace (𝓡 3) x} {k : v.Domain → ℤ} (hψ : IsEndFrame α J.1 v σ ψ)
    (hk : ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p, e z = complexLine α J.1 (v.map z).2
      (normalPart α J.1 v z (0, ψ (v.map z).2)) (endTurn v p (σ p) (k p) z)) {c : ℤ}
    (hc : HasRelativeChernNumber α ψ v c) {Z : Finset v.Domain}
    (hZ : ↑Z = v.interior \ immersedPart v) :
    ∃ m : v.Domain → ℕ, (∀ z ∈ Z, 0 < m z) ∧
      c = ∑ z ∈ Z, (m z : ℤ) - ∑ p ∈ v.punctures, (σ p : ℤ) * (k p + l p) := by
  classical
  have hJ := J.2
  have : T2Space v.Domain := hv.isCurve.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.isCurve.2.2.2.1
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain :=
    HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  have ho : IsOpen v.interior := isOpen_punctured
  have hs := hv.isCurve.2.2.2.2.1
  have hol := hv.isCurve.2.2.2.2.2.1
  let d (z : v.Domain) : ℝ × Space := curveDeriv v z (X z)
  have hd : IsSmoothAlong v d v.interior :=
    isSmoothAlong_curveDeriv ho hs hv.isSurfaceField.contMDiffOn
  let w (z : v.Domain) : ℝ × Space := contactWedge α J.1 (v.map z).2 (e z) (d z)
  have hw : IsSmoothAlong v w v.interior := hv.isSmoothAlong.contactWedge hα hJ ho hd
  have hw0 (z : v.Domain) : (w z).1 = 0 ∧ contactCovector α (v.map z).2 (w z).2 = 0 := by
    have h := reebPart_contactWedge hα hJ (v.map z).2 (e z) (d z)
    rw [reebPart_apply] at h
    exact ⟨by simpa using congrArg re h, by simpa using congrArg im h⟩
  have hX0 (z) (hz : z ∈ immersedPart v) : d z ≠ 0 := fun h =>
    hv.isSurfaceField.ne_zero z hz.1 (hz.2 (h.trans (map_zero _).symm))
  -- the section has no zeros where the curve is an immersion
  have h0 (z) (hz : z ∈ immersedPart v) : (w z).2 ≠ 0 := fun h => by
    obtain ⟨a, ha⟩ := exists_eq_complexLine hα hJ _ _ _ (hX0 z hz) (Prod.ext (hw0 z).1 h)
    refine hv.normalPart_ne_zero z hz ?_
    rw [ha, normalPart_apply hα hJ (hol z hz.1) (hv.isSurfaceField.ne_zero z hz.1),
      quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ (hX0 z hz), mul_one, sub_self]
  -- the order at a critical point
  have hcrit (z₀) (hz₀ : z₀ ∈ Z) : ∃ m : ℕ, 0 < m ∧
      EmbeddedContact.HasSectionOrder α J.1 (fun z => (v.map z).2) (fun z => (w z).2) z₀ m := by
    have hz₀' : z₀ ∈ v.interior \ immersedPart v := hZ ▸ Finset.mem_coe.2 hz₀
    obtain ⟨t, U, m, hU, hzU, ht, htd⟩ := exists_curveDeriv_eq hα hv.isCurve hz₀'.1
    have hsrc := mem_chart_source ℂ z₀
    refine ⟨m, Nat.pos_of_ne_zero fun hm => hz₀'.2 ⟨hz₀'.1, ?_⟩, ?_⟩
    · refine injective_curveDeriv hα (hol z₀ hz₀'.1) fun h => ?_
      obtain ⟨b, hb0, hb⟩ := exists_hasMFDerivAt_chart hsrc
      have h1 := congrArg (quotientMap α J.1 (v.map z₀).2 (t z₀))
        (((htd z₀ hzU).2 1).symm.trans (congrArg (fun L => L 1) h))
      rw [quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ (htd z₀ hzU).1, mul_one, hm,
        pow_zero, one_mul, hb.mfderiv] at h1
      exact mul_ne_zero hb0 one_ne_zero (h1.trans (map_zero _))
    obtain ⟨φ, hφk, hφ0, hφ⟩ := exists_localFrame hα hJ (v.map z₀).2
    refine ⟨φ, fun y hy => ⟨hφk y, hy ▸ hφ0⟩, .of_forall hφk,
      hφ.contMDiffAt ((chartAt _ _).open_source.mem_nhds (mem_chart_source _ _)), ?_⟩
    have hUv := hU.inter ho
    let y (z : v.Domain) : ℝ × Space := contactWedge α J.1 (v.map z).2 (e z) (t z)
    have ht' := ht.mono (inter_subset_left (t := v.interior))
    have he' := hv.isSmoothAlong.mono (inter_subset_right (s := U))
    have hy : IsSmoothAlong v y (U ∩ v.interior) := he'.contactWedge hα hJ hUv ht'
    have hyk (z : v.Domain) : (y z).1 = 0 ∧ contactCovector α (v.map z).2 (y z).2 = 0 := by
      have h := reebPart_contactWedge hα hJ (v.map z).2 (e z) (t z)
      rw [reebPart_apply] at h
      exact ⟨by simpa using congrArg re h, by simpa using congrArg im h⟩
    have hy0 : (y z₀).2 ≠ 0 := fun h => by
      obtain ⟨b, hb⟩ := exists_eq_complexLine hα hJ _ _ _ (htd z₀ hzU).1 (Prod.ext (hyk z₀).1 h)
      let N (z : v.Domain) : ℝ × Space :=
        e z - complexLine α J.1 (v.map z).2 (t z) (quotientMap α J.1 (v.map z).2 (t z) (e z))
      have hN : IsSmoothAlong v N (U ∩ v.interior) :=
        (he'.add hUv ((ht'.complexLine hα hJ hUv (ht'.contMDiffOn_quotientMap hα hJ hUv
          (fun z hz => (htd z hz.1).1) he')).smul hUv (contMDiffOn_const (c := (-1 : ℝ))))).congr
            fun z _ => by rw [neg_one_smul, ← sub_eq_add_neg]
      have hN0 : N z₀ = 0 := by
        simp only [N]
        rw [hb, quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ (htd z₀ hzU).1, mul_one,
          sub_self]
      obtain ⟨-, r, hr, hrz⟩ := hv.isPullbackAt z₀ hz₀'
      have h1 := Real.continuous_sqrt.continuousAt.comp ((hN.contMDiffOn_metricForm hα hJ hUv
        hN).continuousOn.continuousAt (hUv.mem_nhds ⟨hzU, hz₀'.1⟩))
      have h2 : Real.sqrt (metricForm α J.1 (v.map z₀).2 (N z₀) (N z₀)) < r := by
        rw [hN0, map_zero, Real.sqrt_zero]
        exact hr
      have := Parametrisation.neBot_nhdsNE z₀
      obtain ⟨z, ⟨⟨h3, h4⟩, h5⟩, h6, h7⟩ := ((hrz.and (nhdsWithin_le_nhds (h1.eventually_lt_const
        h2))).and (self_mem_nhdsWithin (s := {z₀}ᶜ)) |>.and (nhdsWithin_le_nhds (inter_mem
          (hUv.mem_nhds ⟨hzU, hz₀'.1⟩) ((chartAt ℂ z₀).open_source.mem_nhds hsrc)))).exists
      obtain ⟨b, hb0, hb⟩ := exists_hasMFDerivAt_chart h7
      have h8 : (chartAt ℂ z₀ z - chartAt ℂ z₀ z₀) ^ m * (b * 1) ≠ 0 := mul_ne_zero
        (pow_ne_zero _ (sub_ne_zero.2 fun h => h5 ((chartAt ℂ z₀).injOn h7 hsrc h)))
          (mul_ne_zero hb0 one_ne_zero)
      have h9 := (htd z h6.1).2 1
      rw [hb.mfderiv] at h9
      rw [normalPart_eq_sub hα (hol z h6.2) h8 h9] at h3
      exact h4.not_ge h3
    have hmap (z) (hz : z ∈ v.interior) : ContinuousAt (fun z => (v.map z).2) z :=
      continuous_snd.continuousAt.comp (hs.continuousOn.continuousAt (ho.mem_nhds hz))
    have hφs : ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun z => (⟨(v.map z).2, φ (v.map z).2⟩ :
        TangentBundle (𝓡 3) M)) z := by
      filter_upwards [(hmap z₀ hz₀'.1).eventually_mem ((chartAt (EuclideanSpace ℝ (Fin 3))
        (v.map z₀).2).open_source.mem_nhds (mem_chart_source _ _)), ho.mem_nhds hz₀'.1] with z h1 h2
      exact ContinuousAt.comp (f := fun z => (v.map z).2) (hφ.continuousOn.continuousAt
        ((chartAt _ _).open_source.mem_nhds h1)) (hmap z h2)
    have hG : ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun z => frameCoord α J.1 φ (v.map z).2 (y z).2) z := by
      filter_upwards [hφs, eventually_ne_zero hφs.self_of_nhds hφ0, hUv.mem_nhds ⟨hzU, hz₀'.1⟩]
        with z h1 h2 h3
      exact continuousWithinAt_univ _ _ |>.1 (continuousWithinAt_frameCoord
        (f := fun z => (v.map z).2) hα hJ h1.continuousWithinAt (hy.2.continuousOn.continuousAt
          (hUv.mem_nhds h3)).continuousWithinAt ⟨hφk _, h2⟩)
    have hsymm := (chartAt ℂ z₀).tendsto_symm hsrc
    have hch : ∀ᶠ ζ in 𝓝 (chartAt ℂ z₀ z₀), ContinuousAt (fun ζ => fieldInChart v X z₀ ζ *
        frameCoord α J.1 φ (v.map ((chartAt ℂ z₀).symm ζ)).2 (y ((chartAt ℂ z₀).symm ζ)).2) ζ := by
      have h1 : IsOpen ((chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior) :=
        (chartAt ℂ z₀).symm.isOpen_inter_preimage ho
      filter_upwards [hsymm.eventually hG, h1.mem_nhds ⟨mem_chart_target ℂ z₀, by
        simpa using hz₀'.1⟩] with ζ h2 h3
      exact ((hv.isSurfaceField.contDiffOn z₀).continuousOn.continuousAt (h1.mem_nhds h3)).mul
        (h2.comp (f := (chartAt ℂ z₀).symm) ((chartAt ℂ z₀).continuousAt_symm h3.1))
    have hcoord (z) (hz : z ∈ U ∩ v.interior) (hz' : z ∈ (chartAt ℂ z₀).source) :
        frameCoord α J.1 φ (v.map z).2 (w z).2 = (chartAt ℂ z₀ z - chartAt ℂ z₀ z₀) ^ m *
          (fieldInChart v X z₀ (chartAt ℂ z₀ z) * frameCoord α J.1 φ (v.map z).2 (y z).2) := by
      have h1 (w : ℝ × Space) (hw : w.1 = 0) : (0, w.2) = w := Prod.ext hw.symm rfl
      rw [frameCoord_eq_quotientMap hα hJ (hφk _), frameCoord_eq_quotientMap hα hJ (hφk _),
        h1 _ (hw0 z).1, h1 _ (hyk z).1]
      have h2 : w z = complexLine α J.1 (v.map z).2 (y z) ((chartAt ℂ z₀ z - chartAt ℂ z₀ z₀) ^ m *
          fieldInChart v X z₀ (chartAt ℂ z₀ z)) := by
        simp only [w, y, d]
        rw [(htd z hz.1).2, contactWedge_complexLine hα hJ, fieldInChart,
          (chartAt ℂ z₀).left_inv hz']
      rw [h2, quotientMap_complexLine hα hJ, mul_assoc]
    have h1 : fieldInChart v X z₀ (chartAt ℂ z₀ z₀) * frameCoord α J.1 φ
        (v.map ((chartAt ℂ z₀).symm (chartAt ℂ z₀ z₀))).2
          (y ((chartAt ℂ z₀).symm (chartAt ℂ z₀ z₀))).2 ≠ 0 := by
      rw [(chartAt ℂ z₀).left_inv hsrc]
      refine mul_ne_zero (fun h => ?_) (frameCoord_ne_zero hα hJ ⟨hφk _, hφ0⟩
        ((contactCovector_apply _ _).symm.trans (hyk z₀).2) hy0)
      have h4 := div_eq_fieldInChart (X := X) (X' := X) hsrc
      rw [h, div_zero, div_self (hv.isSurfaceField.ne_zero z₀ hz₀'.1)] at h4
      exact one_ne_zero h4
    simpa using ((hasOrder_sub_pow (chartAt ℂ z₀ z₀) m).mul (hasOrder_zero_of_ne hch h1)).congr (by
      filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ z₀).open_target.mem_nhds
        (mem_chart_target ℂ z₀)), nhdsWithin_le_nhds (hsymm.eventually
          (hUv.mem_nhds ⟨hzU, hz₀'.1⟩))] with ζ h2 h3
      have h4 := hcoord _ h3 ((chartAt ℂ z₀).map_target h2)
      rwa [(chartAt ℂ z₀).right_inv h2] at h4)
  -- the turns at a puncture
  have hend (p) (hp : p ∈ v.punctures) : HasOrder (fun ζ => frameCoord α J.1 ψ
      (v.map ((chartAt ℂ p).symm ζ)).2 (w ((chartAt ℂ p).symm ζ)).2) (chartAt ℂ p p)
        (-(σ p * (k p + l p))) := by
    obtain ⟨C, n, hC, hC1⟩ := hψ.exists_isEnd p hp
    obtain ⟨θ, T, Ψ, K, U, R, hT, hU⟩ := exists_isEndLift_of_isEnd hα hn hJ hv.isCurve hC
    have h1 := hU.tendsto_height hs hv.isSurfaceField hp
    have hC0 : IsFrameOn α ψ C := fun y hy => ⟨hψ.contact_apply y, fun h0 => by
      have h2 := hC1 y hy
      rw [ContinuousAlternatingMap.map_coord_zero _ 0 h0] at h2
      exact zero_ne_one h2⟩
    have hψ1 := eventually_section_ne_zero hα hJ hψ.contMDiff hψ.contact_apply hC hC0
    have hi := eventually_mem_interior p
    have hmap : ContinuousOn (fun z => (v.map z).2) v.interior :=
      continuous_snd.comp_continuousOn hs.continuousOn
    refine (hasOrder_endTurn (v := v) (p := p) (σ p) (k p + l p)).of_re_div_pos ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ p).open_target.mem_nhds
        (mem_chart_target ℂ p)), (tendsto_chartAt_symm p).eventually (hi.and hψ1)] with ζ h2 h3
      refine ContinuousAt.comp (f := (chartAt ℂ p).symm) (g := fun z => frameCoord α J.1 ψ
        (v.map z).2 (w z).2) ?_ ((chartAt ℂ p).continuousAt_symm h2)
      exact continuousWithinAt_univ _ _ |>.1 (continuousWithinAt_frameCoord
        (f := fun z => (v.map z).2) hα hJ (ContinuousAt.comp (f := fun z => (v.map z).2)
          hψ.contMDiff.continuous.continuousAt (hmap.continuousAt
            (ho.mem_nhds h3.1))).continuousWithinAt (hw.2.continuousOn.continuousAt
              (ho.mem_nhds h3.1)).continuousWithinAt ⟨hψ.contact_apply _, h3.2⟩)
    · refine (tendsto_chartAt_symm p).eventually (p := fun z => 0 < (frameCoord α J.1 ψ (v.map z).2
        (w z).2 / endTurn v p (σ p) (k p + l p) z).re) ?_
      filter_upwards [hi, hψ1, hk p hp, h1.eventually ((isOpen_lt continuous_const
        continuous_re).mem_nhds (show 0 < ((T : ℂ)).re from hT))] with z h2 h3 h4 h5
      have h6 : frameCoord α J.1 ψ (v.map z).2 (w z).2 = endTurn v p (σ p) (k p) z *
          (v.heightDeriv z (X z) - I * v.heightDeriv z (I * X z)) := by
        simp only [w, d]
        rw [h4]
        exact frameCoord_contactWedge hα hJ (hol z h2) (hv.isSurfaceField.ne_zero z h2)
          (hψ.contact_apply _) h3 _
      have h7 : endTurn v p (σ p) (k p + l p) z =
          endTurn v p (σ p) (k p) z * endTurn v p (σ p) (l p) z := by
        rw [endTurn, endTurn, endTurn, ← exp_add]
        congr 1
        push_cast
        ring
      rw [h6, h7, mul_div_mul_left _ _ (show endTurn v p (σ p) (k p) z ≠ 0 from exp_ne_zero _)]
      exact h5
  choose! m hm hmo using hcrit
  have hZv (z) (hz : z ∈ Z) : z ∉ v.punctures :=
    (hZ ▸ Finset.mem_coe.2 hz : z ∈ v.interior \ immersedPart v).1
  have h := hc.eq_sum hα hJ (s := fun z => (w z).2) (Z := Z) (hZ ▸ sdiff_subset)
    (hw.2.continuousOn.mono sdiff_subset)
    (fun z _ => (contactCovector_apply _ _).symm.trans (hw0 z).2)
    (fun z hz => h0 z (by_contra fun h => hz.2 (hZ ▸ ⟨hz.1, h⟩)))
    (n := fun z => if z ∈ v.punctures then -(σ z * (k z + l z)) else m z) (fun z hz => ?_)
    fun p hp => ?_
  · refine ⟨m, hm, h.trans ?_⟩
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.sum_congr rfl fun z hz => if_neg
      (hZv z hz), Finset.sum_congr (g := fun z => -((σ z : ℤ) * (k z + l z))) rfl
        fun z hz => if_pos hz]
  · rw [if_neg (hZv z hz)]
    exact hmo z hz
  · rw [if_pos hp]
    exact hend p hp

end FarFloer.Taubes
