/-
The components of the trace of a merge.
-/
import Canon.Lemmas.Lasagna.Twist.Proofs.Saddle.Trace
import Canon.Lemmas.Lasagna.Twist.Saddle.Merge
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The components of the trace of a merge

After a merge what is in the chart lies on one component of the link, and a component of the link
off the chart has for trace a cone which the rest of the trace avoids.  So no component of the
trace meets two components of the last link.

## Main results

* `Lasagna.Saddle.mem_connectedComponentIn_of_merge`: the components.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter
open Lasagna.LevelSheet (Slice lift)
open Lasagna.SphereLink

noncomputable section

namespace Lasagna.Saddle

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

variable {K K' : SphereLink} {q : Slice → S3} {V : Set Slice} {r : ℝ} {G : ℝ × ℂ → ℝ}

/-- The components of a link are open in it. -/
theorem exists_isOpen_inter_component (L : SphereLink) {p : S3} (hp : p ∈ L.carrier) :
    ∃ O : Set S3, IsOpen O ∧ O ∩ L.carrier = connectedComponentIn L.carrier p := by
  obtain ⟨n, ⟨e⟩⟩ := L.exists_homeomorph_carrier
  have : LocallyConnectedSpace Circle :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have : LocallyConnectedSpace L.carrier := e.symm.locallyConnectedSpace
  obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1
    (isOpen_connectedComponent (x := (⟨p, hp⟩ : L.carrier)))
  refine ⟨O, hO, ?_⟩
  rw [connectedComponentIn_eq_image hp, ← hOC, Subtype.image_preimage_coe, inter_comm]

/-- A component of the last link off the chart keeps the component of the trace through it. -/
theorem mem_component_of_disjoint (h : IsLevelMove q V G K K') (hr : 0 < r) (hr1 : r < 1)
    {p p' : S3} (hp : p ∈ K'.carrier)
    (hpV : Disjoint (connectedComponentIn K'.carrier p) (q '' V))
    (hc : (p' : E4) ∈
      connectedComponentIn (traceCarrier K q V r (traceFn r G)) (p : E4)) :
    p' ∈ connectedComponentIn K'.carrier p := by
  set C := traceCarrier K q V r (traceFn r G)
  set P := connectedComponentIn K'.carrier p
  obtain ⟨D, hDc, hDV, hD⟩ := h.stationary
  obtain ⟨O, hO, hOP⟩ := exists_isOpen_inter_component K' hp
  -- the moving points keep away from the component
  have hqD : IsCompact ((fun w : ℂ => q (w, 0)) '' D) :=
    hDc.image_of_continuousOn (h.contMDiffOn.continuousOn.comp (by fun_prop) fun w hw => hDV w hw)
  set N : Set S3 := O \ (fun w : ℂ => q (w, 0)) '' D
  have hN : IsOpen N := hO.sdiff hqD.isClosed
  have hPN : P ⊆ N := fun z hz => by
    refine ⟨(hOP.symm.subset hz).1, ?_⟩
    rintro ⟨w, hw, rfl⟩
    exact hpV.ne_of_mem hz (mem_image_of_mem q (hDV w hw)) rfl
  have hkey : ∀ (z : S3) (t : ℝ), t ∈ Icc r 1 → t • (z : E4) ∈ C → z ∈ N → z ∈ P := by
    intro z t ht hx hz
    refine hOP.subset ⟨hz.1, ?_⟩
    rcases hx with ⟨z', hz', hzV, t', ht', e⟩ | ⟨⟨w, t'⟩, ⟨hw, ht', h0⟩, e⟩
    · obtain ⟨-, rfl⟩ := smul_coe_inj (hr.trans_le ht.1) (hr.trans_le ht'.1) e
      exact (carrier_iff_off (fun v hv => ⟨(h.mem_iff v hv).1.symm, (h.mem_iff v hv).2.symm⟩)
        hzV).2 hz'
    · simp only [LevelSheet.lift_apply, coneChart_lift] at e
      obtain ⟨-, rfl⟩ := smul_coe_inj (hr.trans_le ht'.1) (hr.trans_le ht.1) e
      have hwD : w ∉ D := fun hwD => hz.2 ⟨w, hwD, rfl⟩
      refine (h.target.mem_carrier _ hw).2 ⟨rfl, ?_⟩
      rw [(h.eq_of_stationary hD hwD hw (profile_mem_Icc t') h0).self_of_nhds 1
        ⟨zero_le_one, le_rfl⟩]
      exact h0
  -- the directions of the component of the trace
  have hne : ∀ x ∈ C, ‖x‖ ≠ 0 := fun x hx => by
    obtain ⟨z, t, ht, rfl⟩ := exists_smul_of_mem_traceCarrier hx
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, norm_ne_zero_iff]
    exact (hr.trans_le ht.1).ne'
  let dir : connectedComponentIn C (p : E4) → S3 := fun x =>
    ⟨‖(x : E4)‖⁻¹ • (x : E4), mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (hne _ (connectedComponentIn_subset _ _ x.2))])⟩
  have hdir : Continuous dir :=
    ((continuous_subtype_val.norm.inv₀ fun x =>
      hne _ (connectedComponentIn_subset _ _ x.2)).smul continuous_subtype_val).subtype_mk _
  have hdir' : ∀ (x : connectedComponentIn C (p : E4)) (z : S3) (t : ℝ), 0 < t →
      (x : E4) = t • (z : E4) → dir x = z := fun x z t ht e => by
    refine Subtype.ext ?_
    show ‖(x : E4)‖⁻¹ • (x : E4) = z
    rw [e, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht.le,
      inv_smul_smul₀ ht.ne']
  have hclosed : IsClosed P := by
    obtain ⟨n, ⟨e⟩⟩ := K'.exists_homeomorph_carrier
    have hK : IsClosed K'.carrier :=
      (isCompact_iff_compactSpace.2 e.compactSpace).isClosed
    have hpre := isClosed_connectedComponent (x := (⟨p, hp⟩ : K'.carrier))
    rw [show P = Subtype.val '' connectedComponent (⟨p, hp⟩ : K'.carrier) from
      connectedComponentIn_eq_image hp]
    exact hK.isClosedEmbedding_subtypeVal.isClosedMap _ hpre
  have hclopen : IsClopen (dir ⁻¹' P) := by
    refine ⟨hclosed.preimage hdir, ?_⟩
    have e : dir ⁻¹' P = dir ⁻¹' N := by
      refine Subset.antisymm (preimage_mono hPN) fun x hx => ?_
      obtain ⟨z, t, ht, he⟩ :=
        exists_smul_of_mem_traceCarrier (connectedComponentIn_subset _ _ x.2)
      rw [mem_preimage, hdir' x z t (hr.trans_le ht.1) he] at hx ⊢
      exact hkey z t ht (he ▸ connectedComponentIn_subset _ _ x.2) hx
    exact e ▸ hN.preimage hdir
  have hpC : (p : E4) ∈ C := by
    have := (smul_mem_trace_upper h hr hr1 (p := p) ⟨hr1.le, le_rfl⟩ (by linarith)).2 hp
    rwa [one_smul] at this
  have : PreconnectedSpace (connectedComponentIn C (p : E4)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
  have huniv := hclopen.eq_univ ⟨⟨p, _root_.mem_connectedComponentIn hpC⟩, by
    rw [mem_preimage, hdir' _ p 1 one_pos (one_smul ℝ _).symm]
    exact _root_.mem_connectedComponentIn hp⟩
  have := huniv.ge (mem_univ ⟨p', hc⟩)
  rwa [mem_preimage, hdir' _ p' 1 one_pos (one_smul ℝ _).symm] at this

/-- **The components of the trace of a merge.**  None meets two components of the last link. -/
theorem mem_connectedComponentIn_of_merge (h : IsMergeMove q V G K K') (hr : 0 < r) (hr1 : r < 1) :
    ∀ p ∈ K'.carrier, ∀ p' ∈ K'.carrier,
      (p' : E4) ∈ connectedComponentIn (traceCarrier K q V r (traceFn r G)) (p : E4) →
        p' ∈ connectedComponentIn K'.carrier p := by
  intro p hp p' hp' hc
  by_cases hd : Disjoint (connectedComponentIn K'.carrier p) (q '' V)
  · exact mem_component_of_disjoint h.isLevelMove hr hr1 hp hd hc
  by_cases hd' : Disjoint (connectedComponentIn K'.carrier p') (q '' V)
  · have hc' : (p : E4) ∈
        connectedComponentIn (traceCarrier K q V r (traceFn r G)) (p' : E4) := by
      rw [← connectedComponentIn_eq hc]
      exact _root_.mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hc⟩)
    rw [← connectedComponentIn_eq (mem_component_of_disjoint h.isLevelMove hr hr1 hp' hd' hc')]
    exact _root_.mem_connectedComponentIn hp'
  -- both components meet the connected part in the chart
  set Z : Set S3 := (fun w : ℂ => q (w, 0)) '' {w : ℂ | ((w, 0) : Slice) ∈ V ∧ G (1, w) = 0}
  have hZ : IsPreconnected Z :=
    h.connected.image _ (h.isLevelMove.contMDiffOn.continuousOn.comp (by fun_prop) fun w hw => hw.1)
  have hZK : Z ⊆ K'.carrier := by
    rintro _ ⟨w, hw, rfl⟩
    exact (h.isLevelMove.target.mem_carrier _ hw.1).2 ⟨rfl, hw.2⟩
  have hmeet : ∀ a : S3, ¬ Disjoint (connectedComponentIn K'.carrier a) (q '' V) →
      ∃ z ∈ Z, connectedComponentIn K'.carrier a = connectedComponentIn K'.carrier z :=
    fun a ha => by
    obtain ⟨z, hz, ⟨w, t⟩, hw, rfl⟩ := not_disjoint_iff.1 ha
    obtain ⟨ht, h0⟩ :=
      (h.isLevelMove.target.mem_carrier _ hw).1 (connectedComponentIn_subset _ _ hz)
    obtain rfl : t = 0 := ht
    exact ⟨_, ⟨w, ⟨hw, h0⟩, rfl⟩, connectedComponentIn_eq hz⟩
  obtain ⟨z, hz, e⟩ := hmeet p hd
  obtain ⟨z', hz', e'⟩ := hmeet p' hd'
  rw [e, connectedComponentIn_eq (hZ.subset_connectedComponentIn hz hZK hz'), ← e']
  exact _root_.mem_connectedComponentIn hp'

end Lasagna.Saddle

end
