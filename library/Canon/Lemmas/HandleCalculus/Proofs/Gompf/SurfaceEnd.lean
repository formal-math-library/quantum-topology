/-
A surface mapped to a disc, one to one over a collar of its boundary.
-/
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.PlanarType
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A surface over a disc

Let a compact connected space be mapped to the closed unit disc, one to one over the part outside a
smaller disc.  The part over the smaller disc is connected, and if it is a surface with one boundary
circle then the space is one of the same genus.

## Main results

* `HandleCalculus.Gompf.isConnected_preimage_disc`: the part over the smaller disc.
* `HandleCalculus.Gompf.isOfType_of_disc`: the type.
-/

open Set Function Topology Metric

noncomputable section

namespace HandleCalculus.Gompf

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {ν : X → EuclideanSpace ℝ (Fin 2)}
  {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {R : ℝ}

/-- **The part over the smaller disc is connected.** -/
theorem isConnected_preimage_disc [ConnectedSpace X] (hν : Continuous ν) (hd : IsOpenEmbedding d)
    (hR : 0 < R) (hex : ∀ x, R ≤ ‖x‖ → ∃ z, ν z = d x)
    (hi : InjOn ν {z | ν z ∉ d '' ball 0 R}) : IsConnected (ν ⁻¹' range d) := by
  obtain ⟨z₀⟩ : Nonempty X := inferInstance
  have hK : IsCompact {z | ν z ∉ d '' ball 0 R} :=
    ((hd.isOpenMap _ isOpen_ball).isClosed_compl.preimage hν).isCompact
  have hZ : ∀ x, R ≤ ‖x‖ → d x ∉ d '' ball 0 R := fun x hx h => by
    rw [hd.injective.mem_set_image, mem_ball_zero_iff] at h
    exact h.not_ge hx
  -- the part over the ring
  have hC : IsConnected (ν ⁻¹' (d '' {x | R ≤ ‖x‖})) := by
    have h1 : IsConnected {x : EuclideanSpace ℝ (Fin 2) | R ≤ ‖x‖} := by
      convert (isConnected_compl_singleton_of_one_lt_rank (by simp [← Module.finrank_eq_rank])
        0).image (fun x : EuclideanSpace ℝ (Fin 2) => max (R / ‖x‖) 1 • x)
          (((continuousOn_const.div continuous_norm.continuousOn fun x hx =>
            norm_ne_zero_iff.2 hx).sup continuousOn_const).smul continuousOn_id)
      ext x
      constructor
      · intro hx
        refine ⟨x, norm_pos_iff.1 (hR.trans_le hx), ?_⟩
        show max (R / ‖x‖) 1 • x = x
        rw [max_eq_right ((div_le_one (hR.trans_le hx)).2 hx), one_smul]
      · rintro ⟨x, hx, rfl⟩
        show R ≤ ‖max (R / ‖x‖) 1 • x‖
        rw [norm_smul, Real.norm_of_nonneg (le_max_of_le_right zero_le_one),
          ← div_le_iff₀ (norm_pos_iff.2 hx)]
        exact le_max_left _ _
    convert h1.image (invFunOn ν {z | ν z ∉ d '' ball 0 R} ∘ d)
      ((Jordan.continuousOn_invFunOn hK hν.continuousOn hi).comp hd.continuous.continuousOn fun x hx => by
        obtain ⟨z, hz⟩ := hex x hx
        exact ⟨z, by rw [mem_ofPred_eq, hz]; exact hZ x hx, hz⟩)
    ext z
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨x, hx, ?_⟩
      rw [comp_apply, h]
      exact hi.leftInvOn_invFunOn (show ν z ∉ _ from h ▸ hZ x hx)
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz⟩ := hex x hx
      exact ⟨x, hx, (invFunOn_eq ⟨z, by rw [mem_ofPred_eq, hz]; exact hZ x hx, hz⟩).symm⟩
  have hCO : ν ⁻¹' (d '' {x | R ≤ ‖x‖}) ⊆ ν ⁻¹' range d := preimage_mono (image_subset_range _ _)
  obtain ⟨c, hc⟩ := hC.nonempty
  refine ⟨⟨c, hCO hc⟩, isPreconnected_iff_subset_of_disjoint.2 ?_⟩
  have hO : IsOpen (ν ⁻¹' range d) := hd.isOpen_range.preimage hν
  -- an open part which contains the part over the ring is all
  have key : ∀ u v, IsOpen u → IsOpen v → ν ⁻¹' range d ⊆ u ∪ v → ν ⁻¹' range d ∩ (u ∩ v) = ∅ →
      ν ⁻¹' (d '' {x | R ≤ ‖x‖}) ⊆ u → ν ⁻¹' range d ⊆ u := fun u v hu hv huv h0 hCu => by
    have h1 : ∀ z, ν z ∈ range d → ν z ∉ d '' closedBall 0 R → z ∈ u := by
      rintro z ⟨x, hx⟩ h
      refine hCu ⟨x, not_lt.1 fun h' => h ⟨x, mem_closedBall_zero_iff.2 h'.le, hx⟩, hx⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ
      (ν ⁻¹' range d ∩ u ∪ {z | ν z ∉ d '' closedBall 0 R}) (ν ⁻¹' range d ∩ v)
      ((hO.inter hu).union ((((isCompact_closedBall _ _).image
        hd.continuous).isClosed.isOpen_compl).preimage hν)) (hO.inter hv) (fun z _ => by
        by_cases hz : ν z ∈ range d
        · exact (huv hz).imp (fun h => .inl ⟨hz, h⟩) fun h => ⟨hz, h⟩
        · exact .inl (.inr fun h => hz (image_subset_range _ _ h))) (by
        refine eq_empty_of_forall_notMem ?_
        rintro z ⟨-, ⟨-, h⟩ | h, h2, h3⟩
        · exact h0.subset ⟨h2, h, h3⟩
        · exact h0.subset ⟨h2, h1 z h2 h, h3⟩) with h | h
    · intro z hz
      exact (h (mem_univ z)).elim And.right (h1 z hz)
    · exact (h0.subset ⟨hCO hc, hCu hc, (h (mem_univ c)).2⟩).elim
  intro u v hu hv huv h0
  rcases isPreconnected_iff_subset_of_disjoint.1 hC.isPreconnected u v hu hv (hCO.trans huv)
    (subset_eq_empty (inter_subset_inter_left _ hCO) h0) with h | h
  · exact .inl (key u v hu hv huv h0 h)
  · exact .inr (key v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ h0) h)

/-- **A surface with a collar.** -/
theorem isOfType_of_disc [T2Space X] [Nonempty X] (hν : Continuous ν) (hν1 : ∀ z, ‖ν z‖ ≤ 1)
    (hd : IsOpenEmbedding d) (hd1 : ∀ x, ‖d x‖ < 1) (hR : 0 < R)
    (hex : ∀ x, ‖x‖ ≤ 1 → x ∉ d '' ball 0 R → ∃ z, ν z = x)
    (hi : InjOn ν {z | ν z ∉ d '' ball 0 R})
    (hp : ∀ z, ν z ∈ d '' sphere 0 R → Surface.IsPlanarAt z) {g : ℕ}
    (hA : Surface.IsOfType ↥(ν ⁻¹' (d '' closedBall 0 R)) g 1 0) : Surface.IsOfType X g 1 0 := by
  let A : Set X := ν ⁻¹' (d '' closedBall 0 R)
  let Z : Set X := {z | ν z ∉ d '' ball 0 R}
  have hK : IsCompact Z := ((hd.isOpenMap _ isOpen_ball).isClosed_compl.preimage hν).isCompact
  -- the part over the rest is an annulus
  let D : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x => d (R • x)
  have hDb : D 0 '' ball 0 1 = d '' ball 0 R := by
    show (d ∘ (R • ·)) '' ball 0 1 = _
    rw [image_comp, image_smul, smul_unitBall_of_pos hR]
  have hZ : Surface.IsOfType Z 0 2 0 := by
    have : CompactSpace Z := isCompact_iff_compactSpace.1 hK
    have h := Surface.isOfType_closedBall_diff_discs D (fun _ => hd.comp
      (Homeomorph.smulOfNeZero R hR.ne').isOpenEmbedding) (fun _ => by
        rintro _ ⟨x, -, rfl⟩
        exact mem_ball_zero_iff.2 (hd1 _)) fun i j hij => (hij (Subsingleton.elim i j)).elim
    rw [(iUnion_const _).trans hDb] at h
    let f : Z → ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ d '' ball 0 R) := fun z =>
      ⟨ν z, mem_closedBall_zero_iff.2 (hν1 z), z.2⟩
    have hf : Bijective f := by
      refine ⟨fun z w h => Subtype.ext (hi z.2 w.2 (congrArg Subtype.val h)), fun x => ?_⟩
      obtain ⟨z, hz⟩ := hex x (mem_closedBall_zero_iff.1 x.2.1) x.2.2
      exact ⟨⟨z, show ν z ∉ _ from hz ▸ x.2.2⟩, Subtype.ext hz⟩
    have hfc : Continuous (Equiv.ofBijective f hf) :=
      (hν.comp continuous_subtype_val).subtype_mk _
    exact h.of_homeomorph hfc.homeoOfEquivCompactToT2.symm
  -- the two parts meet in a circle
  let P : Circle → EuclideanSpace ℝ (Fin 2) := fun u => R • Surface.circlePlane u
  have hP : ∀ u, ‖P u‖ = R := fun u => by
    rw [norm_smul, Surface.norm_circlePlane, mul_one, Real.norm_of_nonneg hR.le]
  have hPs : ∀ x, ‖x‖ = R → ∃ u, P u = x := fun x hx => by
    obtain ⟨u, hu⟩ := Surface.range_circlePlane.superset (mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, hx, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_cancel₀ hR.ne'] :
        ‖R⁻¹ • x‖ = 1))
    exact ⟨u, by rw [show P u = R • Surface.circlePlane u from rfl, hu, smul_inv_smul₀ hR.ne']⟩
  have hPZ : ∀ u, d (P u) ∉ d '' ball 0 R := fun u h => by
    rw [hd.injective.mem_set_image, mem_ball_zero_iff, hP] at h
    exact lt_irrefl _ h
  have hνZ : ∀ x, ‖x‖ ≤ 1 → x ∉ d '' ball 0 R → x ∈ ν '' Z := fun x hx hxd => by
    obtain ⟨z, rfl⟩ := hex x hx hxd
    exact ⟨z, hxd, rfl⟩
  let γ : Circle → X := fun u => invFunOn ν Z (d (P u))
  have hγν : ∀ u, ν (γ u) = d (P u) := fun u => invFunOn_eq (hνZ _ (hd1 _).le (hPZ u))
  have hγ : Continuous γ := (Jordan.continuousOn_invFunOn hK hν.continuousOn hi).comp_continuous
    (hd.continuous.comp (Surface.continuous_circlePlane.const_smul R))
      fun u => hνZ _ (hd1 _).le (hPZ u)
  have hγi : Injective γ := fun u v h => by
    have h1 := congrArg ν h
    rw [hγν, hγν] at h1
    exact Surface.injective_circlePlane (smul_right_injective _ hR.ne' (hd.injective h1))
  have hAZ : A ∩ Z = range γ := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, hxz⟩, hz⟩
      obtain ⟨u, rfl⟩ := hPs x ((mem_closedBall_zero_iff.1 hx).antisymm (not_lt.1 fun h =>
        hz ⟨x, mem_ball_zero_iff.2 h, hxz⟩))
      exact ⟨u, by rw [show γ u = invFunOn ν Z (d (P u)) from rfl, hxz]; exact
        hi.leftInvOn_invFunOn hz⟩
    · rintro ⟨u, rfl⟩
      exact ⟨⟨P u, mem_closedBall_zero_iff.2 (hP u).le, (hγν u).symm⟩, by
        rw [show Z = {z | ν z ∉ d '' ball 0 R} from rfl, mem_ofPred_eq, hγν]
        exact hPZ u⟩
  have hun : A ∪ Z = univ := eq_univ_of_forall fun z => by
    by_cases h : ν z ∈ d '' ball 0 R
    · exact .inl (image_mono ball_subset_closedBall h)
    · exact .inr h
  have hun' : Z ∪ A = univ := union_comm Z A ▸ hun
  have hpu : ∀ (B : Set X) (hB : B = univ) (z : B), (z : X) ∈ range γ → Surface.IsPlanarAt z := by
    rintro B hB z ⟨u, hu⟩
    exact .comap (hB ▸ isOpen_univ).isOpenEmbedding_subtypeVal
      (hp z ⟨P u, mem_sphere_zero_iff_norm.2 (hP u), (hu ▸ hγν u).symm⟩)
  have h := hA.union_of_inter_eq_range (n₁ := 0) (n₂ := 1) hZ hγ hγi hAZ
    (fun z hz => hZ.not_isPlanarAt_of_union hγ hγi hAZ hz (hpu _ hun _ hz))
    fun z hz => hA.not_isPlanarAt_of_union hγ hγi (inter_comm A Z ▸ hAZ) hz (hpu _ hun' _ hz)
  exact h.of_homeomorph ((Homeomorph.setCongr hun).trans (Homeomorph.Set.univ X))

end HandleCalculus.Gompf
