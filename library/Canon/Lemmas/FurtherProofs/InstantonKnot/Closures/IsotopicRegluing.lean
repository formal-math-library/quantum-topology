/-
Regluing a space along a surface after isotopic maps.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Regluing
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# Regluing after isotopic maps

A space cut along the middle of a collar can be glued again after isotopic homeomorphisms of the
surface.  The results are homeomorphic: the isotopy is spread over a part of the collar.

## Main results

* `InstantonKnot.IsReglued.exists_homeomorph`: the results are homeomorphic;
* `InstantonKnot.IsReglued.exists_isReglued`: both gluings exist if one does.
-/

open Set Topology

namespace FurtherProofs.InstantonKnot

variable {S Y Z W : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

/-- An isotopy between two homeomorphisms of a compact space is spread over the product with the
line. -/
private theorem exists_homeomorph_prod [CompactSpace S] [T2Space S] {φ ψ : S ≃ₜ S}
    {H : C(unitInterval × S, S)} (h0 : ∀ p, H (0, p) = φ p) (h1 : ∀ p, H (1, p) = ψ p)
    (hH : ∀ t, Function.Bijective fun p => H (t, p)) :
    ∃ κ : S × ℝ ≃ₜ S × ℝ, (∀ p t, (κ (p, t)).2 = t) ∧ (∀ p, ∀ t ≤ 0, κ (p, t) = (p, t)) ∧
      (∀ p, ∀ t ≥ 1, κ (φ p, t) = (ψ p, t)) ∧
        ∀ p t, κ (φ p, t) = (H (projIcc 0 1 zero_le_one t, p), t) := by
  have hbij : Function.Bijective fun a : unitInterval × S => (a.1, H a) := by
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · obtain ⟨s, p⟩ := a
      obtain ⟨t, q⟩ := b
      obtain ⟨rfl, hpq⟩ := Prod.ext_iff.1 hab
      rw [(hH s).1 hpq]
    · obtain ⟨p, hp⟩ := (hH a.1).2 a.2
      exact ⟨(a.1, p), Prod.ext rfl hp⟩
  let K : unitInterval × S ≃ₜ unitInterval × S :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
      (continuous_fst.prodMk H.continuous)
  have hK : ∀ a, K a = (a.1, H a) := fun _ => rfl
  have hK' : ∀ a, (K.symm a).1 = a.1 := fun a => by
    conv_rhs => rw [← K.apply_symm_apply a, hK]
  let c : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hc : Continuous c := continuous_projIcc
  refine ⟨⟨⟨fun a => ((K (c a.2, φ.symm a.1)).2, a.2), fun a => (φ (K.symm (c a.2, a.1)).2, a.2),
    fun a => Prod.ext ?_ rfl, fun a => Prod.ext ?_ rfl⟩, ?_, ?_⟩, fun _ _ => rfl, fun p t ht => ?_,
    fun p t ht => ?_, fun p t => Prod.ext (by simp [hK, c]) rfl⟩
  · have : (c a.2, (K (c a.2, φ.symm a.1)).2) = K (c a.2, φ.symm a.1) := rfl
    simp only [this, K.symm_apply_apply, φ.apply_symm_apply]
  · have : (c a.2, (K.symm (c a.2, a.1)).2) = K.symm (c a.2, a.1) :=
      Prod.ext (hK' (c a.2, a.1)).symm rfl
    simp only [φ.symm_apply_apply, this, K.apply_symm_apply]
  · dsimp only
    fun_prop
  · dsimp only
    fun_prop
  · have : c t = 0 := projIcc_of_le_left _ ht
    exact Prod.ext (by simp [hK, this, h0]) rfl
  · have : c t = 1 := projIcc_of_right_le _ ht
    exact Prod.ext (by simp [hK, this, h1]) rfl

namespace IsReglued

variable {u : S × ℝ → Y} {v : S × ℝ → Z} {w : S × ℝ → W} {φ ψ : S ≃ₜ S} {Ψ : Y ≃ Z} {Φ : Y ≃ W}

/-- The part of the collar between two heights goes to the part between these heights. -/
private theorem apply_mem_image (h : IsReglued u v φ Ψ) {T : Set ℝ} {y : Y}
    (hy : y ∈ u '' (univ ×ˢ T)) : Ψ y ∈ v '' (univ ×ˢ T) := by
  obtain ⟨⟨p, t⟩, ht, rfl⟩ := hy
  obtain h' | h' := le_or_gt t 0
  · exact ⟨(p, t), ht, (h.apply_of_nonpos p t h').symm⟩
  · exact ⟨(φ p, t), ⟨trivial, ht.2⟩, (h.apply_of_pos p t h').symm⟩

private theorem apply_mem_range (h : IsReglued u v φ Ψ) {y : Y} (hy : y ∈ range u) :
    Ψ y ∈ range v := by
  rw [← image_univ, ← univ_prod_univ] at hy ⊢
  exact h.apply_mem_image hy

private theorem isClosed_image (h : IsReglued u v φ Ψ) (hc : IsClosed (u '' (univ ×ˢ Icc 0 1))) :
    IsClosed (v '' (univ ×ˢ Icc 0 1)) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
  have hz' : Ψ.symm z ∈ (u '' (univ ×ˢ Icc 0 1))ᶜ := fun h' =>
    hz (by simpa using h.apply_mem_image h')
  refine Filter.mem_of_superset (h.continuousAt_symm z ?_ (hc.isOpen_compl.mem_nhds hz'))
    fun z' h' h'' => h' (h.symm.apply_mem_image h'')
  rintro ⟨p, rfl⟩
  exact hz ⟨(p, 0), ⟨trivial, by simp⟩, rfl⟩

/-- The map given by `κ` on the collar and by the gluing maps elsewhere. -/
private theorem continuous_extend (h : IsReglued u v φ Ψ) (h' : IsReglued u w ψ Φ)
    (hc : IsClosed (u '' (univ ×ˢ Icc 0 1))) {κ : S × ℝ → S × ℝ} (hκ : Continuous κ)
    (h0 : ∀ p, ∀ t ≤ 0, κ (p, t) = (p, t)) (h1 : ∀ p, ∀ t ≥ 1, κ (φ p, t) = (ψ p, t)) :
    Continuous (Function.extend v (w ∘ κ) (Φ ∘ Ψ.symm)) := by
  have hv := h.isOpenEmbedding_target
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ range v
  · obtain ⟨a, rfl⟩ := hz
    rw [← hv.continuousAt_iff, Function.extend_comp hv.injective]
    exact (h'.isOpenEmbedding_target.continuous.comp hκ).continuousAt
  have hz' : Ψ.symm z ∉ range u := fun h' => hz (by simpa using h.apply_mem_range h')
  have hE : ContinuousAt (Φ ∘ Ψ.symm) z :=
    (h'.continuousAt _ fun ⟨p, hp⟩ => hz' ⟨_, hp⟩).comp
      (h.continuousAt_symm z fun ⟨p, hp⟩ => hz ⟨_, hp⟩)
  refine hE.congr ?_
  have hz'' : z ∈ (v '' (univ ×ˢ Icc 0 1))ᶜ := fun h' => hz (image_subset_range _ _ h')
  filter_upwards [(h.isClosed_image hc).isOpen_compl.mem_nhds hz''] with x hx
  by_cases hx' : ∃ a, v a = x
  · obtain ⟨⟨q, t⟩, rfl⟩ := hx'
    rw [hv.injective.extend_apply]
    obtain ht | ht := le_or_gt t 0
    · rw [Function.comp_apply, Function.comp_apply, h0 q t ht, ← h.apply_of_nonpos q t ht,
        Equiv.symm_apply_apply, h'.apply_of_nonpos q t ht]
    · have ht' : 1 ≤ t := le_of_not_gt fun h' => hx ⟨(q, t), ⟨trivial, ht.le, h'.le⟩, rfl⟩
      obtain ⟨p, rfl⟩ := φ.surjective q
      rw [Function.comp_apply, Function.comp_apply, h1 p t ht', ← h.apply_of_pos p t ht,
        Equiv.symm_apply_apply, h'.apply_of_pos p t ht]
  · rw [Function.extend_apply' _ _ _ hx']

private theorem leftInverse_extend (h : IsReglued u v φ Ψ) (h' : IsReglued u w ψ Φ)
    (κ : S × ℝ ≃ S × ℝ) : Function.LeftInverse (Function.extend w (v ∘ κ.symm) (Ψ ∘ Φ.symm))
      (Function.extend v (w ∘ κ) (Φ ∘ Ψ.symm)) := by
  intro z
  by_cases hz : ∃ a, v a = z
  · obtain ⟨a, rfl⟩ := hz
    rw [h.isOpenEmbedding_target.injective.extend_apply, Function.comp_apply,
      h'.isOpenEmbedding_target.injective.extend_apply, Function.comp_apply, κ.symm_apply_apply]
  · have hz' : ¬∃ a, w a = (Φ ∘ Ψ.symm) z := fun h'' =>
      hz (by simpa using h.apply_mem_range (h'.symm.apply_mem_range h''))
    rw [Function.extend_apply' _ _ _ hz, Function.extend_apply' _ _ _ hz']
    simp

/-- **Isotopic gluing maps give homeomorphic spaces.**  The homeomorphism follows the isotopy along
the collar. -/
theorem exists_homeomorph [CompactSpace S] [T2Space S] (h : IsReglued u v φ Ψ)
    (h' : IsReglued u w ψ Φ) (hc : IsClosed (u '' (univ ×ˢ Icc 0 1))) {H : C(unitInterval × S, S)}
    (h0 : ∀ p, H (0, p) = φ p) (h1 : ∀ p, H (1, p) = ψ p)
    (hH : ∀ t, Function.Bijective fun p => H (t, p)) :
    ∃ F : Z ≃ₜ W, (∀ p, ∀ t ≤ 0, F (v (p, t)) = w (p, t)) ∧
      (∀ p t, F (v (φ p, t)) = w (H (projIcc 0 1 zero_le_one t, p), t)) ∧
        ∀ y ∉ u '' (univ ×ˢ Ioo 0 1), F (Ψ y) = Φ y := by
  obtain ⟨κ, -, hκ0, hκ1, hκ⟩ := exists_homeomorph_prod h0 h1 hH
  have hv : ∀ a, Function.extend v (w ∘ κ) (Φ ∘ Ψ.symm) (v a) = w (κ a) :=
    h.isOpenEmbedding_target.injective.extend_apply _ _
  refine ⟨⟨⟨Function.extend v (w ∘ κ) (Φ ∘ Ψ.symm), Function.extend w (v ∘ κ.symm) (Ψ ∘ Φ.symm),
    h.leftInverse_extend h' κ.toEquiv, h'.leftInverse_extend h κ.toEquiv.symm⟩,
    h.continuous_extend h' hc κ.continuous hκ0 hκ1,
    h'.continuous_extend h hc κ.symm.continuous (fun p t ht => ?_) fun p t ht => ?_⟩,
    fun p t ht => ?_, fun p t => (hv _).trans (congrArg w (hκ p t)), fun y hy => ?_⟩
  · rw [κ.symm_apply_eq, hκ0 p t ht]
  · rw [κ.symm_apply_eq, hκ1 p t ht]
  · exact (hv _).trans (congrArg w (hκ0 p t ht))
  · by_cases hy' : ∃ a, u a = y
    · obtain ⟨⟨p, t⟩, rfl⟩ := hy'
      obtain ht | ht := le_or_gt t 0
      · rw [h.apply_of_nonpos p t ht, h'.apply_of_nonpos p t ht]
        exact (hv _).trans (congrArg w (hκ0 p t ht))
      · have ht' : 1 ≤ t := le_of_not_gt fun h' => hy ⟨(p, t), ⟨trivial, ht, h'⟩, rfl⟩
        rw [h.apply_of_pos p t ht, h'.apply_of_pos p t ht]
        exact (hv _).trans (congrArg w (hκ1 p t ht'))
    · have hy'' : ¬∃ a, v a = Ψ y := fun h'' => hy' (by simpa using h.symm.apply_mem_range h'')
      refine (Function.extend_apply' _ _ _ hy'').trans ?_
      simp

/-- In a collar the continuity of a gluing map off the middle is automatic. -/
private theorem continuousAt_of_ne (hu : IsOpenEmbedding u) (hv : Continuous v) (hφ : Continuous φ)
    {Ψ : Y → Z} (h0 : ∀ p, ∀ t ≤ 0, Ψ (u (p, t)) = v (p, t))
    (h1 : ∀ p, ∀ t > 0, Ψ (u (p, t)) = v (φ p, t)) {p : S} {t : ℝ} (ht : t ≠ 0) :
    ContinuousAt Ψ (u (p, t)) := by
  rw [← hu.continuousAt_iff]
  obtain ht | ht := lt_or_gt_of_ne ht
  · refine hv.continuousAt.congr ?_
    filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds ht] with a ha
    exact (h0 a.1 a.2 (le_of_lt ha)).symm
  · refine (hv.comp (hφ.prodMap continuous_id)).continuousAt.congr ?_
    filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds ht] with a ha
    exact (h1 a.1 a.2 ha).symm

/-- A space that is cut and glued again after `φ` is also glued again after every isotopic map. -/
theorem exists_isReglued [CompactSpace S] [T2Space S] (h : IsReglued u v φ Ψ)
    (hc : IsClosed (u '' (univ ×ˢ Icc 0 1))) {H : C(unitInterval × S, S)}
    (h0 : ∀ p, H (0, p) = ψ p) (h1 : ∀ p, H (1, p) = φ p)
    (hH : ∀ t, Function.Bijective fun p => H (t, p)) :
    ∃ (v' : S × ℝ → Z) (Ψ' : Y ≃ Z), IsReglued u v' ψ Ψ' ∧ (∀ p, ∀ t ≤ 0, v' (p, t) = v (p, t)) ∧
      (∀ p t, ∃ q, v' (p, t) = v (q, t)) ∧ ∀ y ∉ u '' (univ ×ˢ Ioo 0 1), Ψ' y = Ψ y := by
  classical
  obtain ⟨κ, hκ, hκ0, hκ1, -⟩ := exists_homeomorph_prod h0 h1 hH
  have hu := h.isOpenEmbedding_source
  have hv := h.isOpenEmbedding_target
  have hκ' : ∀ a t, a.2 = t → ((κ a).1, t) = κ a := fun a t ht =>
    Prod.ext rfl (by rw [← ht]; exact (hκ a.1 a.2).symm)
  have hκs : ∀ a t, a.2 = t → ((κ.symm a).1, t) = κ.symm a := fun a t ht => Prod.ext rfl (by
    rw [← ht]
    conv_lhs => rw [← κ.apply_symm_apply a]
    exact hκ _ _)
  let m : Equiv.Perm (S × ℝ) := {
    toFun := fun a => if a.2 ≤ 0 then a else (φ.symm (κ (ψ a.1, a.2)).1, a.2)
    invFun := fun a => if a.2 ≤ 0 then a else (ψ.symm (κ.symm (φ a.1, a.2)).1, a.2)
    left_inv := fun a => by
      by_cases ha : a.2 ≤ 0
      · simp [ha]
      · simp [ha, hκ' (ψ a.1, a.2) a.2 rfl]
    right_inv := fun a => by
      by_cases ha : a.2 ≤ 0
      · simp [ha]
      · simp [ha, hκs (φ a.1, a.2) a.2 rfl] }
  let E : Equiv.Perm Y := m.viaEmbedding ⟨u, hu.injective⟩
  have hE : ∀ a, E (u a) = u (m a) := m.viaEmbedding_apply ⟨u, hu.injective⟩
  have hE' : ∀ y ∉ range u, E y = y := fun y hy => m.viaEmbedding_apply_of_notMem _ _ hy
  have hneg : ∀ p, ∀ t ≤ 0, Ψ (E (u (p, t))) = v (κ (p, t)) := fun p t ht => by
    rw [hE, hκ0 p t ht, ← h.apply_of_nonpos p t ht]
    simp [m, ht]
  have hpos : ∀ p, ∀ t > 0, Ψ (E (u (p, t))) = v (κ (ψ p, t)) := fun p t ht => by
    rw [hE]
    simp only [m, Equiv.coe_fn_mk, not_le.2 ht, if_false]
    rw [h.apply_of_pos _ t ht, φ.apply_symm_apply, hκ' (ψ p, t) t rfl]
  have hoff : ∀ y ∉ u '' (univ ×ˢ Ioo 0 1), Ψ (E y) = Ψ y := fun y hy => by
    by_cases hy' : y ∈ range u
    · obtain ⟨⟨p, t⟩, rfl⟩ := hy'
      obtain ht | ht := le_or_gt t 0
      · rw [hneg p t ht, hκ0 p t ht, h.apply_of_nonpos p t ht]
      · have ht' : 1 ≤ t := le_of_not_gt fun h' => hy ⟨(p, t), ⟨trivial, ht, h'⟩, rfl⟩
        rw [hpos p t ht, hκ1 p t ht', h.apply_of_pos p t ht]
    · rw [hE' y hy']
  have hsub : u '' (univ ×ˢ Ioo 0 1) ⊆ u '' (univ ×ˢ Icc 0 1) :=
    image_mono (prod_mono_right Ioo_subset_Icc_self)
  refine ⟨v ∘ κ, E.trans Ψ, ⟨hu, hv.comp κ.isOpenEmbedding, hneg, hpos, fun y hy => ?_,
    fun z hz => ?_⟩, fun p t ht => congrArg v (hκ0 p t ht), fun p t => ⟨(κ (p, t)).1,
    congrArg v (hκ' (p, t) t rfl).symm⟩, hoff⟩
  · by_cases hy' : y ∈ range u
    · obtain ⟨⟨p, t⟩, rfl⟩ := hy'
      refine continuousAt_of_ne hu (hv.comp κ.isOpenEmbedding).continuous ψ.continuous hneg hpos ?_
      rintro rfl
      exact hy ⟨p, rfl⟩
    · refine (h.continuousAt y fun ⟨p, hp⟩ => hy' ⟨_, hp⟩).congr ?_
      filter_upwards [hc.isOpen_compl.mem_nhds fun h' => hy' (image_subset_range _ _ h')] with x hx
      exact (hoff x fun h' => hx (hsub h')).symm
  · by_cases hz' : z ∈ range v
    · obtain ⟨a, rfl⟩ := hz'
      obtain ⟨⟨p, t⟩, rfl⟩ := κ.surjective a
      refine continuousAt_of_ne (hv.comp κ.isOpenEmbedding) hu.continuous ψ.symm.continuous
        (fun p t ht => ?_) (fun p t ht => ?_) ?_
      · exact (E.trans Ψ).symm_apply_eq.2 (hneg p t ht).symm
      · exact (E.trans Ψ).symm_apply_eq.2 (by simpa using (hpos (ψ.symm p) t ht).symm)
      · rintro rfl
        exact hz ⟨p, rfl⟩
    · refine (h.continuousAt_symm z fun ⟨p, hp⟩ => hz' ⟨_, hp⟩).congr ?_
      filter_upwards [(h.isClosed_image hc).isOpen_compl.mem_nhds fun h' =>
        hz' (image_subset_range _ _ h')] with x hx
      refine ((E.trans Ψ).symm_apply_eq.2 ?_).symm
      refine ((hoff _ fun h' => hx ?_).trans (Ψ.apply_symm_apply x)).symm
      simpa using h.apply_mem_image (hsub h')

end IsReglued

end FurtherProofs.InstantonKnot
