import Canon.Lemmas.HigherFusion.Ribbon.CurveClass
import Canon.Lemmas.Tangle.ProductWords

/-!
# Cutting a framed curve into two boxes

A framed curve that crosses a horizontal plane with the standard framing has as class the
composite of the classes of the parts below and above it, and one that keeps away from a vertical
plane has as class the tensor product of the classes of the parts to the left and to the right of
it.  The parts are parametrised with one smooth framing on space, so that the framed tangles
stack without further isotopy.

## Main results

* `HigherFusion.Ribbon.IsCurveClass.eq_comp`: cutting at a height.
* `HigherFusion.Ribbon.IsCurveClass.eq_tensor`: cutting at a width.
-/

open Set Filter Topology Function Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {S C : Set EuclideanThree} {W H : ℝ} {v ν : EuclideanThree → EuclideanThree}
  {a b c a' b' : List Bool}

/-- A tangent field restricts to the part of the curve in an open set. -/
theorem IsTangentField.inter_isOpen (hv : IsTangentField S v) {U : Set EuclideanThree}
    (hU : IsOpen U) : IsTangentField (S ∩ U) v :=
  ⟨hv.1.mono inter_subset_left, fun x hx => by
    obtain ⟨hv0, k, F, hk, hF, hFv⟩ := hv.2 x hx.1
    exact ⟨hv0, k, F, hk, hF.congr_inter hU hx.2 (by rw [inter_assoc, inter_self]), hFv⟩⟩

/-- A tangent field of a translated curve. -/
theorem IsTangentField.translate (hv : IsTangentField S v) (e : EuclideanThree) :
    IsTangentField ((· + e) ⁻¹' S) fun x => v (x + e) := by
  refine ⟨hv.1.comp (continuous_add_const e).continuousOn fun _ h => h, fun x hx => ?_⟩
  obtain ⟨hv0, k, F, hk, ⟨hFs, hsurj, U, hU, hxU, hMU⟩, hFv⟩ := hv.2 _ hx
  have hd : fderiv ℝ (fun y => F (y + e)) x = fderiv ℝ F (x + e) := fderiv_comp_add_right e
  refine ⟨hv0, k, fun y => F (y + e), hk, ⟨hFs.comp (contDiff_id.add contDiff_const),
    hd ▸ hsurj, (· + e) ⁻¹' U, hU.preimage (continuous_add_const e), hxU, ?_⟩, hd ▸ hFv⟩
  rw [← preimage_inter, hMU]
  rfl

/-- Vectors close to a nowhere tangent field on a compact set are nowhere tangent. -/
theorem exists_tangent_margin {Q : Set EuclideanThree} (hQ : IsCompact Q) (hv : ContinuousOn v Q)
    (hν : ContinuousOn ν Q) (hv0 : ∀ x ∈ Q, v x ≠ 0) (hn : ∀ x ∈ Q, ∀ t : ℝ, ν x ≠ t • v x) :
    ∃ δ > 0, ∀ x ∈ Q, ∀ u ∈ ball (ν x) δ, ∀ t : ℝ, u ≠ t • v x := by
  obtain ⟨δ, hδ, hδG⟩ := (hQ.image_of_continuousOn
    (hv.prodMk hν)).exists_cthickening_subset_open
    (isOpen_normalSet (w := fun q : EuclideanThree => q) continuous_id)
    (image_subset_iff.2 fun p hp => (mem_normalSet (hv0 p hp)).2 (hn p hp))
  refine ⟨δ, hδ, fun x hx u hu =>
    (mem_normalSet (w := fun q : EuclideanThree => q) (hv0 x hx)).1 (hδG ?_)⟩
  refine mem_cthickening_of_dist_le (v x, u) (v x, ν x) δ _ ⟨x, hx, rfl⟩ ?_
  rw [Prod.dist_eq, dist_self, max_le_iff]
  exact ⟨hδ.le, (mem_ball.1 hu).le⟩

namespace IsPresentation

variable {m n : ℕ} {T : FramedTangleB m n}

/-- The part of the curve in the slab is compact. -/
theorem isCompact (h : IsPresentation T S W H v ν) : IsCompact (S ∩ height ⁻¹' Icc 0 H) := by
  have hc := (T.toTangleB.isCompact_carrier).image toBox.symm.continuous
  rwa [h.carrier_eq, ← image_comp, show (toBox.symm : _ → EuclideanThree) ∘ toBox = id from
    funext toBox.symm_apply_apply, image_id] at hc

/-- The oriented image is given by the tangent field. -/
theorem orientedCarrier_eq (h : IsPresentation T S W H v ν) (hv : IsTangentField S v) :
    T.orientedCarrier =
      {q | ∃ x ∈ S ∩ height ⁻¹' Icc 0 H, ∃ r : ℝ, 0 < r ∧
        q = (toBox x, r • toBox (v x))} := by
  ext q
  constructor
  · rintro (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩)
    · obtain ⟨r, hr, e⟩ := h.arc_velocity hv i ht
      exact ⟨_, h.arc_mem i ht, k * r, mul_pos hk hr,
        by rw [toBox.apply_symm_apply, e, smul_smul]⟩
    · obtain ⟨r, hr, e⟩ := h.circle_velocity hv j t
      exact ⟨_, h.circle_mem j t, k * r, mul_pos hk hr,
        by rw [toBox.apply_symm_apply, e, smul_smul]⟩
  · rintro ⟨x, hx, r, hr, rfl⟩
    have hm : toBox x ∈ T.carrier := h.carrier_eq ▸ mem_image_of_mem _ hx
    rcases hm with hm | hm
    · obtain ⟨i, t, ht, e'⟩ := mem_iUnion.1 hm
      obtain ⟨s, hs, e⟩ := h.arc_velocity hv i ht
      refine .inl ⟨i, t, ht, r / s, div_pos hr hs, ?_⟩
      rw [e, e', toBox.symm_apply_apply, smul_smul, div_mul_cancel₀ _ hs.ne']
    · obtain ⟨j, t, e'⟩ := mem_iUnion.1 hm
      obtain ⟨s, hs, e⟩ := h.circle_velocity hv j t
      refine .inr ⟨j, t, r / s, div_pos hr hs, ?_⟩
      rw [e, e', toBox.symm_apply_apply, smul_smul, div_mul_cancel₀ _ hs.ne']

/-- A smooth field on space close to the normal field is a framing of a presentation. -/
theorem exists_reframe (h : IsPresentation T S W H v ν) (hv : IsTangentField S v)
    {η : EuclideanThree → EuclideanThree} (hη : ContDiff ℝ ∞ η)
    (hend : ∀ x ∈ S, height x = 0 ∨ height x = H → η x = endVector) {δ : ℝ}
    (hball : ∀ x ∈ S ∩ height ⁻¹' Icc 0 H, η x ∈ ball (ν x) δ ∧
      ∀ u ∈ ball (ν x) δ, ∀ t : ℝ, u ≠ t • v x) :
    ∃ T' : FramedTangleB m n, IsPresentation T' S W H v ν ∧
      T'.framing = (fun x => (toBox x, toBox (η x))) '' (S ∩ height ⁻¹' Icc 0 H) := by
  have key : ∀ {x d : EuclideanThree} {w : ℝ × ℝ × ℝ} {r : ℝ}, x ∈ S ∩ height ⁻¹' Icc 0 H →
      w = r • toBox (v x) → d ∈ ball (ν x) δ → ∀ t : ℝ, toBox d ≠ t • w := by
    intro x d w r hx hw hd t e
    refine (hball x hx).2 d hd (t * r) (toBox.injective ?_)
    rw [e, hw, smul_smul, map_smul]
  have hseg : ∀ {x : EuclideanThree} {u : ℝ × ℝ × ℝ}, x ∈ S ∩ height ⁻¹' Icc 0 H →
      u ∈ segment ℝ (toBox (ν x)) (toBox (η x)) → ∃ d ∈ ball (ν x) δ, toBox d = u := by
    intro x u hx hu
    obtain ⟨p, hp, rfl⟩ := (image_segment ℝ
      (toBox : EuclideanThree →ₗ[ℝ] ℝ × ℝ × ℝ).toAffineMap _ _).symm.subset hu
    exact ⟨p, (convex_ball _ _).segment_subset
      (mem_ball_self (dist_nonneg.trans_lt (mem_ball.1 (hball x hx).1))) (hball x hx).1 hp, rfl⟩
  have hface : ∀ e : Fin m × Bool, toBox (η (toBox.symm (T.endPoint e))) = (0, -1, 0) := fun e =>
    (congrArg toBox (hend _ (h.endPoint_mem e).1 (h.endPoint_mem e).2)).trans toBox_endVector
  let T' : FramedTangleB m n :=
    { T.toTangleB with
      arcFrame := fun i t => toBox (η (toBox.symm (T.arc i t)))
      circleFrame := fun j t => toBox (η (toBox.symm (T.circle j t)))
      arcFrame_not_tangent := fun i t ht k => by
        obtain ⟨r, -, e⟩ := h.arc_velocity hv i ht
        exact key (h.arc_mem i ht) e (hball _ (h.arc_mem i ht)).1 k
      arcFrame_zero := fun i => hface (i, false)
      arcFrame_one := fun i => hface (i, true)
      arcFrame_contDiff := fun i =>
        toBox.contDiff.comp (hη.comp (toBox.symm.contDiff.comp (T.arc_contDiff i)))
      circleFrame_not_tangent := fun j t k => by
        obtain ⟨r, -, e⟩ := h.circle_velocity hv j t
        exact key (h.circle_mem j t) e (hball _ (h.circle_mem j t)).1 k
      circleFrame_periodic := fun j t => by
        show toBox (η (toBox.symm (T.circle j (t + 1)))) = _
        rw [T.circle_periodic j t]
      circleFrame_contDiff := fun j =>
        toBox.contDiff.comp (hη.comp (toBox.symm.contDiff.comp (T.circle_contDiff j))) }
  refine ⟨T', ⟨h.width_eq, h.height_eq, h.carrier_eq, h.arc_forward, h.circle_forward,
    fun i t ht u hu k => ?_, fun j t u hu k => ?_⟩, ?_⟩
  · obtain ⟨d, hd, rfl⟩ := hseg (h.arc_mem i ht) hu
    obtain ⟨r, -, e⟩ := h.arc_velocity hv i ht
    exact key (h.arc_mem i ht) e hd k
  · obtain ⟨d, hd, rfl⟩ := hseg (h.circle_mem j t) hu
    obtain ⟨r, -, e⟩ := h.circle_velocity hv j t
    exact key (h.circle_mem j t) e hd k
  · ext q
    constructor
    · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
      · exact ⟨_, h.arc_mem i ht, Prod.ext (toBox.apply_symm_apply _) rfl⟩
      · exact ⟨_, h.circle_mem j t, Prod.ext (toBox.apply_symm_apply _) rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hm : toBox x ∈ T.carrier := h.carrier_eq ▸ mem_image_of_mem _ hx
      rcases hm with hm | hm
      · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hm
        exact .inl ⟨i, t, ht, Prod.ext e.symm (by
          show _ = toBox (η (toBox.symm (T.arc i t)))
          rw [e, toBox.symm_apply_apply])⟩
      · obtain ⟨j, t, e⟩ := mem_iUnion.1 hm
        exact .inr ⟨j, t, Prod.ext e.symm (by
          show _ = toBox (η (toBox.symm (T.circle j t)))
          rw [e, toBox.symm_apply_apply])⟩

end IsPresentation

/-- A smooth field on space that is close to the normal field and standard on a closed set. -/
theorem IsFramedCurve.exists_field (hS : IsFramedCurve S H v ν)
    (hQ : IsCompact (S ∩ height ⁻¹' Icc 0 H)) {B : Set EuclideanThree} (hB : IsClosed B)
    (hend : ∀ x ∈ S, height x ∈ Icc 0 H → x ∈ B → ν x = endVector) :
    ∃ (η : EuclideanThree → EuclideanThree) (δ : ℝ), ContDiff ℝ ∞ η ∧
      (∀ x ∈ S, height x ∈ Icc 0 H → x ∈ B → η x = endVector) ∧
      ∀ x ∈ S ∩ height ⁻¹' Icc 0 H, η x ∈ ball (ν x) δ ∧
        ∀ u ∈ ball (ν x) δ, ∀ t : ℝ, u ≠ t • v x := by
  obtain ⟨δ, hδ, hball⟩ := exists_tangent_margin hQ (hS.tangent.1.mono inter_subset_left)
    (hS.continuous.mono inter_subset_left) (fun x hx => (hS.tangent.2 x hx.1).1)
    fun x hx => hS.normal x hx.1 hx.2
  obtain ⟨η, hη, hηB, hηd⟩ := exists_smooth_approx hQ hB (hS.continuous.mono inter_subset_left)
    (e := fun _ => endVector) contDiff_const (fun x hx => hend x hx.1.1 hx.1.2 hx.2) hδ
  exact ⟨η, δ, hη, fun x hx hh hxB => hηB x ⟨⟨hx, hh⟩, hxB⟩,
    fun x hx => ⟨hηd x hx, hball x hx⟩⟩

namespace IsCurveClass

/-- **Cutting at a height.**  The class of a curve that crosses a horizontal plane with the
standard framing is the composite of the classes of the parts below and above it. -/
theorem eq_comp {H₁ H₂ : ℝ} (hC : IsFramedCurve C (H₁ + H₂) v ν)
    (hmid : ∀ x ∈ C, height x = H₂ → ν x = endVector ∧ height (v x) ≠ 0) {f : FramedHom a c}
    (hf : IsCurveClass C W (H₁ + H₂) v ν f) {g₂ : FramedHom a b}
    (h₂ : IsCurveClass C W H₂ v ν g₂) {g₁ : FramedHom b c}
    (h₁ : IsCurveClass ((· + toBox.symm (0, 0, H₂)) ⁻¹' C) W H₁
      (fun x => v (x + toBox.symm (0, 0, H₂))) (fun x => ν (x + toBox.symm (0, 0, H₂))) g₁) :
    f = FramedHom.comp g₂ g₁ := by
  set e := toBox.symm (0, 0, H₂)
  have he : toBox e = (0, 0, H₂) := toBox.apply_symm_apply _
  have hh : ∀ x, height (x + e) = height x + H₂ := fun x => by
    rw [map_add, ← toBox_snd_snd e, he]
  obtain ⟨m, n, T, hT, hfT⟩ := hf
  obtain ⟨m₂, n₂, T₂, hT₂, hgT₂⟩ := h₂
  obtain ⟨m₁, n₁, T₁, hT₁, hgT₁⟩ := h₁
  have p₁ : 0 < H₁ := hT₁.height_eq ▸ T₁.height_pos
  have p₂ : 0 < H₂ := hT₂.height_eq ▸ T₂.height_pos
  have hC₂ : IsFramedCurve C H₂ v ν := ⟨hC.tangent, hC.continuous,
    fun x hx hi => hC.normal x hx ⟨hi.1, by linarith [hi.2]⟩,
    fun x hx hi => hi.elim (fun h => hC.at_faces x hx (.inl h)) (hmid x hx)⟩
  have hC₁ : IsFramedCurve ((· + e) ⁻¹' C) H₁ (fun x => v (x + e)) fun x => ν (x + e) :=
    ⟨hC.tangent.translate e, hC.continuous.comp (continuous_add_const e).continuousOn fun _ h => h,
      fun x hx hi => hC.normal _ hx (by rw [hh]; constructor <;> linarith [hi.1, hi.2]),
      fun x hx hi => hi.elim (fun h => hmid _ hx (by rw [hh, h, zero_add]))
        fun h => hC.at_faces _ hx (.inr (by rw [hh, h]))⟩
  obtain ⟨η, δ, hη, hηB, hball⟩ := hC.exists_field hT.isCompact
    (B := height ⁻¹' {0, H₂, H₁ + H₂})
    (((((Set.finite_singleton _).insert _).insert _)).isClosed.preimage height.continuous)
    (fun x hx _ hB => by
      rcases hB with hB | hB | hB
      · exact (hC.at_faces x hx (.inl hB)).1
      · exact (hmid x hx hB).1
      · exact (hC.at_faces x hx (.inr hB)).1)
  obtain ⟨U, hU, hUf⟩ := hT.exists_reframe hC.tangent hη
    (fun x hx hi => hηB x hx (by rcases hi with h | h <;> rw [h] <;> constructor <;> linarith)
      (by rcases hi with h | h <;> simp [h])) hball
  obtain ⟨U₂, hU₂, hU₂f⟩ := hT₂.exists_reframe hC.tangent hη
    (fun x hx hi => hηB x hx (by rcases hi with h | h <;> rw [h] <;> constructor <;> linarith)
      (by rcases hi with h | h <;> simp [h]))
    fun x hx => hball x ⟨hx.1, hx.2.1, by linarith [show height x ≤ H₂ from hx.2.2]⟩
  obtain ⟨U₁, hU₁, hU₁f⟩ := hT₁.exists_reframe hC₁.tangent
    (η := fun x => η (x + e)) (hη.comp (contDiff_id.add contDiff_const))
    (fun x hx hi => hηB _ hx (by rw [hh]; rcases hi with h | h <;> rw [h] <;> constructor <;>
      linarith)
      (by rcases hi with h | h <;> simp [hh, h]))
    fun x hx => hball (x + e) ⟨hx.1, by
      rw [mem_preimage, hh]
      constructor <;> linarith [show 0 ≤ height x from hx.2.1, show height x ≤ H₁ from hx.2.2]⟩
  have hsplit : C ∩ height ⁻¹' Icc 0 (H₁ + H₂) =
      C ∩ height ⁻¹' Icc 0 H₂ ∪
        (· + e) '' ((· + e) ⁻¹' C ∩ height ⁻¹' Icc 0 H₁) := by
    ext x
    constructor
    · rintro ⟨hx, h0, h1⟩
      rcases le_or_gt (height x) H₂ with h | h
      · exact .inl ⟨hx, h0, h⟩
      · refine .inr ⟨x - e, ⟨?_, ?_, ?_⟩, sub_add_cancel x e⟩
        · rwa [mem_preimage, sub_add_cancel]
        all_goals
          have := hh (x - e)
          rw [sub_add_cancel] at this
          linarith
    · rintro (⟨hx, h0, h1⟩ | ⟨y, ⟨hy, h0, h1⟩, rfl⟩)
      · exact ⟨hx, h0, by linarith⟩
      · exact ⟨hy, by rw [mem_preimage, hh]; constructor <;> linarith⟩
  have hadd : ∀ x, toBox (x + e) = toBox x + (0, 0, H₂) := fun x => by rw [map_add, he]
  have hP : U₁.IsProduct U₂ U := by
    refine ⟨⟨hU₁.width_eq.trans hU₂.width_eq.symm, hU.width_eq.trans hU₂.width_eq.symm, ?_, ?_, ?_⟩,
      ?_⟩
    · rw [hU.height_eq, hU₁.height_eq, hU₂.height_eq]
    · intro x w
      rw [hU₁.orientedCarrier_eq hC₁.tangent, hU₂.orientedCarrier_eq hC.tangent, hU₂.height_eq]
      constructor
      · rintro ⟨y, ⟨hy, hy'⟩, r, hr, e'⟩
        obtain ⟨e1, e2⟩ := Prod.mk.inj e'
        have hy0 : height y = 0 := by rw [← toBox_snd_snd, ← e1]
        refine ⟨y + e, ⟨hy, ?_⟩, r, hr, Prod.ext ?_ e2⟩
        · rw [mem_preimage, hh, hy0]
          constructor <;> linarith
        · rw [hadd, ← e1]
          simp
      · rintro ⟨y, ⟨hy, hy'⟩, r, hr, e'⟩
        obtain ⟨e1, e2⟩ := Prod.mk.inj e'
        have hy0 : height y = H₂ := by rw [← toBox_snd_snd, ← e1]
        refine ⟨y - e, ⟨?_, ?_⟩, r, hr, Prod.ext ?_ (by rw [sub_add_cancel]; exact e2)⟩
        · rwa [mem_preimage, sub_add_cancel]
        · rw [mem_preimage, map_sub, hy0, ← toBox_snd_snd e, he]
          constructor <;> linarith
        · rw [map_sub, he, ← e1]
          simp
    · rw [hU.orientedCarrier_eq hC.tangent, hU₂.orientedCarrier_eq hC.tangent,
        hU₁.orientedCarrier_eq hC₁.tangent, hU₂.height_eq, hsplit]
      ext q
      simp only [mem_ofPred_eq, mem_union, mem_image]
      constructor
      · rintro ⟨x, hx | ⟨y, hy, rfl⟩, r, hr, rfl⟩
        · exact .inl ⟨x, hx, r, hr, rfl⟩
        · exact .inr ⟨_, ⟨y, hy, r, hr, rfl⟩, by rw [hadd]⟩
      · rintro (⟨x, hx, r, hr, rfl⟩ | ⟨_, ⟨y, hy, r, hr, rfl⟩, rfl⟩)
        · exact ⟨x, .inl hx, r, hr, rfl⟩
        · exact ⟨y + e, .inr ⟨y, hy, rfl⟩, r, hr, by rw [hadd]⟩
    · rw [hUf, hU₂f, hU₁f, hU₂.height_eq, hsplit, image_union, ← image_comp, ← image_comp]
      simp [hadd]
  obtain ⟨d₂, e₂⟩ := hU₂.isClassOf hC₂ ⟨_, _, T₂, hT₂, hgT₂⟩
  obtain ⟨d₁, e₁⟩ := hU₁.isClassOf hC₁ ⟨_, _, T₁, hT₁, hgT₁⟩
  obtain ⟨d, ef⟩ := hU.isClassOf hC ⟨_, _, T, hT, hfT⟩
  rw [ef, e₂, e₁, FramedHom.comp_mk d₂ d₁ hP d]

/-- **Cutting at a width.**  The class of a curve that keeps away from a vertical plane is the
tensor product of the classes of the parts to the left and to the right of it. -/
theorem eq_tensor {W₁ W₂ : ℝ} (hC : IsFramedCurve C H v ν)
    (hsep : ∀ x ∈ C, height x ∈ Icc 0 H → (toBox x).1 ≠ W₁) {f : FramedHom (a ++ a') (b ++ b')}
    (hf : IsCurveClass C (W₁ + W₂) H v ν f) {g₁ : FramedHom a b}
    (h₁ : IsCurveClass (C ∩ {x | (toBox x).1 < W₁}) W₁ H v ν g₁) {g₂ : FramedHom a' b'}
    (h₂ : IsCurveClass ((· + toBox.symm (W₁, 0, 0)) ⁻¹' (C ∩ {x | W₁ < (toBox x).1})) W₂ H
      (fun x => v (x + toBox.symm (W₁, 0, 0))) (fun x => ν (x + toBox.symm (W₁, 0, 0))) g₂) :
    f = FramedHom.tensor g₁ g₂ := by
  set e := toBox.symm (W₁, 0, 0)
  have he : toBox e = (W₁, 0, 0) := toBox.apply_symm_apply _
  have hh : ∀ x, height (x + e) = height x := fun x => by
    rw [map_add, ← toBox_snd_snd e, he, add_zero]
  obtain ⟨m, n, T, hT, hfT⟩ := hf
  obtain ⟨m₁, n₁, T₁, hT₁, hgT₁⟩ := h₁
  obtain ⟨m₂, n₂, T₂, hT₂, hgT₂⟩ := h₂
  have hH : 0 < H := hT.height_eq ▸ T.height_pos
  have hx : Continuous fun x : EuclideanThree => (toBox x).1 :=
    continuous_fst.comp toBox.continuous
  have hC₁ : IsFramedCurve (C ∩ {x | (toBox x).1 < W₁}) H v ν :=
    ⟨hC.tangent.inter_isOpen (isOpen_lt hx continuous_const),
      hC.continuous.mono inter_subset_left, fun x hx hi => hC.normal x hx.1 hi,
      fun x hx hi => hC.at_faces x hx.1 hi⟩
  have hC₂ : IsFramedCurve ((· + e) ⁻¹' (C ∩ {x | W₁ < (toBox x).1})) H (fun x => v (x + e))
      fun x => ν (x + e) :=
    ⟨(hC.tangent.inter_isOpen (isOpen_lt continuous_const hx)).translate e,
      hC.continuous.comp (continuous_add_const e).continuousOn fun _ h => h.1,
      fun x hx hi => hC.normal _ hx.1 (by rwa [hh]),
      fun x hx hi => hC.at_faces _ hx.1 (by rwa [hh])⟩
  obtain ⟨η, δ, hη, hηB, hball⟩ := hC.exists_field hT.isCompact
    (B := height ⁻¹' {0, H})
    ((((Set.finite_singleton _).insert _)).isClosed.preimage height.continuous)
    (fun x hx _ hB => (hC.at_faces x hx hB).1)
  have hend : ∀ x ∈ C, height x = 0 ∨ height x = H → η x = endVector := fun x hx hi =>
    hηB x hx (by rcases hi with h | h <;> rw [h] <;> constructor <;> linarith) hi
  obtain ⟨U, hU, hUf⟩ := hT.exists_reframe hC.tangent hη hend hball
  obtain ⟨U₁, hU₁, hU₁f⟩ := hT₁.exists_reframe hC₁.tangent hη
    (fun x hx => hend x hx.1) fun x hx => hball x ⟨hx.1.1, hx.2⟩
  obtain ⟨U₂, hU₂, hU₂f⟩ := hT₂.exists_reframe hC₂.tangent
    (η := fun x => η (x + e)) (hη.comp (contDiff_id.add contDiff_const))
      (fun x hx hi => hend _ hx.1 (by rwa [hh]))
    fun x hx => hball (x + e) ⟨hx.1.1, by rw [mem_preimage, hh]; exact hx.2⟩
  have hsplit : C ∩ height ⁻¹' Icc 0 H =
      C ∩ {x | (toBox x).1 < W₁} ∩ height ⁻¹' Icc 0 H ∪
        (· + e) '' ((· + e) ⁻¹' (C ∩ {x | W₁ < (toBox x).1}) ∩ height ⁻¹' Icc 0 H) := by
    ext x
    constructor
    · rintro ⟨hx, hi⟩
      rcases lt_or_gt_of_ne (hsep x hx hi) with h | h
      · exact .inl ⟨⟨hx, h⟩, hi⟩
      · refine .inr ⟨x - e, ⟨?_, ?_⟩, sub_add_cancel x e⟩
        · rw [mem_preimage, sub_add_cancel]
          exact ⟨hx, h⟩
        · rw [mem_preimage, ← hh, sub_add_cancel]
          exact hi
    · rintro (⟨⟨hx, -⟩, hi⟩ | ⟨y, ⟨⟨hy, -⟩, hi⟩, rfl⟩)
      · exact ⟨hx, hi⟩
      · exact ⟨hy, by rwa [mem_preimage, hh]⟩
  have hadd : ∀ x, toBox (x + e) = toBox x + (W₁, 0, 0) := fun x => by rw [map_add, he]
  have hP : U₁.IsTensor U₂ U := by
    refine ⟨⟨hU₁.height_eq.trans hU₂.height_eq.symm, hU.height_eq.trans hU₁.height_eq.symm, ?_, ?_⟩,
      ?_⟩
    · rw [hU.width_eq, hU₁.width_eq, hU₂.width_eq]
    · rw [hU.orientedCarrier_eq hC.tangent, hU₁.orientedCarrier_eq hC₁.tangent,
        hU₂.orientedCarrier_eq hC₂.tangent, hU₁.width_eq, hsplit]
      ext q
      simp only [mem_ofPred_eq, mem_union, mem_image]
      constructor
      · rintro ⟨x, hx | ⟨y, hy, rfl⟩, r, hr, rfl⟩
        · exact .inl ⟨x, hx, r, hr, rfl⟩
        · exact .inr ⟨_, ⟨y, hy, r, hr, rfl⟩, by rw [hadd]⟩
      · rintro (⟨x, hx, r, hr, rfl⟩ | ⟨_, ⟨y, hy, r, hr, rfl⟩, rfl⟩)
        · exact ⟨x, .inl hx, r, hr, rfl⟩
        · exact ⟨y + e, .inr ⟨y, hy, rfl⟩, r, hr, by rw [hadd]⟩
    · rw [hUf, hU₁f, hU₂f, hU₁.width_eq, hsplit, image_union, ← image_comp, ← image_comp]
      simp [hadd]
  obtain ⟨d₁, e₁⟩ := hU₁.isClassOf hC₁ ⟨_, _, T₁, hT₁, hgT₁⟩
  obtain ⟨d₂, e₂⟩ := hU₂.isClassOf hC₂ ⟨_, _, T₂, hT₂, hgT₂⟩
  obtain ⟨d, ef⟩ := hU.isClassOf hC ⟨_, _, T, hT, hfT⟩
  rw [ef, e₁, e₂, FramedHom.tensor_mk d₁ d₂ hP d]

end IsCurveClass

end HigherFusion.Ribbon
