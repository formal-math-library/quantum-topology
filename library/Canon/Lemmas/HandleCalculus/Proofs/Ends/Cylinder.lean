/-
The interior of a cylinder and its empty node.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Analysis.MorseModel
import Canon.Lemmas.Bordism.CylinderHeight
import Canon.Lemmas.HandleCalculus.Proofs.Ends.FieldNodes
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Interior

/-!
# The interior of a cylinder and its empty node

The height of a cylinder, reparametrised, is an adapted collared height without critical points.
In the coordinate `log s - log (1 - s)` it makes the interior of the cylinder the product of the
line with the manifold, and the translations of the line are the flow of a standard
pseudo-gradient whose node has no tubes.  So the product cobordism has the empty node, and the
level of that node is a slice.

## Main results

* `BordismB.exists_cylinder_collaredHeight`: the collared height;
* `BordismB.exists_diffeomorph_cylinder_interior`: the interior is `ℝ × M`;
* `BordismB.exists_cylinder_node`: the empty node, with translations as flow;
* `HandleCalculus.Ends.IsNodeOf.count_eq_zero`: without critical points every node is empty.
-/

noncomputable section

open Set Filter Function Topology Canon HandleCalculus HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Ends

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) V]
  [IsManifold (𝓡 4) ∞ V] {E : Ends 4 V} {f : V → ℝ} {N : Node V}

/-- A node of a function without critical points has no tubes. -/
theorem IsNodeOf.count_eq_zero (hN : E.IsNodeOf f N)
    (hf : ∀ x, ¬Canon.IsCriticalPoint (𝓡 4) f x) : N.count = 0 := by
  obtain ⟨X, φ, hX, hFN, -⟩ := hN
  obtain ⟨c, -, -, hc, -⟩ := hFN.exists_boxes
  by_contra hne
  obtain ⟨i⟩ : Nonempty (Fin N.count) := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
  have h0 : X (c i 0) = 0 := ((hc _).2 ⟨i, rfl⟩).field_eq_zero
  have hpos := hX.pseudo.pos _ (hf (c i 0))
  rw [h0, map_zero] at hpos
  exact lt_irrefl _ hpos

end HandleCalculus.Ends

namespace BordismB

variable {m : ℕ} (M : ClosedOrientedManifold m)

/-- An increasing change of variable of the unit interval which inverts the collar profile near
both ends. -/
theorem exists_cylinderProfile : ∃ (κ : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 / 8 ∧ ContDiff ℝ ∞ κ ∧
    (∀ t, 0 < deriv κ t) ∧ κ 0 = 0 ∧ κ 1 = 1 ∧
    ∀ s, 0 ≤ s → s ≤ δ → κ (collarProfile s) = s ∧ κ (1 - collarProfile s) = 1 - s := by
  have h₀ : ∀ᶠ u in 𝓝 (0 : ℝ),
      ContDiffAt ℝ ∞ collarProfileInv u ∧ 0 < deriv collarProfileInv u := by
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
    refine ⟨contDiffOn_collarProfileInv.contDiffAt (Iio_mem_nhds hu), ?_⟩
    have hne : 1 - 2 * u ≠ 0 := by linarith [show u < 1 / 2 from hu]
    have hd : HasDerivAt collarProfileInv (1 / (1 - 2 * u) ^ 2) u := by
      refine ((hasDerivAt_id' u).div (((hasDerivAt_id' u).const_mul 2).const_sub 1)
        hne).congr_deriv ?_
      field_simp
      ring
    rw [hd.deriv]
    positivity
  have h₁ : ∀ᶠ u in 𝓝 (1 : ℝ), ContDiffAt ℝ ∞ (fun v => 1 - collarProfileInv (1 - v)) u ∧
      0 < deriv (fun v => 1 - collarProfileInv (1 - v)) u := by
    have ht : Tendsto (fun v : ℝ => 1 - v) (𝓝 1) (𝓝 0) :=
      (continuous_const.sub continuous_id).tendsto' 1 0 (sub_self 1)
    filter_upwards [ht.eventually h₀] with u hu
    refine ⟨contDiffAt_const.sub (hu.1.comp u (contDiffAt_const.sub contDiffAt_id)), ?_⟩
    have hd := (((hu.1.differentiableAt (by simp)).hasDerivAt.comp u
      ((hasDerivAt_id' u).const_sub 1))).const_sub 1
    rw [show (fun v => 1 - collarProfileInv (1 - v)) =
      fun v => 1 - (collarProfileInv ∘ fun v => 1 - v) v from rfl, hd.deriv]
    linarith [hu.2]
  obtain ⟨κ, hκ, hpos, he₀, he₁⟩ := MorseModel.exists_contDiff_deriv_pos_eventuallyEq
    zero_lt_one h₀ h₁ (by simp [collarProfileInv])
  obtain ⟨ε₀, hε₀, hb₀⟩ := Metric.eventually_nhds_iff.1 he₀
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.1 he₁
  refine ⟨κ, min (min ε₀ ε₁) (1 / 4) / 2, by positivity,
    by linarith [min_le_right (min ε₀ ε₁) (1 / 4 : ℝ)], hκ, hpos,
    by simpa [collarProfileInv] using he₀.eq_of_nhds,
    by simpa [collarProfileInv] using he₁.eq_of_nhds, fun s hs hsδ => ?_⟩
  have hle : collarProfile s ≤ s := by
    unfold collarProfile
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlt : |collarProfile s| < min ε₀ ε₁ := by
    rw [abs_of_nonneg (collarProfile_nonneg hs)]
    linarith [min_le_left (min ε₀ ε₁) (1 / 4 : ℝ), lt_min hε₀ hε₁]
  have hinv := collarProfileInv_collarProfile (show -(1 / 2) < s by linarith)
  constructor
  · rw [hb₀ (by rw [Real.dist_eq, sub_zero]; exact hlt.trans_le (min_le_left _ _)), hinv]
  · rw [hb₁ (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]
                exact hlt.trans_le (min_le_right _ _))]
    show 1 - collarProfileInv (1 - (1 - collarProfile s)) = 1 - s
    rw [sub_sub_cancel, hinv]

/-- **The height of a cylinder.**  The reparametrised height of a cylinder is an adapted collared
height without critical points. -/
theorem exists_cylinder_collaredHeight : ∃ (κ : ℝ → ℝ) (δ : ℝ), ContDiff ℝ ∞ κ ∧
    (∀ t, 0 < deriv κ t) ∧ κ 0 = 0 ∧ κ 1 = 1 ∧
    IsAdaptedMorseFunction (𝓡∂ (m + 1)) (κ ∘ cylinderHeight M)
      ((cylinder M).inCollar '' {p | p.1.1 0 = 0})
      ((cylinder M).outCollar '' {p | p.1.1 0 = 0}) ∧
    IsCollaredHeight (cylinder M) (κ ∘ cylinderHeight M) δ ∧
    ∀ x, ¬Canon.IsCriticalPoint (𝓡∂ (m + 1)) (κ ∘ cylinderHeight M) x := by
  obtain ⟨κ, δ, hδ, hδ8, hκ, hpos, hκ0, hκ1, hκe⟩ := exists_cylinderProfile
  have hmono : StrictMono κ := strictMono_of_deriv_pos hpos
  have hcp : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → collarProfile s ≤ collarProfile t :=
    fun {s t} hs hst => by
      unfold collarProfile
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  have hnc : ∀ x, ¬Canon.IsCriticalPoint (𝓡∂ (m + 1)) (κ ∘ cylinderHeight M) x := fun x hx =>
    (hpos _).ne' ((isCriticalPoint_comp_cylinderHeight_iff M x
      (hκ.differentiable (by simp) _).hasDerivAt).1 hx)
  have hin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 ≤ δ →
      κ (cylinderHeight M ((cylinder M).inCollar p)) = p.1.1 0 := fun p hp => by
    rw [cylinderHeight_inCollar]
    exact (hκe _ (_root_.Manifold.halfLineCoord_nonneg p.1) hp).1
  have hout : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 ≤ δ →
      κ (cylinderHeight M ((cylinder M).outCollar p)) = 1 - p.1.1 0 := fun p hp => by
    rw [cylinderHeight_outCollar]
    exact (hκe _ (_root_.Manifold.halfLineCoord_nonneg p.1) hp).2
  refine ⟨κ, δ, hκ, hpos, hκ0, hκ1, ?_, ⟨hδ, hδ8, fun p hp => hin p hp.le,
    fun p hp => hout p hp.le, fun x hx => ?_⟩, hnc⟩
  · refine ⟨⟨hκ.contMDiff.comp (contMDiff_cylinderHeight M), fun x hx => absurd hx (hnc x)⟩,
      fun x => ?_, ?_, ?_, (cylinder M).boundary_eq, ?_, fun x hx => absurd hx (hnc x),
      fun hx => absurd hx (hnc _)⟩
    · exact ⟨hκ0 ▸ hmono.monotone (cylinderHeight_mem_Icc M x).1,
        hκ1 ▸ hmono.monotone (cylinderHeight_mem_Icc M x).2⟩
    · rw [preimage_comp, show κ ⁻¹' {0} = {0} from ext fun t => hmono.injective.eq_iff' hκ0,
        cylinderHeight_preimage_zero]
    · rw [preimage_comp, show κ ⁻¹' {1} = {1} from ext fun t => hmono.injective.eq_iff' hκ1,
        cylinderHeight_preimage_one]
    · simp only [hnc, Set.ofPred_false, finite_empty]
  · have hmem := cylinderHeight_mem_Icc M x
    have hp := (hκe δ hδ.le le_rfl)
    constructor
    · by_contra hlt
      have h1 : cylinderHeight M x < collarProfile δ :=
        hmono.lt_iff_lt.1 (hp.1.symm ▸ not_le.1 hlt)
      have h2 : cylinderHeight M x < 1 / 2 := h1.trans (collarProfile_lt_half hδ.le)
      obtain ⟨p, hp'⟩ : x ∈ range (cylinder M).inCollar := by
        rw [show range (cylinder M).inCollar = range (cylinderInCollar M.carrier) from rfl,
          range_cylinderInCollar]
        exact h2
      refine hx (.inl ⟨p, ?_, hp'⟩)
      rw [← hp', cylinderHeight_inCollar] at h1
      by_contra hge
      exact h1.not_ge (hcp hδ.le (not_lt.1 hge))
    · by_contra hlt
      have h1 : 1 - collarProfile δ < cylinderHeight M x :=
        hmono.lt_iff_lt.1 (hp.2.symm ▸ not_le.1 hlt)
      obtain ⟨p, hp'⟩ : x ∈ range (cylinder M).outCollar := by
        rw [show range (cylinder M).outCollar = range (cylinderOutCollar M.carrier) from rfl,
          range_cylinderOutCollar]
        show 1 / 2 < cylinderHeight M x
        linarith [collarProfile_lt_half hδ.le]
      refine hx (.inr ⟨p, ?_, hp'⟩)
      rw [← hp', cylinderHeight_outCollar] at h1
      by_contra hge
      linarith [hcp hδ.le (show δ ≤ Manifold.halfLineCoord p.1 from not_lt.1 hge)]

variable {M} {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) U]
  [IsManifold (𝓡 (m + 1)) ∞ U] {ι : U → (cylinder M).carrier}

omit [IsManifold (𝓡 (m + 1)) ∞ U] in
/-- **The interior of a cylinder** is the product of the line with the manifold, the line being
the reparametrised height in the coordinate of the interval. -/
theorem exists_diffeomorph_cylinder_interior
    (hι : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ι) (he : IsOpenEmbedding ι)
    (hr : range ι = (𝓡∂ (m + 1)).interior (cylinder M).carrier) {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hpos : ∀ t, 0 < deriv κ t) (hκ0 : κ 0 = 0) (hκ1 : κ 1 = 1) :
    ∃ e : U ≃ₘ^∞⟮𝓡 (m + 1), 𝓘(ℝ).prod (𝓡 m)⟯ (ℝ × M.carrier), ∀ u,
      e u = (endCoord (κ (cylinderHeight M (ι u))), (cylinderDiffeomorph M (ι u)).2) := by
  have hmono : StrictMono κ := strictMono_of_deriv_pos hpos
  set c := cylinderDiffeomorph M
  have hint : ∀ x, (𝓡∂ (m + 1)).IsInteriorPoint x ↔ cylinderHeight M x ∈ Ioo (0 : ℝ) 1 :=
    fun x => by
      rw [(𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint]
      show x ∉ (𝓡∂ (m + 1)).boundary (cylinder M).carrier ↔ _
      rw [(cylinder M).boundary_eq, ← cylinderHeight_preimage_zero, ← cylinderHeight_preimage_one]
      have hh := cylinderHeight_mem_Icc M x
      simp only [mem_union, mem_preimage, mem_singleton_iff, not_or, mem_Ioo]
      exact ⟨fun h => ⟨hh.1.lt_of_ne' h.1, hh.2.lt_of_ne h.2⟩, fun h => ⟨h.1.ne', h.2.ne⟩⟩
  have hmem : ∀ u, cylinderHeight M (ι u) ∈ Ioo (0 : ℝ) 1 := fun u =>
    (hint _).1 (((hι u).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
  have hκmem : ∀ τ ∈ Ioo (0 : ℝ) 1, κ τ ∈ Ioo (0 : ℝ) 1 := fun τ hτ =>
    ⟨hκ0 ▸ hmono hτ.1, hκ1 ▸ hmono hτ.2⟩
  have hrange : ∀ t, Real.sigmoid t ∈ κ '' Ioo 0 1 := fun t =>
    intermediate_value_Ioo zero_le_one hκ.continuous.continuousOn
      (by rw [hκ0, hκ1]; exact ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩)
  set ρ : U → ℝ × M.carrier := fun u => (endCoord (κ (cylinderHeight M (ι u))), (c (ι u)).2)
  have hρ : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ∞ ρ := fun u => by
    have h2 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)) ∞
        (fun q : Icc (0 : ℝ) 1 × M.carrier => (id (endCoord (κ q.1)), q.2)) (c (ι u)) := by
      refine (Manifold.isRealCoord_Icc (a := (0 : ℝ)) (b := 1)).isLocalDiffeomorphAt_prod (I := 𝓡 m)
        (N := M.carrier) Manifold.isRealCoord_real (U := Ioo 0 1) (V := univ) isOpen_Ioo isOpen_univ
        (φ := fun τ => endCoord (κ τ)) (ψ := fun t => Function.invFun κ (Real.sigmoid t))
        (contDiffOn_endCoord.comp hκ.contDiffOn fun τ hτ => hκmem τ hτ) ?_
        (fun _ _ _ => ⟨mem_univ _, mem_univ _⟩) (fun t _ _ => ?_) (fun τ hτ _ => ?_)
        (fun t _ _ => ?_) (hmem u)
      · exact (MonotoneInterpolation.contDiffOn_invFun hκ hpos).comp
          (contDiff_sigmoid.of_le le_top).contDiffOn
          fun t _ => image_subset_range _ _ (hrange t)
      · obtain ⟨τ, hτ, hτt⟩ := hrange t
        rw [← hτt, leftInverse_invFun hmono.injective τ]
        exact ⟨hτ, Ioo_subset_Icc_self hτ⟩
      · rw [sigmoid_endCoord (hκmem τ hτ), leftInverse_invFun hmono.injective τ]
      · obtain ⟨τ, hτ, hτt⟩ := hrange t
        rw [← hτt, leftInverse_invFun hmono.injective τ, hτt, endCoord_sigmoid]
    exact (hι u).comp _ _ ((c.isLocalDiffeomorph (ι u)).comp _ _ h2)
  have hbij : Bijective ρ := by
    refine ⟨fun u v huv => he.injective (c.injective (Prod.ext (Subtype.ext ?_)
      (congrArg (fun q : ℝ × M.carrier => q.2) huv))), fun ⟨t, y⟩ => ?_⟩
    · have h := congrArg (Real.sigmoid ∘ Prod.fst) huv
      simp only [ρ, comp_apply, sigmoid_endCoord (hκmem _ (hmem _))] at h
      exact hmono.injective h
    · obtain ⟨τ, hτ, hτt⟩ := hrange t
      obtain ⟨u, hu⟩ : c.symm (⟨τ, Ioo_subset_Icc_self hτ⟩, y) ∈ range ι := by
        rw [hr]
        exact (hint _).2 ((cylinderHeight_symm_apply M _ y).symm ▸ hτ)
      refine ⟨u, Prod.ext ?_ ?_⟩
      · show endCoord (κ (cylinderHeight M (ι u))) = t
        rw [hu, cylinderHeight_symm_apply, hτt, endCoord_sigmoid]
      · show (c (ι u)).2 = y
        rw [hu, c.apply_symm_apply]
  exact ⟨hρ.diffeomorphOfBijective hbij, fun u => rfl⟩

omit [IsManifold (𝓡 (m + 1)) ∞ U] in
/-- The standard field near the ends is the coordinate field of the line. -/
theorem IsCollarField.eventually_mfderiv_eq [T2Space U] [Nonempty M.carrier]
    (he : IsOpenEmbedding ι) (hr : range ι = (𝓡∂ (m + 1)).interior (cylinder M).carrier)
    {κ : ℝ → ℝ} {δ : ℝ} (hh : IsCollaredHeight (cylinder M) (κ ∘ cylinderHeight M) δ)
    (hκc : Continuous κ) (e : U ≃ₘ^∞⟮𝓡 (m + 1), 𝓘(ℝ).prod (𝓡 m)⟯ (ℝ × M.carrier))
    (heq : ∀ u, e u = (endCoord (κ (cylinderHeight M (ι u))), (cylinderDiffeomorph M (ι u)).2))
    {Z : U → EuclideanSpace ℝ (Fin (m + 1))} (hZ : IsCollarField (cylinder M) ι Z) :
    ∀ᶠ u in cocompact U, mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) e u (Z u) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) := by
  have hc : Continuous (κ ∘ cylinderHeight M) :=
    hκc.comp (contMDiff_cylinderHeight M).continuous
  have hcu : Continuous fun u => κ (cylinderHeight M (ι u)) := hc.comp he.continuous
  have hcpt : IsCompact {u | κ (cylinderHeight M (ι u)) ∈ Icc δ (1 - δ)} := by
    refine he.toIsEmbedding.isInducing.isCompact_preimage'
      (K := (κ ∘ cylinderHeight M) ⁻¹' Icc δ (1 - δ)) (isClosed_Icc.preimage hc).isCompact ?_
    intro x hx
    rw [hr]
    exact hh.isInteriorPoint ⟨by linarith [hx.1, hh.pos], by linarith [hx.2, hh.pos]⟩
  filter_upwards [hZ, hcpt.compl_mem_cocompact] with u hu hu'
  rw [mem_compl_iff, mem_ofPred_eq, mem_Icc, not_and_or, not_le, not_le] at hu'
  rcases hu' with h | h
  · obtain ⟨p, hp, hpu⟩ := hh.exists_inCollar (x := ι u) h
    have hlt : Manifold.halfLineCoord p.1 < 1 / 2 := by
      show p.1.1 0 < 1 / 2
      rw [hp]
      exact h.trans_le (hh.le_eighth.trans (by norm_num))
    suffices hev : (e : U → ℝ × M.carrier) =ᶠ[𝓝 u]
        Manifold.collarCoord (cylinder M).inCollar (fun s => 1 * endCoord s) ∘ ι from
      (DFunLike.congr_fun (hev.mfderiv_eq (I := 𝓡 (m + 1)) (I' := 𝓘(ℝ).prod (𝓡 m))) (Z u)).trans
        (hu.1 p hpu hlt)
    filter_upwards [(isOpen_lt hcu continuous_const).mem_nhds h] with v hv
    obtain ⟨q, hq, hqv⟩ := hh.exists_inCollar (x := ι v) hv
    show e v = Manifold.collarCoord _ _ (ι v)
    rw [heq, ← hqv, Manifold.collarCoord_apply (cylinder M).injective_inCollar, hqv]
    refine Prod.ext ?_ ?_
    · show endCoord _ = 1 * endCoord (q.1.1 0)
      rw [one_mul, hq, comp_apply]
    · show (cylinderDiffeomorph M (ι v)).2 = q.2
      rw [← hqv, cylinderDiffeomorph_inCollar, cylinderInCollar_snd]
  · obtain ⟨p, hp, hpu⟩ := hh.exists_outCollar (x := ι u) h
    have hlt : Manifold.halfLineCoord p.1 < 1 / 2 := by
      show p.1.1 0 < 1 / 2
      rw [hp, comp_apply]
      linarith [hh.le_eighth]
    suffices hev : (e : U → ℝ × M.carrier) =ᶠ[𝓝 u]
        Manifold.collarCoord (cylinder M).outCollar (fun s => -1 * endCoord s) ∘ ι from
      (DFunLike.congr_fun (hev.mfderiv_eq (I := 𝓡 (m + 1)) (I' := 𝓘(ℝ).prod (𝓡 m))) (Z u)).trans
        (hu.2 p hpu hlt)
    filter_upwards [(isOpen_lt continuous_const hcu).mem_nhds h] with v hv
    obtain ⟨q, hq, hqv⟩ := hh.exists_outCollar (x := ι v) hv
    show e v = Manifold.collarCoord _ _ (ι v)
    rw [heq, ← hqv, Manifold.collarCoord_apply (cylinder M).injective_outCollar, hqv]
    refine Prod.ext ?_ ?_
    · show endCoord _ = -1 * endCoord (q.1.1 0)
      rw [hq, comp_apply, endCoord_one_sub]
      ring
    · show (cylinderDiffeomorph M (ι v)).2 = q.2
      rw [← hqv, cylinderDiffeomorph_outCollar, cylinderOutCollar_snd]

/-- **The empty node of a cylinder.**  On the interior of a cylinder of dimension four the
translations of the line are the flow of a standard pseudo-gradient of the height, and the slice
at zero is the level of its node, which has no tubes. -/
theorem exists_cylinder_node {M : ClosedOrientedManifold 3} {U : Type} [TopologicalSpace U]
    [T2Space U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U]
    [Nonempty M.carrier] {ι : U → (cylinder M).carrier}
    (he : IsOpenEmbedding ι) (hr : range ι = (𝓡∂ 4).interior (cylinder M).carrier)
    {κ : ℝ → ℝ} {δ : ℝ} (hκ : Continuous κ)
    (hh : IsCollaredHeight (cylinder M) (κ ∘ cylinderHeight M) δ)
    (e : U ≃ₘ^∞⟮𝓡 4, 𝓘(ℝ).prod (𝓡 3)⟯ (ℝ × M.carrier))
    (heq : ∀ u, e u = (endCoord (κ (cylinderHeight M (ι u))), (cylinderDiffeomorph M (ι u)).2))
    {E : Ends 4 U} (hE : IsCollarField (cylinder M) ι E.field)
    (hf : E.IsTame fun u => (e u).1) :
    ∃ X, E.IsGradient (fun u => (e u).1) X ∧
      IsFieldNode X (fun t u => e.symm ((e u).1 + t, (e u).2))
        ⟨fun u => (e u).1, 0, Fin.elim0⟩ ∧
      E.IsNodeOf (fun u => (e u).1) ⟨fun u => (e u).1, 0, Fin.elim0⟩ := by
  set g : U → ℝ := fun u => (e u).1
  set φ : ℝ → U → U := fun t u => e.symm ((e u).1 + t, (e u).2)
  set X : U → EuclideanSpace ℝ (Fin 4) :=
    VectorField.mpullback (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) e
      (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))))
  have hkey : ∀ u, ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun v => (⟨v, X v⟩ : TangentBundle (𝓡 4) U)) u ∧
      mfderiv (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) e u (X u) = ((1 : ℝ), 0) ∧
      differential (𝓡 4) 𝓘(ℝ, ℝ) g u (X u) = 1 := fun u =>
    mpullback_lineField (e.isLocalDiffeomorph u) EventuallyEq.rfl
  have hinj : ∀ u, Injective (mfderiv (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) e u) := fun u =>
    IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (e.isLocalDiffeomorph u) (by simp) ▸
      ((e.isLocalDiffeomorph u).mfderivToContinuousLinearEquiv (by simp)).injective
  have hX0 : ∀ u, X u ≠ 0 := fun u h0 => by
    have := (hkey u).2.2
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have hXc : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun v => (⟨v, X v⟩ : TangentBundle (𝓡 4) U) :=
    fun u => (hkey u).1
  have hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g := contMDiff_fst.comp e.contMDiff
  have hnc : ∀ u, ¬Canon.IsCriticalPoint (𝓡 4) g u := fun u hu => by
    have h1 := (hkey u).2.2
    rw [differential, hu.2] at h1
    exact zero_ne_one (α := ℝ) h1
  have hφ : IsFlowOf φ X := by
    refine ⟨e.symm.contMDiff.comp (ContMDiff.prodMk
      ((hg.comp contMDiff_snd).add contMDiff_fst)
      (contMDiff_snd.comp (e.contMDiff.comp contMDiff_snd))), fun u => by simp [φ],
      fun s t u => by simp [φ, add_assoc, add_comm s t], fun u t => ?_⟩
    have h1 : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod (𝓡 3)) (fun s : ℝ => ((e u).1 + s, (e u).2)) t
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
      (((hasFDerivAt_id t).const_add (e u).1).hasMFDerivAt).prodMk
        (hasMFDerivAt_const (e u).2 t)
    have h2 := ((e.symm.mdifferentiable (by simp)) ((e u).1 + t, (e u).2)).hasMFDerivAt.comp t h1
    refine h2.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    have hid : (e : U → ℝ × M.carrier) ∘ e.symm = id := funext e.apply_symm_apply
    have h3 := mfderiv_comp ((e u).1 + t, (e u).2) (e.mdifferentiable (by simp) _)
      (e.symm.mdifferentiable (by simp) ((e u).1 + t, (e u).2))
    rw [hid, mfderiv_id] at h3
    refine hinj (φ t u) ?_
    refine Eq.trans ?_ (((congrArg (mfderiv (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) e (φ t u)) (one_smul ℝ
      (X (φ t u)))).trans (hkey (φ t u)).2.1).symm)
    exact (DFunLike.congr_fun h3 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))).symm
  have hGr : E.IsGradient g X := by
    refine ⟨⟨hXc, fun u hu => absurd hu (hnc u), fun u _ => (hkey u).2.2 ▸ one_pos⟩, ?_⟩
    filter_upwards [hE.eventually_mfderiv_eq he hr hh hκ e heq] with u hu
    exact hinj u ((hkey u).2.1.trans hu.symm)
  have hN : IsFieldNode X φ ⟨g, 0, Fin.elim0⟩ :=
    { contMDiff_field := hXc
      isFlow := hφ
      isLinearZero := fun p hp => absurd hp (hX0 p)
      isFlowCut := ⟨hg, fun u _ => (hkey u).2.2 ▸ one_pos⟩
      neg_iff := fun p _ hp => absurd hp.field_eq_zero (hX0 p)
      noConnection := fun _ p _ _ hp => absurd hp.field_eq_zero (hX0 p)
      isTubeSystem := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0⟩
      exists_boxes := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0,
        fun p => ⟨fun hp => absurd hp.field_eq_zero (hX0 p), fun ⟨i, _⟩ => i.elim0⟩,
        fun i => i.elim0⟩ }
  refine ⟨X, hGr, hN, X, φ, hGr, hN, ?_⟩
  simpa using hf.isStdCut_sub_const 0

end BordismB

end
