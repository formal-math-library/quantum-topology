/-
Systems of circles of exchanges, under diffeomorphisms and with one more handle.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappingSurface
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BodySystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ClearedArcs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.LiftedCurves

/-!
# Systems of circles of exchanges

Complete systems of handlebodies, and pairs of systems in which some circles are exchanged for dual
ones, are carried along by diffeomorphisms and extended over one more handle.

## Main definitions

* `FurtherProofs.FloerNaturality.IsDoubleExchangeSystem`: two exchanges in a row.

## Main results

* `FurtherProofs.FloerNaturality.Body.IsCompleteSystem.map`;
* `FurtherProofs.FloerNaturality.IsExchangeSystem.map`;
* `FurtherProofs.FloerNaturality.IsExchangeSystem.exists_double_handle`,
  `FurtherProofs.FloerNaturality.IsExchangeSystem.exists_handle`.
-/

noncomputable section

open Set Function Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface} {V : Body F}

namespace Body

/-- A diffeomorphism carries the circles that bound to circles that bound. -/
theorem bounds_map_iff (hV : V.Normal) (g : Diffeo F F') {γ : SimpleClosedCurve (𝓡 2) F}
    {γ' : SimpleClosedCurve (𝓡 2) F'} (hr : g '' γ.range = γ'.range) :
    Body.Bounds (V.map g.loops) γ' ↔ V.Bounds γ := by
  have hi : Injective g.loops := LeftInverse.injective (g := g.symm.loops) fun x =>
    DFunLike.congr_fun g.loops_symm_comp x
  have h := bounds_comap_iff (hV.map g.loops g.loops_surjective) g hr
  rw [Subgroup.comap_map_eq_self_of_injective hi] at h
  exact h.symm

/-- A diffeomorphism carries systems of circles along. -/
theorem IsOfSystem.map {n : ℕ} {a : Fin n → SimpleClosedCurve (𝓡 2) F} (h : V.IsOfSystem a)
    (g : Diffeo F F') {a' : Fin n → SimpleClosedCurve (𝓡 2) F'}
    (hr : ∀ i, g '' (a i).range = (a' i).range) : Body.IsOfSystem (V.map g.loops) a' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun i j hij => ?_, fun i => ?_, ?_, h4.map _ g.loops_surjective,
    fun i => (bounds_map_iff h4 g (hr i)).2 (h5 i), fun W hW hb => ?_⟩
  · show Disjoint (a' i).range (a' j).range
    rw [← hr, ← hr]
    exact (disjoint_image_iff g.toDiffeomorph.injective).2 (h1 hij)
  · rw [← hr, ← g.map_point]
    exact fun h => h2 i ((g.toDiffeomorph.injective.mem_set_image).1 h)
  · have h : (⋃ i, (a' i).range)ᶜ = g '' (⋃ i, (a i).range)ᶜ := by
      refine Eq.trans ?_ (image_compl_eq g.toDiffeomorph.bijective).symm
      refine congrArg compl (Eq.trans ?_ image_iUnion.symm)
      exact iUnion_congr fun i => (hr i).symm
    rw [h]
    exact h3.image _ g.toDiffeomorph.continuous.continuousOn
  · exact Subgroup.map_le_iff_le_comap.2 (h6 _ (hW.comap _) fun i =>
      (bounds_comap_iff hW g (hr i)).2 (hb i))

/-- A diffeomorphism carries complete systems along. -/
theorem IsCompleteSystem.map {n : ℕ} {a : Fin n → SimpleClosedCurve (𝓡 2) F}
    (h : V.IsCompleteSystem a) (g : Diffeo F F') {a' : Fin n → SimpleClosedCurve (𝓡 2) F'}
    (hr : ∀ i, g '' (a i).range = (a' i).range) : Body.IsCompleteSystem (V.map g.loops) a' :=
  ⟨h.pos, h.isOfType.of_homeomorph g.toDiffeomorph.toHomeomorph, h.isOfSystem.map g hr⟩

end Body

namespace Cut

variable (K : Cut F)

/-- The surface has one handle more than after surgery. -/
theorem isOfType_succ {g : ℕ} (h : Surface.IsOfType K.base g 0 0) :
    Surface.IsOfType F (g + 1) 0 0 := by
  obtain ⟨n, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface F.surface
  have hF : Surface.IsOfType F n 0 0 :=
    (StableMappingClass.isOfType_closedModel n).of_homeomorph e.toHomeomorph.symm
  obtain ⟨h1, h2⟩ := K.cap.isSurfaceOfType_surface hF.isSurfaceOfType_other K.isConnected
  have h3 := (h.isSurfaceOfType_other (T := K.base.surface)).unique h2
  obtain rfl : n = g + 1 := by omega
  exact hF

end Cut

/-- Complete systems of `X`, `Y` and `Z` of which any two make an exchange.  Each circle of the
second one belongs to the first or to the third one. -/
structure IsDoubleExchangeSystem (V X Y Z : Body F) {g : ℕ}
    (b b' b'' : Fin g → SimpleClosedCurve (𝓡 2) F) : Prop where
  fst : IsExchangeSystem V X Y b b'
  snd : IsExchangeSystem V Y Z b' b''
  both : IsExchangeSystem V X Z b b''
  kept (i : Fin g) : (b i).range = (b' i).range ∨ (b' i).range = (b'' i).range

namespace IsExchangeSystem

variable {X X' : Body F} {g : ℕ} {b b' : Fin g → SimpleClosedCurve (𝓡 2) F}

/-- Without an exchange. -/
theorem refl (h : X.IsCompleteSystem b) : IsExchangeSystem V X X b b :=
  ⟨h, h, fun _ _ hij => h.isOfSystem.1 hij, fun _ => .inl rfl⟩

/-- Diffeomorphisms carry exchanges along. -/
theorem map (h : IsExchangeSystem V X X' b b') (hV : V.Normal) (f : Diffeo F F') :
    IsExchangeSystem (V.map f.loops) (X.map f.loops) (X'.map f.loops)
      (fun i => (b i).mapDiffeomorph f.toDiffeomorph)
      fun i => (b' i).mapDiffeomorph f.toDiffeomorph where
  left := h.left.map f fun i => ((b i).range_mapDiffeomorph _).symm
  right := h.right.map f fun i => ((b' i).range_mapDiffeomorph _).symm
  disjoint i j hij := by
    rw [range_mapDiffeomorph, range_mapDiffeomorph]
    exact (disjoint_image_iff f.toDiffeomorph.injective).2 (h.disjoint i j hij)
  exchange i := by
    rw [range_mapDiffeomorph, range_mapDiffeomorph]
    refine (h.exchange i).imp (congrArg _) fun ⟨h1, h2, x, hx⟩ => ⟨?_, h2.mapDiffeomorph _, f x, ?_⟩
    · exact (Body.bounds_map_iff hV f ((b' i).range_mapDiffeomorph _).symm).2 h1
    · exact (image_inter f.toDiffeomorph.injective).symm.trans
        ((congrArg _ hx).trans image_singleton)

/-- One more circle. -/
theorem cons {K : Cut F} {V X X' : Body K.base} {b b' : Fin g → SimpleClosedCurve (𝓡 2) K.base}
    (h : IsExchangeSystem V X X' b b') {β β' : Fin g → SimpleClosedCurve (𝓡 2) F}
    {δ δ' : SimpleClosedCurve (𝓡 2) F} {Y Y' : Body F}
    (hY : Y.IsOfSystem (Fin.cons δ β : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F))
    (hY' : Y'.IsOfSystem (Fin.cons δ' β' : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F))
    (hβ : ∀ i, Disjoint (β i).range (K.curve.range ∪ δ'.range))
    (hβ' : ∀ i, Disjoint (β' i).range (K.curve.range ∪ δ.range))
    (hb : ∀ i t, b i t = K.cap.toFun (β i t)) (hb' : ∀ i t, b' i t = K.cap.toFun (β' i t))
    (hδ : δ.range = δ'.range ∨ (K.addCut V).Bounds δ' ∧ δ.IsTransverse δ' ∧
      ∃ x, δ.range ∩ δ'.range = {x}) :
    IsExchangeSystem (K.addCut V) Y Y' (Fin.cons δ β : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F)
      (Fin.cons δ' β' : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F) where
  left := ⟨g.succ_pos, K.isOfType_succ h.left.isOfType, hY⟩
  right := ⟨g.succ_pos, K.isOfType_succ h.left.isOfType, hY'⟩
  disjoint i j hij := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact ((hβ' j).mono_right subset_union_right).symm
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (hβ i).mono_right subset_union_right
      | succ j =>
        refine disjoint_left.2 ?_
        rintro x ⟨s, rfl⟩ ⟨t, hst⟩
        exact disjoint_left.1 (h.disjoint i j fun h => hij (congrArg _ h)) ⟨s, rfl⟩
          ⟨t, (hb' j t).trans ((congrArg K.cap.toFun hst).trans (hb i s).symm)⟩
  exchange i := by
    induction i using Fin.cases with
    | zero => exact hδ
    | succ i =>
      have hβK : (β i).range ⊆ K.curve.rangeᶜ := fun x hx hx' =>
        disjoint_left.1 (hβ i) hx (.inl hx')
      have hβK' : (β' i).range ⊆ K.curve.rangeᶜ := fun x hx hx' =>
        disjoint_left.1 (hβ' i) hx (.inl hx')
      have hr : K.cap.toFun '' (β i).range = (b i).range :=
        (range_comp _ _).symm.trans (congrArg Set.range (funext fun t => (hb i t).symm))
      have hr' : K.cap.toFun '' (β' i).range = (b' i).range :=
        (range_comp _ _).symm.trans (congrArg Set.range (funext fun t => (hb' i t).symm))
      refine (h.exchange i).imp (fun h1 => ?_) fun ⟨h1, h2, x, hx⟩ =>
        ⟨?_, isTransverse_of_toFun h2 hβK hβK' (hb i) (hb' i), ?_⟩
      · exact (K.cap.leftInvOn.injOn.image_eq_image_iff hβK hβK').1 (hr.trans (h1.trans hr'.symm))
      · rw [Cut.addCut_eq_add]
        refine K.bounds_add_of_bounds (b := none) ?_ hr' h1
        exact (union_self K.curve.range).symm ▸ disjoint_left.2 hβK'
      · obtain ⟨⟨s, hs⟩, t, ht⟩ := hx.symm.subset (mem_singleton x)
        have hst : β i s = β' i t := K.cap.leftInvOn.injOn (hβK ⟨s, rfl⟩) (hβK' ⟨t, rfl⟩)
          ((hb i s).symm.trans (hs.trans (ht.symm.trans (hb' i t))))
        refine ⟨β i s, Subset.antisymm (fun y hy => ?_) ?_⟩
        · have hy' := hx.subset ⟨hr.subset (mem_image_of_mem _ hy.1),
            hr'.subset (mem_image_of_mem _ hy.2)⟩
          exact K.cap.leftInvOn.injOn (hβK hy.1) (hβK ⟨s, rfl⟩)
            ((mem_singleton_iff.1 hy').trans (hs.symm.trans (hb i s)))
        · rintro _ rfl
          exact ⟨⟨s, rfl⟩, t, hst.symm⟩

/-- **Two exchanges with one more handle**: the exchange and that of a dual circle for the circle of
the cut, in both orders. -/
theorem exists_double_handle {K : Cut F} {V X X' : Body K.base}
    {b b' : Fin g → SimpleClosedCurve (𝓡 2) K.base} (h : IsExchangeSystem V X X' b b')
    (hV : V.Normal) (e : K.Dual) :
    (∃ c c' c'' : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F, IsDoubleExchangeSystem (K.addCut V)
      (K.addDual e X) (K.addDual e X') (K.addCut X') c c' c'') ∧
    ∃ c c' c'' : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F, IsDoubleExchangeSystem (K.addCut V)
      (K.addDual e X) (K.addCut X) (K.addCut X') c c' c'' := by
  let C : Set K.base := (⋃ i, (b i).range) ∪ ⋃ i, (b' i).range
  have hC : IsClosed C := (isClosed_iUnion_of_finite fun i => (b i).isCompact_range.isClosed).union
    (isClosed_iUnion_of_finite fun i => (b' i).isCompact_range.isClosed)
  have hd : Dense Cᶜ := by
    have h := dense_compl (F := K.base) ((finite_range fun i => (b i).range).union
      (finite_range fun i => (b' i).range)).countable (P := ∅) countable_empty (by
        rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
        exacts [⟨_, rfl⟩, ⟨_, rfl⟩])
    rwa [union_empty, sUnion_union, sUnion_range, sUnion_range] at h
  obtain ⟨k, hk, hkC⟩ := e.exists_diffeo_disjoint_arc hC hd
  have h1 := h.map hV k
  rw [hk, Subgroup.map_id, Subgroup.map_id, Subgroup.map_id] at h1
  have hlift : ∀ γ : SimpleClosedCurve (𝓡 2) K.base, γ.range ⊆ C →
      ∃ γ' : SimpleClosedCurve (𝓡 2) F, Disjoint γ'.range (K.curve.range ∪ e.curve.range) ∧
        (∀ t, γ.mapDiffeomorph k.toDiffeomorph t = K.cap.toFun (γ' t)) ∧
        K.cap.toFun '' γ'.range = (γ.mapDiffeomorph k.toDiffeomorph).range := fun γ hγ => by
    have h2 : Disjoint (γ.mapDiffeomorph k.toDiffeomorph).range e.arc := by
      rw [range_mapDiffeomorph]
      exact hkC.mono_left (image_mono hγ)
    obtain ⟨γ', h3, h4⟩ := exists_curve_invFun K.cap (γ.mapDiffeomorph k.toDiffeomorph)
      (h2.mono_right subset_union_left).symm
    have h5 : K.cap.toFun '' γ'.range = (γ.mapDiffeomorph k.toDiffeomorph).range :=
      (range_comp K.cap.toFun _).symm.trans (congrArg Set.range (funext h4).symm)
    refine ⟨γ', disjoint_left.2 fun x hx hx' => ?_, h4, h5⟩
    have hxK := disjoint_left.1 h3 hx
    exact disjoint_left.1 h2 (h5.subset (mem_image_of_mem _ hx))
      (.inr (mem_image_of_mem _ ⟨hx'.resolve_left hxK, hxK⟩))
  choose β hβ hβt hβr using fun i => hlift (b i) fun x hx => .inl (mem_iUnion.2 ⟨i, hx⟩)
  choose β' hβ' hβt' hβr' using fun i =>
    hlift (b' i) fun x hx => .inr (mem_iUnion.2 ⟨i, hx⟩)
  have hK : ∀ i, Disjoint (β i).range K.curve.range := fun i => (hβ i).mono_right subset_union_left
  have hK' : ∀ i, Disjoint (β' i).range K.curve.range := fun i =>
    (hβ' i).mono_right subset_union_left
  obtain ⟨x, hx⟩ := e.crossing
  have hKK : K.curve.range ∪ (K.rim none).range = K.curve.range := union_self _
  have hs : ∀ {Z : Body K.base} {c : Fin g → SimpleClosedCurve (𝓡 2) K.base}
      {γ : Fin g → SimpleClosedCurve (𝓡 2) F}, Z.IsOfSystem c →
      (∀ i, Disjoint (γ i).range K.curve.range) →
      (∀ i, K.cap.toFun '' (γ i).range = (c i).range) → (K.addCut Z).IsOfSystem
        (Fin.cons K.curve γ : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F) := fun hZ hγ hr => by
    rw [Cut.addCut_eq_add]
    exact K.isOfSystem_add none hZ (fun i => hKK.symm ▸ hγ i) hr
  have hi : (K.addCut V).Bounds K.curve ∧ e.curve.IsTransverse K.curve ∧
      ∃ x, e.curve.range ∩ K.curve.range = {x} :=
    ⟨K.bounds_addCut V, e.isTransverse.symm, x, (inter_comm _ _).trans hx⟩
  have hn : ∀ {γ : Fin g → SimpleClosedCurve (𝓡 2) F}, (∀ i, Disjoint (γ i).range K.curve.range) →
      ∀ i, Disjoint (γ i).range (K.curve.range ∪ K.curve.range) := fun h i =>
    (union_self K.curve.range).symm ▸ h i
  have u := K.isOfSystem_add (some e) h1.left.isOfSystem hβ hβr
  have u' := K.isOfSystem_add (some e) h1.right.isOfSystem hβ' hβr'
  have w := hs h1.left.isOfSystem hK hβr
  have w' := hs h1.right.isOfSystem hK' hβr'
  have both := h1.cons u w' (hn hK) hβ' hβt hβt' (.inr hi)
  refine ⟨⟨_, _, _, h1.cons u u' hβ hβ' hβt hβt' (.inl rfl),
      (refl h1.right).cons u' w' (hn hK') hβ' hβt' hβt' (.inr hi), both, fun i => ?_⟩,
    ⟨_, _, _, (refl h1.left).cons u w (hn hK) hβ hβt hβt (.inr hi),
      h1.cons w w' (hn hK) (hn hK') hβt hβt' (.inl rfl), both, fun i => ?_⟩⟩
  all_goals
    induction i using Fin.cases with
    | zero => simp
    | succ i => simp

/-- **Exchanges of circles with one more handle**: the circle of the cut for both, a dual circle for
both, or the circle for the dual one. -/
theorem exists_handle {K : Cut F} {V X X' : Body K.base}
    {b b' : Fin g → SimpleClosedCurve (𝓡 2) K.base} (h : IsExchangeSystem V X X' b b')
    (hV : V.Normal) (e : K.Dual) :
    (∃ c c' : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F,
      IsExchangeSystem (K.addCut V) (K.addCut X) (K.addCut X') c c') ∧
    (∃ c c' : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F,
      IsExchangeSystem (K.addCut V) (K.addDual e X) (K.addDual e X') c c') ∧
    ∃ c c' : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F,
      IsExchangeSystem (K.addCut V) (K.addDual e X) (K.addCut X') c c' :=
  let ⟨⟨_, _, _, h1⟩, _, _, _, h2⟩ := h.exists_double_handle hV e
  ⟨⟨_, _, h2.snd⟩, ⟨_, _, h1.fst⟩, _, _, h1.both⟩

end IsExchangeSystem

end FurtherProofs.FloerNaturality

end
