/-
Exchanged systems of circles after surgery on one of the circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutCubes
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SewnReadings

/-!
# Exchanged systems after surgery

If one circle of a system of a handlebody is exchanged for a dual one, then both handlebodies have
one handle more than two handlebodies of the surface after surgery on this circle, which differ by
the other exchanges.

## Main results

* `FurtherProofs.FloerNaturality.Body.exists_isOfSystem`: a system of circles has a body;
* `FurtherProofs.FloerNaturality.IsExchangeSystem.exists_cut`: surgery on an exchanged circle.
-/

open Set Function Canon
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface Canon.SimpleClosedCurve

variable {F : BasedSurface} {n : ℕ} {V X Y : Body F} {a b : Fin n → SimpleClosedCurve (𝓡 2) F}

/-- A system of circles has a body. -/
theorem Body.exists_isOfSystem (h1 : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (h2 : ∀ i, F.point ∉ (a i).range) (h3 : IsConnected (⋃ i, (a i).range)ᶜ) :
    ∃ V : Body F, V.IsOfSystem a := by
  choose z hz using fun i => Body.exists_loopRepresents (a i)
  exact ⟨Subgroup.normalClosure (range z), h1, h2, h3, Subgroup.normalClosure_normal,
    fun i => Body.bounds_iff.2 ⟨z i, Subgroup.subset_normalClosure ⟨i, rfl⟩, hz i⟩,
    fun W hW hb => Subgroup.normalClosure_le_normal (range_subset_iff.2 fun i =>
      (hb i).mem hW (hz i))⟩

/-- Systems with the same points have the same body. -/
theorem Body.IsOfSystem.eq_of_range_eq (ha : X.IsOfSystem a) (hb : Y.IsOfSystem b)
    (h : ∀ i, (a i).range = (b i).range) : X = Y :=
  le_antisymm (ha.2.2.2.2.2 Y hb.2.2.2.1 fun i => (hb.2.2.2.2.1 i).of_range_eq (h i).symm)
    (hb.2.2.2.2.2 X ha.2.2.2.1 fun i => (ha.2.2.2.2.1 i).of_range_eq (h i))

/-- Sets off two dual circles that do not separate the surface together with one of them do not
with the other. -/
theorem Cut.Dual.isConnected_compl_union {K : Cut F} (e : K.Dual) {B : Set F} (hB : IsClosed B)
    (hoff : Disjoint B (K.curve.range ∪ e.curve.range)) (h : IsConnected (e.curve.range ∪ B)ᶜ) :
    IsConnected (K.curve.range ∪ B)ᶜ := by
  obtain ⟨x, hx⟩ := e.crossing
  have h2 := isPreconnected_diff_diff_of_meetsOnce F.surface.orientation hB.isOpen_compl
    (fun x hx hx' => disjoint_left.1 hoff hx' (.inr hx))
    (fun x hx hx' => disjoint_left.1 hoff hx' (.inl hx)) e.isTransverse.symm
    (by rw [inter_comm, hx, ncard_singleton])
    (by rw [sdiff_eq, ← compl_union, union_comm]; exact h.2)
  have h3 : (Bᶜ \ e.curve.range) \ K.curve.range = (K.curve.range ∪ B)ᶜ ∩ e.curve.rangeᶜ := by
    ext x
    simp only [mem_sdiff, mem_compl_iff, mem_union, mem_inter_iff]
    tauto
  rw [h3] at h2
  have ho : IsOpen (K.curve.range ∪ B)ᶜ := (K.curve.isCompact_range.isClosed.union hB).isOpen_compl
  obtain ⟨y, hy, hy'⟩ := (dense_compl_range_curve K.curve).inter_open_nonempty _
    (e.curve.isCompact_range.isClosed.union hB).isOpen_compl h.nonempty
  exact ⟨⟨y, fun h => h.elim hy' fun h => hy (.inr h)⟩, h2.subset_closure inter_subset_left
    ((dense_compl_range_curve e.curve).open_subset_closure_inter ho)⟩

/-- A system of circles off the circle of a cut, which does not separate the surface together with
that circle, has a body after surgery. -/
theorem Cut.exists_isOfSystem_image (K : Cut F) {b : Fin n → SimpleClosedCurve (𝓡 2) K.base}
    (hK : ∀ i, Disjoint (a i).range K.curve.range)
    (hd : Pairwise fun i j => Disjoint (a i).range (a j).range) (hw : ∀ i, F.point ∉ (a i).range)
    (hc : IsConnected (K.curve.range ∪ ⋃ i, (a i).range)ᶜ)
    (hb : ∀ i, (b i).range = K.cap.toFun '' (a i).range) : ∃ V : Body K.base, V.IsOfSystem b := by
  refine Body.exists_isOfSystem (fun i j hij => ?_) (fun i => ?_) ?_
  · show Disjoint (b i).range (b j).range
    rw [hb, hb]
    exact K.disjoint_image_toFun (hK i) (hK j) (hd hij)
  · rw [hb]
    rintro ⟨y, hy, hye⟩
    exact hw i (K.cap.leftInvOn.injOn (disjoint_left.1 (hK i) hy) K.notMem hye ▸ hy)
  · have he : ⋃ i, (b i).range = K.cap.toFun '' ⋃ i, (a i).range := by
      rw [image_iUnion]
      exact iUnion_congr hb
    rw [he]
    exact Cut.isConnected_compl_image
      (he ▸ isClosed_iUnion_of_finite fun i => (b i).isCompact_range.isClosed)
      (disjoint_iUnion_left.2 hK) hc

/-- The surface has one handle less after surgery. -/
theorem Cut.isOfType_of_succ (K : Cut F) (h : Surface.IsOfType F (n + 1) 0 0) :
    Surface.IsOfType K.base n 0 0 := by
  obtain ⟨m, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface K.base.surface
  have hm : Surface.IsOfType K.base m 0 0 :=
    (StableMappingClass.isOfType_closedModel m).of_homeomorph e.toHomeomorph.symm
  have := (K.isOfType_succ hm).genus_unique h
  obtain rfl : m = n := by omega
  exact hm

/-- One circle of a system does not separate the surface. -/
theorem Body.IsOfSystem.isConnected_compl (h : X.IsOfSystem a) (i : Fin n) :
    IsConnected (a i).rangeᶜ := by
  have hd := dense_compl (F := F) (finite_range fun i => (a i).range).countable (P := ∅)
    countable_empty (by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩)
  rw [union_empty, sUnion_range] at hd
  exact h.2.2.1.subset_closure (compl_subset_compl.2 (subset_iUnion (fun i => (a i).range) i))
    fun x _ => hd x

/-- The order of the circles does not matter. -/
theorem IsExchangeSystem.comp_equiv (h : IsExchangeSystem V X Y a b) (τ : Fin n ≃ Fin n) :
    IsExchangeSystem V X Y (a ∘ τ) (b ∘ τ) where
  left := ⟨h.left.pos, h.left.isOfType, h.left.isOfSystem.comp_equiv τ⟩
  right := ⟨h.right.pos, h.right.isOfType, h.right.isOfSystem.comp_equiv τ⟩
  disjoint _ _ hij := h.disjoint _ _ (τ.injective.ne hij)
  exchange i := h.exchange (τ i)

/-- **Surgery on an exchanged circle.** If the first circle is exchanged for a dual one, then the
handlebodies come from exchanged ones of the surface after surgery, whose systems are the images of
the other circles. -/
theorem IsExchangeSystem.exists_cut {b b' : Fin (n + 1) → SimpleClosedCurve (𝓡 2) F}
    (h : IsExchangeSystem V X Y b b') (hn : 0 < n) (h0 : (b 0).IsTransverse (b' 0))
    (hx : ∃ x, (b 0).range ∩ (b' 0).range = {x}) :
    ∃ (K : Cut F) (e : K.Dual) (X₀ Y₀ : Body K.base)
      (γ γ' : Fin n → SimpleClosedCurve (𝓡 2) K.base), K.curve = b 0 ∧ e.curve = b' 0 ∧
        (∀ i, (γ i).range = K.cap.toFun '' (b i.succ).range) ∧
        (∀ i, (γ' i).range = K.cap.toFun '' (b' i.succ).range) ∧ IsExchangeSystem ⊤ X₀ Y₀ γ γ' ∧
          K.addCut X₀ = X ∧ K.addDual e Y₀ = Y := by
  obtain ⟨⟨-, hF, hX⟩, ⟨-, -, hY⟩, hdis, hex⟩ := h
  let K : Cut F :=
    { curve := b 0
      notMem := hX.2.1 0
      isConnected := hX.isConnected_compl 0
      cap := (b 0).nonempty_cutAndCap.some }
  let e : K.Dual := ⟨b' 0, hY.2.1 0, h0, hx⟩
  -- the other circles
  have h1 : ∀ i : Fin n, Disjoint (b i.succ).range (K.curve.range ∪ e.curve.range) := fun i =>
    disjoint_union_right.2 ⟨hX.1 (Fin.succ_ne_zero i), hdis _ _ (Fin.succ_ne_zero i)⟩
  have h2 : ∀ i : Fin n, Disjoint (b' i.succ).range (K.curve.range ∪ e.curve.range) := fun i =>
    disjoint_union_right.2 ⟨(hdis _ _ (Fin.succ_ne_zero i).symm).symm, hY.1 (Fin.succ_ne_zero i)⟩
  have h1K := fun i => (h1 i).mono_right subset_union_left
  have h2K := fun i => (h2 i).mono_right subset_union_left
  have hlift : ∀ δ : SimpleClosedCurve (𝓡 2) F, Disjoint δ.range K.curve.range →
      ∃ δ' : SimpleClosedCurve (𝓡 2) K.base, (∀ t, δ' t = K.cap.toFun (δ t)) ∧
        δ'.range = K.cap.toFun '' δ.range := fun δ h =>
    CutAndCap.exists_curve_toFun K.cap δ (disjoint_left.1 h)
  choose γ hγt hγ using fun i => hlift _ (h1K i)
  choose γ' hγt' hγ' using fun i => hlift _ (h2K i)
  have hunion : ∀ c : Fin (n + 1) → SimpleClosedCurve (𝓡 2) F,
      ⋃ i, (c i).range = (c 0).range ∪ ⋃ i : Fin n, (c i.succ).range := fun c => by
    ext x
    simp [Fin.exists_fin_succ]
  obtain ⟨X₀, hX₀⟩ := K.exists_isOfSystem_image h1K
    (fun i j hij => hX.1 ((Fin.succ_injective _).ne hij)) (fun i => hX.2.1 _)
    (hunion b ▸ hX.2.2.1) hγ
  obtain ⟨Y₀, hY₀⟩ := K.exists_isOfSystem_image h2K
    (fun i j hij => hY.1 ((Fin.succ_injective _).ne hij)) (fun i => hY.2.1 _)
    (e.isConnected_compl_union
      (isClosed_iUnion_of_finite fun i => (b' i.succ).isCompact_range.isClosed)
      (disjoint_iUnion_left.2 h2) (hunion b' ▸ hY.2.2.1)) hγ'
  have hK := K.isOfType_of_succ hF
  refine ⟨K, e, X₀, Y₀, γ, γ', rfl, rfl, hγ, hγ', ⟨⟨hn, hK, hX₀⟩, ⟨hn, hK, hY₀⟩,
    fun i j hij => ?_, fun i => ?_⟩, ?_, ?_⟩
  · rw [hγ, hγ']
    exact K.disjoint_image_toFun (h1K i) (h2K j) (hdis _ _ ((Fin.succ_injective _).ne hij))
  · refine (hex i.succ).imp (fun h => by rw [hγ, hγ', h]) fun ⟨_, ht, x, hx⟩ => ⟨?_,
      CutAndCap.isTransverse_toFun ht (disjoint_left.1 (h1K i)) (disjoint_left.1 (h2K i)) (hγt i)
        (hγt' i), K.cap.toFun x, ?_⟩
    · obtain ⟨z, hz⟩ := Body.exists_loopRepresents (F := K.base) (γ' i)
      exact Body.bounds_iff.2 ⟨z, Subgroup.mem_top z, hz⟩
    · rw [hγ, hγ']
      exact (K.cap.leftInvOn.injOn.image_inter (disjoint_left.1 (h1K i))
        (disjoint_left.1 (h2K i))).symm.trans ((congrArg _ hx).trans image_singleton)
  · rw [Cut.addCut_eq_add]
    exact (K.isOfSystem_add none hX₀ (fun i => (union_self K.curve.range).symm ▸ h1K i)
      fun i => (hγ i).symm).eq_of_range_eq hX (Fin.cases rfl fun _ => rfl)
  · exact (K.isOfSystem_add (some e) hY₀ h2 fun i => (hγ' i).symm).eq_of_range_eq hY
      (Fin.cases rfl fun _ => rfl)

/-- **Surgery on an exchanged circle**: the circles that stay do so after surgery. -/
theorem IsExchangeSystem.exists_base {b b' : Fin (n + 1) → SimpleClosedCurve (𝓡 2) F}
    (h : IsExchangeSystem V X Y b b') (hn : 0 < n) (h0 : (b 0).IsTransverse (b' 0))
    (hx : ∃ x, (b 0).range ∩ (b' 0).range = {x}) :
    ∃ (K : Cut F) (e : K.Dual) (X₀ Y₀ : Body K.base)
      (γ γ' : Fin n → SimpleClosedCurve (𝓡 2) K.base), IsExchangeSystem ⊤ X₀ Y₀ γ γ' ∧
        (∀ i, (b i.succ).range = (b' i.succ).range → (γ i).range = (γ' i).range) ∧
          K.addCut X₀ = X ∧ K.addDual e Y₀ = Y := by
  obtain ⟨K, e, X₀, Y₀, γ, γ', -, -, hγ, hγ', hE, h1, h2⟩ := h.exists_cut hn h0 hx
  exact ⟨K, e, X₀, Y₀, γ, γ', hE, fun i hi => (hγ i).trans ((congrArg _ hi).trans (hγ' i).symm), h1,
    h2⟩

end FurtherProofs.FloerNaturality
