/-
Nodes of tame Morse functions and of nearby members of families.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Family
import Canon.Lemmas.HandleCalculus.Proofs.Ends.FieldNodes
import Canon.Lemmas.HandleCalculus.Proofs.Ends.GeneralPosition
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Chain
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.Nearby

/-!
# Stability of nodes on a manifold with standard ends

A tame Morse function has standard pseudo-gradients, also generic ones which are adapted at the
critical points, hence nodes.  A diffeomorphism of compact support carries all this along.  Near
a Morse time of a tame family a family of flow maps of compact support brings the critical points
back, so the nearby members share such a field and a node: if the nodes of one function are
joined, so are those of nearby members.

## Main definitions

* `HandleCalculus.Ends.AreNodesJoined`: the nodes of two functions are joined by moves.

## Main results

* `HandleCalculus.Ends.IsMorse.exists_isGradient`, `IsGradient.exists_generic_adapted`;
* `HandleCalculus.Ends.IsMorse.exists_isNodeOf`;
* `HandleCalculus.Ends.IsTameFamily.exists_flowMap_shared`;
* `HandleCalculus.Ends.IsTameFamily.eventually_areNodesJoined_of_refl`.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends

section Gradient

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {E : Ends n M} {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin n)}

/-- A tame Morse function has a standard pseudo-gradient. -/
theorem IsMorse.exists_isGradient (hf : E.IsMorse f) : ∃ X, E.IsGradient f X := by
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  obtain ⟨K₁, hK₁, hpos⟩ := mem_cocompact.1 hf.isTame.pos
  have hfin := hf.finite_setOf_isCriticalPoint
  have : Finite {p // IsCriticalPoint (𝓡 n) f p} := hfin.to_subtype
  obtain ⟨K, hK, hKi⟩ := exists_compact_superset (hK₁.union hfin.isCompact)
  obtain ⟨U, hU, hdis⟩ := hfin.t2_separation
  choose i e he using fun q : {p // IsCriticalPoint (𝓡 n) f p} =>
    exists_isAdaptedChart hf.isMorse q.2
  have ho : ∀ q : {p // IsCriticalPoint (𝓡 n) f p}, IsOpen (U q.1 ∩ interior K) := fun q =>
    (hU q.1).2.inter isOpen_interior
  have hs : ∀ q, ((e q).restr (U q.1 ∩ interior K)).source =
      (e q).source ∩ (U q.1 ∩ interior K) := fun q => (e q).restr_source' _ (ho q)
  have hrate : Continuous fun y => differential (𝓡 n) 𝓘(ℝ, ℝ) f y (E.field y) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp
      ((hf.isMorse.1.contMDiff_tangentMap (m := ∞) le_rfl).continuous.comp
        E.contMDiff_field.continuous)
  obtain ⟨Z, hZ, hZL, -⟩ := exists_linearField_of_finite hf.isMorse.1 (c := Subtype.val)
    (fun q => (he q).toIsNormalChart.restr (ho q) ⟨(hU q.1).1, hKi (.inr q.2)⟩) (fun q => q.2)
    (fun p hp => ⟨⟨p, hp⟩, rfl⟩)
    (fun q q' hne => by
      rw [hs, hs]
      exact (hdis q.2 q'.2 fun h => hne (Subtype.ext h)).mono (fun _ h => h.2.1) fun _ h => h.2.1)
    (K := fun q => {q.1}) (fun _ => isClosed_singleton)
    (fun q => singleton_subset_iff.2
      ((hs q).symm ▸ ⟨(he q).mem_source, (hU q.1).1, hKi (.inr q.2)⟩))
    (fun _ => rfl) (L := (interior K)ᶜ)
    (fun q => disjoint_compl_right.mono_left (by rw [hs]; exact fun _ h => h.2.2))
    E.field fun x₀ hx₀ => by
      by_cases hK₀ : x₀ ∈ interior K
      · obtain ⟨W, hW, V, hV, hp⟩ := exists_local_field_pos hf.isMorse.1 hx₀
        exact ⟨W ∩ interior K, inter_mem hW (isOpen_interior.mem_nhds hK₀), V,
          hV.mono inter_subset_left, fun y hy => ⟨fun _ => hp y hy.1, fun h => absurd hy.2 h⟩⟩
      · exact ⟨_, (hrate.tendsto x₀).eventually
          (eventually_gt_nhds (hpos fun h => hK₀ (hKi (.inl h)))), E.field,
          E.contMDiff_field.contMDiffOn, fun y hy => ⟨fun _ => hy, fun _ => rfl⟩⟩
  refine ⟨Z, hZ, ?_⟩
  filter_upwards [hK.compl_mem_cocompact] with x hx
  exact hZL fun h => hx (interior_subset h)

/-- **Adapted general position.**  A standard pseudo-gradient is changed, off a closed set
without critical points, to a standard one adapted at the critical points, with linear zeros and
no orbit from a zero to another one of equal or smaller index. -/
theorem IsGradient.exists_generic_adapted (hX : E.IsGradient f X) (hf : E.IsMorse f)
    {L : Set M} (hLc : IsClosed L) (hL : ∀ p, IsCriticalPoint (𝓡 n) f p → p ∉ L) :
    ∃ X' : M → EuclideanSpace ℝ (Fin n), E.IsGradient f X' ∧ EqOn X' X L ∧
      (∀ p, IsCriticalPoint (𝓡 n) f p → IsAdaptedAt f X' p) ∧
      (∀ p, X' p = 0 → ∃ k, IsLinearZero X' p k) ∧
      ∀ φ : ℝ → M → M, IsFlowOf φ X' → ∀ x p q i j, IsLinearZero X' p i → IsLinearZero X' q j →
        j ≤ i → Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) →
        x = q := by
  obtain ⟨K, hK, hKc⟩ := hf.exists_compact_mem_interior
  obtain ⟨X₁, hX₁, hXL, had⟩ := exists_isPseudoGradient_adapted_of_finite hf.isMorse
    hf.finite_setOf_isCriticalPoint hX.pseudo (hLc.union isOpen_interior.isClosed_compl)
    (L := L ∪ (interior K)ᶜ) fun p hp h => h.elim (hL p hp) fun h => h (hKc p hp)
  have hX₁' : E.IsGradient f X₁ := ⟨hX₁, by
    filter_upwards [hX.std, hK.compl_mem_cocompact] with x h₁ h₂
    rw [hXL (.inr fun h => h₂ (interior_subset h)), h₁]⟩
  obtain ⟨X', hX', hX'L, hev, hzero, hno⟩ := hX₁'.exists_generic hf
    (fun p hp => let ⟨i, _, _, hi⟩ := (had p hp).isLinearZero; ⟨i, hi⟩) hLc hL
  exact ⟨X', hX', hX'L.trans fun x hx => hXL (.inl hx),
    fun p hp => (had p hp).congr (hev p hp), hzero, hno⟩

omit [IsManifold (𝓡 n) ∞ M] [SigmaCompactSpace M] in
/-- A diffeomorphism of compact support changes a field in a compact set only. -/
theorem eventually_fieldImage_eq (ψ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) {S : Set M} (hS : IsCompact S)
    (hψ : ∀ x ∉ S, ψ x = x) (X : M → EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ y in cocompact M, fieldImage ψ X y = X y := by
  filter_upwards [hS.compl_mem_cocompact] with y hy
  have hy' : ψ.symm y = y := ψ.injective ((ψ.apply_symm_apply y).trans (hψ y hy).symm)
  have he : ⇑ψ =ᶠ[𝓝 y] id := eventually_of_mem (hS.isClosed.isOpen_compl.mem_nhds hy) hψ
  rw [fieldImage, hy', differential, he.mfderiv_eq, mfderiv_id]
  rfl

end Gradient

namespace IsTameFamily

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {E : Ends n M} {F : ℝ → M → ℝ}

/-- Near each time the members increase along a given standard field off one compact set. -/
theorem exists_pos (hF : E.IsTameFamily F) {X : M → EuclideanSpace ℝ (Fin n)}
    (hX : E.IsStdField X) (t₀ : ℝ) : ∃ K, IsCompact K ∧
      ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (F t) x (X x) := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 (hF.eventually_pos t₀)
  obtain ⟨K, hK, hKV⟩ := mem_cocompact.1 hV
  obtain ⟨K', hK', hKX⟩ := mem_cocompact.1 hX
  refine ⟨K ∪ K', hK.union hK', mem_of_superset hU fun t ht x hx => ?_⟩
  rw [show X x = E.field x from hKX fun h => hx (.inr h)]
  exact hUV (mk_mem_prod ht (hKV fun h => hx (.inl h)))

/-- A tame function which does not move is a tame family. -/
theorem const {f : M → ℝ} (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hf : E.IsTame f) :
    E.IsTameFamily fun _ => f where
  contMDiff := hs.comp contMDiff_snd
  isTame _ := hf
  eventually_pos _ := tendsto_snd.eventually hf.pos

/-- Being a tame Morse function is an open condition on the time. -/
theorem eventually_isMorse (hF : E.IsTameFamily F) {t₀ : ℝ} (hf : E.IsMorse (F t₀)) :
    ∀ᶠ t in 𝓝 t₀, E.IsMorse (F t) := by
  obtain ⟨K, hK, hout⟩ := hF.exists_isCompact_critical t₀
  have hin : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K,
      IsCriticalPoint (𝓡 n) (F t) x → IsNondegenerateCriticalPoint (𝓡 n) (F t) x :=
    hK.eventually_forall_of_forall_eventually fun x _ =>
      (isOpen_setOf_critical_imp_nondegenerate hF.contMDiff).mem_nhds
        (x := (t₀, x)) (hf.isMorse.2 x)
  filter_upwards [hin, hout] with t h₁ h₂
  exact hF.isMorse ⟨hF.contMDiff_apply t, fun x hx => h₁ x (by_contra fun h => h₂ x h hx) hx⟩

end IsTameFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] (E : Ends 4 M)

/-- Any nodes of the two functions are joined by moves. -/
def AreNodesJoined (f g : M → ℝ) : Prop :=
  AreChainJoined E.IsNodeOf E.IsMove f g

variable {E} [T2Space M] {f : M → ℝ} {N : Node M}

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- A flow map moves no point outside a compact set. -/
theorem exists_support_of_isFlowMap {ψ : M → M} (hψ : IsFlowMap ψ) :
    ∃ S, IsCompact S ∧ ∀ x ∉ S, ψ x = x :=
  let ⟨_, _, _, _, h1, S, hS, _, hfix⟩ := hψ
  ⟨S, hS, fun x hx => (congrFun h1 x).symm.trans (hfix 1 x hx)⟩

/-- A standard pseudo-gradient of the pullback by a flow map is carried to one of the function. -/
theorem IsGradient.fieldImage {X : M → EuclideanSpace ℝ (Fin 4)} (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M)
    (hψ : IsFlowMap ψ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hX : E.IsGradient (f ∘ ψ) X) :
    E.IsGradient f (Canon.fieldImage ψ X) := by
  obtain ⟨S, hS, hψS⟩ := exists_support_of_isFlowMap hψ
  refine ⟨isPseudoGradient_fieldImage ψ hf hX.pseudo, ?_⟩
  filter_upwards [eventually_fieldImage_eq ψ hS hψS X, hX.std] with y h₁ h₂
  rw [h₁, h₂]

omit [T2Space M] in
/-- Standard cuts are carried to standard cuts by flow maps. -/
theorem IsStdCut.map {h : M → ℝ} (hs : E.IsStdCut h) (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M) (hψ : IsFlowMap ψ) :
    E.IsStdCut (h ∘ ψ.symm) := by
  obtain ⟨S, hS, hψS⟩ := exists_support_of_isFlowMap hψ
  have hev : ∀ᶠ y in cocompact M, ψ.symm y = y := by
    filter_upwards [hS.compl_mem_cocompact] with y hy
    exact ψ.injective ((ψ.apply_symm_apply y).trans (hψS y hy).symm)
  refine ⟨?_, ?_⟩
  · filter_upwards [hs.pos, hev.filter_mono inf_le_left] with y h₁ h₂
    simpa only [comp_apply, h₂] using h₁
  · filter_upwards [hs.neg, hev.filter_mono inf_le_left] with y h₁ h₂
    simpa only [comp_apply, h₂] using h₁

/-- A node of the pullback by a flow map is one move from a node of the function. -/
theorem IsNodeOf.exists_isMove (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M) (hψ : IsFlowMap ψ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (h : E.IsNodeOf (f ∘ ψ) N) :
    ∃ N', E.IsNodeOf f N' ∧ E.IsMove N N' := by
  obtain ⟨X, φ, hX, hN, hcut⟩ := h
  exact ⟨N.map ψ, ⟨_, _, hX.fieldImage ψ hψ hf, hN.map ψ, hcut.map ψ hψ⟩,
    .inl ⟨hN.isRegular, (hN.map ψ).isRegular, .inl ⟨ψ, Equiv.refl _, hψ,
      (Node.low_map ψ).symm, (Node.level_map ψ).symm, fun _ _ => rfl⟩⟩⟩

variable [SigmaCompactSpace M]

/-- A tame Morse function has a node of a pseudo-gradient adapted at every critical point. -/
theorem IsMorse.exists_adapted_fieldNode (hf : E.IsMorse f) :
    ∃ X φ, ∃ N : Node M, E.IsGradient f X ∧
      (∀ q, IsCriticalPoint (𝓡 4) f q → IsAdaptedAt f X q) ∧ IsFieldNode X φ N ∧
      E.IsStdCut N.cut := by
  obtain ⟨X₀, hX₀⟩ := hf.exists_isGradient
  obtain ⟨X, hX, -, had, hlin, hno⟩ := hX₀.exists_generic_adapted hf isClosed_empty
    fun _ _ => notMem_empty _
  obtain ⟨φ, hφ⟩ := hX.std.exists_isFlowOf hX.pseudo.contMDiff_field
  obtain ⟨N, hN, hs⟩ := hX.exists_isFieldNode hf hφ hlin fun x p q i j hp hi hq hj =>
    hno φ hφ x p q i j hp hq (by omega)
  exact ⟨X, φ, N, hX, had, hN, hs⟩

/-- A tame Morse function has a node. -/
theorem IsMorse.exists_isNodeOf (hf : E.IsMorse f) : ∃ N : Node M, E.IsNodeOf f N :=
  let ⟨X, φ, N, hX, _, hN, hs⟩ := hf.exists_adapted_fieldNode
  ⟨N, X, φ, hX, hN, hs⟩

namespace IsTameFamily

variable {F : ℝ → M → ℝ} (hF : E.IsTameFamily F) {t₀ : ℝ} (hf : E.IsMorse (F t₀))
include hF hf

omit [SigmaCompactSpace M] in
/-- **Stability.**  Near a Morse time of a tame family flow maps of compact support carry the
critical points of that member to those of the nearby members, and each adapted standard
pseudo-gradient of it is one of the nearby members carried back. -/
theorem exists_flowMap_shared :
    ∃ Ψ : ℝ → M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, (∀ x, Ψ t₀ x = x) ∧ (∀ t, IsFlowMap (Ψ t)) ∧
      E.IsTameFamily (fun t => F t ∘ Ψ t) ∧
      (∀ᶠ t in 𝓝 t₀, ∀ x, IsCriticalPoint (𝓡 4) (F t ∘ Ψ t) x ↔
        IsCriticalPoint (𝓡 4) (F t₀) x) ∧
      ∀ X : M → EuclideanSpace ℝ (Fin 4), E.IsGradient (F t₀) X →
        (∀ p, IsCriticalPoint (𝓡 4) (F t₀) p → IsAdaptedAt (F t₀) X p) →
        ∀ᶠ t in 𝓝 t₀, E.IsGradient (F t ∘ Ψ t) X := by
  have hfin := hf.finite_setOf_isCriticalPoint
  obtain ⟨K₁, hK₁, hout⟩ := hF.exists_isCompact_critical t₀
  obtain ⟨c, hc0, hcs, hciff⟩ :=
    exists_critical_curves_of_compact hF.contMDiff hf.isMorse hfin hK₁ hout
  have : Finite {p // IsCriticalPoint (𝓡 4) (F t₀) p} := hfin.to_subtype
  obtain ⟨K, hK, hKc⟩ := hf.exists_compact_mem_interior
  obtain ⟨U, hU, hdis⟩ := hfin.t2_separation
  obtain ⟨Ψ, hΨ, hΨ0, hΨf, hΨS, hΨc⟩ := exists_family_follow_points hcs
    (W := fun q => U q.1 ∩ interior K)
    (fun q => by
      rw [hc0 q]
      exact ((hU q.1).2.inter isOpen_interior).mem_nhds ⟨(hU q.1).1, hKc q.1 q.2⟩)
    fun q q' hne => (hdis q.2 q'.2 fun h => hne (Subtype.ext h)).mono inter_subset_left
      inter_subset_left
  set G : ℝ → M → ℝ := fun t => F t ∘ Ψ t
  have hG : E.IsTameFamily G := hF.congr (hF.contMDiff.comp (contMDiff_fst.prodMk hΨ)) hK
    fun t x hx => congrArg (F t) (hΨS t x fun j h => hx (interior_subset h.2))
  have hG0 : G t₀ = F t₀ := funext fun x => congrArg (F t₀) (hΨ0 x)
  have hcrit : ∀ᶠ t in 𝓝 t₀, ∀ x, IsCriticalPoint (𝓡 4) (G t) x ↔
      IsCriticalPoint (𝓡 4) (F t₀) x := by
    filter_upwards [hciff, hΨc] with t ht htc x
    rw [show IsCriticalPoint (𝓡 4) (G t) x ↔ IsCriticalPoint (𝓡 4) (F t) (Ψ t x) from
      isCriticalPoint_comp_diffeomorph_iff (Ψ t), ht]
    constructor
    · rintro ⟨q, hq⟩
      have hq' := htc q
      rw [hc0 q, ← hq] at hq'
      exact (Ψ t).injective hq' ▸ q.2
    · intro hx
      refine ⟨⟨x, hx⟩, ?_⟩
      have hq' := htc ⟨x, hx⟩
      rwa [hc0] at hq'
  refine ⟨Ψ, hΨ0, hΨf, hG, hcrit, fun X hX hlin => ?_⟩
  obtain ⟨K₂, hK₂, hpos⟩ := hG.exists_pos hX.std t₀
  exact (eventually_isPseudoGradient_of_compact hG.contMDiff (hG0.symm ▸ hX.pseudo)
    (fun p hp => hG0.symm ▸ hlin p (hG0 ▸ hp)) (hcrit.mono fun t ht x => hG0.symm ▸ ht x)
    hK₂ hpos).mono fun t ht => ⟨ht, hX.std⟩

/-- If any two nodes of one function are joined, the nodes of nearby Morse members of a tame
family are joined. -/
theorem eventually_areNodesJoined_of_refl
    (hfix : ∀ g : M → ℝ, E.IsMorse g → E.AreNodesJoined g g) :
    ∀ᶠ t in 𝓝 t₀, E.AreNodesJoined (F t₀) (F t) := by
  obtain ⟨Ψ, -, hΨf, -, -, hshare⟩ := hF.exists_flowMap_shared hf
  obtain ⟨X, φ, N₀, hX, hXad, hN₀, hs⟩ := hf.exists_adapted_fieldNode
  filter_upwards [hshare X hX hXad, hF.eventually_isMorse hf] with t hXt hft
  obtain ⟨N₁, hN₁, hmove⟩ := IsNodeOf.exists_isMove (Ψ t) (hΨf t) hft.isMorse.1
    (N := N₀) ⟨X, φ, hXt, hN₀, hs⟩
  intro N N' hN hN'
  exact .trans _ _ _ (hfix _ hf N N₀ hN ⟨X, φ, hX, hN₀, hs⟩)
    (.trans _ _ _ (.rel _ _ hmove) (hfix _ hft N₁ N' hN₁ hN'))

end IsTameFamily

end Ends

end HandleCalculus

end
