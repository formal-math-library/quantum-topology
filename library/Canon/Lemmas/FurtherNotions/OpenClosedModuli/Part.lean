/-
Open parts of families of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.CompositeOfPieces
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Part

/-!
# Parts of a family of surfaces

An open part of the surface under a family that is bounded by collars carries a family of surfaces.
Holomorphic open embeddings are given on pieces that cover a surface.

## Main definitions

* `FurtherNotions.OpenClosedModuli.IsBoundedPart`: an open part that is bounded by collars.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_desc_of_pieces`
* `FurtherNotions.OpenClosedModuli.IsBoundedPart.exists_family`
-/

open Set Filter Topology Function Manifold TopologicalSpace ChainFactorization
open StatementNotions.OpenModuli
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

section Pieces

variable {n : ℕ} {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  {I : ExtendedSimplex n → ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
  {J : ExtendedSimplex n → ∀ x : T, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}

/-- A map of the half-plane that is a holomorphic open embedding of an open part is a constant
family of collars. -/
theorem isCollar_const {V : Opens (EuclideanHalfSpace 2)} {g : EuclideanHalfSpace 2 → S}
    (h : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ g x) (hg : InjOn g V)
    (hI : ∀ b, ∀ x ∈ V, ∀ v : Plane, mfderiv (𝓡∂ 2) (𝓡∂ 2) g x (planeI v) =
      I b (g x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) g x v)) (E : Set V) :
    IsCollar I (fun _ z => g z.1) E := by
  refine ⟨isEmbeddingFamily_const (fun z => IsLocalDiffeomorphAt.comp
    (hf := isLocalDiffeomorph_subtype_val V z) (hg := h z.1 z.2)) (fun z w hzw =>
      Subtype.ext (hg z.2 w.2 hzw)) n, fun b z v => ?_, fun _ _ _ _ => rfl⟩
  have h1 := mfderiv_comp z ((h z.1 z.2).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := 1) (I := 𝓡∂ 2) z).mdifferentiableAt one_ne_zero)
  rw [mfderiv_opens_subtype_val] at h1
  exact (DFunLike.congr_fun h1 (planeI v)).trans ((hI b z.1 z.2 v).trans
    (congrArg (I b (g z.1)) (DFunLike.congr_fun h1 v).symm))

/-- Holomorphic open embeddings of pieces that cover a surface are the restrictions of one. -/
theorem exists_desc_of_pieces {ι : Type*} {V : ι → Opens (EuclideanHalfSpace 2)}
    {a : ∀ k, ExtendedSimplex n → V k → S} {c : ∀ k, ExtendedSimplex n → V k → T}
    (ha : ∀ k, IsCollar I (a k) ∅) (hc : ∀ k, IsCollar J (c k) ∅)
    (hS : ∀ b x, ∃ k z, a k b z = x) (h : ∀ b k k' z w, a k b z = a k' b w ↔ c k b z = c k' b w) :
    ∃ f : ExtendedSimplex n → S → T, IsEmbeddingFamily f ∧
      (∀ b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (f b) x (I b x v) =
        J b (f b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f b) x v)) ∧ ∀ b k z, f b (a k b z) = c k b z := by
  choose k z hkz using hS
  have hf : ∀ b k' w, c (k b (a k' b w)) b (z b (a k' b w)) = c k' b w := fun b k' w =>
    (h b _ _ _ _).1 (hkz b _)
  have he : IsEmbeddingFamily fun b x => c (k b x) b (z b x) := by
    refine ⟨fun b x y hxy => ?_, fun ⟨b, x⟩ => ?_⟩
    · rw [← hkz b x, ← hkz b y]
      exact (h b _ _ _ _).2 hxy
    · obtain ⟨k', w, rfl⟩ : ∃ k' w, a k' b w = x := ⟨_, _, hkz b x⟩
      exact isLocalDiffeomorphAt_of_eventually_comp_eq (w := (b, w))
        (ψ := fun q : ExtendedSimplex n × S => (q.1, c (k q.1 q.2) q.1 (z q.1 q.2)))
        ((ha k').1.isLocalDiffeomorph (b, w)) ((hc k').1.isLocalDiffeomorph (b, w))
        (Eventually.of_forall fun q => Prod.ext rfl (hf q.1 k' q.2))
  refine ⟨_, he, fun b x v => ?_, hf⟩
  obtain ⟨k', w, rfl⟩ : ∃ k' w, a k' b w = x := ⟨_, _, hkz b x⟩
  obtain ⟨v, rfl⟩ := (ha k').1.surjective_mfderiv b w v
  have h1 : ∀ u : Plane, (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x => c (k b x) b (z b x)) (a k' b w)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (a k' b) w u) : Plane) =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (c k' b) w u := fun u => by
    rw [← show (fun x => c (k b x) b (z b x)) ∘ a k' b = c k' b from funext (hf b k')]
    exact (DFunLike.congr_fun (mfderiv_comp w (he.mdifferentiableAt b _)
      ((ha k').1.mdifferentiableAt b w)) u).symm
  have h2 : ∀ y, y = c k' b w → ∀ u : Plane, (J b y u : Plane) = J b (c k' b w) u := by
    rintro _ rfl u
    rfl
  refine (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x => c (k b x) b (z b x)) (a k' b w))
    ((ha k').2.1 b w v)).symm.trans ?_
  exact (h1 _).trans (((hc k').2.1 b w v).trans
    ((congrArg (J b (c k' b w)) (h1 v).symm).trans (h2 _ (hf b k' w) _).symm))

end Pieces

/-- The images of maps to a subtype. -/
theorem mem_iUnion_image_mk_iff {S κ : Type*} {V : κ → Type*} {U : Set S} {f : ∀ k, V k → S}
    (h : ∀ k z, f k z ∈ U) (E : ∀ k, Set (V k)) (x : U) :
    x ∈ ⋃ k, (fun z => (⟨f k z, h k z⟩ : U)) '' E k ↔ x.1 ∈ ⋃ k, f k '' E k := by
  simp only [mem_iUnion, mem_image, Subtype.ext_iff]

variable {L : Type u} {α β γ δ : OpenClosedBoundary L} {n : ℕ}

/-- The incoming collars leave a neighbourhood of every point as the radius tends to `1`. -/
theorem exists_le_radius (Z : OpenClosedFamily α β n) (k : Fin α.numClosed ⊕ Fin α.numOpen)
    (b : ExtendedSimplex n) (x : Z.carrier) :
    ∃ s > 1, ∀ᶠ y in 𝓝 x, ∀ z, Z.incoming k b z = y → s ≤ collarRadius k z := by
  have : LocallyCompactSpace Z.carrier := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  obtain ⟨t, ht, h⟩ := mem_comap.1 (Z.tendsto_incoming k b hK.compl_mem_cocompact)
  obtain ⟨s, hs, hst⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ht
  refine ⟨s, hs, mem_of_superset hx fun y hy z hz => not_lt.1 fun hs => ?_⟩
  exact h (hst ⟨z.2.1, hs⟩) (show Z.incoming k b z ∈ K from hz ▸ hy)

/-- The outgoing collars leave a neighbourhood of every point as the radius tends to `8`. -/
theorem exists_radius_le (Z : OpenClosedFamily α β n) (k : Fin β.numClosed ⊕ Fin β.numOpen)
    (b : ExtendedSimplex n) (x : Z.carrier) :
    ∃ s < 8, ∀ᶠ y in 𝓝 x, ∀ z, Z.outgoing k b z = y → collarRadius k z ≤ s := by
  have : LocallyCompactSpace Z.carrier := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  obtain ⟨t, ht, h⟩ := mem_comap.1 (Z.tendsto_outgoing k b hK.compl_mem_cocompact)
  obtain ⟨s, hs, hst⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 ht
  refine ⟨s, hs, mem_of_superset hx fun y hy z hz => not_lt.1 fun hs => ?_⟩
  exact h (hst ⟨hs, z.2.2⟩) (show Z.outgoing k b z ∈ K from hz ▸ hy)

/-- An open part `U` of the surface under a family that is bounded by incoming collars `a` and
outgoing collars `c`. -/
structure IsBoundedPart (Z : OpenClosedFamily α β n) (U : Opens Z.carrier)
    (a : ∀ k : Fin γ.numClosed ⊕ Fin γ.numOpen, ExtendedSimplex n → collar k → Z.carrier)
    (c : ∀ k : Fin δ.numClosed ⊕ Fin δ.numOpen, ExtendedSimplex n → collar k → Z.carrier) :
    Prop where
  isCollar_incoming : ∀ k, IsCollar Z.J (a k) {z | collarRadius k z < 2}
  isCollar_outgoing : ∀ k, IsCollar Z.J (c k) {z | 4 < collarRadius k z}
  incoming_mem : ∀ k b z, a k b z ∈ U
  outgoing_mem : ∀ k b z, c k b z ∈ U
  exists_le_radius : ∀ k b, ∀ x ∈ U, ∃ s > 1, ∀ᶠ y in 𝓝 x, ∀ z, a k b z = y → s ≤ collarRadius k z
  exists_radius_le : ∀ k b, ∀ x ∈ U, ∃ s < 8, ∀ᶠ y in 𝓝 x, ∀ z, c k b z = y → collarRadius k z ≤ s
  eq_of_incoming : ∀ k k' b z z', a k b z = a k' b z' → k = k'
  eq_of_outgoing : ∀ k k' b z z', c k b z = c k' b z' → k = k'
  radius_le_radius : ∀ k k' b z w, a k b z = c k' b w → collarRadius k' w ≤ collarRadius k z
  isCompact_core : ∀ b, IsCompact ((U : Set Z.carrier) \
    ((⋃ k, a k b '' {z | collarRadius k z < 2}) ∪ ⋃ k, c k b '' {z | 4 < collarRadius k z}))
  label_incoming : ∀ k b z (x : (𝓡∂ 2).boundary Z.carrier), x.1 = a (.inr k) b z →
    Z.label x = if z.1.1 1 < 0 then γ.src k else γ.tgt k
  label_outgoing : ∀ k b z (x : (𝓡∂ 2).boundary Z.carrier), x.1 = c (.inr k) b z →
    Z.label x = if z.1.1 1 < 0 then δ.src k else δ.tgt k

/-- **An open part of a family of surfaces** that is bounded by collars is a family of surfaces. -/
theorem IsBoundedPart.exists_family {Z : OpenClosedFamily α β n} {U : Opens Z.carrier}
    {a : ∀ k : Fin γ.numClosed ⊕ Fin γ.numOpen, ExtendedSimplex n → collar k → Z.carrier}
    {c : ∀ k : Fin δ.numClosed ⊕ Fin δ.numOpen, ExtendedSimplex n → collar k → Z.carrier}
    (h : IsBoundedPart Z U a c)
    (hb : ∀ b, ∀ x ∈ U, (connectedComponentIn U x ∩ (𝓡∂ 2).boundary Z.carrier).Nonempty ∨
      ∃ k z, a (.inl k) b z ∈ connectedComponentIn U x) :
    ∃ (Y : OpenClosedFamily γ δ n) (f : Y.carrier → Z.carrier),
      OpenClosedFamily.IsEmbedding Y Z (fun _ => f) ∧ range f = U ∧
      (∀ b k z, f (Y.incoming k b z) = a k b z) ∧ ∀ b k z, f (Y.outgoing k b z) = c k b z := by
  obtain ⟨ha, hc, haU, hcU, ha1, hc8, haa, hcc, hac, hK, hla, hlc⟩ := h
  have hv : IsEmbeddingFamily fun _ : ExtendedSimplex n => (Subtype.val : U → Z.carrier) :=
    .const n (isLocalDiffeomorph_subtype_val U) Subtype.val_injective
  have b₀ : ExtendedSimplex n := Classical.arbitrary _
  have hcol : ∀ {V : Opens (EuclideanHalfSpace 2)} {c : ExtendedSimplex n → V → Z.carrier}
      {E : Set V} (hc : IsCollar Z.J c E) (h : ∀ b z, c b z ∈ U),
      IsCollar (pullbackEnd (fun _ => (Subtype.val : U → Z.carrier)) Z.J)
        (fun b z => ⟨c b z, h b z⟩) E := fun {V c E} hc h => by
    obtain ⟨C, hC, hC'⟩ := hv.exists_lift hc.1 fun b z => ⟨⟨c b z, h b z⟩, rfl⟩
    obtain rfl : C = fun b z => ⟨c b z, h b z⟩ := funext fun b => funext fun z =>
      Subtype.ext (hC' b z)
    refine ⟨hC, fun b z v => (hv.isInvertible_mfderiv b _).injective ?_,
      fun b b' z hz => Subtype.ext (hc.2.2 b b' z hz)⟩
    have h1 := mfderiv_comp z (hv.mdifferentiableAt b _) (hC.mdifferentiableAt b z)
    rw [mfderiv_pullbackEnd hv]
    exact (DFunLike.congr_fun h1 _).symm.trans ((hc.2.1 b z v).trans
      (congrArg _ (DFunLike.congr_fun h1 v)))
  have hb' : ∀ x : U, x.1 ∈ (𝓡∂ 2).boundary Z.carrier ↔ x ∈ (𝓡∂ 2).boundary U := fun x =>
    hv.mem_boundary_iff b₀
  let Y : OpenClosedFamily γ δ n :=
    { carrier := U
      J := pullbackEnd (fun _ => Subtype.val) Z.J
      isComplexFamily := Z.isComplexFamily.pullback hv
      incoming := fun k b z => ⟨a k b z, haU k b z⟩
      isCollar_incoming := fun k => hcol (ha k) (haU k)
      tendsto_incoming := fun k b => tendsto_cocompact_of_forall fun x => by
        obtain ⟨s, hs, h⟩ := ha1 k b x.1 x.2
        refine ⟨_, preimage_mem_comap (Ioo_mem_nhdsGT hs),
          (continuous_subtype_val.continuousAt.eventually h).mono fun y hy z hz e => ?_⟩
        exact (hy z (congrArg Subtype.val e)).not_gt hz.2
      incoming_ne := fun k k' hk b z z' h => hk (haa k k' b z z' (congrArg Subtype.val h))
      outgoing := fun k b z => ⟨c k b z, hcU k b z⟩
      isCollar_outgoing := fun k => hcol (hc k) (hcU k)
      tendsto_outgoing := fun k b => tendsto_cocompact_of_forall fun x => by
        obtain ⟨s, hs, h⟩ := hc8 k b x.1 x.2
        refine ⟨_, preimage_mem_comap (Ioo_mem_nhdsLT hs),
          (continuous_subtype_val.continuousAt.eventually h).mono fun y hy z hz e => ?_⟩
        exact (hy z (congrArg Subtype.val e)).not_gt hz.1
      outgoing_ne := fun k k' hk b z z' h => hk (hcc k k' b z z' (congrArg Subtype.val h))
      radius_le_radius := fun k k' b z w h => hac k k' b z w (congrArg Subtype.val h)
      isCompact_core := fun b => by
        refine (congrArg IsCompact (ext fun x => ?_)).mpr <|
          (IsInducing.subtypeVal.isCompact_preimage_iff fun x hx => ⟨⟨x, hx.1⟩, rfl⟩).2 (hK b)
        exact ⟨fun h => ⟨x.2, fun h' => h <| h'.imp
          (mem_iUnion_image_mk_iff _ _ x).2 (mem_iUnion_image_mk_iff _ _ x).2⟩,
          fun h h' => h.2 <| h'.imp
            (mem_iUnion_image_mk_iff _ _ x).1 (mem_iUnion_image_mk_iff _ _ x).1⟩
      nonempty_boundary := fun b x => by
        have hx : ∀ y ∈ connectedComponentIn (U : Set Z.carrier) x.1, ∃ h : y ∈ U,
            (⟨y, h⟩ : U) ∈ connectedComponent x := fun y hy => by
          rw [connectedComponentIn_eq_image x.2] at hy
          obtain ⟨y, hy, rfl⟩ := hy
          exact ⟨y.2, hy⟩
        rcases hb b x.1 x.2 with ⟨y, hy, hy'⟩ | ⟨k, z, hz⟩
        · obtain ⟨h, h'⟩ := hx y hy
          exact .inl ⟨_, h', (hb' _).1 hy'⟩
        · obtain ⟨_, h'⟩ := hx _ hz
          exact .inr ⟨k, z, h'⟩
      label := fun x => Z.label ⟨x.1.1, (hb' x.1).2 x.2⟩
      isLocallyConstant_label := Z.isLocallyConstant_label.comp_continuous (by fun_prop)
      label_incoming := fun k b z x hx => hla k b z _ (congrArg Subtype.val hx)
      label_outgoing := fun k b z x hx => hlc k b z _ (congrArg Subtype.val hx) }
  refine ⟨Y, Subtype.val, ⟨⟨hv, fun b x v => ⟨0, 1, one_pos, ?_⟩, fun b x y h => ?_⟩,
    fun b x v => mfderiv_pullbackEnd hv b x v⟩, Subtype.range_coe, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩
  · rw [zero_smul, one_smul, zero_add]
    exact mfderiv_pullbackEnd hv b x v
  · exact congrArg Z.label (Subtype.ext h.symm)

end FurtherNotions.OpenClosedModuli

end
