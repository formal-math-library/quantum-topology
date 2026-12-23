import Canon.Lemmas.FurtherNotions.EmbeddedCut.LowerPart

/-!
# The upper part of a proper submanifold

The reflection `(v, s) ↦ (v, 1 - s)`, which is `rescale V 1 0`, turns the lower part of a member of
`Sub(V)` into its upper part.

## Main results

* `FurtherNotions.EmbeddedCut.upperPart_mem`: the upper part is in `Sub(V)`.
* `FurtherNotions.EmbeddedCut.continuous_upperPart`: it varies continuously.
-/

open Set Function Topology Filter Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.EmbeddedCut

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : Set (V × ℝ)} {a b : ℝ}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Two rescalings in succession. -/
theorem rescale_rescale (a b c d : ℝ) (N : Set (V × ℝ)) :
    rescale V a b (rescale V c d N) = rescale V (c + (d - c) * a) (c + (d - c) * b) N := by
  ext ⟨v, s⟩
  simp only [rescale, mem_preimage]
  ring_nf

/-- A rescaled set is transverse to the levels that come from transverse levels. -/
theorem isTransverseAt_rescale (hab : a ≠ b) {s : ℝ} (h : IsTransverseAt V N (a + (b - a) * s)) :
    IsTransverseAt V (rescale V a b N) s := by
  rintro ⟨v, _⟩ hx rfl
  obtain ⟨γ, hγ, hγ0, hγN, hγ'⟩ := h _ hx rfl
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  refine ⟨fun s => ((γ s).1, ((γ s).2 - a) / (b - a)), by fun_prop, by simp [hγ0, hba], ?_, ?_⟩
  · filter_upwards [hγN] with s hs
    simpa [rescale, mul_div_cancel₀ _ hba] using hs
  · have hd := (hγ.differentiable (by simp) 0).hasDerivAt
    have h1 := (ContinuousLinearMap.fst ℝ V ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
    have h2 := (ContinuousLinearMap.snd ℝ V ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
    have h3 := congrArg Prod.snd (h1.prodMk ((h2.sub_const a).div_const (b - a))).deriv
    exact fun h0 => div_ne_zero hγ' hba (h3.symm.trans h0)

variable [FiniteDimensional ℝ V] {n : ℕ} [NeZero n]

/-- The reflections of a family of embeddings with images in `Sub(V)`. -/
theorem exists_emb_reflection (M : Type*) [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] :
    ∃ g : {f : Emb (V × ℝ) (𝓡∂ n) M // range f.1 ∈ properSubmanifolds V n} →
        {f : Emb (V × ℝ) (𝓡∂ n) M // range f.1 ∈ properSubmanifolds V n}, Continuous g ∧
      ∀ f, range (g f).1.1 = rescale V 1 0 (range f.1.1) := by
  obtain ⟨g, hg, hgx⟩ := exists_emb_affine_comp
    (T := {f : Emb (V × ℝ) (𝓡∂ n) M // range f.1 ∈ properSubmanifolds V n}) (i := id) contMDiff_id
    injective_id (fun x => by rw [mfderiv_id]; exact injective_id) continuous_subtype_val
    (A := fun _ => (ContinuousLinearMap.fst ℝ V ℝ).prod (-.snd ℝ V ℝ)) continuous_const
    (fun _ p p' hp => by simpa [Prod.ext_iff] using hp) (c := fun _ => (0, 1)) continuous_const
  have hgx' (f) (x : M) : (g f).1 x = ((f.1.1 x).1, 1 - (f.1.1 x).2) := by
    rw [hgx]
    ext <;> simp [sub_eq_neg_add]
  refine ⟨fun f => ⟨g f, range_mem_properSubmanifolds (g f).2 (fun x => ?_) ?_⟩, hg.subtype_mk _,
    fun f => ?_⟩
  · have h := f.2.2.1 (mem_range_self x)
    rw [hgx']
    exact ⟨sub_nonneg.2 h.2, sub_le_self _ h.1⟩
  · ext x
    rw [← preimage_ends_eq_boundary f.1.2 f.2, mem_preimage, mem_preimage, hgx', mem_ofPred_eq,
      mem_ofPred_eq, sub_eq_zero, sub_eq_self, eq_comm (a := 1), or_comm]
  · ext ⟨v, s⟩
    constructor
    · rintro ⟨x, hx⟩
      rw [hgx', Prod.mk_inj] at hx
      exact ⟨x, by simp [← hx.1, ← hx.2]⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, by simp [hgx', hx]⟩

/-- The reflection of a member of `Sub(V)` is in `Sub(V)`. -/
theorem reflection_mem (hN : N ∈ properSubmanifolds V n) :
    rescale V 1 0 N ∈ properSubmanifolds V n := by
  obtain ⟨hK, -, cs, hM, hval, -⟩ := id hN
  have : CompactSpace N := isCompact_iff_compactSpace.1 hK
  obtain ⟨g, -, hg⟩ := exists_emb_reflection (V := V) (n := n) N
  have hr : range (Subtype.val : N → V × ℝ) = N := Subtype.range_coe
  let f : Emb (V × ℝ) (𝓡∂ n) N := ⟨⟨Subtype.val, hval.contMDiff⟩, hval⟩
  have h := (g ⟨f, hr.symm ▸ hN⟩).2
  rwa [hg, show range f.1 = N from hr] at h

/-- The reflection of a member of `Sub(V)` varies continuously. -/
theorem continuous_reflection : Continuous fun N : properSubmanifolds V n =>
    (⟨_, reflection_mem N.2⟩ : properSubmanifolds V n) := by
  refine continuous_def.2 fun W hW => (isOpen_imageTopology_iff _ _).2 fun M _ _ _ _ => ?_
  obtain ⟨g, hg, hgr⟩ := exists_emb_reflection (V := V) (n := n) M
  convert ((isOpen_imageTopology_iff _ _).1 hW M _ _ _ inferInstance).preimage hg using 1
  ext f
  simp only [mem_preimage, ← hgr]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The upper part is the reflection of the lower part of the reflection. -/
theorem upperPart_eq (a : ℝ) (N : Set (V × ℝ)) : rescale V a 1 (N ∩ slab V a 1) =
    rescale V 1 0 (rescale V 0 (1 - a) (rescale V 1 0 N ∩ slab V 0 (1 - a))) := by
  ext ⟨v, s⟩
  simp only [rescale, slab, mem_preimage, mem_inter_iff, mem_Icc]
  rw [show 1 + (0 - 1) * (0 + (1 - a - 0) * (1 + (0 - 1) * s)) = a + (1 - a) * s by ring]
  refine and_congr_right fun _ => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

omit [FiniteDimensional ℝ V] in
/-- The reflection is transverse to the reflected level. -/
theorem isTransverseAt_reflection (h : IsTransverseAt V N a) :
    IsTransverseAt V (rescale V 1 0 N) (1 - a) :=
  isTransverseAt_rescale one_ne_zero (by rwa [show 1 + (0 - 1) * (1 - a) = a by ring])

/-- The part of `N` above a transverse level, stretched to `V × [0, 1]`, lies in `Sub(V)`. -/
theorem upperPart_mem (hN : N ∈ properSubmanifolds V n) (ha : a ∈ Ioo 0 1)
    (h : IsTransverseAt V N a) : rescale V a 1 (N ∩ slab V a 1) ∈ properSubmanifolds V n := by
  rw [upperPart_eq]
  exact reflection_mem (lowerPart_mem (reflection_mem hN) ⟨sub_pos.2 ha.2, sub_lt_self _ ha.1⟩
    (isTransverseAt_reflection h))

/-- The part of a submanifold above a transverse level varies continuously. -/
theorem continuous_upperPart {T : Type*} [TopologicalSpace T] {a : T → ℝ} (ha : Continuous a)
    {N P : T → properSubmanifolds V n} (hN : Continuous N) (h01 : ∀ t, a t ∈ Ioo 0 1)
    (h : ∀ t, IsTransverseAt V (N t) (a t))
    (hP : ∀ t, (P t : Set (V × ℝ)) = rescale V (a t) 1 (N t ∩ slab V (a t) 1)) : Continuous P := by
  have h01' (t : T) : 1 - a t ∈ Ioo 0 1 := ⟨sub_pos.2 (h01 t).2, sub_lt_self _ (h01 t).1⟩
  let L : T → properSubmanifolds V n := fun t =>
    ⟨_, lowerPart_mem (reflection_mem (N t).2) (h01' t) (isTransverseAt_reflection (h t))⟩
  have hL : Continuous L := continuous_lowerPart (continuous_const.sub ha)
    (continuous_reflection.comp hN) h01' (fun t => isTransverseAt_reflection (h t)) fun _ => rfl
  exact (continuous_reflection.comp hL).congr fun t =>
    Subtype.ext ((upperPart_eq _ _).symm.trans (hP t).symm)

end FurtherNotions.EmbeddedCut
