/-
The skein module of an open part of a 3-manifold into which every compact set can be pushed by
maps that keep this part.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.PointRemoval
import Canon.Lemmas.Skein.PunctureIsotopy

/-!
# Skein modules of open parts that engulf compact sets

Let `U` be an open part of an oriented 3-manifold `M` such that every compact set of `M` is carried
into `U` by the last stage of a smooth family of embeddings of `M` in itself which starts at the
identity and keeps `U`.  Then the inclusion of `U` induces a bijection of skein modules.

An isotopy of framed links lives in a compact set.  Pushed into `U`, it becomes an isotopy of `U`,
and framed links of `U` are isotopic in `U` to their images under the push.

## Main results

* `FurtherNotions.PointAction.exists_isCompact_isotopicB`: an isotopy lives in a compact set.
* `FurtherNotions.PointAction.bijective_map_subtype_val_of_push`: the bijection.
-/

open Set Function TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PointAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The union of the bands of a smooth family, for the times in `[0, 1]`, lies in a compact set. -/
theorem exists_isCompact_bandSet {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => F q.1 i q.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u)) :
    ∃ C : Set M, IsCompact C ∧ ∀ u ∈ Icc (0 : ℝ) 1, bandSet (F u) ⊆ C := by
  refine ⟨⋃ i, (fun q : ℝ × ℝ × ℝ => F q.1 i q.2) '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc (-1) 1),
    isCompact_iUnion fun i => (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (hF i),
    ?_⟩
  rintro u hu _ ⟨i, s, t, ht, rfl⟩
  refine mem_iUnion.2 ⟨i, (u, Int.fract s, t), ⟨hu, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
    abs_le.1 ht⟩, ?_⟩
  have h := (hband u hu).apply_add_int i (Int.fract s) t ⌊s⌋
  rw [Int.fract_add_floor] at h
  exact h.symm

/-- **An isotopy lives in a compact set.**  For two isotopic framed links there is a compact set
such that they are isotopic in every open part containing it. -/
theorem exists_isCompact_isotopicB [IsManifold I ∞ M] {L L' : FramedLink I M}
    (h : L.IsotopicB L') :
    ∃ C : Set M, IsCompact C ∧ (L : Set M) ⊆ C ∧ (L' : Set M) ⊆ C ∧ ∀ V : Opens M, C ⊆ V →
      ∀ K K' : FramedLink I V, Subtype.val '' (K : Set V) = (L : Set M) →
        Subtype.val '' (K' : Set V) = (L' : Set M) → K.IsotopicB K' := by
  induction h with
  | rel L L' h =>
    obtain ⟨n, F, hF, hband, h0, h1⟩ := h
    obtain ⟨C, hC, hFC⟩ := exists_isCompact_bandSet (fun i => (hF i).continuous) hband
    refine ⟨C, hC, h0 ▸ hFC 0 ⟨le_rfl, zero_le_one⟩, h1 ▸ hFC 1 ⟨zero_le_one, le_rfl⟩,
      fun V hV K K' hK hK' => ?_⟩
    exact (FramedLink.bandIsotopic_opens_of_forall_mem hF hband
      (fun u hu i s t ht => hV (hFC u hu ⟨i, s, t, ht, rfl⟩)) (hK.trans h0)
      (hK'.trans h1)).isotopic
  | refl L =>
    refine ⟨L, L.isCompact_coe, subset_rfl, subset_rfl, fun V _ K K' hK hK' => ?_⟩
    rw [FramedLink.ext (image_injective.2 Subtype.val_injective (hK.trans hK'.symm))]
    exact Relation.EqvGen.refl _
  | symm L L' _ ih =>
    obtain ⟨C, hC, hL, hL', h⟩ := ih
    exact ⟨C, hC, hL', hL, fun V hV K K' hK hK' => Relation.EqvGen.symm _ _ (h V hV K' K hK' hK)⟩
  | trans L L' L'' _ _ ih ih' =>
    obtain ⟨C, hC, hL, hL', h⟩ := ih
    obtain ⟨C', hC', -, hL'', h'⟩ := ih'
    refine ⟨C ∪ C', hC.union hC', hL.trans subset_union_left, hL''.trans subset_union_right,
      fun V hV K K'' hK hK'' => ?_⟩
    have hCV := subset_union_left.trans hV
    obtain ⟨K', hK'⟩ := L'.exists_opens (hL'.trans hCV)
    exact Relation.EqvGen.trans _ _ _ (h V hCV K K' hK hK')
      (h' V (subset_union_right.trans hV) K' K'' hK' hK'')

variable [IsManifold I ∞ M]

/-- **An open part that engulfs compact sets has the same skein module.**  Suppose that every
compact set of an oriented 3-manifold is carried into the open part `U` by the last stage of a
smooth family of injective orientation-preserving maps which starts at the identity and keeps
`U`.  Then the inclusion of `U` induces a bijection of skein modules. -/
theorem bijective_map_subtype_val_of_push [T2Space M] [CompleteSpace E]
    (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
    (A : Rˣ) (U : Opens M)
    (hpush : ∀ C : Set M, IsCompact C → ∃ G : ℝ → M → M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => G p.1 p.2) ∧ (∀ u, Injective (G u)) ∧
        (∀ u, o.Preserves o (G u)) ∧ G 0 = id ∧ (∀ u, ∀ x ∈ U, G u x ∈ U) ∧ G 1 '' C ⊆ U) :
    Bijective (SkeinModule.map (o.restrictOpens U) o R A (Subtype.val : U → M)) := by
  refine SkeinModule.bijective_map_subtype_val_of_family hE o R A U (fun C hC _ => ?_)
    fun K₀ K₁ h => ?_
  · obtain ⟨G, hG, hinj, ho, h0, -, hGC⟩ := hpush C hC
    exact ⟨G, hG, hinj, ho, h0, hGC⟩
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨C, hC, hC₀, hC₁, hiso⟩ := exists_isCompact_isotopicB h
  obtain ⟨G, hG, hinj, ho, h0, hGU, hGC⟩ := hpush C hC
  have hGu : ∀ u, ContMDiff I I ∞ (G u) := fun u =>
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  -- the part which the last stage carries into `U`
  let V : Opens M := ⟨G 1 ⁻¹' (U : Set M), U.isOpen.preimage (hGu 1).continuous⟩
  let g : V → U := fun v => ⟨G 1 v, v.2⟩
  have hg : ContMDiff I I ∞ g :=
    (ContMDiff.subtypeVal_comp_iff U g).1 ((hGu 1).comp contMDiff_subtype_val)
  have hginj : Injective g := fun v w h => Subtype.ext (hinj 1 (congrArg Subtype.val h))
  have hgo : (o.restrictOpens V).Preserves (o.restrictOpens U) g :=
    Manifold.Orientation.preserves_restrictOpens_of_comp (j := G 1) (fun _ => rfl)
      (fun v => (hg v).mdifferentiableAt (by simp))
      (fun x _ => (hGu 1 x).mdifferentiableAt (by simp)) (fun x _ => ho 1 x)
  -- the stages as maps of `U`
  let k : ℝ → U → U := fun u x => ⟨G u x, hGU u x x.2⟩
  have hk : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × U => k p.1 p.2 :=
    (ContMDiff.subtypeVal_comp_iff U _).1
      (hG.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)))
  have hku : ∀ u, ContMDiff I I ∞ (k u) := fun u =>
    hk.comp (contMDiff_const.prodMk contMDiff_id)
  have hkinj : ∀ u, Injective (k u) := fun u v w h =>
    Subtype.ext (hinj u (congrArg Subtype.val h))
  have hko : ∀ u, (o.restrictOpens U).Preserves (o.restrictOpens U) (k u) := fun u =>
    Manifold.Orientation.preserves_restrictOpens_of_comp (j := G u) (fun _ => rfl)
      (fun v => (hku u v).mdifferentiableAt (by simp))
      (fun x _ => (hGu u x).mdifferentiableAt (by simp)) (fun x _ => ho u x)
  have hcoe : ∀ K : FramedLink I U,
      ((K.map Subtype.val : FramedLink I M) : Set M) = Subtype.val '' (K : Set U) := fun K =>
    FramedLink.coe_map contMDiff_subtype_val Subtype.val_injective (o.restrictOpens_preserves U) K
  -- a framed link of `U` and its image under the push
  have hmove : ∀ (K : FramedLink I U) (K' : FramedLink I V),
      Subtype.val '' (K' : Set V) = Subtype.val '' (K : Set U) → K.IsotopicB (K'.map g) := by
    intro K K' hK
    obtain ⟨m, c, hc, hce⟩ := (∅ : FramedLink I U).exists_bands
    have hce : (∅ : Set U) = bandSet c := hce
    refine FramedLink.BandIsotopic.isotopic (FramedLink.bandIsotopic_of_family_union hk
      (fun u _ => hkinj u) (fun u _ => hko u) hc (fun u _ => by rw [← hce]; exact disjoint_empty _)
      K ?_ ?_)
    · have hk0 : k 0 = id := funext fun x => Subtype.ext (congrFun h0 x)
      rw [hk0, image_id, ← hce, union_empty]
    · rw [FramedLink.coe_map hg hginj hgo, ← hce, union_empty]
      apply image_injective.2 Subtype.val_injective
      calc Subtype.val '' (g '' (K' : Set V)) = G 1 '' (Subtype.val '' (K' : Set V)) := by
            rw [image_image, image_image]
        _ = Subtype.val '' (k 1 '' (K : Set U)) := by
            rw [hK, image_image, image_image]
  have hCV : C ⊆ V := fun x hx => hGC ⟨x, hx, rfl⟩
  obtain ⟨K₀', hK₀⟩ := (K₀.map Subtype.val : FramedLink I M).exists_opens (hC₀.trans hCV)
  obtain ⟨K₁', hK₁⟩ := (K₁.map Subtype.val : FramedLink I M).exists_opens (hC₁.trans hCV)
  exact Relation.EqvGen.trans _ _ _ (hmove K₀ K₀' (hK₀.trans (hcoe K₀)))
    (Relation.EqvGen.trans _ _ _
      (FramedLink.IsotopicB.map hg hginj hgo (hiso V hCV K₀' K₁' hK₀ hK₁))
      (Relation.EqvGen.symm _ _ (hmove K₁ K₁' (hK₁.trans (hcoe K₁)))))

end FurtherNotions.PointAction
