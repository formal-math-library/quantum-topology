/-
Unions of skeins in disjoint pieces of a three-manifold, in the two parts of the library.
-/
import Canon.Bridge.Proofs.Skein.BandLink
import Canon.Bridge.Proofs.Skein.UnionMap
import Canon.Lemmas.Links2.Proofs.Skein.SkeinModule
import Canon.Published2.SkeinUnion

/-!
# Unions of skeins

An embedding `j : M → N` of oriented three-manifolds and a framed link `K` outside its image give
the linear map `[L] ↦ [j(L) ∪ K]` of skein modules, and two embeddings with disjoint images give the
bilinear map `([L₁], [L₂]) ↦ [j₁(L₁) ∪ j₂(L₂)]`.  The isomorphism of the skein modules carries the
maps of the proofs to the official ones.  In the first map `K` may be any union of annuli outside
the image of `j`; in the proofs it is replaced by its core curves with the vectors across them.

## Main definitions and results

* `Published2.Links.SkeinUnion.IsThickening L K`: the annuli `K` thicken the curves with vector
  fields `L`.  All unions of annuli thicken their core curves
  (`Published2.Links.SkeinUnion.exists_isThickening_left`), and all links in the interior have
  thickenings in all their neighbourhoods (`Published2.Links.SkeinUnion.exists_isThickening`).
* `Published2.Links.SkeinUnion.unionMap_eq_unionRight`: the official map `[L] ↦ [j(L) ∪ K]` in terms
  of the total map `Skein.SkeinModule.unionRight`.
* `Published2.Links.SkeinUnion.moduleEquiv_unionMap`: the maps `[L] ↦ [j(L) ∪ K]` agree.
* `Published2.Links.SkeinUnion.moduleEquiv_union₂`: the maps `([L₁], [L₂]) ↦ [j₁(L₁) ∪ j₂(L₂)]`
  agree.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinUnion

open Skein Skein.OtherBridge LinkClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-! ### Thickenings -/

/-- The union of annuli `K` is a thickening of the curves with vector fields `L`: it consists of
thin bands along the curves in the direction of the vectors. -/
def IsThickening (L : Canon.FramedLink I M) (K : FramedLink I M) : Prop :=
  ∃ b, IsGermOf L b ∧ ∃ w : ℝ, 0 < w ∧ IsBandFamily I (thinBand w b) ∧
    (K : Set M) = bandSet (thinBand w b)

variable {L : Canon.FramedLink I M} {K : FramedLink I M}

/-- A link with a thickening is in the interior. -/
theorem IsThickening.isInterior (h : IsThickening L K) : IsInterior L := by
  obtain ⟨b, hb, -⟩ := h
  exact hb.isInterior

/-- The curves of a link lie in its thickening. -/
theorem IsThickening.image_subset (h : IsThickening L K) : L.image ⊆ K := by
  obtain ⟨b, hb, w, hw, hw', hK⟩ := h
  intro x hx
  obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
  refine hK ▸ ⟨i, t, 0, by simp, ?_⟩
  rw [thinBand_apply, mul_zero, hb.core]
  rfl

/-- Every union of annuli thickens its core curves. -/
theorem exists_isThickening_left (K : FramedLink I M) :
    ∃ L : Canon.FramedLink I M, IsThickening L K := by
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  exact ⟨bandLink hb.isBandGerm, b, isGermOf_bandLink hb.isBandGerm, 1, one_pos,
    (congrArg (IsBandFamily I) (thinBand_one b)).mpr hb,
    Eq.trans hK (congrArg bandSet (thinBand_one b)).symm⟩

/-- The image of a thickening under an orientation-preserving embedding is a thickening of the image
link. -/
theorem IsThickening.map {o : Manifold.Orientation I M} {o' : Manifold.Orientation J N}
    (h : IsThickening L K) {j : M → N} (hj : ContMDiff I J ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) (himm : ∀ x, Injective (mfderiv I J j x)) {P : FramedLink J N}
    (hP : (P : Set N) = j '' K) : IsThickening (L.map hj hinj himm) P := by
  obtain ⟨b, ⟨hb, hband⟩, w, hw, hfam, hK⟩ := h
  refine ⟨fun i => j ∘ b i, ⟨⟨fun i => hj.comp (hb.1 i), fun i s t => congrArg j (hb.2.1 i s t),
    fun i s => ?_, fun i i' s s' e => hb.2.2.2.1 i i' s s' (hinj e),
    fun i s => isInteriorPoint_of_preserves hj ho (hb.2.2.2.2 i s)⟩, fun i t => ?_⟩, w, hw,
    hfam.comp_of_preserves hj hinj ho, ?_⟩
  · rw [mfderiv_comp _ (hj.mdifferentiableAt (by simp)) ((hb.1 i).mdifferentiableAt (by simp))]
    exact (himm _).comp (hb.2.2.1 i s)
  · refine Eq.trans ?_ (congrArg (tangentMap I J j) (hband i t))
    exact tangentMap_comp_at _ (hj.mdifferentiableAt (by simp))
      ((hb.1 i).mdifferentiableAt (by simp))
  · rw [hP, hK]
    exact (bandSet_comp j _).symm

variable [FiniteDimensional ℝ E] [T2Space M]

/-- The class of a link is that of its thickenings. -/
theorem IsThickening.linkClass_eq (h : IsThickening L K) :
    linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K := by
  obtain ⟨b, hb, w, hw, hfam, hK⟩ := h
  exact (linkClass_eq_germClass hb).trans (germClass_eq hb.1 hw hfam K hK)

/-- A link in the interior has thickenings in every neighbourhood. -/
theorem exists_isThickening (hL : IsInterior L) {U : Set M} (hU : IsOpen U) (hLU : L.image ⊆ U) :
    ∃ K : FramedLink I M, IsThickening L K ∧ (K : Set M) ⊆ U := by
  obtain ⟨b, hb⟩ := exists_isGermOf hL
  obtain ⟨ε, hε, hthin⟩ := exists_pos_forall_isBandFamily hb.1
  obtain ⟨δ, hδ, hδU⟩ := exists_pos_forall_bandSet_thinBand_subset
    (fun i => (hb.1.1 i).continuous) hb.1.2.1 hU
    (fun i s => hLU (by rw [hb.core]; exact L.proj_band_mem_image i s))
  have hw : 0 < min ε δ := lt_min hε hδ
  have hfam := hthin _ hw (min_le_left _ _)
  exact ⟨⟨_, _, _, hfam, rfl⟩, ⟨b, hb, _, hw, hfam, rfl⟩, hδU _ hw (min_le_right _ _)⟩

/-- A union of two links with thickenings is in the interior, and its class is that of the union of
the thickenings if these are disjoint. -/
theorem isInterior_union_and_linkClass_eq {L₁ L₂ : Canon.FramedLink I M} {K₁ K₂ P : FramedLink I M}
    (h₁ : IsThickening L₁ K₁) (h₂ : IsThickening L₂ K₂) (hd : Disjoint (K₁ : Set M) (K₂ : Set M))
    (h : Disjoint L₁.image L₂.image) (hP : (P : Set M) = (K₁ : Set M) ∪ K₂) :
    IsInterior (L₁.union L₂ h) ∧
      linkClass (L₁.union L₂ h) = Quotient.mk (FramedLink.isotopySetoid I M) P := by
  obtain ⟨b, hb, v, hv, hbfam, hK₁⟩ := h₁
  obtain ⟨c, hc, w, hw, hcfam, hK₂⟩ := h₂
  have hu := hb.union hc h
  set a : Fin (L₁.numComponents + L₂.numComponents) → ℝ :=
    Fin.append (fun _ => v) fun _ => w with ha
  have hpos : ∀ i : Fin (L₁.numComponents + L₂.numComponents), 0 < a i := fun i => by
    induction i using Fin.addCases <;> simp [ha, hv, hw]
  have e : (fun (i : Fin (L₁.numComponents + L₂.numComponents)) (p : ℝ × ℝ) =>
      Fin.append b c i (p.1, a i * p.2)) = Fin.append (thinBand v b) (thinBand w c) := by
    funext i ⟨s, t⟩
    induction i using Fin.addCases <;> simp [ha, thinBand_apply]
  refine ⟨hu.isInterior, ?_⟩
  rw [linkClass_eq_germClass hu, ← germClass_scale hu.1 hpos]
  refine (congrArg germClass e).trans ?_
  rw [hK₁, hK₂] at hd hP
  exact germClass_eq_of_isBandFamily (hbfam.append hcfam hd) P (hP.trans (bandSet_append _ _).symm)

/-! ### The linear maps -/

variable [SecondCountableTopology M] [FiniteDimensional ℝ E'] [T2Space N]
  [SecondCountableTopology N]
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation J N}
  {R : Type*} [CommRing R] {A : Rˣ}

omit [SecondCountableTopology M] in
/-- The skein module of the proofs is spanned by the classes of links in the interior. -/
theorem linearMap_ext {V : Type*} [AddCommGroup V] [Module R V]
    {f g : Canon.SkeinModule o.toOther R A →ₗ[R] V}
    (h : ∀ L, IsInterior L → f (Canon.SkeinModule.mk o.toOther R A L) =
      g (Canon.SkeinModule.mk o.toOther R A L)) : f = g :=
  Canon.SkeinModule.hom_ext fun L => by
    obtain ⟨L', e, hL'⟩ := exists_isIsotopic_isInterior L
    rw [Canon.SkeinModule.mk_eq_mk_of_isIsotopic e, h L' hL']

/-- The isomorphism of the skein modules sends the class of a link to that of its thickenings. -/
theorem moduleEquiv_mk_of_isThickening (hE : Module.finrank ℝ E = 3) (h : IsThickening L K) :
    SkeinModule.moduleEquiv o hE R A (Canon.SkeinModule.mk o.toOther R A L) =
      Skein.SkeinModule.mk o R A K :=
  SkeinModule.moduleEquiv_mk o hE R A L K
    ((linkClassEquiv_mk o hE h.isInterior).trans h.linkClass_eq)

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [FiniteDimensional ℝ E']
  [SecondCountableTopology N] in
/-- The official map `[L] ↦ [j(L) ∪ K]` is the value of the total map at the embedding `j`. -/
theorem unionMap_eq_unionRight {j : M → N} (hj : ContMDiff I J ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) {K : FramedLink J N} (hK : Disjoint (range j) (K : Set N)) :
    Published2.SkeinUnion.unionMap R A hj hinj ho K hK = SkeinModule.unionRight o o' R A j K :=
  SkeinModule.hom_ext _ _ _ fun L => by
    rw [Published2.SkeinUnion.unionMap, Skein.SkeinModule.lift_mk]
    exact (SkeinModule.unionRight_mk_of_coe_eq hj hinj ho hK rfl).symm

/-- **The maps `[L] ↦ [j(L) ∪ K]` agree**, for every orientation-preserving embedding `j` and every
union of annuli `K'` outside its image: the isomorphism of the skein modules carries the map of the
proofs for curves `K` with the thickening `K'` to the official map for `K'`. -/
theorem moduleEquiv_unionMap (hE : Module.finrank ℝ E = 3) (hE' : Module.finrank ℝ E' = 3)
    {j : M → N} (hj : ContMDiff I J ∞ j) (hinj : Injective j)
    (ho : Canon.IsOrientationPreserving o.toOther o'.toOther j)
    {K : Canon.FramedLink J N} {K' : FramedLink J N} (h : IsThickening K K')
    (hK' : Disjoint (range j) (K' : Set N)) (x : Canon.SkeinModule o.toOther R A) :
    SkeinModule.moduleEquiv o' hE' R A
        (Canon.SkeinModule.unionMap R A hj hinj ho K (hK'.symm.mono_left h.image_subset) x) =
      Published2.SkeinUnion.unionMap R A hj hinj ((o.preserves_toOther_iff o' j).1 ho) K' hK'
        (SkeinModule.moduleEquiv o hE R A x) := by
  have ho' := (o.preserves_toOther_iff o' j).1 ho
  refine LinearMap.congr_fun (linearMap_ext
    (f := (SkeinModule.moduleEquiv o' hE' R A).toLinearMap ∘ₗ Canon.SkeinModule.unionMap R A hj hinj
      ho K (hK'.symm.mono_left h.image_subset))
    (g := Published2.SkeinUnion.unionMap R A hj hinj ho' K' hK' ∘ₗ
      (SkeinModule.moduleEquiv o hE R A).toLinearMap) fun L hL => ?_) x
  obtain ⟨V, hV, -⟩ := exists_isThickening hL isOpen_univ (subset_univ _)
  have hu := isInterior_union_and_linkClass_eq
    (hV.map (P := ⟨_, FramedLink.exists_bands_image_of_preserves hj hinj ho' V⟩) hj hinj ho'
      ho.injective_mfderiv rfl) h (hK'.mono_left (image_subset_range j _))
    (L.disjoint_image_map hj hinj ho.injective_mfderiv (hK'.symm.mono_left h.image_subset))
    (P := ⟨_, Published2.SkeinUnion.exists_bands_image_union hj hinj ho' hK' V⟩) rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    Canon.SkeinModule.unionMap_mk, moduleEquiv_mk_of_isThickening hE hV,
    SkeinModule.moduleEquiv_mk o' hE' R A _ _ ((linkClassEquiv_mk o' hE' hu.1).trans hu.2)]
  rw [Published2.SkeinUnion.unionMap, Skein.SkeinModule.lift_mk]

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
  [SecondCountableTopology M₂] {o₂ : Manifold.Orientation I₂ M₂}

/-- **The maps `([L₁], [L₂]) ↦ [j₁(L₁) ∪ j₂(L₂)]` agree**, for all orientation-preserving embeddings
`j₁` and `j₂` with disjoint images.  The official map is also defined for pieces that meet along
their boundaries. -/
theorem moduleEquiv_union₂ (hE : Module.finrank ℝ E = 3) (hE₂ : Module.finrank ℝ E₂ = 3)
    (hE' : Module.finrank ℝ E' = 3) {j₁ : M → N} (h₁ : ContMDiff I J ∞ j₁) (hinj₁ : Injective j₁)
    (ho₁ : Canon.IsOrientationPreserving o.toOther o'.toOther j₁) {j₂ : M₂ → N}
    (h₂ : ContMDiff I₂ J ∞ j₂) (hinj₂ : Injective j₂)
    (ho₂ : Canon.IsOrientationPreserving o₂.toOther o'.toOther j₂)
    (hd : Disjoint (range j₁) (range j₂)) (x : Canon.SkeinModule o.toOther R A)
    (y : Canon.SkeinModule o₂.toOther R A) :
    SkeinModule.moduleEquiv o' hE' R A
        (Canon.SkeinModule.union₂ R A h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hd x y) =
      Published2.SkeinUnion.unionPairing R A h₁ hinj₁ ((o.preserves_toOther_iff o' j₁).1 ho₁)
        h₂ hinj₂ ((o₂.preserves_toOther_iff o' j₂).1 ho₂)
        (fun x₁ x₂ e => absurd ⟨x₂, e.symm⟩ (disjoint_left.1 hd ⟨x₁, rfl⟩))
        (SkeinModule.moduleEquiv o hE R A x) (SkeinModule.moduleEquiv o₂ hE₂ R A y) := by
  have ho₁' := (o.preserves_toOther_iff o' j₁).1 ho₁
  have ho₂' := (o₂.preserves_toOther_iff o' j₂).1 ho₂
  have hd' : ∀ x₁ x₂, j₁ x₁ = j₂ x₂ → x₁ ∈ I.boundary M ∧ x₂ ∈ I₂.boundary M₂ :=
    fun x₁ x₂ e => absurd ⟨x₂, e.symm⟩ (disjoint_left.1 hd ⟨x₁, rfl⟩)
  refine LinearMap.congr_fun₂
    (f := (Canon.SkeinModule.union₂ R A h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hd).compr₂
      (SkeinModule.moduleEquiv o' hE' R A).toLinearMap)
    (g := (Published2.SkeinUnion.unionPairing R A h₁ hinj₁ ho₁' h₂ hinj₂ ho₂' hd').compl₁₂
      (SkeinModule.moduleEquiv o hE R A).toLinearMap
      (SkeinModule.moduleEquiv o₂ hE₂ R A).toLinearMap)
    (linearMap_ext fun L hL => linearMap_ext fun L₂ hL₂ => ?_) x y
  obtain ⟨V, hV, -⟩ := exists_isThickening hL isOpen_univ (subset_univ _)
  obtain ⟨V₂, hV₂, -⟩ := exists_isThickening hL₂ isOpen_univ (subset_univ _)
  have hd₂ : Disjoint (range j₁) (j₂ '' (V₂ : Set M₂)) := hd.mono_right (image_subset_range _ _)
  have hu := isInterior_union_and_linkClass_eq
    (hV.map (P := ⟨_, FramedLink.exists_bands_image_of_preserves h₁ hinj₁ ho₁' V⟩) h₁ hinj₁ ho₁'
      ho₁.injective_mfderiv rfl)
    (hV₂.map (P := ⟨_, FramedLink.exists_bands_image_of_preserves h₂ hinj₂ ho₂' V₂⟩) h₂ hinj₂ ho₂'
      ho₂.injective_mfderiv rfl) (hd₂.mono_left (image_subset_range j₁ _))
    (L.disjoint_image_map h₁ hinj₁ ho₁.injective_mfderiv (hd.symm.mono_left
      (by rw [Canon.FramedLink.image_map]; exact image_subset_range _ _)))
    (P := ⟨_, Published2.SkeinUnion.exists_bands_image_union
      (K := ⟨_, FramedLink.exists_bands_image_of_preserves h₂ hinj₂ ho₂' V₂⟩) h₁ hinj₁ ho₁' hd₂ V⟩)
    rfl
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, Canon.SkeinModule.union₂_mk, moduleEquiv_mk_of_isThickening hE hV,
    moduleEquiv_mk_of_isThickening hE₂ hV₂,
    SkeinModule.moduleEquiv_mk o' hE' R A _ _ ((linkClassEquiv_mk o' hE' hu.1).trans hu.2)]
  rw [Published2.SkeinUnion.unionPairing, Published2.SkeinUnion.lift₂_mk_mk]
  rfl

end Published2.Links.SkeinUnion
