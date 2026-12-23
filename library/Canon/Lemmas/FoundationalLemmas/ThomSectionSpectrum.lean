import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse
import Canon.Lemmas.FoundationalLemmas.ThomBundle

/-!
# The spectrum of sections over a compact family of isometries

For a compact Hausdorff family `ξ : K → J(U, U')` and a spectrum `Y` over `U'`, the based maps from
the Thom space of `S - ξV` to `Y_S`, `S` the span of all `ξ(k)V`, form a spectrum over `U` in `V`:
the right adjoint of the twisted half-smash product with `K`. A map into it is a family of maps
`X → ξ(k)*Y` that is jointly continuous on Thom spaces.

## Main definitions

* `FoundationalLemmas.ThomSection.sections`: the spectrum.
* `FoundationalLemmas.ThomSection.eval`: its evaluation at a point of `K`.
* `FoundationalLemmas.ThomSection.ofFamily`: the map given by a jointly continuous family.

## Main results

* `FoundationalLemmas.ThomSection.continuous_thom_of_hom`: the family of a map into the sections is
  jointly continuous.
-/

universe u

open CategoryTheory OnePoint Topology CoordinateFree
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace FoundationalLemmas.ThomSection

open ThomBundle

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

/-- A based homeomorphism of the targets gives a homeomorphism of based mapping spaces. -/
def basedMapCongr {X Z Z' : Type*} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Z']
    (x₀ : X) (e : Z ≃ₜ Z') {z₀ : Z} {z₀' : Z'} (h : e z₀ = z₀') :
    ContinuousMap.BasedMap x₀ z₀ ≃ₜ ContinuousMap.BasedMap x₀ z₀' :=
  Homeomorph.subtype ((Homeomorph.refl X).arrowCongr e) fun _ =>
    ⟨fun hf => (congrArg e hf).trans h, fun hf => e.injective (hf.trans h.symm)⟩

variable {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  (ξ : C(K, LinearIsometrySpace U U')) (Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U'))

/-- The based maps on the Thom space of `W - ξV` with values in `Y_W`. -/
abbrev Maps (V : (IndexingSet.univ : IndexingSet U)) (W :
    (IndexingSet.univ : IndexingSet U')) : Type u :=
  ContinuousMap.BasedMap (∞ : OnePoint (Bundle ξ V W)) (Y.obj.base W)

/-- The adjoint structure map of `Y`, as a homeomorphism. -/
def adjoint {W W' : (IndexingSet.univ : IndexingSet U')} (h : W.1 ≤ W'.1) :
    Y.obj.space W ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(W'.1 ⊓ W.1ᗮ)) (Y.obj.base W') :=
  (Y.property W W' h).homeomorph

/-- The adjoint structure map evaluates to the structure map. -/
theorem adjoint_apply {W W' : (IndexingSet.univ : IndexingSet U')} (h : W.1 ≤ W'.1)
    (y : Y.obj.space W)
    (a : OnePoint ↥(W'.1 ⊓ W.1ᗮ)) : (adjoint Y h y).1 a = Y.obj.structureMap W W' h (y, a) :=
  rfl

/-- Based maps on the Thom space over `W` are the same as those over a larger `W'`. -/
def enlarge {V : (IndexingSet.univ : IndexingSet U)} {W W' : (IndexingSet.univ : IndexingSet U')}
    (hW : ∀ k, (mapIsometry (ξ k).toLinearIsometry V).1 ≤ W.1)
    (h : W.1 ≤ W'.1) : Maps ξ Y V W ≃ₜ Maps ξ Y V W' :=
  (basedMapCongr (∞ : OnePoint (Bundle ξ V W)) (adjoint Y h)
      (z₀ := Y.obj.base W) (z₀' := ⟨ContinuousMap.const _ (Y.obj.base W'), rfl⟩)
      (Subtype.ext (ContinuousMap.ext fun a => Y.obj.structureMap_base W W' h a))).trans
    (loopJoinHomeomorph (addComplement ξ hW h) (Y.obj.base W')).symm

/-- Enlargement is the structure map of `Y` on the splitting. -/
theorem enlarge_join {V : (IndexingSet.univ : IndexingSet U)} {W W' :
    (IndexingSet.univ : IndexingSet U')}
    (hW : ∀ k, (mapIsometry (ξ k).toLinearIsometry V).1 ≤ W.1) (h : W.1 ≤ W'.1)
    (x : Maps ξ Y V W) (p : OnePoint (Bundle ξ V W)) (q : OnePoint ↥(W'.1 ⊓ W.1ᗮ)) :
    (enlarge ξ Y hW h x).1 (join (addComplement ξ hW h) (p, q)) =
      Y.obj.structureMap W W' h (x.1 p, q) := by
  rw [← loopJoinHomeomorph_apply]
  change ((loopJoinHomeomorph _ _ ((loopJoinHomeomorph _ _).symm _)).1 p).1 q = _
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- The level at `V` of the sections. -/
abbrev Level (V : (IndexingSet.univ : IndexingSet U)) : Type u := Maps ξ Y V (imageSpan ξ V)

/-- A level of the sections, over any `W` that contains all the `ξ(k)V`. -/
def extend {V : (IndexingSet.univ : IndexingSet U)} {W : (IndexingSet.univ : IndexingSet U')} (hW :
    (imageSpan ξ V).1 ≤ W.1) : Level ξ Y V ≃ₜ Maps ξ Y V W :=
  enlarge ξ Y (map_le_imageSpan ξ V) hW

/-- The adjoint structure map of the sections. -/
def adjointSections {V V' : (IndexingSet.univ : IndexingSet U)} (h : V.1 ≤ V'.1) :
    Level ξ Y V ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(V'.1 ⊓ V.1ᗮ))
      (⟨ContinuousMap.const _ (Y.obj.base (imageSpan ξ V')), rfl⟩ : Level ξ Y V') :=
  (extend ξ Y (imageSpan_mono ξ h)).trans
    (loopJoinHomeomorph (addImage ξ h (map_le_imageSpan ξ V')) (Y.obj.base (imageSpan ξ V')))

/-- The adjoint structure map is the enlargement read through the splitting. -/
theorem adjointSections_apply_apply {V V' : (IndexingSet.univ : IndexingSet U)} (h : V.1 ≤ V'.1)
    (x : Level ξ Y V)
    (a : OnePoint ↥(V'.1 ⊓ V.1ᗮ)) (q : OnePoint (Bundle ξ V' (imageSpan ξ V'))) :
    ((adjointSections ξ Y h x).1 a).1 q = (extend ξ Y (imageSpan_mono ξ h) x).1
      (join (addImage ξ h (map_le_imageSpan ξ V')) (a, q)) :=
  loopJoinHomeomorph_apply (addImage ξ h (map_le_imageSpan ξ V')) _ _ a q

omit [CompactSpace K] [T2Space K] in
/-- Points of a bundle with the same base point and the same vector are equal. -/
theorem bundle_ext {V : (IndexingSet.univ : IndexingSet U)} {W :
    (IndexingSet.univ : IndexingSet U')} {z z' : Bundle ξ V W} (h₁ : z.1.1 = z'.1.1)
    (h₂ : (z.1.2 : U') = z'.1.2) : z = z' :=
  Subtype.ext (Prod.ext h₁ (Subtype.ext h₂))

/-- The adjoint structure map on a vector split in the two ways. -/
theorem adjointSections_apply {V V' : (IndexingSet.univ : IndexingSet U)} (h : V.1 ≤ V'.1)
    (x : Level ξ Y V) {k : K}
    {u : Bundle ξ V (imageSpan ξ V)} {w : Bundle ξ V' (imageSpan ξ V')}
    (r : ↥((imageSpan ξ V').1 ⊓ (imageSpan ξ V).1ᗮ)) (a : ↥(V'.1 ⊓ V.1ᗮ))
    (hu : u.1.1 = k) (hw : w.1.1 = k)
    (e : (u.1.2 : U') + r = (w.1.2 : U') + (ξ k) (a : U)) :
    ((adjointSections ξ Y h x).1 (OnePoint.some a)).1 (OnePoint.some w) =
      Y.obj.structureMap _ _ (imageSpan_mono ξ h) (x.1 (OnePoint.some u), OnePoint.some r) := by
  rw [adjointSections_apply_apply, join_coe, extend,
    show addImage ξ h (map_le_imageSpan ξ V') (a, w) =
      addComplement ξ (map_le_imageSpan ξ V) (imageSpan_mono ξ h) (u, r) from bundle_ext ξ
        (by rw [addImage_fst, addComplement_fst, hu, hw])
        (by rw [addImage_snd, addComplement_snd, hw, e]),
    ← join_coe, enlarge_join]

/-- The structure map of the sections at the identical subspaces. -/
theorem adjointSections_self (V : (IndexingSet.univ : IndexingSet U)) (x : Level ξ Y V) :
    (adjointSections ξ Y (le_refl V.1) x).1 (OnePoint.some 0) = x := by
  refine Subtype.ext (ContinuousMap.ext fun p => ?_)
  induction p using OnePoint.rec with
  | infty => exact ((adjointSections ξ Y _ x).1 _).2.trans x.2.symm
  | coe w =>
    refine (adjointSections_apply ξ Y (le_refl V.1) x (u := w) 0 0 rfl rfl ?_).trans
      (Y.obj.structureMap_self _ _)
    simp

/-- Two structure maps of the sections compose to one. -/
theorem adjointSections_trans {V₁ V₂ V₃ : (IndexingSet.univ : IndexingSet U)} (h₁₂ : V₁.1 ≤ V₂.1)
    (h₂₃ : V₂.1 ≤ V₃.1)
    (x : Level ξ Y V₁) (a : ↥(V₂.1 ⊓ V₁.1ᗮ)) (b : ↥(V₃.1 ⊓ V₂.1ᗮ)) :
    (adjointSections ξ Y h₂₃ ((adjointSections ξ Y h₁₂ x).1 (OnePoint.some a))).1
        (OnePoint.some b) =
      (adjointSections ξ Y (h₁₂.trans h₂₃) x).1 (OnePoint.some ⟨(a : U) + b,
        add_mem (h₂₃ a.2.1) b.2.1, add_mem a.2.2 (Submodule.orthogonal_le h₁₂ b.2.2)⟩) := by
  refine Subtype.ext (ContinuousMap.ext fun q => ?_)
  induction q using OnePoint.rec with
  | infty =>
    exact Eq.trans ((adjointSections ξ Y h₂₃ ((adjointSections ξ Y h₁₂ x).1 _)).1 _).2
      ((adjointSections ξ Y (h₁₂.trans h₂₃) x).1 _).2.symm
  | coe w =>
    obtain ⟨u₂, r₂, hu₂, e₂⟩ := exists_add_eq ξ h₂₃ (map_le_imageSpan ξ V₂)
      (imageSpan_mono ξ h₂₃) (map_le_imageSpan ξ V₃) w b
    obtain ⟨u₁, r₁, hu₁, e₁⟩ := exists_add_eq ξ h₁₂ (map_le_imageSpan ξ V₁)
      (imageSpan_mono ξ h₁₂) (map_le_imageSpan ξ V₂) u₂ a
    refine (adjointSections_apply ξ Y h₂₃ _ r₂ b hu₂ rfl e₂).trans ?_
    refine (congrArg (fun y => Y.obj.structureMap _ _ (imageSpan_mono ξ h₂₃) (y, OnePoint.some r₂))
      (adjointSections_apply ξ Y h₁₂ x r₁ a hu₁ rfl e₁)).trans ?_
    refine (Y.obj.structureMap_trans _ _ _ _ _ _ _ _).trans ?_
    refine (adjointSections_apply ξ Y (h₁₂.trans h₂₃) x (u := u₁) (w := w)
      ⟨(r₁ : U') + r₂, add_mem (imageSpan_mono ξ h₂₃ r₁.2.1) r₂.2.1,
        add_mem r₁.2.2 (Submodule.orthogonal_le (imageSpan_mono ξ h₁₂) r₂.2.2)⟩
      ⟨(a : U) + b, add_mem (h₂₃ a.2.1) b.2.1,
        add_mem a.2.2 (Submodule.orthogonal_le h₁₂ b.2.2)⟩ (hu₁.trans hu₂) rfl ?_).symm
    rw [← add_assoc, e₁, hu₂, add_right_comm, e₂, map_add]
    abel

/-- The structure maps of the sections are based. -/
theorem adjointSections_base {V V' : (IndexingSet.univ : IndexingSet U)} (h : V.1 ≤ V'.1)
    (a : OnePoint ↥(V'.1 ⊓ V.1ᗮ)) :
    (adjointSections ξ Y h ⟨ContinuousMap.const _ (Y.obj.base _), rfl⟩).1 a =
      ⟨ContinuousMap.const _ (Y.obj.base _), rfl⟩ := by
  refine Subtype.ext (ContinuousMap.ext fun q => ?_)
  refine (adjointSections_apply_apply ξ Y h _ a q).trans ?_
  obtain ⟨⟨p, r⟩, e⟩ := join_surjective (addComplement ξ (map_le_imageSpan ξ V)
    (imageSpan_mono ξ h)) (join (addImage ξ h (map_le_imageSpan ξ V')) (a, q))
  rw [← e, extend, enlarge_join]
  exact Y.obj.structureMap_base _ _ _ r

/-- The uncurried adjoint structure map is continuous. -/
theorem continuous_adjointSections {V V' : (IndexingSet.univ : IndexingSet U)} (h : V.1 ≤ V'.1) :
    Continuous fun p : Level ξ Y V × OnePoint ↥(V'.1 ⊓ V.1ᗮ) =>
      (adjointSections ξ Y h p.1).1 p.2 :=
  continuous_eval.comp
    (((continuous_subtype_val.comp (adjointSections ξ Y h).continuous).comp continuous_fst).prodMk
      continuous_snd)

/-- The prespectrum of sections. -/
def sectionsObj : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U) where
  space := Level ξ Y
  base _ := ⟨ContinuousMap.const _ (Y.obj.base _), rfl⟩
  structureMap _ _ h := ⟨_, continuous_adjointSections ξ Y h⟩
  structureMap_base _ _ h := adjointSections_base ξ Y h
  structureMap_infty _ _ h x := (adjointSections ξ Y h x).2
  structureMap_self := adjointSections_self ξ Y
  structureMap_trans _ _ _ := adjointSections_trans ξ Y

/-- The sections form a spectrum. -/
theorem isSpectrum_sectionsObj : Prespectrum.IsSpectrum (sectionsObj ξ Y) :=
  fun _ _ h => (adjointSections ξ Y h).isHomeomorph

/-- The spectrum of sections over the compact family `ξ`. -/
def sections : Spectrum.{u, u}
    (IndexingSet.univ : IndexingSet U) := ⟨sectionsObj ξ Y, isSpectrum_sectionsObj ξ Y⟩

/-- The inclusion of the fibre `S - ξ(k)V` in the Thom space. -/
def fibre (V : (IndexingSet.univ : IndexingSet U)) (W : (IndexingSet.univ : IndexingSet U'))
    (k : K) :
    C(OnePoint ↥(W.1 ⊓ (mapIsometry (ξ k).toLinearIsometry V).1ᗮ), OnePoint (Bundle ξ V W)) :=
  have he : IsClosedEmbedding fun w : ↥(W.1 ⊓ (mapIsometry (ξ k).toLinearIsometry V).1ᗮ) =>
      (⟨(k, ⟨w, w.2.1⟩), w.2.2⟩ : Bundle ξ V W) := by
    refine ⟨⟨⟨?_⟩, fun w w' e => Subtype.ext (congrArg (fun q : Bundle ξ V W => (q.1.2 : U')) e)⟩,
      ?_⟩
    · simp only [instTopologicalSpaceSubtype, instTopologicalSpaceProd, induced_compose,
        induced_inf, Function.comp_def, induced_const, top_inf_eq]
    · rw [show Set.range (fun w : ↥(W.1 ⊓ (mapIsometry (ξ k).toLinearIsometry V).1ᗮ) =>
          (⟨(k, ⟨w, w.2.1⟩), w.2.2⟩ : Bundle ξ V W)) = {q | q.1.1 = k} by
        ext ⟨⟨k', w⟩, hw⟩
        refine ⟨by rintro ⟨w', e⟩; exact e ▸ rfl, ?_⟩
        rintro (rfl : k' = k)
        exact ⟨⟨w, w.2, hw⟩, rfl⟩]
      exact isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  ⟨OnePoint.map fun w => ⟨(k, ⟨w, w.2.1⟩), w.2.2⟩, OnePoint.continuous_map he.continuous (by
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    exact he.tendsto_cocompact)⟩

/-- The value at `k` of a section. -/
def evalLevel (V : (IndexingSet.univ : IndexingSet U)) (k : K) :
    C(Level ξ Y V, Y.obj.space (mapIsometry (ξ k).toLinearIsometry V)) :=
  ⟨fun x => (adjoint Y (map_le_imageSpan ξ V k)).symm
      ⟨x.1.comp (fibre ξ V (imageSpan ξ V) k), x.2⟩,
    (adjoint Y _).symm.continuous.comp
      (((ContinuousMap.continuous_precomp _).comp continuous_subtype_val).subtype_mk _)⟩

/-- The value at `k` spreads to the fibre of the section over `k`. -/
theorem structureMap_evalLevel (V : (IndexingSet.univ : IndexingSet U)) (k : K) (x : Level ξ Y V)
    (w : OnePoint ↥((imageSpan ξ V).1 ⊓ (mapIsometry (ξ k).toLinearIsometry V).1ᗮ)) :
    Y.obj.structureMap _ _ (map_le_imageSpan ξ V k) (evalLevel ξ Y V k x, w) =
      x.1 (fibre ξ V (imageSpan ξ V) k w) := by
  rw [← adjoint_apply]
  exact congrArg (fun f : ContinuousMap.BasedMap _ _ => f.1 w)
    ((adjoint Y (map_le_imageSpan ξ V k)).apply_symm_apply _)

/-- A section is its values, spread by the structure maps of `Y`. -/
theorem apply_eq_structureMap_evalLevel (V : (IndexingSet.univ : IndexingSet U)) (x : Level ξ Y V)
    (u : Bundle ξ V (imageSpan ξ V)) :
    x.1 (OnePoint.some u) = Y.obj.structureMap _ _ (map_le_imageSpan ξ V u.1.1)
      (evalLevel ξ Y V u.1.1 x, OnePoint.some ⟨u.1.2, u.1.2.2, u.2⟩) :=
  (structureMap_evalLevel ξ Y V u.1.1 x (OnePoint.some ⟨u.1.2, u.1.2.2, u.2⟩)).symm

/-- A section over a larger `W` is its values, spread by the structure maps of `Y`. -/
theorem extend_apply {V : (IndexingSet.univ : IndexingSet U)} {W :
    (IndexingSet.univ : IndexingSet U')} (hW : (imageSpan ξ V).1 ≤ W.1) (x : Level ξ Y V)
    (z : Bundle ξ V W) :
    (extend ξ Y hW x).1 (OnePoint.some z) = Y.obj.structureMap _ _
        ((map_le_imageSpan ξ V z.1.1).trans hW)
      (evalLevel ξ Y V z.1.1 x, OnePoint.some ⟨z.1.2, z.1.2.2, z.2⟩) := by
  obtain ⟨p, rfl⟩ := (addComplement ξ (map_le_imageSpan ξ V) hW).surjective z
  refine (enlarge_join ξ Y (map_le_imageSpan ξ V) hW x (OnePoint.some p.1)
      (OnePoint.some p.2)).trans ?_
  rw [apply_eq_structureMap_evalLevel ξ Y V x p.1]
  exact Y.obj.structureMap_trans _ _ _ _ _ _ _ _

/-- Sections with the same values are equal. -/
theorem level_ext {V : (IndexingSet.univ : IndexingSet U)} {x x' : Level ξ Y V}
    (h : ∀ k, evalLevel ξ Y V k x = evalLevel ξ Y V k x') : x = x' := by
  refine Subtype.ext (ContinuousMap.ext fun p => ?_)
  induction p using OnePoint.rec with
  | infty => exact x.2.trans x'.2.symm
  | coe u => rw [apply_eq_structureMap_evalLevel, apply_eq_structureMap_evalLevel, h]

/-- The value at `k` of the structure map of the sections. -/
theorem evalLevel_adjointSections {V V' : (IndexingSet.univ : IndexingSet U)} (h : V.1 ≤ V'.1)
    (k : K) (x : Level ξ Y V)
    (a : OnePoint ↥(V'.1 ⊓ V.1ᗮ)) :
    evalLevel ξ Y V' k ((adjointSections ξ Y h x).1 a) =
      (Y.obj.pullback (ξ k).toLinearIsometry).structureMap V V' h (evalLevel ξ Y V k x, a) := by
  refine (Y.property _ _ (map_le_imageSpan ξ V' k)).injective
    (Subtype.ext (ContinuousMap.ext fun w => ?_))
  refine (structureMap_evalLevel ξ Y V' k ((adjointSections ξ Y h x).1 a) w).trans ?_
  symm
  induction w using OnePoint.rec with
  | infty =>
    exact (Y.obj.structureMap_infty _ _ _ _).trans ((adjointSections ξ Y h x).1 a).2.symm
  | coe w =>
    induction a using OnePoint.rec with
    | infty =>
      have e : (adjointSections ξ Y h x).1 ∞ = _ := (adjointSections ξ Y h x).2
      refine (congrArg (fun y => Y.obj.structureMap _ _ (map_le_imageSpan ξ V' k)
        (y, OnePoint.some w)) ?_).trans ((Y.obj.structureMap_base _ _ _ _).trans
          (congrArg (fun f : Level ξ Y V' => f.1 _) e).symm)
      exact (Y.obj.pullback (ξ k).toLinearIsometry).structureMap_infty V V' h _
    | coe a =>
      let w' : Bundle ξ V' (imageSpan ξ V') := ⟨(k, ⟨w, w.2.1⟩), w.2.2⟩
      obtain ⟨u, r, hu, e⟩ := exists_add_eq ξ h (map_le_imageSpan ξ V) (imageSpan_mono ξ h)
        (map_le_imageSpan ξ V') w' a
      obtain ⟨⟨k', u⟩, hu'⟩ := u
      obtain rfl : k' = k := hu
      refine ((Y.obj.structureMap_trans _ _ _ _ _ _ _ _).trans ?_).trans
        (adjointSections_apply ξ Y h x (u := ⟨(k', u), hu'⟩) (w := w') r a rfl rfl e).symm
      rw [apply_eq_structureMap_evalLevel]
      refine Eq.trans ?_ (Y.obj.structureMap_trans _ _ _ _ _ _ _ _).symm
      refine congrArg (fun b => Y.obj.structureMap _ _ _ (evalLevel ξ Y V k' x, OnePoint.some b))
        (Subtype.ext ?_)
      exact (add_comm _ _).trans e.symm

/-- Evaluation at `k`, a map of spectra from the sections to `ξ(k)*Y`. -/
def eval (k : K) : (sections ξ Y).obj ⟶ Y.obj.pullback (ξ k).toLinearIsometry where
  map V := evalLevel ξ Y V k
  map_base V := by
    refine (Y.property _ _ (map_le_imageSpan ξ V k)).injective
      (Subtype.ext (ContinuousMap.ext fun w => ?_))
    exact (structureMap_evalLevel ξ Y V k _ w).trans (Y.obj.structureMap_base _ _ _ w).symm
  map_structureMap _ _ h p := evalLevel_adjointSections ξ Y h k p.1 p.2

/-- A map of spectra into the sections evaluates to a family that is jointly continuous on the
Thom spaces over every `W` that contains all the `ξ(k)V`. -/
theorem continuous_thom_of_hom {X : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)} (f : X ⟶
    (sections ξ Y).obj)
    (V : (IndexingSet.univ : IndexingSet U)) (W : (IndexingSet.univ : IndexingSet U')) (hW : ∀ k,
        (mapIsometry (ξ k).toLinearIsometry V).1 ≤ W.1) :
    Continuous fun q : OnePoint (Bundle ξ V W) × X.space V =>
      q.1.elim (Y.obj.base W) fun p => Y.obj.structureMap _ W (hW p.1.1)
        (evalLevel ξ Y V p.1.1 (f.map V q.2), OnePoint.some ⟨p.1.2, p.1.2.2, p.2⟩) := by
  have hS : (imageSpan ξ V).1 ≤ W.1 := iSup_le hW
  refine (continuous_eval.comp
    (((continuous_subtype_val.comp (extend ξ Y hS).continuous).comp
      ((f.map V).continuous.comp continuous_snd)).prodMk continuous_fst)).congr fun q => ?_
  obtain ⟨q, x⟩ := q
  induction q using OnePoint.rec with
  | infty => exact (extend ξ Y hS (f.map V x)).2
  | coe p => exact extend_apply ξ Y hS (f.map V x) p

section OfFamily

variable {X : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)} (f : ∀ k, X ⟶ Y.obj.pullback
    (ξ k).toLinearIsometry)
  (hf : ∀ V, Continuous fun q : OnePoint (Bundle ξ V (imageSpan ξ V)) × X.space V =>
    q.1.elim (Y.obj.base (imageSpan ξ V)) fun p =>
      Y.obj.structureMap _ _ (map_le_imageSpan ξ V p.1.1)
        ((f p.1.1).map V q.2, OnePoint.some ⟨p.1.2, p.1.2.2, p.2⟩))

/-- The section of a jointly continuous family at a point. -/
def familyLevel (V : (IndexingSet.univ : IndexingSet U)) : C(X.space V, Level ξ Y V) :=
  let g : C(X.space V, C(OnePoint (Bundle ξ V (imageSpan ξ V)), Y.obj.space (imageSpan ξ V))) :=
    ContinuousMap.curry ⟨_, (hf V).comp continuous_swap⟩
  ⟨fun x => ⟨g x, rfl⟩, g.continuous.subtype_mk _⟩

/-- The section of a family has the values of the family. -/
theorem evalLevel_familyLevel (V : (IndexingSet.univ : IndexingSet U)) (x : X.space V) (k : K) :
    evalLevel ξ Y V k (familyLevel ξ Y f hf V x) = (f k).map V x := by
  refine (Y.property _ _ (map_le_imageSpan ξ V k)).injective
    (Subtype.ext (ContinuousMap.ext fun w => ?_))
  refine (structureMap_evalLevel ξ Y V k _ w).trans ?_
  induction w using OnePoint.rec with
  | infty => exact (Y.obj.structureMap_infty _ _ _ _).symm
  | coe w => rfl

/-- The map into the sections given by a jointly continuous family of maps `X → ξ(k)*Y`. -/
def ofFamily : X ⟶ (sections ξ Y).obj where
  map := familyLevel ξ Y f hf
  map_base V := level_ext ξ Y fun k =>
    (evalLevel_familyLevel ξ Y f hf V _ k).trans
      (((f k).map_base V).trans ((eval ξ Y k).map_base V).symm)
  map_structureMap V V' h p := level_ext ξ Y fun k => by
    refine (evalLevel_familyLevel ξ Y f hf V' _ k).trans ?_
    refine ((f k).map_structureMap V V' h p).trans ?_
    refine Eq.trans ?_ ((eval ξ Y k).map_structureMap V V' h _).symm
    exact congrArg (fun y => (Y.obj.pullback (ξ k).toLinearIsometry).structureMap V V' h (y, p.2))
      (evalLevel_familyLevel ξ Y f hf V p.1 k).symm

end OfFamily

end FoundationalLemmas.ThomSection
