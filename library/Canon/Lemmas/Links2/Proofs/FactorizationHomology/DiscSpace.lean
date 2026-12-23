import Canon.Lemmas.Links2.EmbeddingSpace.LocalSign
import Canon.Lemmas.Links2.Proofs.Manifold.LocalDegreeOne
import Canon.Lemmas.Manifold.DiscreteCopies
import Canon.Other.Proofs.Lemmas.FactorizationHomology.OpenSubsurface
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PunctureKernel.Lasso
import Canon.Published2.EmbeddingSpace

/-!
# Spaces of embedded discs

The proofs embed copies of the unit disc of `ℂ` in a topological surface, oriented by charts with
values in `ℂ`.  The official notion embeds copies of an oriented manifold, such as the unit disc of
`ℝ²`, in another, whose tangent spaces are oriented.  When the two orientations of the surface
agree, the spaces of embeddings are the same.

## Main results

* `Published2.Links.DiscSpace.exists_agree`: every orientation of the tangent planes of a surface
  agrees with one by charts. Conversely, one by charts agrees with exactly one of the tangent planes
  (`Published2.Links.SurfaceOrientation.existsUnique_agree`).
* `Published2.Links.DiscSpace.isPositiveEmbedding_iff`: the embeddings are the same.
* `Published2.Links.DiscSpace.homeomorph`: the spaces of embeddings are the same.
* `Published2.Links.DiscSpace.homeomorph_includeOpen`: discs in an open subset are regarded as discs
  in the surface in the same way.
* `Published2.Links.DiscSpace.homeomorph_omitDisc`: one disc is left out in the same way.
-/

open Filter Metric Set Topology
open TopologicalSpace (Opens)
open scoped Manifold
open Manifold (Orientation)

noncomputable section

namespace Published2.Links.DiscSpace

universe u

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : Canon.SurfaceOrientation S} {oS : Orientation I S}

/-- The real and the imaginary part as coordinates of the plane `ℂ`. -/
abbrev coords : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- The inverse of the chart `e`, with values in `ℂ`, of an oriented surface preserves
orientation. -/
def IsPositiveChart (oS : Orientation I S) (e : OpenPartialHomeomorph S ℂ) : Prop :=
  ∀ z ∈ e.target, oS.HasLocalSign (e.symm ∘ coords.symm) (coords z) 1

/-- An orientation of a surface by charts with values in `ℂ` agrees with an orientation of its
tangent planes when the inverses of these charts preserve orientation. -/
def Agree (o : Canon.SurfaceOrientation S) (oS : Orientation I S) : Prop :=
  ∀ e ∈ o.charts, IsPositiveChart oS e

/-- If a composite and its second map have local sign one, then the first map, when it is injective
and continuous, has local degree one. -/
theorem isOrientationPreservingAt_of_comp
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {φ : EuclideanSpace ℝ (Fin 2) → S}
    {V W : Set (EuclideanSpace ℝ (Fin 2))} {y : EuclideanSpace ℝ (Fin 2)} (hW : IsOpen W)
    (hg : ContinuousOn g W) (hgi : InjOn g W) (hy : y ∈ W) (hgV : MapsTo g W V)
    (hφ : ContinuousOn φ V) (hφi : InjOn φ V) (h : oS.HasLocalSign φ (g y) 1)
    (h' : oS.HasLocalSign (φ ∘ g) y 1) : IsOrientationPreservingAt g y := by
  obtain ⟨s, hs⟩ := Orientation.exists_hasLocalSign le_rfl (.euclidean 2) hW hg hgi hy
  have hs' : oS.HasLocalSign (φ ∘ g) y s := by
    obtain ⟨B, hB, hop⟩ := h
    exact hs.comp_of_chart (hg.continuousAt (hW.mem_nhds hy)) B
      (hB.resolve_right fun h => absurd h.1 (by norm_num)).2 hop
  obtain rfl := h'.unique hW (hφ.comp hg hgV) (hφi.comp hgi hgV) hy hs'
  obtain ⟨A, hA, hop⟩ := hs
  have hA' : 0 < LinearMap.det A.symm.toLinearMap := by
    rw [LinearEquiv.det_coe_symm]
    exact inv_pos.2 ((_root_.Orientation.map_eq_iff_det_pos _ A (Fintype.card_fin _)).1
      (hA.resolve_right fun h => absurd h.1 (by norm_num)).2)
  exact (isOrientationPreservingAt_linear_comp_iff A.symm.toContinuousLinearEquiv hA').1 hop

/-- A map from the plane to a surface, injective and continuous on an open set, preserves
orientation at a point of this set exactly when it does so read in a chart whose inverse preserves
orientation. -/
theorem isPlaneOrientationPreservingAt_iff {e : OpenPartialHomeomorph S ℂ}
    (he : IsPositiveChart oS e) {f : ℂ → S} {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn f U)
    (hi : InjOn f U) {p : ℂ} (hp : p ∈ U) (hpe : f p ∈ e.source) :
    Canon.IsPlaneOrientationPreservingAt (e ∘ f) p ↔
      oS.HasLocalSign (f ∘ coords.symm) (coords p) 1 := by
  let W : Set (EuclideanSpace ℝ (Fin 2)) := coords.symm ⁻¹' (U ∩ f ⁻¹' e.source)
  have hW : IsOpen W := (hc.isOpen_inter_preimage hU e.open_source).preimage coords.symm.continuous
  have hpW : coords p ∈ W := by simpa [W] using ⟨hp, hpe⟩
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := coords ∘ (e ∘ f) ∘ coords.symm
  have hg : ContinuousOn g W := coords.continuous.comp_continuousOn
    ((e.continuousOn.comp (hc.mono inter_subset_left) fun z hz => hz.2).comp
      coords.symm.continuous.continuousOn fun z hz => hz)
  have hgi : InjOn g W := fun a ha b hb hab => coords.symm.injective
    (hi ha.1 hb.1 (e.injOn ha.2 hb.2 (coords.injective hab)))
  have hgp : g (coords p) = coords (e (f p)) := by simp [g]
  have hφ : oS.HasLocalSign (e.symm ∘ coords.symm) (g (coords p)) 1 :=
    hgp ▸ he (e (f p)) (e.map_source hpe)
  have hcomp : (e.symm ∘ coords.symm) ∘ g =ᶠ[𝓝 (coords p)] f ∘ coords.symm := by
    filter_upwards [hW.mem_nhds hpW] with y hy
    simpa [g] using e.left_inv hy.2
  refine (LocalDegree.isOrientationPreservingAt_iff_of_continuousAt
    (mem_of_superset (hW.mem_nhds hpW) fun y hy => hg.continuousAt (hW.mem_nhds hy))).trans
      ⟨fun h => (hφ.comp_isOrientationPreservingAt h).congr hcomp, fun h => ?_⟩
  refine isOrientationPreservingAt_of_comp (V := coords.symm ⁻¹' e.target) hW hg hgi hpW
    (fun z hz => ?_) ?_ ?_ hφ (h.congr hcomp.symm)
  · simpa [g] using e.map_source hz.2
  · exact e.symm.continuousOn.comp coords.symm.continuous.continuousOn fun z hz => hz
  · exact fun a ha b hb hab => coords.symm.injective (e.symm.injOn ha hb hab)

/-- A map from the plane to a surface, injective and continuous on an open set, is positive at a
point of this set that it sends to the interior exactly when it preserves orientation there. -/
theorem isPositiveAt_iff (h : Agree o oS) {f : ℂ → S} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hi : InjOn f U) {p : ℂ} (hp : p ∈ U)
    (hfp : f p ∈ Canon.manifoldInterior 2 S) :
    o.IsPositiveAt f p ↔ oS.HasLocalSign (f ∘ coords.symm) (coords p) 1 := by
  have key : ∀ e ∈ o.charts, f p ∈ e.source → (Canon.IsPlaneOrientationPreservingAt (e ∘ f) p ↔
      oS.HasLocalSign (f ∘ coords.symm) (coords p) 1) := fun e he hpe =>
    isPlaneOrientationPreservingAt_iff (h e he) hU hc hi hp hpe
  obtain ⟨e, he, hpe⟩ := o.exists_chart _ hfp
  exact ⟨fun hf => (key e he hpe).1 (hf.2.2 e he hpe), fun hf =>
    ⟨hfp, hc.continuousAt (hU.mem_nhds hp), fun e he hpe => (key e he hpe).2 hf⟩⟩

/-- Every orientation of the tangent planes of a surface is given by charts with values in `ℂ`. -/
theorem exists_agree (oS : Orientation I S) : ∃ o : Canon.SurfaceOrientation S, Agree o oS := by
  refine ⟨⟨{e | IsPositiveChart oS e}, ?_, ?_⟩, fun e he => he⟩
  · rintro x ⟨b, hb⟩
    have hi : InjOn b.symm b.target := b.symm.injOn
    obtain ⟨s, hs⟩ := Orientation.exists_hasLocalSign le_rfl oS b.open_target b.symm.continuousOn hi
      (b.map_source hb)
    obtain ⟨V, hV, hVo, hbV⟩ := _root_.mem_nhds_iff.1
      (hs.eventually b.open_target b.symm.continuousOn hi (b.map_source hb))
    obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
        ∀ y, oS.HasLocalSign b.symm (L y) s → oS.HasLocalSign (b.symm ∘ L) y 1 := by
      rcases hs.eq_one_or_neg_one with rfl | rfl
      · exact ⟨.refl ℝ _, fun y h => h⟩
      · let R := (ℝ ∙ (coords 1))ᗮ.reflection
        have hR : LinearMap.det R.toLinearEquiv.toLinearMap = -1 :=
          SphereDegree.det_reflection_orthogonal_singleton (by simp)
        refine ⟨R.toContinuousLinearEquiv, fun y h => ?_⟩
        have h' := Orientation.HasLocalSign.comp_linear_add (y := y) R.toContinuousLinearEquiv 0
          (Or.inr ⟨rfl, hR.trans_lt neg_one_lt_zero⟩) (by rwa [add_zero])
        exact h'.congr (.of_forall fun w => congrArg b.symm (add_zero _))
    refine ⟨(b.symm.restrOpen V hVo).symm.transHomeomorph
      (L.symm.toHomeomorph.trans coords.symm.toHomeomorph), fun z hz => ?_, by simp [hb, hbV]⟩
    have hz : L (coords z) ∈ b.target ∩ V := by simpa using hz
    exact (hL (coords z) (hV hz.2)).congr
      (.of_forall fun y => congrArg (b.symm ∘ L) (coords.apply_symm_apply y).symm)
  · rintro e he e' he' x ⟨hx, hx'⟩
    exact (isPlaneOrientationPreservingAt_iff he' e.open_target e.symm.continuousOn e.symm.injOn
      (e.map_source hx) (by rwa [e.left_inv hx])).2 (he _ (e.map_source hx))

/-- The open unit disc of `ℝ²`. -/
def disc : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨ball 0 1, isOpen_ball⟩

/-- The open unit disc of `ℝ²` is that of the plane `ℂ`. -/
def discHomeomorph : disc ≃ₜ Canon.PlaneDisc :=
  coords.symm.toHomeomorph.subtype fun x => by
    rw [mem_ball_zero_iff]
    exact mem_ball_zero_iff.trans (by rw [← coords.symm.norm_map x]; rfl)

/-- Copies of the unit disc of `ℝ²` are copies of the unit disc of `ℂ`. -/
def copies (r : ℕ) : Fin r × disc ≃ₜ Fin r × Canon.PlaneDisc :=
  (Homeomorph.refl _).prodCongr discHomeomorph

/-- The standard orientation of the unit disc. -/
abbrev discOrientation : Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) disc :=
  (Orientation.euclidean 2).restrictOpens disc

/-- An embedded disc in a surface preserves orientation in the sense of the proofs exactly when it
does so in the official sense. -/
theorem forall_isPositiveAt_iff (h : Agree o oS) {k : Canon.PlaneDisc → S}
    (hk : IsOpenEmbedding k) :
    (∀ z ∈ ball (0 : ℂ) 1, o.IsPositiveAt (Canon.discToPlane k) z) ↔
      ∀ (f : EuclideanSpace ℝ (Fin 2) → disc) (y : EuclideanSpace ℝ (Fin 2)), ContinuousAt f y →
        discOrientation.HasLocalSign f y 1 →
          oS.HasLocalSign (fun z => k (discHomeomorph (f z))) y 1 := by
  have hd : ∀ w : Canon.PlaneDisc, Canon.discToPlane k w = k w := Canon.discToPlane_coe k
  have hc : ContinuousOn (Canon.discToPlane k) (ball 0 1) :=
    continuousOn_iff_continuous_domRestrict.2 (hk.continuous.congr fun w => (hd w).symm)
  have hi : InjOn (Canon.discToPlane k) (ball 0 1) := fun v hv w hw e =>
    congrArg Subtype.val (hk.injective ((hd ⟨v, hv⟩).symm.trans (e.trans (hd ⟨w, hw⟩))))
  have hint : ∀ w, k w ∈ Canon.manifoldInterior 2 S := fun w => by
    have : Nonempty Canon.PlaneDisc := ⟨w⟩
    exact ⟨(hk.toOpenPartialHomeomorph k).symm.trans
      ((isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
        coords.toHomeomorph.toOpenPartialHomeomorph), by simp⟩
  have key : ∀ z ∈ ball (0 : ℂ) 1, o.IsPositiveAt (Canon.discToPlane k) z ↔
      oS.HasLocalSign (Canon.discToPlane k ∘ coords.symm) (coords z) 1 := fun z hz =>
    isPositiveAt_iff h isOpen_ball hc hi hz (by rw [hd ⟨z, hz⟩]; exact hint _)
  refine (forall₂_congr key).trans ⟨fun hs f y hf hy => ?_, fun hs z hz => ?_⟩
  · have h1 := hs (discHomeomorph (f y)) (discHomeomorph (f y)).2
    rw [show coords (discHomeomorph (f y)) = f y from coords.apply_symm_apply _] at h1
    exact (EmbeddingSpace.hasLocalSign_comp (f := fun z => (f z : EuclideanSpace ℝ (Fin 2)))
      (continuous_subtype_val.continuousAt.comp hf) hy h1).congr
        (.of_forall fun x => hd (discHomeomorph (f x)))
  · let f := Canon.discToPlane discHomeomorph.symm ∘ coords.symm
    have hz' : ∀ᶠ x in 𝓝 (coords z), coords.symm x ∈ ball (0 : ℂ) 1 :=
      (isOpen_ball.preimage coords.symm.continuous).mem_nhds (by simpa using hz)
    have hf : (fun x => (f x : EuclideanSpace ℝ (Fin 2))) =ᶠ[𝓝 (coords z)] id :=
      hz'.mono fun x hx => (congrArg Subtype.val (Canon.discToPlane_coe discHomeomorph.symm
        ⟨_, hx⟩)).trans (coords.apply_symm_apply x)
    refine (hs f (coords z) (IsInducing.subtypeVal.continuousAt_iff.2
      (continuousAt_id.congr hf.symm)) ((EmbeddingSpace.hasLocalSign_id _).congr hf.symm)).congr
        (.of_forall fun x => ?_)
    simp only [f, Function.comp_apply, Canon.discToPlane]
    split_ifs <;> simp

variable {r : ℕ}

/-- A family of discs in a surface is positively embedded in the sense of the proofs exactly when
it is an orientation-preserving embedding in the official sense. -/
theorem isPositiveEmbedding_iff (h : Agree o oS) (e : C(Fin r × Canon.PlaneDisc, S)) :
    Canon.IsPositiveEmbedding o e ↔ IsOrientedEmbedding discOrientation oS (e ∘ copies r) := by
  have hcopies : IsOpenEmbedding (e ∘ copies r) ↔ IsOpenEmbedding e :=
    ⟨fun he => by simpa [Function.comp_assoc] using he.comp (copies r).symm.isOpenEmbedding,
      fun he => he.comp (copies r).isOpenEmbedding⟩
  rw [IsOrientedEmbedding, hcopies]
  exact and_congr_right fun he => forall_congr' fun i =>
    forall_isPositiveAt_iff h (he.comp (Manifold.isOpenEmbedding_copy i))

/-- The space of embedded discs of the proofs is the official one: an embedding of copies of the
unit disc of `ℂ` corresponds to the same embedding of copies of the unit disc of `ℝ²`. -/
def homeomorph (h : Agree o oS) (r : ℕ) :
    Canon.positiveEmbeddingSpace o r ≃ₜ EmbeddingSpace (Fin r) discOrientation oS :=
  ((copies r).symm.arrowCongr (.refl S)).subtype fun e => isPositiveEmbedding_iff h e

theorem homeomorph_apply (h : Agree o oS) (e : Canon.positiveEmbeddingSpace o r) (i : Fin r)
    (x : disc) : (homeomorph h r e).1 (i, x) = e.1 (i, discHomeomorph x) :=
  rfl

/-- Agreeing orientations of a surface restrict to agreeing orientations of an open subset. -/
theorem Agree.restrict (h : Agree o oS) (U : Opens S) :
    Agree (S := U) (o.restrict U.isOpen) (oS.restrictOpens U) := by
  rintro c ⟨e, he, hce, hcs⟩ z hz
  have hc : ∀ w ∈ c.target, w ∈ e.target ∧ ((c.symm w : U) : S) = e.symm w := fun w hw => by
    have hw' : e (c.symm w : U) = w := (hce _).symm.trans (c.right_inv hw)
    have hs : ((c.symm w : U) : S) ∈ e.source := hcs (c.map_target hw)
    exact ⟨hw' ▸ e.map_source hs, by rw [← e.left_inv hs, hw']⟩
  have hz' : ∀ᶠ x in 𝓝 (coords z), coords.symm x ∈ c.target :=
    (c.open_target.preimage coords.symm.continuous).mem_nhds (by simpa using hz)
  exact (h e he z (hc z hz).1).congr (hz'.mono fun x hx => (hc _ hx).2.symm)

/-- The inclusion of an open subset of an oriented surface, as an embedding. -/
def inclusion (oS : Orientation I S) (U : Opens S) : EmbeddingSpace Unit (oS.restrictOpens U) oS :=
  ⟨⟨fun p => p.2, by fun_prop⟩, U.isOpen.isOpenEmbedding_subtypeVal.comp
    (Homeomorph.punitProd U).isOpenEmbedding, fun _ _ _ _ hs => hs⟩

/-- Discs embedded in an open subset are regarded as discs in the surface by composition with the
inclusion, in the proofs as in the official sense. -/
theorem homeomorph_includeOpen (h : Agree o oS) (U : Opens S)
    (e : Canon.DiscEmbeddings (o.restrict U.isOpen) r) :
    homeomorph h r (Canon.DiscEmbeddings.includeOpen U.isOpen e) =
      EmbeddingSpace.pushforward (inclusion oS U) (homeomorph (h.restrict U) r e) :=
  rfl

/-- To leave out the disc `i` of a family, as the proofs do, is to restrict the embedding to the
other copies in the official sense. -/
theorem homeomorph_omitDisc (h : Agree o oS) (i : Fin (r + 1))
    (e : Canon.DiscEmbeddings o (r + 1)) :
    homeomorph h r (Canon.PunctureKernel.omitDisc i e) =
      EmbeddingSpace.select i.succAboveEmb (homeomorph h (r + 1) e) := by
  refine Subtype.ext (ContinuousMap.ext fun ⟨j, x⟩ => congrArg e.1 (Prod.ext
    (Canon.PunctureKernel.toFirst_symm_succ i j) (Subtype.ext ?_)))
  refine Eq.trans (b := ((discHomeomorph x : Canon.PlaneDisc) : ℂ)) ?_ rfl
  simp [Canon.DiscConfiguration.toFun, Canon.DiscConfiguration.drop,
    Canon.DiscConfiguration.relabel, copies]

end Published2.Links.DiscSpace

end
