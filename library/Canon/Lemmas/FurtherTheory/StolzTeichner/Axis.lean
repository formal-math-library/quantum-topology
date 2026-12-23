import Canon.Lemmas.FurtherTheory.StolzTeichner.ChartModel
import Canon.Lemmas.FurtherTheory.StolzTeichner.Hyperplane
import Canon.Lemmas.FurtherTheory.StolzTeichner.OpenUnion
import Canon.Lemmas.FurtherTheory.StolzTeichner.Pieces

/-!
# The axis of a family of super Euclidean surfaces

The set on which `z = z̄` in the charts of a family of super Euclidean surfaces is a supermanifold
with one even dimension less.

## Main definitions

* `FurtherTheory.EuclideanFamily.IsAxis`: the subset is given by `z = z̄` in the charts.
* `FurtherTheory.EuclideanFamily.IsAxial`: the functions `z - z̄` are pulled back to zero.
* `FurtherTheory.EuclideanFamily.IsAxis.core`: the axis as a supermanifold, with its inclusion
  `IsAxis.incl`.

## Main results

* `FurtherTheory.EuclideanFamily.IsAxis.isEmbedding_incl`, `range_incl`, `isAxial_incl`: the
  inclusion is an embedding with the axis as image, and is axial.
* `FurtherTheory.EuclideanFamily.IsAxis.existsUnique_comp_eq`: the morphisms to the axis.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold
open Supermanifold (openImage)

variable {M S T : CSManifold.{0}}

theorem CSManifold.isIsoOnto_domainInclusion {p q : ℕ} {W₁ W : Opens (EuclideanSpace ℝ (Fin p))}
    (h : W₁ ≤ W) : (domainInclusion q h).IsIsoOnto ⟨Subtype.val ⁻¹' (W₁ : Set _),
      W₁.2.preimage continuous_subtype_val⟩ :=
  ⟨fun x => x.2, fun _ f hf => existsUnique_factor h f hf⟩

namespace PlaneChart

/-- The part of a surface on which the coordinate `z` of a chart is real is near each point a
superdomain with one even dimension less, into which every morphism factors that pulls `z - z̄` back
to zero. -/
theorem IsOpenEmbedding.exists_axis {p : Hom M S} {c : PlaneChart M} (hc : c.IsOpenEmbedding p)
    {y : M.space} (hy : y ∈ c.domain) {W : Opens M.space} (hyW : y ∈ W) :
    ∃ (U : Opens M.space) (hU : U ≤ c.domain) (O : Opens (EuclideanSpace ℝ (Fin (S.evenDim + 1))))
      (i : Hom (superDomain (S.evenDim + 1) (S.oddDim + 1) O) M) (hi : ∀ x, i x ∈ U),
        y ∈ U ∧ U ≤ W ∧ i.IsEmbedding ∧
          range i = {x | x ∈ U ∧ ∃ r : ℝ, M.HasValue c.coords.z x r} ∧
            i.onOpen c.domain (fun x => hU (hi x)) (c.coords.z - c.coords.zbar) = 0 ∧
              ∀ (T : CSManifold.{0}) (f : Hom T M) (hf : ∀ t, f t ∈ U),
                f.onOpen c.domain (fun t => hU (hf t)) (c.coords.z - c.coords.zbar) = 0 →
                  ∃ h, i.comp h = f := by
  obtain ⟨t, ht⟩ := S.locallyTrivial (p y)
  obtain ⟨D, hD, g, hg, hgp, hgz⟩ := hc.exists_model t
  let V : Opens (joinOpens D) := Opens.comap g.toContinuousMap W
  have hV : openImage V ≤ joinOpens D := fun x hx => (mem_openImage ⟨x, hx⟩).1
  let k := domainInclusion (S.oddDim + 1) hV
  let a := g.comp k
  have ha := hg.comp (isIsoOnto_domainInclusion (q := S.oddDim + 1) hV)
  let U : Opens M.space := ⟨_, hg.isOpenEmbedding.1.isOpenMap _
    ((openImage V).2.preimage continuous_subtype_val)⟩
  have hgc : ∀ x, g x ∈ c.domain := fun x => (hg.1 x).1
  have hU : U ≤ c.domain := by
    rintro _ ⟨x, -, rfl⟩
    exact hgc x
  have hz := (pullback_eq_restrict_iff c.coords g hgc (standardPoint _ D)).1 hgz
  have hdiff : ∀ (T : CSManifold.{0})
      (h : Hom T (superDomain (S.evenDim + 2) (S.oddDim + 1) (openImage V))),
      (a.comp h).onOpen c.domain (fun t => hgc (k (h t))) (c.coords.z - c.coords.zbar) =
        (2 * Complex.I) • h.onGlobal (evenCoord (Fin.last (S.evenDim + 1))) := fun T h => by
    have e : g.onOpen c.domain hgc (c.coords.z - c.coords.zbar) =
        (2 * Complex.I) • evenCoord (Fin.natAdd S.evenDim 1) := by
      rw [map_sub, hz.1, hz.2.1, evenCoord_im, smul_smul,
        mul_inv_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul]
      rfl
    refine (a.onOpen_comp c.domain (fun t => hgc (k t)) h _).trans ?_
    refine (congrArg h.onGlobal.toAlgHom ((g.onOpen_comp c.domain hgc k _).trans
      (congrArg k.onGlobal.toAlgHom e))).trans ?_
    rw [map_smul, map_smul]
    exact congrArg (fun s => (2 * Complex.I) • h.onGlobal s) (domainInclusion_evenCoord hV _)
  have hval : ∀ x : openImage V, M.HasValue c.coords.z (a x) (splitPlane S.evenDim x.1).2 :=
    fun x => by
    obtain ⟨w, hw⟩ := exists_hasValue (hgc (k x)) c.coords.z
    have h := (hw.pullback g).restrict (top_le_comap hgc) trivial
    rw [show (planeDomain _ D).restrict (top_le_comap hgc) (g.pullback c.domain c.coords.z) = _ from
      hz.1] at h
    exact h.unique (U := ⊤) trivial (hasValue_zCoord (k x)) ▸ hw
  refine ⟨U, hU, hyperOpens (openImage V), a.comp (hyperplane (S.oddDim + 1) (openImage V)),
    fun x => ha.1 _, ?_, ?_, ?_, ?_, ?_, fun T f hf h0 => ?_⟩
  · obtain ⟨x, rfl⟩ := hg.isOpenEmbedding.2.symm.subset
      (show y ∈ c.domain ⊓ Opens.comap p.toContinuousMap t.domain from ⟨hy, ht⟩)
    exact ⟨x, ⟨x, hyW, rfl⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (mem_openImage ⟨x.1, hx⟩).2
  · exact ha.isEmbedding.comp isEmbedding_hyperplane
  · have hr : range (a.comp (hyperplane (S.oddDim + 1) (openImage V))) =
        a '' {x | x.1 (Fin.last (S.evenDim + 1)) = 0} :=
      (range_comp a _).trans (congrArg (a '' ·) range_hyperplane)
    have key : ∀ x : openImage V, x.1 (Fin.last (S.evenDim + 1)) = 0 ↔
        ∃ r : ℝ, M.HasValue c.coords.z (a x) r := fun x => by
      refine ⟨fun h => ⟨(splitPlane S.evenDim x.1).2.re, ?_⟩, fun ⟨r, hr⟩ => ?_⟩
      · have e : (splitPlane S.evenDim x.1).2 = ((splitPlane S.evenDim x.1).2.re : ℂ) :=
          Complex.ext rfl h
        exact e ▸ hval x
      · exact (congrArg Complex.im ((hval x).unique (hgc _) hr)).trans (Complex.ofReal_im r)
    rw [hr]
    ext m
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ha.1 x, (key x).1 hx⟩
    · rintro ⟨hm, hr'⟩
      obtain ⟨x, rfl⟩ := ha.isOpenEmbedding.2.symm.subset hm
      exact ⟨x, (key x).2 hr', rfl⟩
  · refine (hdiff _ (hyperplane (S.oddDim + 1) (openImage V))).trans ?_
    rw [hyperplane_last, smul_zero]
  · obtain ⟨h, rfl, -⟩ := ha.2 T f hf
    obtain ⟨h', rfl, -⟩ := existsUnique_hyperplane (f := h)
      ((smul_eq_zero_iff_right (mul_ne_zero two_ne_zero Complex.I_ne_zero)).1
        ((hdiff T h).symm.trans h0))
    exact ⟨h', rfl⟩

end PlaneChart

namespace EuclideanFamily

variable (Y : EuclideanFamily S)

/-- The subset `C` of a family of surfaces is an **axis**: near each of its points it consists of
the points at which the coordinate `z` of a chart is real, and `z - z̄` is there the same function
in all charts up to a factor. -/
structure IsAxis (C : Set Y.total.space) : Prop where
  mem_iff : ∀ c ∈ Y.atlas, ∀ y ∈ C, y ∈ c.domain → ∃ W : Opens Y.total.space, y ∈ W ∧
    ∀ x ∈ W, x ∈ C ↔ ∃ r : ℝ, Y.total.HasValue c.coords.z x r
  exists_mul : ∀ c ∈ Y.atlas, ∀ c' ∈ Y.atlas, ∀ y ∈ C, y ∈ c.domain → y ∈ c'.domain →
    ∃ (W : Opens Y.total.space) (h : W ≤ c.domain) (h' : W ≤ c'.domain)
      (u : Y.total.functions W), y ∈ W ∧ Y.total.restrict h' (c'.coords.z - c'.coords.zbar) =
        u * Y.total.restrict h (c.coords.z - c.coords.zbar)

variable {Y}

/-- A morphism to a family of surfaces is axial if it pulls the functions `z - z̄` back to zero. -/
def IsAxial (Y : EuclideanFamily S) (f : Hom T Y.total) : Prop :=
  ∀ c ∈ Y.atlas, f.pullback c.domain (c.coords.z - c.coords.zbar) = 0

theorem IsAxial.comp {f : Hom T Y.total} (hf : Y.IsAxial f) {T' : CSManifold.{0}} (k : Hom T' T) :
    Y.IsAxial (f.comp k) := fun c hc =>
  (congrArg (k.pullback _).toAlgHom (hf c hc)).trans (map_zero (k.pullback _).toAlgHom)

namespace IsAxis

variable {C : Set Y.total.space} (h : Y.IsAxis C)

include h in
/-- A morphism to the axis is axial if it is so for one chart near each point. -/
theorem isAxial_of_exists {f : Hom T Y.total} (hf : ∀ t, f t ∈ C) (h0 : ∀ t, ∃ c ∈ Y.atlas,
    f t ∈ c.domain ∧ f.pullback c.domain (c.coords.z - c.coords.zbar) = 0) : Y.IsAxial f :=
  fun c hc => eq_of_locally_eq fun t ht => by
    obtain ⟨c', hc', ht', e⟩ := h0 t
    obtain ⟨O, hO, hO', u, htO, hu⟩ := h.exists_mul c' hc' c hc (f t) (hf t) ht' ht
    refine ⟨Opens.comap f.toContinuousMap O, fun _ hx => hO' hx, htO, ?_⟩
    rw [← f.pullback_restrict hO', hu, map_mul, f.pullback_restrict, e, map_zero, mul_zero,
      map_zero]

include h in
/-- Near each point the axis is the image of a superdomain. -/
theorem exists_piece (y : C) : ∃ (U : Opens Y.total.space)
    (O : Opens (EuclideanSpace ℝ (Fin (S.evenDim + 1))))
      (i : Hom (superDomain (S.evenDim + 1) (S.oddDim + 1) O) Y.total), y.1 ∈ U ∧ i.IsEmbedding ∧
        range i = C ∩ U ∧ Y.IsAxial i ∧ ∀ (T : CSManifold.{0}) (f : Hom T Y.total),
          (∀ t, f t ∈ U) → Y.IsAxial f → ∃ h, i.comp h = f := by
  obtain ⟨c, hc, hy⟩ := Y.exists_chart y.1
  obtain ⟨W, hyW, hW⟩ := h.mem_iff c hc y.1 y.2 hy
  obtain ⟨U, hU, O, i, hi, hyU, hUW, hiE, hr, h0, hu⟩ := (Y.isOpenEmbedding c hc).exists_axis hy hyW
  have hr' : range i = C ∩ U := by
    rw [hr]
    ext x
    exact ⟨fun hx => ⟨(hW x (hUW hx.1)).2 hx.2, hx.1⟩, fun hx => ⟨hx.2, (hW x (hUW hx.2)).1 hx.1⟩⟩
  exact ⟨U, O, i, hyU, hiE, hr', h.isAxial_of_exists (fun x => (hr'.subset ⟨x, rfl⟩).1) fun x =>
    ⟨c, hc, hU (hi x), (i.onOpen_eq_zero_iff _).1 h0⟩,
    fun T f hf hf0 => hu T f hf ((f.onOpen_eq_zero_iff _).2 (hf0 c hc))⟩

include h in
theorem exists_pieces : ∃ P : Pieces Y.total C (S.evenDim + 1) (S.oddDim + 1),
    (∀ y, Y.IsAxial (P.map y)) ∧ ∀ y (T : CSManifold.{0}) (f : Hom T Y.total),
      (∀ t, f t ∈ P.opens y) → Y.IsAxial f → ∃ k, (P.map y).comp k = f := by
  choose U O i hyU hi hr h0 hu using h.exists_piece
  refine ⟨{
    index := C
    piece := fun y => superDomain (S.evenDim + 1) (S.oddDim + 1) (O y)
    map := i
    opens := U
    isEmbedding := hi
    range_map := hr
    exists_mem := fun y hy => ⟨⟨y, hy⟩, hyU _⟩
    pullback_eq_zero := fun y y' W hW a ha => Hom.pullback_eq_zero fun t ht => ?_
    exists_trivialization := fun y x => ⟨domainTrivialization _ _ _, trivial⟩ }, h0, hu⟩
  let Q : Opens (O y') := Opens.comap (i y').toContinuousMap W
  obtain ⟨k, hk⟩ := hu y _ ((i y').comp ((superDomain _ _ (O y')).incl Q)) (fun t => hW t.2)
    ((h0 y').comp _)
  exact ⟨Q, _, i y, k, ht, hk, ha⟩

/-- Pieces that cover the axis. -/
def pieces : Pieces Y.total C (S.evenDim + 1) (S.oddDim + 1) :=
  h.exists_pieces.choose

/-- The axis as a supermanifold. -/
def core : CSManifold.{0} :=
  h.pieces.glued

/-- The inclusion of the axis. -/
def incl : Hom h.core Y.total :=
  h.pieces.incl

theorem isEmbedding_incl : h.incl.IsEmbedding :=
  h.pieces.isEmbedding_incl

theorem range_incl : range h.incl = C :=
  Subtype.range_coe

/-- The functions `z - z̄` vanish on the axis. -/
theorem isAxial_incl : Y.IsAxial h.incl := fun c hc =>
  Subtype.ext (funext fun y => h.exists_pieces.choose_spec.1 y c hc)

/-- The morphisms to the axis are the axial morphisms with values in it. -/
theorem existsUnique_comp_eq {f : Hom T Y.total} (hf : ∀ t, f t ∈ C) (h0 : Y.IsAxial f) :
    ∃! k, h.incl.comp k = f := by
  refine h.isEmbedding_incl.existsUnique_comp_eq (fun t => h.range_incl.symm.subset (hf t))
    fun W a ha => Hom.pullback_eq_zero fun t ht => ?_
  obtain ⟨y, hy⟩ := h.pieces.exists_mem (f t) (hf t)
  let Q : Opens T.space := Opens.comap f.toContinuousMap (h.pieces.opens y)
  obtain ⟨k, hk⟩ := h.exists_pieces.choose_spec.2 y _ (f.comp (T.incl Q)) (fun t => t.2)
    (h0.comp _)
  exact ⟨Q, _, h.pieces.map y, k, hy, hk, congrFun (congrArg Subtype.val ha) y⟩

end IsAxis

end EuclideanFamily

end FurtherTheory

end
