import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Gluing
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.AffineFinal
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MonoRestriction
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport
import Canon.Lemmas.InfinityCat.StableSections.SectionsOverValues
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# Values of extended sections

The value of a section moves along an edge of the base by transport, and evaluation at a strongly
initial vertex is an equivalence.  So, when restriction along `z : Z ⟶ K` has a right adjoint with
pointwise final counits and the part of `Z` under a point `y` of `K` has a strongly initial
vertex `w`, the value at `y` of an extension is the right adjoint of the transport along the edge
from `y` to `w`, applied to the value at `w`: pushforward along an affine morphism is restriction
of scalars (Lurie, *Higher topos theory*, Proposition 4.3.2.15).

## Main results

* `InfinityCat.MarkedPair.isEquivalence_valueIn`: values at strongly initial vertices.
* `InfinityCat.MarkedPair.areNaturallyEquivalent_valueIn_comp`: values along edges.
* `InfinityCat.LocalComma.exists_areNaturallyEquivalent_extensionValue`: values of extensions.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

namespace MarkedPair

variable {X S K C : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S}

variable (v) in
/-- Transport of the values of sections along an edge of the source. -/
abbrev valueTransformation (q : X ⟶ S) (e : K _⦋1⦌) :
    (sectionsOver q v : SSet.{u}) ⊗ Δ[1] ⟶ X :=
  lift (snd _ _ ≫ SSet.yonedaEquiv.symm e) (fst _ _) ≫ sectionFamily q _ _

variable (v) in
/-- The value of sections at a vertex, in the fibre over a given name of its image. -/
abbrev valueIn (q : X ⟶ S) (c : K _⦋0⦌) {s : S _⦋0⦌} (hs : v.app _ c = s) :
    sectionsOver q v ⟶ (fibre q s : SSet.{u}) :=
  Subcomplex.lift (lift (SSet.const c) (𝟙 _) ≫ sectionFamily q _ _) (range_le_fibre _ _ _ (by
    rw [Category.assoc, sectionFamily_comp, lift_fst_assoc, baseAt_fst, const_comp, hs]))

/-- It is the value. -/
theorem valueIn_eq (c : K _⦋0⦌) : valueIn v q c rfl = sectionsOverValue q v c := rfl

/-- The values of restrictions. -/
theorem restriction_comp_valueIn {u : C ⟶ S} (r : C ⟶ K) (h : r ≫ v = u) (c : C _⦋0⦌)
    {s : S _⦋0⦌} (hs : u.app _ c = s) :
    restriction q r h ≫ valueIn u q c hs =
      valueIn v q (r.app _ c) (by subst h; exact hs) := by
  subst h hs
  exact (cancel_mono (fibre q ((r ≫ v).app _ c)).ι).1
    ((Category.assoc _ _ _).trans (restriction_comp_sectionsOverValue_ι r c))

/-- **Transport of values along an edge is coCartesian.** -/
theorem isCoCartesianTransformation_valueTransformation {c c' : K _⦋0⦌} (e : Edge c c') :
    IsCoCartesianTransformation q (v.app _ e.edge) (valueTransformation v q e.edge) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [valueTransformation, Category.assoc, sectionFamily_comp, lift_fst_assoc, baseAt_fst,
      Category.assoc, ← SSet.yonedaEquiv_symm_comp]
  · rw [valueTransformation, comp_lift_assoc, lift_snd_assoc, lift_fst, Category.id_comp]
    have h := isCoCartesianEdge_sectionFamily (q := q) (g := fst K (Δ[0] : SSet.{u}) ≫ v)
      (t := stdSimplex.obj₀Equiv.symm 0) e.edge x
    rw [SSet.yonedaEquiv_comp]
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr h
    refine congrArg ((sectionFamily q _ _).app _)
      (Prod.ext (SSet.yonedaEquiv.apply_symm_apply _) ?_)
    exact congrArg (fun f => (sectionsOver q v).map f x)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- **Values along an edge are transports.** -/
theorem areNaturallyEquivalent_valueIn_comp (hq : IsCoCartesianFibration q)
    {c c' : K _⦋0⦌} (e : Edge c c') {s t : S _⦋0⦌} (hs : v.app _ c = s) (ht : v.app _ c' = t)
    (f : Edge s t) (hf : v.app _ e.edge = f.edge)
    {F : (fibre q s : SSet.{u}) ⟶ fibre q t} (hF : IsAssociatedFunctor q f F) :
    AreNaturallyEquivalent (valueIn v q c hs ≫ F) (valueIn v q c' ht) := by
  refine hF.areNaturallyEquivalent_comp_of_transformation hq
    (hf ▸ isCoCartesianTransformation_valueTransformation e) ?_ ?_
  · rw [valueTransformation, comp_lift_assoc, ι₀_fst, ι₀_snd_assoc, const_comp,
      yonedaEquiv_symm_app_zero, e.src_eq, Subcomplex.lift_ι]
  · rw [valueTransformation, comp_lift_assoc, ι₁_fst, ι₁_snd_assoc, const_comp,
      yonedaEquiv_symm_app_one, e.tgt_eq, Subcomplex.lift_ι]

/-- **The value at a strongly initial vertex is an equivalence.** -/
theorem isEquivalence_valueIn [Quasicategory S] [Quasicategory K] (hq : IsCoCartesianFibration q)
    {c : K _⦋0⦌} (hc : IsStronglyInitial c) {s : S _⦋0⦌} (hs : v.app _ c = s) :
    IsEquivalence (valueIn v q c hs) := by
  have := hq.1
  let r : (Δ[0] : SSet.{u}) ⟶ K := SSet.const c
  let t : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hrt : r.app _ t = c := const_app_vertex c t
  have hts : (r ≫ v).app _ t = s := (congrArg (v.app _) hrt).trans hs
  have hT : trivialFibrations (restriction q r (rfl : r ≫ v = r ≫ v)) :=
    trivialFibrations_restriction_of_leftAnodyne hq
      (SSet.yonedaEquiv_symm_zero c ▸ hc.leftAnodyne : leftAnodyne (SSet.const c)) rfl
  -- the value of sections over a point is an isomorphism onto the fibre
  have hp : valueIn (r ≫ v) q t hts ≫ (fibre q s).ι = pointValue q (r ≫ v) := by
    rw [Subcomplex.lift_ι, pointValue]
    exact congrArg (fun a => lift a (𝟙 _) ≫ sectionFamily q _ _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨g, hg⟩ := exists_comp_pointValue (q := q) (u := r ≫ v) (fibre q s).ι (by
    rw [fibre_ι_comp, ← hts]
    refine (const_comp _ (r ≫ v)).symm.trans ?_
    exact congrArg (· ≫ r ≫ v) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have := mono_pointValue (q := q) (r ≫ v)
  have : IsIso (valueIn (r ≫ v) q t hts) := by
    refine ⟨g, ?_, ?_⟩
    · rw [← cancel_mono (pointValue q (r ≫ v)), Category.assoc, hg, hp, Category.id_comp]
    · rw [← cancel_mono (fibre q s).ι, Category.assoc, hp, hg, Category.id_comp]
  have : Quasicategory (sectionsOver q v) := quasicategory_sectionsOver hq.1 v
  have : Quasicategory (fibre q s : SSet.{u}) := quasicategory_fibre q _
  have e : restriction q r (rfl : r ≫ v = r ≫ v) ≫ valueIn (r ≫ v) q t hts = valueIn v q c hs :=
    (restriction_comp_valueIn r rfl t hts).trans (by simp only [hrt])
  rw [← e]
  have : Quasicategory (sectionsOver q (r ≫ v)) := quasicategory_sectionsOver hq.1 _
  exact (isEquivalence_of_trivialFibration _ fun n =>
    hT _ (MorphismProperty.monomorphisms.infer_property _)).comp (isEquivalence_of_isIso _)

end MarkedPair

open MarkedPair

namespace LocalComma

variable {X S K K' Z W : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {z : Z ⟶ K} [Quasicategory S]
  (hq : IsCoCartesianFibration q)

/-- The fibre over a vertex, as a quasicategory. -/
abbrev fibreQCatAt (s : S _⦋0⦌) : SSet.QCat.{u} :=
  ⟨(fibre q s : SSet.{u}),
    have := hq.1
    quasicategory_fibre q s⟩

include hq in
/-- **The value of an extension is a right adjoint of transport.**  For a left fibration
`g : K' ⟶ K` with a strongly initial vertex `o`, and a strongly initial vertex `w` of the base
change of `z` along it, the value of an extension at the image of `o` is the value at the image of
`w` followed by any right adjoint of the transport along an edge from the one to the other. -/
theorem exists_areNaturallyEquivalent_extensionValue [Quasicategory K'] [Quasicategory W]
    {G : sectionsQCat hq (z ≫ v) ⟶ sectionsQCat hq v}
    (adj : InfinityCat.Adjunction
      (ObjectProperty.homMk (restriction q z rfl) : sectionsQCat hq v ⟶ sectionsQCat hq (z ≫ v))
      G)
    (hfin : ∀ d, IsPointwiseFinal ((toComma q v z d).app _ (adj.counitObject d)))
    {g : K' ⟶ K} (hg : leftFibrations g) {z' : W ⟶ K'} {gZ : W ⟶ Z} (hz : IsPullback gZ z' z g)
    {o : K' _⦋0⦌} (ho : IsStronglyInitial o) {w : W _⦋0⦌} (hw : IsStronglyInitial w)
    {s t : S _⦋0⦌} (hs : v.app _ (g.app _ o) = s) (ht : v.app _ (z.app _ (gZ.app _ w)) = t) :
    ∃ f : Edge s t, ∀ {F : fibreQCatAt hq s ⟶ fibreQCatAt hq t}
        {G' : fibreQCatAt hq t ⟶ fibreQCatAt hq s},
      IsAssociatedFunctor q f F.hom → InfinityCat.Adjunction F G' →
        AreNaturallyEquivalent (G.hom ≫ valueIn v q (g.app _ o) hs)
          (valueIn (z ≫ v) q (gZ.app _ w) ht ≫ G'.hom) := by
  have hsq : g.app _ (z'.app _ w) = z.app _ (gZ.app _ w) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hz.w (op ⦋0⦌)) w).symm
  obtain ⟨τ, τ₀, τ₁⟩ := exists_edge_of_isStronglyInitial ho
    (SSet.const (z'.app _ w) : (Δ[0] : SSet.{u}) ⟶ K')
  let e : Edge o (z'.app _ w) := Edge.mk (SSet.yonedaEquiv τ)
    (by
      rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
      exact ((SSet.yonedaEquiv_const _).symm.trans
        (congrArg SSet.yonedaEquiv ((const_comp _ τ).symm.trans τ₀))).trans
          (SSet.yonedaEquiv_const _))
    (by
      rw [← yonedaEquiv_symm_app_one, Equiv.symm_apply_apply]
      exact ((SSet.yonedaEquiv_const _).symm.trans
        (congrArg SSet.yonedaEquiv ((const_comp _ τ).symm.trans τ₁))).trans
          (SSet.yonedaEquiv_const _))
  have hwt : v.app _ (g.app _ (z'.app _ w)) = t := (congrArg (v.app _) hsq).trans ht
  let f : Edge s t := Edge.mk ((e.map g).map v).edge (((e.map g).map v).src_eq.trans hs)
    (((e.map g).map v).tgt_eq.trans hwt)
  refine ⟨f, fun {F G'} hF aF => ?_⟩
  -- restriction along `z'` is transport along `e` under the values at `o` and at `w`
  let Φ : sectionsQCat hq (g ≫ v) ⟶ fibreQCatAt hq s :=
    ObjectProperty.homMk (valueIn (g ≫ v) q o hs)
  let Ψ : sectionsQCat hq (z' ≫ g ≫ v) ⟶ fibreQCatAt hq t :=
    ObjectProperty.homMk (valueIn (z' ≫ g ≫ v) q w hwt)
  have hΦ : IsEquivalence Φ.hom := isEquivalence_valueIn hq ho hs
  have hΨ : IsEquivalence Ψ.hom := isEquivalence_valueIn hq hw hwt
  let R : sectionsQCat hq (g ≫ v) ⟶ sectionsQCat hq (z' ≫ g ≫ v) :=
    ObjectProperty.homMk (restriction q z' rfl)
  have hR : AreNaturallyEquivalent (R.hom ≫ Ψ.hom) (Φ.hom ≫ F.hom) := by
    have : Quasicategory (fibre q t : SSet.{u}) := (fibreQCatAt hq t).property
    have h := areNaturallyEquivalent_valueIn_comp (v := g ≫ v) hq e hs hwt f rfl hF
    rw [← restriction_comp_valueIn z' (rfl : z' ≫ g ≫ v = _) w hwt] at h
    exact h.symm
  obtain ⟨G'', ⟨adj''⟩, hG''⟩ := exists_rightAdjoint_square R aF hΦ hΨ hR
  -- base change for restriction
  obtain ⟨d, hd, hdinv⟩ := isExchangeEquivalence_restriction q v hq hg hz adj adj'' hfin
  obtain ⟨-, -, d₀, d₁, -⟩ := hd
  have hgZ : gZ ≫ z ≫ v = z' ≫ g ≫ v := by rw [← Category.assoc, hz.w, Category.assoc]
  have hex : AreNaturallyEquivalent (G.hom ≫ restriction q g (rfl : g ≫ v = g ≫ v))
      (restriction q gZ hgZ ≫ G''.hom) := ⟨d, d₀, d₁, hdinv⟩
  have : Quasicategory (fibre q s : SSet.{u}) := (fibreQCatAt hq s).property
  have h₁ := hex.comp_right Φ.hom
  have h₂ := hG''.comp_left (restriction q gZ hgZ)
  rw [Category.assoc, show restriction q g (rfl : g ≫ v = g ≫ v) ≫ Φ.hom = valueIn v q _ hs from
    restriction_comp_valueIn g rfl o hs, Category.assoc] at h₁
  rw [← Category.assoc (restriction q gZ hgZ) Ψ.hom, show restriction q gZ hgZ ≫ Ψ.hom =
    valueIn (z ≫ v) q _ ht from restriction_comp_valueIn gZ hgZ w hwt] at h₂
  exact h₁.trans h₂

end LocalComma

end InfinityCat
