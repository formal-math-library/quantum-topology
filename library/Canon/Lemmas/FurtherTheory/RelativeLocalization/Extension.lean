import Canon.InfinityCat.EquivalenceOver
import Canon.InfinityCat.RelativeLocalization
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.RelativeLocalization.Strict
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.SSet.HomSpaceKanComplex

/-!
# Extension along the relative localization

Let `p : E ⟶ S` be an inner fibration and `K₀ ⊆ K`. A map on `L ⊗ K₀ ∪ C ⊗ K` over the base,
`L` the localization of `q : C ⟶ S` at `W` relative to the base, extends to `L ⊗ K` over the base
as soon as it sends the vertical edges of `W` to invertible edges at every vertex of `K`. So
restriction along the unit is a trivial fibration from the maps over `S` out of `L` onto the maps
out of `C` that invert these edges, and the inner anodyne replacement in the definition is unique
up to an equivalence over the base.

## Main results

* `FurtherTheory.RelativeLocalization.exists_extension_rel`: the extension.
* `FurtherTheory.RelativeLocalization.exists_isEquivalenceOver_of_factorization`: independence of
  the replacement.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet

namespace FurtherTheory.RelativeLocalization

open InfinityCat

variable {A B C E K S : SSet.{u}}

/-- An inner anodyne map and a simplicial subset give an extension problem over the base that an
inner fibration solves. -/
theorem exists_lift_pushoutProduct (i : A ⟶ B) (hi : innerAnodyneExtensions i) (p : E ⟶ S)
    [InnerFibration p] (K₀ : K.Subcomplex) (U : B ⊗ (K₀ : SSet.{u}) ⟶ E) (V : A ⊗ K ⟶ E)
    (hUV : i ▷ (K₀ : SSet.{u}) ≫ U = A ◁ K₀.ι ≫ V) (b : B ⊗ K ⟶ S)
    (hU : U ≫ p = B ◁ K₀.ι ≫ b) (hV : V ≫ p = i ▷ K ≫ b) :
    ∃ W : B ⊗ K ⟶ E, B ◁ K₀.ι ≫ W = U ∧ i ▷ K ≫ W = V ∧ W ≫ p = b := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i K₀.ι
  let g : sq.pt ⟶ E := sq.isPushout.desc U V (by simpa using hUV)
  have hg₁ : sq.inl ≫ g = U := sq.isPushout.inl_desc _ _ _
  have hg₂ : sq.inr ≫ g = V := sq.isPushout.inr_desc _ _ _
  have := innerAnodyneExtensions_pushoutObjObjι' sq hi p (mem_innerFibrations p)
  have c : CommSq g sq.ι p b := ⟨by
    refine sq.isPushout.hom_ext ?_ ?_
    · rw [reassoc_of% hg₁, hU]
      exact (congrArg (· ≫ b) sq.inl_ι).symm.trans (Category.assoc _ _ _)
    · rw [reassoc_of% hg₂, hV]
      exact (congrArg (· ≫ b) sq.inr_ι).symm.trans (Category.assoc _ _ _)⟩
  refine ⟨c.lift, ?_, ?_, c.fac_right⟩
  · exact ((congrArg (· ≫ c.lift) sq.inl_ι).symm.trans (Category.assoc _ _ _)).trans
      ((congrArg (sq.inl ≫ ·) c.fac_left).trans hg₁)
  · exact ((congrArg (· ≫ c.lift) sq.inr_ι).symm.trans (Category.assoc _ _ _)).trans
      ((congrArg (sq.inr ≫ ·) c.fac_left).trans hg₂)

/-- Two maps over the base of an inner fibration that agree along an inner anodyne map are
naturally equivalent over the base. -/
theorem areNaturallyEquivalentOver_of_innerAnodyne {i : A ⟶ B} (hi : innerAnodyneExtensions i)
    (p : E ⟶ S) [InnerFibration p] {f g : B ⟶ E} (hfg : i ≫ f = i ≫ g)
    (hp : f ≫ p = g ≫ p) : AreNaturallyEquivalentOver p f g := by
  let U : B ⊗ (∂Δ[1] : SSet.{u}) ⟶ E := (β_ _ _).hom ≫ SSet.HomSpaceKan.ends f g
  have hUV : i ▷ (∂Δ[1] : SSet.{u}) ≫ U =
      A ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ fst A Δ[1] ≫ i ≫ f := by
    ext m ⟨a, t⟩
    change (if stdSimplex.asOrderHom t.1 0 = 0 then f.app m (i.app m a) else g.app m (i.app m a)) =
      f.app m (i.app m a)
    split_ifs
    · rfl
    · exact congrArg (fun φ => φ.app m a) hfg.symm
  have hU : U ≫ p = B ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ fst B Δ[1] ≫ f ≫ p := by
    ext m ⟨b, t⟩
    change p.app m (if stdSimplex.asOrderHom t.1 0 = 0 then f.app m b else g.app m b) =
      p.app m (f.app m b)
    split_ifs
    · rfl
    · exact congrArg (fun φ => φ.app m b) hp.symm
  obtain ⟨h, hh₁, hh₂, hhp⟩ := exists_lift_pushoutProduct i hi p ∂Δ[1] U (fst A Δ[1] ≫ i ≫ f)
    hUV (fst B Δ[1] ≫ f ≫ p) hU (by simp)
  have hmem : ∀ a : Fin 2, (stdSimplex.obj₀Equiv.symm a : (Δ[1] : SSet.{u}) _⦋0⦌) ∈
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun a => by
    rw [boundary_obj_eq_univ 0 1]
    exact Set.mem_univ _
  refine areNaturallyEquivalentOver_of_transformation h ?_ ?_ hhp fun k => ?_
  · ext m b
    refine (congrArg (fun φ => φ.app m (b, ⟨(Δ[1] : SSet.{u}).map
      (SimplexCategory.const m.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0),
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (hmem 0)⟩)) hh₁).trans ?_
    change (if (0 : Fin 2) = 0 then f.app m b else g.app m b) = f.app m b
    exact if_pos rfl
  · ext m b
    refine (congrArg (fun φ => φ.app m (b, ⟨(Δ[1] : SSet.{u}).map
      (SimplexCategory.const m.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 1),
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (hmem 1)⟩)) hh₁).trans ?_
    change (if (1 : Fin 2) = 0 then f.app m b else g.app m b) = g.app m b
    exact if_neg (by decide)
  · obtain ⟨a, rfl⟩ := exists_vertex_of_innerAnodyne hi k
    refine isInvertibleEdge_of_edge_eq (f := Edge.id ((i ≫ f).app _ a)) ?_ (isInvertibleEdge_id _)
    refine (component_fst_comp (i ≫ f) a).symm.trans (congrArg SSet.yonedaEquiv ?_)
    rw [← hh₂, lift_whiskerRight_assoc, const_comp]

variable (q : C ⟶ S) (W : Set (C _⦋1⦌))

/-- The coherent isomorphism glued to a vertical edge. -/
noncomputable abbrev gluedIso (e : VerticalEdge q W) : coherentIso.{u} ⟶ withInverses q W :=
  Sigma.ι (fun _ : VerticalEdge q W => (coherentIso.{u} : SSet.{u})) e ≫
    pushout.inr (verticalEdges q W) (intervalsToIsos q W)

/-- A glued coherent isomorphism lies over the source of its edge. -/
theorem gluedIso_toBase (e : VerticalEdge q W) :
    gluedIso q W e ≫ withInverses.toBase q W = SSet.const (q.app _ (C.δ 1 e.1)) := by
  rw [Category.assoc, withInverses.toBase, pushout.inr_desc, isosToBase, Sigma.ι_desc]

/-- Maps out of `withInverses q W ⊗ K` are determined on `C` and on the glued isomorphisms. -/
theorem hom_ext_withInverses {Y : SSet.{u}} (f g : withInverses q W ⊗ K ⟶ Y)
    (h₁ : pushout.inl (verticalEdges q W) (intervalsToIsos q W) ▷ K ≫ f =
      pushout.inl (verticalEdges q W) (intervalsToIsos q W) ▷ K ≫ g)
    (h₂ : ∀ e, gluedIso q W e ▷ K ≫ f = gluedIso q W e ▷ K ≫ g) : f = g := by
  refine (cancel_epi (β_ K (withInverses q W)).hom).1 (curry_injective ?_)
  refine pushout.hom_ext ?_ (Sigma.hom_ext _ _ fun e => ?_)
  · rw [← curry_natural_left, ← curry_natural_left,
      BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc, h₁]
  · rw [← Category.assoc, ← Category.assoc, ← curry_natural_left, ← curry_natural_left,
      BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc, h₂ e]

/-- Compatible maps on `C ⊗ K` and on each `J ⊗ K` glue to a map on `withInverses q W ⊗ K`. -/
theorem exists_desc_withInverses {Y : SSet.{u}} (f : C ⊗ K ⟶ Y)
    (g : VerticalEdge q W → (coherentIso.{u} ⊗ K ⟶ Y))
    (h : ∀ e, forwardEdge ▷ K ≫ g e = SSet.yonedaEquiv.symm e.1 ▷ K ≫ f) :
    ∃ H : withInverses q W ⊗ K ⟶ Y,
      pushout.inl (verticalEdges q W) (intervalsToIsos q W) ▷ K ≫ H = f ∧
        ∀ e, gluedIso q W e ▷ K ≫ H = g e := by
  let w : withInverses q W ⟶ (ihom K).obj Y :=
    pushout.desc (curry ((β_ _ _).hom ≫ f)) (Sigma.desc fun e => curry ((β_ _ _).hom ≫ g e))
      (Sigma.hom_ext _ _ fun e => by
        rw [verticalEdges, intervalsToIsos, Sigma.ι_desc_assoc, Limits.Sigma.ι_map_assoc,
          Sigma.ι_desc, ← curry_natural_left, ← curry_natural_left,
          BraidedCategory.braiding_naturality_right_assoc,
          BraidedCategory.braiding_naturality_right_assoc]
        exact congrArg (fun z => curry ((β_ _ _).hom ≫ z)) (h e).symm)
  refine ⟨(β_ _ _).hom ≫ uncurry w, ?_, fun e => ?_⟩
  · rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left]
    erw [pushout.inl_desc]
    rw [uncurry_curry, SymmetricCategory.symmetry_assoc]
  · rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, Category.assoc]
    erw [pushout.inr_desc, Sigma.ι_desc]
    rw [uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- A map over the base on `withInverses ⊗ K₀ ∪ C ⊗ K` that inverts the vertical edges at every
vertex of `K` extends to `withInverses ⊗ K` over the base. -/
theorem exists_extension_withInverses (p : E ⟶ S) [InnerFibration p] (K₀ : K.Subcomplex)
    (U : withInverses q W ⊗ (K₀ : SSet.{u}) ⟶ E) (V : C ⊗ K ⟶ E)
    (hUV : pushout.inl (verticalEdges q W) (intervalsToIsos q W) ▷ (K₀ : SSet.{u}) ≫ U =
      C ◁ K₀.ι ≫ V)
    (hU : U ≫ p = fst _ _ ≫ withInverses.toBase q W) (hV : V ≫ p = fst _ _ ≫ q)
    (hinv : ∀ e, verticalClass q W e → ∀ k : K _⦋0⦌,
      IsInvertibleEdge (Edge.mk' (V.app _ (e, K.σ 0 k)))) :
    ∃ H : withInverses q W ⊗ K ⟶ E, withInverses q W ◁ K₀.ι ≫ H = U ∧
      pushout.inl (verticalEdges q W) (intervalsToIsos q W) ▷ K ≫ H = V ∧
        H ≫ p = fst _ _ ≫ withInverses.toBase q W := by
  have key : ∀ e : VerticalEdge q W, ∃ G : coherentIso.{u} ⊗ K ⟶ E,
      coherentIso.{u} ◁ K₀.ι ≫ G = gluedIso q W e ▷ _ ≫ U ∧
        forwardEdge ▷ K ≫ G = SSet.yonedaEquiv.symm e.1 ▷ K ≫ V ∧
          G ≫ p = fst _ _ ≫ gluedIso q W e ≫ withInverses.toBase q W := fun e => by
    let s : S _⦋0⦌ := q.app _ (C.δ 1 e.1)
    have he : SSet.yonedaEquiv.symm e.1 ≫ q = SSet.const s := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, e.2.2]
      exact congrArg (fun f => (S.map (Quiver.Hom.op f)) s) (Subsingleton.elim _ _)
    have hU' : (gluedIso q W e ▷ (K₀ : SSet.{u}) ≫ U) ≫ p = SSet.const s := by
      rw [Category.assoc, hU, whiskerRight_fst_assoc, gluedIso_toBase, comp_const]
    have hV' : (SSet.yonedaEquiv.symm e.1 ▷ K ≫ V) ≫ p = SSet.const s := by
      rw [Category.assoc, hV, whiskerRight_fst_assoc, he, comp_const]
    let U' := Subcomplex.lift _ (range_le_fibre p s _ hU')
    let V' := Subcomplex.lift _ (range_le_fibre p s _ hV')
    obtain ⟨G, hGU, hGV⟩ := exists_extension_coherentIso K₀ U' V' (by
        rw [← cancel_mono (fibre p s).ι]
        simp only [U', V', Category.assoc, Subcomplex.lift_ι]
        rw [whisker_exchange_assoc, ← hUV, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
          verticalEdge_comp_inl])
      fun k => by
        let x : (fibre p s : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ V')
        have hx : x.1 = V.app _ (e.1, K.σ 0 k) := by
          change ((lift (𝟙 Δ[1]) (const k) ≫ V') ≫ (fibre p s).ι).app _ _ = _
          rw [Category.assoc, Subcomplex.lift_ι, lift_whiskerRight_assoc, Category.id_comp]
          refine congrArg (V.app _) (Prod.ext (Equiv.apply_symm_apply SSet.yonedaEquiv e.1) ?_)
          exact congrArg (fun f => (K.map (Quiver.Hom.op f)) k) (Subsingleton.elim _ _)
        have hxs : p.app _ (Edge.mk' (V.app _ (e.1, K.σ 0 k))).edge = S.σ 0 s := by
          refine (congrArg (fun φ => φ.app _ (e.1, K.σ 0 k)) hV).trans ?_
          exact e.2.2
        obtain ⟨x', hx', hinv'⟩ := exists_invertible_fibre_edge (hinv e.1 e.2 k) hxs
        obtain rfl : x' = x := Subtype.ext (hx'.trans hx.symm)
        exact (isInvertibleEdge_iff_edge _).1 hinv'
    refine ⟨G ≫ (fibre p s).ι, ?_, ?_, ?_⟩
    · rw [reassoc_of% hGU, Subcomplex.lift_ι]
    · rw [reassoc_of% hGV, Subcomplex.lift_ι]
    · rw [Category.assoc, fibre_ι_comp, gluedIso_toBase, comp_const, comp_const]
  choose G hGU hGV hGp using key
  obtain ⟨H, hH₁, hH₂⟩ := exists_desc_withInverses q W V G hGV
  refine ⟨H, hom_ext_withInverses q W _ _ ?_ fun e => ?_, hH₁,
    hom_ext_withInverses q W _ _ ?_ fun e => ?_⟩
  · rw [← whisker_exchange_assoc, hH₁, hUV]
  · rw [← whisker_exchange_assoc, hH₂ e, hGU]
  · rw [reassoc_of% hH₁, hV, whiskerRight_fst_assoc, withInverses.toBase, pushout.inl_desc]
  · rw [reassoc_of% (hH₂ e), hGp, whiskerRight_fst_assoc]

/-- The inner anodyne map of the replacement. -/
theorem innerAnodyneExtensions_i :
    innerAnodyneExtensions (relativeLocalizationData q W).i := by
  rw [innerAnodyneExtensions_eq_llp_rlp]
  exact (relativeLocalizationData q W).hi

/-- **Extension along the relative localization**: restriction along the unit is a trivial
fibration from the maps over `S` out of the localization onto the maps out of `C` that invert the
vertical edges of the class. -/
theorem exists_extension_rel (p : E ⟶ S) [InnerFibration p] (K₀ : K.Subcomplex)
    (U : relativeLocalization q W ⊗ (K₀ : SSet.{u}) ⟶ E) (V : C ⊗ K ⟶ E)
    (hUV : relativeLocalization.unit q W ▷ (K₀ : SSet.{u}) ≫ U = C ◁ K₀.ι ≫ V)
    (hU : U ≫ p = fst _ _ ≫ relativeLocalization.toBase q W) (hV : V ≫ p = fst _ _ ≫ q)
    (hinv : ∀ e, verticalClass q W e → ∀ k : K _⦋0⦌,
      IsInvertibleEdge (Edge.mk' (V.app _ (e, K.σ 0 k)))) :
    ∃ H : relativeLocalization q W ⊗ K ⟶ E, relativeLocalization q W ◁ K₀.ι ≫ H = U ∧
      relativeLocalization.unit q W ▷ K ≫ H = V ∧
        H ≫ p = fst _ _ ≫ relativeLocalization.toBase q W := by
  let i : withInverses q W ⟶ relativeLocalization q W := (relativeLocalizationData q W).i
  have hi : i ≫ relativeLocalization.toBase q W = withInverses.toBase q W :=
    (relativeLocalizationData q W).fac
  obtain ⟨H₀, h₁, h₂, h₃⟩ := exists_extension_withInverses q W p K₀ (i ▷ _ ≫ U) V
    (by
      rw [← hUV]
      exact (comp_whiskerRight_assoc _ _ _ _).symm)
    (by rw [Category.assoc, hU, whiskerRight_fst_assoc, hi]) hV hinv
  obtain ⟨H, hH₁, hH₂, hH₃⟩ := exists_lift_pushoutProduct i (innerAnodyneExtensions_i q W) p K₀ U
    H₀ h₁.symm (fst _ _ ≫ relativeLocalization.toBase q W)
    (by rw [hU, whiskerLeft_fst_assoc]) (by rw [h₃, whiskerRight_fst_assoc, hi])
  refine ⟨H, hH₁, ?_, hH₃⟩
  rw [← h₂, ← hH₂]
  exact comp_whiskerRight_assoc _ _ _ _

/-- **The inner anodyne replacement is unique**: any other factorisation of the map to the base
by an inner anodyne map and an inner fibration is equivalent over the base, under the glued
simplicial set. -/
theorem exists_isEquivalenceOver_of_factorization
    (F : MorphismProperty.MapFactorizationData innerHornInclusions.{u}.rlp.llp
      innerHornInclusions.{u}.rlp (withInverses.toBase q W)) :
    ∃ T : relativeLocalization q W ⟶ F.Z, (relativeLocalizationData q W).i ≫ T = F.i ∧
      IsEquivalenceOver (relativeLocalization.toBase q W) F.p T := by
  let D := relativeLocalizationData q W
  have : InnerFibration (relativeLocalization.toBase q W) := ⟨D.hp⟩
  have : InnerFibration F.p := ⟨F.hp⟩
  have hFi : innerAnodyneExtensions F.i := by
    rw [innerAnodyneExtensions_eq_llp_rlp]
    exact F.hi
  have := D.hi F.p F.hp
  have := F.hi D.p D.hp
  have sqT : CommSq F.i D.i F.p D.p := ⟨F.fac.trans D.fac.symm⟩
  have sqG : CommSq D.i F.i D.p F.p := ⟨D.fac.trans F.fac.symm⟩
  refine ⟨sqT.lift, sqT.fac_left, sqT.fac_right, sqG.lift, sqG.fac_right, ?_, ?_⟩
  · refine areNaturallyEquivalentOver_of_innerAnodyne (innerAnodyneExtensions_i q W) _ ?_ ?_
    · exact (Category.comp_id _).trans (sqG.fac_left.symm.trans
        ((congrArg (· ≫ sqG.lift) sqT.fac_left).symm.trans (Category.assoc _ _ _)))
    · exact (Category.id_comp _).trans ((sqT.fac_right.symm.trans
        (congrArg (sqT.lift ≫ ·) sqG.fac_right).symm).trans (Category.assoc _ _ _).symm)
  · refine areNaturallyEquivalentOver_of_innerAnodyne hFi _ ?_ ?_
    · exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sqT.lift) sqG.fac_left).trans
        sqT.fac_left)).trans (Category.comp_id _).symm
    · exact ((Category.assoc _ _ _).trans ((congrArg (sqG.lift ≫ ·) sqT.fac_right).trans
        sqG.fac_right)).trans (Category.id_comp _).symm

end FurtherTheory.RelativeLocalization
