import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.FamilySheaves.Colimits
import Canon.Lemmas.InfinityCat.FamilySheaves.Extensions
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.AffineTriples
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExtensionColimits
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MonoRestriction

/-!
# Pushforward of sheaves of a family of modules along affine maps

Let `z : L ⟶ K` be an affine left fibration and `v : K ⟶ S` a left fibration.  For a family of
modules over `S`, pullback of sheaves along `z` has a pointwise right adjoint: at a vertex it is
the right adjoint of a transport applied to the value at the initial vertex of `L` under it.  So
every right adjoint preserves small colimits and is conservative, and it is fully faithful when
`z` is a monomorphism (Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main results

* `InfinityCat.FamilySheaves.IsModuleFamily.exists_affinePushforward`: the pushforward.
* `InfinityCat.FamilySheaves.IsModuleFamily.isConservative_affinePushforward`: conservativity.
* `InfinityCat.FamilySheaves.IsModuleFamily.hasPointwisePushforward_and_forall_adjoint`: what
  base change needs from affine maps.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat.MarkedPair InfinityCat.LocalComma InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.FamilySheaves.IsModuleFamily

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {M S K L : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}} [Quasicategory S]
  (hp : IsModuleFamily p) {v : K ⟶ S} (hv : leftFibrations v) {z : L ⟶ K}
  (hz : leftFibrations z) (haff : IsAffineMorphism z)

include hv hz haff in
/-- **Pushforward along an affine map** exists pointwise, preserves small colimits and at each
vertex is the right adjoint of a transport applied to a value. -/
theorem exists_affinePushforward :
    ∃ (G : underlyingQCat (sheaves hp.family (z ≫ v)) ⟶ underlyingQCat (sheaves hp.family v))
      (adj : InfinityCat.Adjunction
        (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v)) G),
      (Mono z → IsInvertibleTransformation adj.counit) ∧
        HasPointwisePushforward p v z ∧ SSet.PreservesSmallColimits.{u} G.hom ∧
        ∀ (y : K _⦋0⦌)
          (w : (Limits.pullback z (altSlice.forget (SSet.const y : Δ[0] ⟶ K))) _⦋0⦌),
          IsStronglyInitial w →
            let c := (Limits.pullback.fst z (altSlice.forget _)).app _ w
            ∃ f : Edge (v.app _ y) ((z ≫ v).app _ c),
              ∀ {F : fibreQCatAt hp.isCoCartesianFibration_one (v.app _ y) ⟶
                  fibreQCatAt hp.isCoCartesianFibration_one _}
                {G' : fibreQCatAt hp.isCoCartesianFibration_one _ ⟶
                  fibreQCatAt hp.isCoCartesianFibration_one _},
                IsAssociatedFunctor (oneProj p) f F.hom → InfinityCat.Adjunction F G' →
                  AreNaturallyEquivalent
                    (G.hom ≫ (sectionsIso hp.family v).inv ≫ valueIn v (oneProj p) y rfl)
                    (((sectionsIso hp.family (z ≫ v)).inv ≫
                      valueIn (z ≫ v) (oneProj p) c rfl) ≫ G'.hom) := by
  have hq := hp.isCoCartesianFibration_one
  have := hv.innerFibration
  have : Quasicategory K := quasicategory_of_innerFibration v
  have := hz.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration z
  have hinit := exists_initial_arrowTriples haff
  -- the pushforward of sections
  obtain ⟨G₁, adj₁, hfin⟩ := exists_adjunction_restriction hq (z := z) (v := v)
    (fun d y => by
      obtain ⟨c, hc⟩ := hinit y
      obtain ⟨w, -, -, -, hw⟩ := exists_isStronglyFinal_point (v := v) d hq hp.cartesian hc
      exact ⟨w, hw⟩)
    (fun d σ => exists_isPointwiseFinal_edge (d := d) hq hv hz hp.cartesian hp.baseChange hinit σ)
  have hcol : ∀ T : SSet.{u + 1}, (∀ n, Small.{u} (T.obj n)) →
      PreservesColimitsOfShape T G₁.hom := fun T hT =>
    preservesColimitsOfShape_extension hq adj₁ hz hfin
      (fun s => hp.hasColimitsOfShape_fibre s hT) (hp.exists_transport_colimits hT)
      (fun f => by
        obtain ⟨F, G', hF, hadj, hG', -⟩ :=
          hp.adjunction f (fibreQCatAt hq _).property (fibreQCatAt hq _).property
        exact ⟨F, G', hF, hadj, hG' T hT⟩)
      fun y => (exists_isStronglyInitial_pointFibreProduct_iff z y).1 (haff y)
  -- sheaves are sections
  let C := underlyingQCat (sheaves hp.family v)
  let D := underlyingQCat (sheaves hp.family (z ≫ v))
  let eK := (sectionsIso hp.family v).inv
  let eL := (sectionsIso hp.family (z ≫ v)).inv
  have e : (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v)).hom ≫ eL =
      eK ≫ restriction (oneProj p) z rfl := (sectionsIso_inv_comp_restriction _ z rfl).symm
  have : Quasicategory (sectionsOver (oneProj p) v) := quasicategory_sectionsOver hq.1 _
  have : Quasicategory (sectionsOver (oneProj p) (z ≫ v)) := quasicategory_sectionsOver hq.1 _
  have := C.property
  have := D.property
  let G : D ⟶ C := ObjectProperty.homMk (eL ≫ G₁.hom ≫ inv eK)
  obtain ⟨G', ⟨adj'⟩, hG'⟩ := exists_rightAdjoint_square
    (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v) : C ⟶ D) adj₁
    (ΦC := ObjectProperty.homMk eK) (ΦD := ObjectProperty.homMk eL)
    (isEquivalence_of_isIso eK) (isEquivalence_of_isIso eL)
    (show AreNaturallyEquivalent ((pullbackFunctor hp.family z _).hom ≫ eL) _ from
      e ▸ areNaturallyEquivalent_refl _)
  have hGG' := hG'.comp_right (inv eK)
  simp only [Category.assoc] at hGG'
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent (f := G') (g := G)
    (by
      have h : G'.hom ≫ eK ≫ inv eK = G'.hom := by rw [IsIso.hom_inv_id, Category.comp_id]
      change AreNaturallyEquivalent G'.hom (eL ≫ G₁.hom ≫ inv eK)
      rw [← h]
      exact hGG')
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj'⟩
  obtain ⟨b⟩ := a.nonempty_of_isoRight i
  obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory _ _).2 ⟨b⟩
  refine ⟨G, adj, fun _ => adj.isInvertibleTransformation_counit_iff_fullyFaithful.2 ?_,
    fun d => ⟨_, hfin d⟩,
    (preservesSmallColimits_iff _).2 fun T hT =>
      (hcol T hT).iso_comp_iso (asIso eL) (asIso eK).symm,
    fun y w hw => ?_⟩
  rotate_left
  · obtain ⟨f, hf⟩ := exists_value_extension hq adj₁ hz hfin y hw
      (rfl : v.app _ y = _) (rfl : (z ≫ v).app _ _ = _)
    refine ⟨f, fun {F G'} hF aF => ?_⟩
    have h := (hf hF aF).comp_left eL
    change AreNaturallyEquivalent ((eL ≫ G₁.hom ≫ inv eK) ≫ eK ≫ _) _
    simp only [Category.assoc, IsIso.inv_hom_id_assoc] at h ⊢
    exact h
  obtain ⟨h₁⟩ := adj₁.isInvertibleTransformation_counit_iff_fullyFaithful.1
    (isInvertibleTransformation_counit_of_mono hq hz adj₁ hfin)
  have hf : ∀ {A B : SSet.{u + 1}} (φ : A ⟶ B) [IsIso φ],
      Nonempty (hoFunctor.map φ).toFunctor.FullyFaithful := fun φ _ =>
    ⟨(Cat.equivOfIso (hoFunctor.mapIso (asIso φ))).fullyFaithfulFunctor⟩
  obtain ⟨f₁⟩ := hf eL
  obtain ⟨f₂⟩ := hf (inv eK)
  have hcomp : HoCat.functor G = (hoFunctor.map eL).toFunctor ⋙
      (hoFunctor.map G₁.hom).toFunctor ⋙ (hoFunctor.map (inv eK)).toFunctor := by
    change (hoFunctor.map (eL ≫ G₁.hom ≫ inv eK)).toFunctor = _
    rw [Functor.map_comp, Functor.map_comp]
    rfl
  rw [hcomp]
  exact ⟨f₁.comp (Functor.FullyFaithful.comp (G := (hoFunctor.map (inv eK)).toFunctor) h₁ f₂)⟩

include hv hz haff in
/-- **Pushforward along an affine map is conservative.** -/
theorem isConservative_affinePushforward
    {G : underlyingQCat (sheaves hp.family (z ≫ v)) ⟶ underlyingQCat (sheaves hp.family v)}
    (adj : InfinityCat.Adjunction (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v)) G) :
    IsConservative G.hom := by
  have hq := hp.isCoCartesianFibration_one
  have := hv.innerFibration
  have : Quasicategory K := quasicategory_of_innerFibration v
  have := (underlyingQCat (sheaves hp.family v)).property
  have := (underlyingQCat (sheaves hp.family (z ≫ v))).property
  obtain ⟨G₀, adj₀, -, -, -, hval⟩ := hp.exists_affinePushforward hv hz haff
  refine IsConservative.of_areNaturallyEquivalent (f := G₀.hom) (fun a b e he => ?_)
    (adj₀.areNaturallyEquivalent_right adj (areNaturallyEquivalent_refl _))
  let Ψ := sectionsIso hp.family (z ≫ v)
  let E := e.map Ψ.inv
  suffices hE : IsInvertibleEdge E by
    refine isInvertibleEdge_of_edge_eq (f := E.map Ψ.hom) ?_ (hE.map Ψ.hom)
    exact Ψ.inv_hom_id_app_apply (op ⦋1⦌) e.edge
  have : Quasicategory (sectionsOver (oneProj p) (z ≫ v) : SSet.{u + 1}) :=
    quasicategory_sectionsOver hq.1 _
  have hfib : ∀ s, Quasicategory (InfinityCat.fibre (oneProj p) s : SSet.{u + 1}) :=
    hp.quasicategory_fibre
  refine isInvertibleEdge_sectionsOver hq.1 E fun c₀ => ?_
  -- the initial vertex over the image of `c₀`, with an edge to `c₀`
  let y := z.app _ c₀
  obtain ⟨w, hw⟩ := (exists_isStronglyInitial_pointFibreProduct_iff z y).1 (haff y)
  obtain ⟨o, -, hoy⟩ := exists_isStronglyInitial_slice y
  let w₀ := SSet.yonedaEquiv (Limits.pullback.lift (SSet.yonedaEquiv.symm c₀)
    (SSet.yonedaEquiv.symm o) (f := z)
    (g := altSlice.forget (SSet.const y : Δ[0] ⟶ K))
    (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hoy]))
  have hw₀ : (Limits.pullback.fst z
      (altSlice.forget (SSet.const y : Δ[0] ⟶ K))).app _ w₀ = c₀ := by
    rw [← SSet.yonedaEquiv_comp, Limits.pullback.lift_fst, Equiv.apply_symm_apply]
  obtain ⟨α₀⟩ := hw.nonempty_edge w₀
  let c := (Limits.pullback.fst z (altSlice.forget _)).app _ w
  let α : Edge c c₀ := (α₀.map (Limits.pullback.fst z _)).ofEq rfl hw₀
  -- the value at `c` is detected by the right adjoint of a transport
  obtain ⟨f, hf⟩ := hval y w hw
  obtain ⟨F, G', hF, ⟨aF⟩, -, hcons⟩ :=
    hp.adjunction f (fibreQCatAt hq _).property (fibreQCatAt hq _).property
  have hc : IsInvertibleEdge (E.map (sectionsOverValue (oneProj p) (z ≫ v) c)) := by
    refine hcons _ ?_
    refine isInvertibleEdge_of_edge_eq
      (f := e.map ((Ψ.inv ≫ valueIn (z ≫ v) (oneProj p) c rfl) ≫ G'.hom)) rfl ?_
    refine (isInvertibleEdge_map_iff_of_areNaturallyEquivalent (hf hF aF) e).1 ?_
    exact isInvertibleEdge_of_edge_eq
      (f := (e.map G₀.hom).map ((sectionsIso hp.family v).inv ≫ valueIn v (oneProj p) y rfl))
      rfl (he.map _)
  -- transport it to `c₀`
  obtain ⟨T, hT⟩ := hq.exists_isAssociatedFunctor (α.map (z ≫ v))
  exact (isInvertibleEdge_map_iff_of_areNaturallyEquivalent
    (areNaturallyEquivalent_valueIn_comp hq α rfl rfl (α.map (z ≫ v)) rfl hT) E).1
    (isInvertibleEdge_of_edge_eq
      (f := (E.map (sectionsOverValue (oneProj p) (z ≫ v) c)).map T) rfl (hc.map T))

include hv hz haff in
/-- **Pushforward along an affine map** is pointwise, and every right adjoint of pullback
preserves small colimits and is conservative. -/
theorem hasPointwisePushforward_and_forall_adjoint :
    HasPointwisePushforward p v z ∧
      ∀ (G : underlyingQCat (sheaves hp.family (z ≫ v)) ⟶ underlyingQCat (sheaves hp.family v))
        (_ : InfinityCat.Adjunction (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v)) G),
        SSet.PreservesSmallColimits.{u} G.hom ∧ IsConservative G.hom := by
  have := (underlyingQCat (sheaves hp.family v)).property
  have := (underlyingQCat (sheaves hp.family (z ≫ v))).property
  obtain ⟨G₀, adj₀, -, hP, hcol, -⟩ := hp.exists_affinePushforward hv hz haff
  refine ⟨hP, fun G adj => ⟨?_, hp.isConservative_affinePushforward hv hz haff adj⟩⟩
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent
    (adj.areNaturallyEquivalent_right adj₀ (areNaturallyEquivalent_refl _))
  exact (preservesSmallColimits_iff _).2 fun T hT =>
    TwoCells.preservesColimitsOfShape_of_iso i.symm (hp.hasColimitsOfShape_sheaves v hT)
      ((preservesSmallColimits_iff _).1 hcol T hT)

end InfinityCat.FamilySheaves.IsModuleFamily

end
