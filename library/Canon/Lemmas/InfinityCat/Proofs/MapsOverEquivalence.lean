import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FullEssential
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.RestrictionEquivalence
import Canon.Lemmas.HigherCat.DeltaPowerPush
import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.InfinityCat.MapsOver
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.RelativeLocalization.EquivalentOver
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Equivalences between infinity-categories of maps over a base

Composition with maps over a base sends maps over the base to such maps.  If this is an equivalence
of infinity-categories for all maps that belong to a given set, then it is so for the maps that
belong to smaller sets, provided that every map of the set in the target comes from one of the set
in the source, up to equivalence over the base.  Restriction along a localization is an example.

## Main results

* `InfinityCat.isEquivalence_mapsOverMap_of_subset`: smaller sets of maps.
* `InfinityCat.isEquivalence_mapsOverMap_of_isLocalizationAt`: restriction along a localization.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {X Y : SSet.{u}} {A A₀ : X.Subcomplex} {B B₀ : Y.Subcomplex} {P : Set (X _⦋0⦌)}
  {Q : Set (Y _⦋0⦌)}

/-- The part of a simplicial subset with vertices in `P`, as a full part. -/
def infFullIso (A : X.Subcomplex) (P : Set (X _⦋0⦌)) :
    ((A ⊓ fullSubcomplex X P : X.Subcomplex) : SSet.{u}) ≅
      ((A : SSet.{u}).fullSubcomplex_o (fun a => a.1 ∈ P) : SSet.{u}) where
  hom := Subcomplex.lift (Subcomplex.homOfLE inf_le_left) (by
    rintro Δ _ ⟨x, rfl⟩ i
    exact x.2.2 _)
  inv := Subcomplex.lift (Subcomplex.ι _ ≫ A.ι) (by
    rintro Δ _ ⟨x, rfl⟩
    refine ⟨x.1.2, fun v => ?_⟩
    have e := x.2 (v.toOrderHom 0)
    rw [← SimplexCategory.eq_const_of_zero v] at e
    exact e)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- An equivalence between simplicial subsets restricts to one between parts with given vertices,
if every vertex of the part in the target is equivalent to the image of one of the part in the
source. -/
theorem isEquivalence_of_inf_fullSubcomplex {f : (A : SSet.{u}) ⟶ (B : SSet.{u})}
    (hf : IsEquivalence f) (hA : A ⊓ fullSubcomplex X P = A₀) (hB : B ⊓ fullSubcomplex Y Q = B₀)
    {g : (A₀ : SSet.{u}) ⟶ (B₀ : SSet.{u})}
    (h : g ≫ B₀.ι = Subcomplex.homOfLE (hA ▸ inf_le_left) ≫ f ≫ B.ι)
    (hs : ∀ b : (B : SSet.{u}) _⦋0⦌, b.1 ∈ Q → ∃ (a : (A : SSet.{u}) _⦋0⦌) (e : Edge (f.app _ a) b),
      a.1 ∈ P ∧ IsInvertibleEdge e) : IsEquivalence g := by
  subst hA hB
  obtain ⟨_, _, -⟩ := id hf
  have := quasicategory_inf_fullSubcomplex A P
  have := quasicategory_inf_fullSubcomplex B Q
  have hPQ : ∀ a : (A : SSet.{u}) _⦋0⦌, a.1 ∈ P → (f.app _ a).1 ∈ Q := fun a ha => by
    let a' : ((A ⊓ fullSubcomplex X P : X.Subcomplex) : SSet.{u}) _⦋0⦌ :=
      ⟨a.1, a.2, (vertex_mem_fullSubcomplex_iff _).2 ha⟩
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) a'
    change (g.app _ a').1 = (f.app _ a).1 at e
    exact e ▸ (vertex_mem_fullSubcomplex_iff _).1 (g.app _ a').2.2
  have key := isCategoricalEquivalence_fullPartMap (P := fun a : (A : SSet.{u}) _⦋0⦌ => a.1 ∈ P)
    (Q := fun b : (B : SSet.{u}) _⦋0⦌ => b.1 ∈ Q)
    ((isEquivalence_iff_isCategoricalEquivalence f).1 hf) hPQ fun b hb => by
      obtain ⟨a, e, ha, he⟩ := hs b hb
      exact ⟨a, e, ha, he.nonempty_invStruct⟩
  have := SSet.quasicategory_fullSubcomplex (X := A) fun a => a.1 ∈ P
  have := SSet.quasicategory_fullSubcomplex (X := B) fun b => b.1 ∈ Q
  have e : g = (infFullIso A P).hom ≫ fullPartMap f hPQ ≫ (infFullIso B Q).inv := by
    rw [← cancel_mono (Subcomplex.ι _), h]
    rfl
  rw [e]
  exact ((isEquivalence_iff_isCategoricalEquivalence _).2 key).iso_comp_iso (infFullIso A P)
    (infFullIso B Q).symm

section MapsOver

variable {O O' V V' S : SSet.{u}} {p : O ⟶ S} {q : V ⟶ S} {A : Set (O ⟶ V)}

/-- The value of a constant family of maps. -/
theorem uncurry_const_eq_fst_comp {K : SSet.{u}} (x : ((ihom O).obj V) _⦋0⦌) :
    MonoidalClosed.uncurry (SSet.const x : K ⟶ (ihom O).obj V) =
      fst O K ≫ (homVertexEquiv O V).symm x := by
  refine MonoidalClosed.curry_injective ?_
  rw [MonoidalClosed.curry_uncurry, HomologyTheories.curry_fst_comp, Equiv.apply_symm_apply]

/-- Maps over the base that are equivalent over it are joined by an equivalence in the
infinity-category of maps over the base. -/
theorem exists_edge_mapsOver [Quasicategory V] [InnerFibration q]
    {x y : (mapsOver p q A : SSet.{u}) _⦋0⦌}
    (h : AreNaturallyEquivalentOver q ((homVertexEquiv O V).symm x.1)
      ((homVertexEquiv O V).symm y.1)) : ∃ e : Edge x y, IsInvertibleEdge e := by
  have e (z : (mapsOver p q A : SSet.{u}) _⦋0⦌) :
      MonoidalClosed.uncurry ((SSet.const z : (Δ[0] : SSet.{u}) ⟶ _) ≫ (mapsOver p q A).ι) =
        fst O _ ≫ (homVertexEquiv O V).symm z.1 :=
    (congrArg MonoidalClosed.uncurry (SSet.const_comp z _)).trans (uncurry_const_eq_fst_comp _)
  have key : AreNaturallyEquivalentOver q
      (MonoidalClosed.uncurry ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ _) ≫ (mapsOver p q A).ι))
      (MonoidalClosed.uncurry (SSet.const y ≫ (mapsOver p q A).ι)) := by
    rw [e, e]
    exact h.precomp_of_quasicategory _
  have hc (z : (mapsOver p q A : SSet.{u}) _⦋0⦌) (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
      (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋0⦌) v = z :=
    (congrArg (fun g => (mapsOver p q A : SSet.{u}).map g z) (show _ = 𝟙 (op ⦋0⦌) from
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))).trans
        ((mapsOver p q A).toSSet.map_id_apply _ z)
  obtain ⟨e', he'⟩ := AreNaturallyEquivalent.exists_edge (areNaturallyEquivalent_of_uncurry key)
    (stdSimplex.obj₀Equiv.symm 0)
  exact ⟨Edge.mk e'.edge (e'.src_eq.trans (hc x _)) (e'.tgt_eq.trans (hc y _)),
    isInvertibleEdge_of_edge_eq (f := e') rfl he'⟩

/-- The map that belongs to a vertex of the infinity-category of maps over the base lies over it. -/
theorem comp_eq_of_mem_mapsOver (x : (mapsOver p q A : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv O V).symm x.1 ≫ q = p :=
  (homVertexEquiv_symm_ihom_map q x.1).symm.trans
    ((Equiv.symm_apply_eq _).2 ((vertex_mem_fibre_iff _ _ _).1 x.2.1))

/-- The maps of the infinity-category of maps over the base lie over it. -/
theorem mapsOver_ι_comp :
    (mapsOver p q A).ι ≫ (ihom O).map q = SSet.const (homVertexEquiv O S p) := by
  change (Subcomplex.homOfLE inf_le_left ≫ (fibre _ _).ι) ≫ _ = _
  rw [Category.assoc, fibre_ι_comp, SSet.comp_const]

/-- A map over the base that belongs to `A` is a vertex of the infinity-category of such maps. -/
theorem homVertexEquiv_mem_mapsOver {a : O ⟶ V} (ha : a ∈ A) (h : a ≫ q = p) :
    homVertexEquiv O V a ∈ (mapsOver p q A).obj (op ⦋0⦌) :=
  ⟨(vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv O S) h),
    (vertex_mem_fullSubcomplex_iff _).2 ha⟩

/-- The infinity-category of the maps over the base in `A`, inside a larger one. -/
theorem mapsOver_inf_fullSubcomplex {A₁ : Set (O ⟶ V)} (hA : ∀ a ∈ A, a ≫ q = p → a ∈ A₁) :
    mapsOver p q A₁ ⊓ fullSubcomplex _ {x | (homVertexEquiv O V).symm x ∈ A} = mapsOver p q A :=
  le_antisymm (inf_le_inf_right _ inf_le_left) fun _ _ hx => ⟨⟨hx.1, fun v =>
    hA _ (hx.2 v) (comp_eq_of_mem_mapsOver ⟨_, (mapsOver p q A).map v.op hx⟩)⟩, hx.2⟩

variable {p' : O' ⟶ S} {q' : V' ⟶ S} {A' : Set (O' ⟶ V')} {F : O' ⟶ O} {G : V ⟶ V'}

/-- If composition on both sides is an equivalence from the infinity-category of the maps over the
base in `A₁` to that of the maps in `A₁'`, then it is one from that of the maps in a subset `A` to
that of the maps in `A'`, provided that all maps in `A'` come from maps in `A`, up to equivalence
over the base. -/
theorem isEquivalence_mapsOverMap_of_subset [Quasicategory V'] [InnerFibration q']
    {hF : F ≫ p = p'} {hG : G ≫ q' = q} {A₁ : Set (O ⟶ V)} {A₁' : Set (O' ⟶ V')}
    {h₁ : ∀ a ∈ A₁, F ≫ a ≫ G ∈ A₁'} (hE : IsEquivalence (mapsOverMap F G hF hG h₁))
    (hA : ∀ a ∈ A, a ≫ q = p → a ∈ A₁) (hA' : ∀ a ∈ A', a ≫ q' = p' → a ∈ A₁')
    {h : ∀ a ∈ A, F ≫ a ≫ G ∈ A'}
    (ess : ∀ a' ∈ A', a' ≫ q' = p' →
      ∃ a ∈ A, a ≫ q = p ∧ AreNaturallyEquivalentOver q' (F ≫ a ≫ G) a') :
    IsEquivalence (mapsOverMap F G hF hG h) :=
  isEquivalence_of_inf_fullSubcomplex hE (mapsOver_inf_fullSubcomplex hA)
    (mapsOver_inf_fullSubcomplex hA') rfl fun b hb => by
      obtain ⟨a, ha, haq, hab⟩ := ess _ hb (comp_eq_of_mem_mapsOver b)
      obtain ⟨e, he⟩ := exists_edge_mapsOver (x := (mapsOverMap F G hF hG h₁).app _
        ⟨_, homVertexEquiv_mem_mapsOver (hA _ ha haq) haq⟩) (y := b) hab
      exact ⟨_, e, ha, he⟩

end MapsOver

section Localization

variable {X Y V : SSet.{u}} {C : Type u} [Category.{0} C] [Quasicategory X] [Quasicategory Y]
  {E : X _⦋1⦌ → Prop} {L : X ⟶ Y} {q : V ⟶ nerve C} {p : Y ⟶ nerve C}

/-- Restriction along a localization is an equivalence from the infinity-category of the maps over
the nerve of a category to that of the maps over it that invert the given edges. -/
theorem isEquivalence_mapsOverMap_inverting (hL : IsLocalizationAt E L)
    (hq : IsCoCartesianFibration q)
    (h : ∀ a ∈ Set.univ, L ≫ a ≫ 𝟙 V ∈ {a | ∀ e, E e → V.IsInvertibleEdge (a.app _ e)}) :
    IsEquivalence (mapsOverMap (p := p) L (𝟙 V) rfl (Category.id_comp q) h) := by
  have := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  let A' : Set (X ⟶ V) := {a | ∀ e, E e → V.IsInvertibleEdge (a.app _ e)}
  let T := mapsOver (L ≫ p) q A'
  have : Quasicategory (T : SSet.{u}) := quasicategory_inf_fullSubcomplex _ _
  have := quasicategory_tensorObj X (T : SSet.{u})
  have := quasicategory_tensorObj Y (T : SSet.{u})
  obtain ⟨G, hG, hres⟩ := exists_extension_over_of_isLocalizationAt
    (q := fst Y (T : SSet.{u}) ≫ p) (L' := MonoidalClosed.uncurry T.ι) hq
    (isLocalizationAt_whiskerRight (B := (T : SSet.{u})) hL) (by
      rintro _ ⟨b, s, hs, rfl⟩
      have h := (congrArg (fun a : X ⟶ V => V.IsInvertibleEdge (a.app _ s))
        (homVertexEquiv_symm_app_eq_lift_comp_uncurry T.ι b)).mp
          ((vertex_mem_fullSubcomplex_iff _).1 b.2.2 s hs)
      rw [← const_app_one b s]
      exact h) (by
      have e : T.ι ≫ (ihom X).map q = SSet.const (homVertexEquiv X _ (L ≫ p)) := mapsOver_ι_comp
      rw [← MonoidalClosed.uncurry_natural_right, e, uncurry_const_eq_fst_comp,
        Equiv.symm_apply_apply, whiskerRight_fst_assoc])
  obtain ⟨R, hR, hR'⟩ := exists_isEquivalence_of_extension L p
    {x | (homVertexEquiv Y V).symm x ∈ Set.univ} {x | (homVertexEquiv X V).symm x ∈ A'}
    (fun φ _ _ e he => by
      rw [Equiv.symm_apply_apply]
      exact LocalizationExistence.isInvertibleEdge_app φ (hL.1 e he)) G hG (fun _ => trivial) hres
    fun {K} _ _ _ h₁ h₂ _ _ => by
      have := quasicategory_tensorObj X K
      have := quasicategory_tensorObj Y K
      exact areNaturallyEquivalentOver_of_isLocalizationAt
        (isLocalizationAt_whiskerRight (B := K) hL) (h₁.trans h₂.symm)
  have e : ihomMap L (𝟙 V) = (MonoidalClosed.pre L).app V := by
    rw [ihomMap, CategoryTheory.Functor.map_id, Category.comp_id]
  have e' : mapsOverMap (p := p) L (𝟙 V) rfl (Category.id_comp q) h = R :=
    (cancel_mono (mapsOver (L ≫ p) q A').ι).1 ((congrArg (Subcomplex.ι _ ≫ ·) e).trans hR.symm)
  exact e' ▸ hR'

/-- **Restriction along a localization** is an equivalence from the infinity-category of the maps
over the nerve of a category that belong to `A` to that of the maps over it that belong to `A'`, if
the maps in `A'` are the restrictions of the maps in `A`, up to equivalence over the base. -/
theorem isEquivalence_mapsOverMap_of_isLocalizationAt (hL : IsLocalizationAt E L)
    (hq : IsCoCartesianFibration q) {p' : X ⟶ nerve C} (hp : L ≫ p = p') {A : Set (Y ⟶ V)}
    {A' : Set (X ⟶ V)} {h : ∀ a ∈ A, L ≫ a ≫ 𝟙 V ∈ A'} (ess : ∀ a' ∈ A', a' ≫ q = p' →
      ∃ a ∈ A, a ≫ q = p ∧ AreNaturallyEquivalentOver q (L ≫ a) a') :
    IsEquivalence (mapsOverMap L (𝟙 V) hp (Category.id_comp q) h) := by
  subst hp
  have := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine isEquivalence_mapsOverMap_of_subset (isEquivalence_mapsOverMap_inverting hL hq
    fun a _ e he => ?_) (fun _ _ _ => trivial) (fun a' ha' haq e he => ?_) fun a' ha' haq => ?_
  · rw [Category.comp_id]
    exact LocalizationExistence.isInvertibleEdge_app a (hL.1 e he)
  · obtain ⟨a, -, -, h⟩ := ess a' ha' haq
    exact (isInvertibleEdge_iff_edge _).1 ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent
      h.areNaturallyEquivalent (Edge.mk' e)).1 ((isInvertibleEdge_iff_edge _).2
        (LocalizationExistence.isInvertibleEdge_app a (hL.1 e he))))
  · obtain ⟨a, ha, haq, h⟩ := ess a' ha' haq
    exact ⟨a, ha, haq, by rwa [Category.comp_id]⟩

end Localization

end InfinityCat
