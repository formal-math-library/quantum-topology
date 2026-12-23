import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianComparison
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianSections
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.AllSections
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.Inverter
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.RightTransport
import Canon.Lemmas.InfinityCat.PrLLimits.ProductPresentable

/-!
# Cartesian sections of a family of presentable infinity-categories are presentable

Let `p` be a coCartesian fibration over the nerve of an essentially small category with
presentable fibres and colimit preserving associated functors.  A section is Cartesian as soon
as it is so over the morphisms between representatives of the objects, so the Cartesian sections
are the inverter of a transformation between morphisms of `PrR` out of all sections.  They form
a presentable infinity-category and their values are right adjoints (Lurie, *Higher topos
theory*, Theorem 5.5.3.18).

## Main results

* `InfinityCat.isPresentable_cartesianSections`
* `InfinityCat.exists_adjunction_cartesianSectionsValue`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

attribute [local instance] Adjunction.quasicategory_obj

section Generation

variable {B B' : Type u} [Category.{0} B] [Category.{0} B'] {X : SSet.{u}} {p : X ⟶ nerve B}
  [InnerFibration p]

/-- A map of the base into the total space sends a composite to a Cartesian edge if it sends the
two factors to Cartesian edges. -/
theorem isCartesianEdge_app_comp (σ : nerve B ⟶ X) {x y z : B} (g : x ⟶ y) (h : y ⟶ z)
    (hg : SSet.IsCartesianEdge p (σ.app _ (ComposableArrows.mk₁ g)))
    (hh : SSet.IsCartesianEdge p (σ.app _ (ComposableArrows.mk₁ h))) :
    SSet.IsCartesianEdge p (σ.app _ (ComposableArrows.mk₁ (g ≫ h))) := by
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff g h (g ≫ h)).2 rfl
  have key := IsCartesianEdge.long_of_triangle (q := p) inferInstance (σ.app _ c.simplex)
  have e₀ : X.δ 0 (σ.app _ c.simplex) = σ.app _ (nerve.edgeMk h).edge :=
    (δ_naturality_apply σ 0 _).symm.trans (congrArg (σ.app _) c.d₀)
  have e₂ : X.δ 2 (σ.app _ c.simplex) = σ.app _ (nerve.edgeMk g).edge :=
    (δ_naturality_apply σ 2 _).symm.trans (congrArg (σ.app _) c.d₂)
  have e₁ : X.δ 1 (σ.app _ c.simplex) = σ.app _ (nerve.edgeMk (g ≫ h)).edge :=
    (δ_naturality_apply σ 1 _).symm.trans (congrArg (σ.app _) c.d₁)
  rw [e₀, e₁, e₂] at key
  exact key hh hg

/-- A map of the base into the total space sends isomorphisms to Cartesian edges. -/
theorem isCartesianEdge_app_isIso (σ : nerve B ⟶ X) {x y : B} (g : x ⟶ y) [IsIso g] :
    SSet.IsCartesianEdge p (σ.app _ (ComposableArrows.mk₁ g)) := by
  have : Quasicategory X := quasicategory_of_innerFibration p
  exact isCartesianEdge_of_isInvertibleEdge (q := p) inferInstance ((nerve.edgeMk g).map σ)
    (((isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_nerve_mk₁ g)).map σ)

/-- **A section is Cartesian if it is so over the morphisms between representatives.** -/
theorem isCartesianEdge_app_of_equivalence (σ : nerve B ⟶ X) (e : B' ≌ B)
    (h : ∀ (a b : B') (g : e.functor.obj a ⟶ e.functor.obj b),
      SSet.IsCartesianEdge p (σ.app _ (ComposableArrows.mk₁ g)))
    (f : (nerve B) _⦋1⦌) : SSet.IsCartesianEdge p (σ.app _ f) := by
  obtain ⟨x, y, g, rfl⟩ := ComposableArrows.mk₁_surjective f
  let α := e.counitIso.app x
  let β := e.counitIso.app y
  have hg : g = α.inv ≫ (α.hom ≫ g ≫ β.inv) ≫ β.hom := by simp
  rw [hg]
  exact isCartesianEdge_app_comp σ _ _ (isCartesianEdge_app_isIso σ _)
    (isCartesianEdge_app_comp σ _ _ (h _ _ _) (isCartesianEdge_app_isIso σ _))

end Generation

variable {B B' : Type u} [Category.{0} B] [Category.{0} B'] {X : SSet.{u}} {p : X ⟶ nerve B}
  (hp : IsCoCartesianFibration p)
  (hfib : ∀ s, ∃ _ : (fibre p s : SSet.{u}).Quasicategory,
    IsPresentable.{w} (fibre p s : SSet.{u}))
  (hF : ∀ (s t : (nerve B) _⦋0⦌) (f : Edge s t) (T : (fibre p s : SSet.{u}) ⟶ fibre p t),
    IsAssociatedFunctor p f T → SSet.PreservesSmallColimits.{w} T)
  [InnerFibration p] [Small.{w} B'] (e : B' ≌ B)

include hp hfib hF e in
omit [InnerFibration p] in
/-- The values of all sections are morphisms of `PrR`. -/
theorem isRightMap_fullSectionsValue {P : Set (((ihom (nerve B)).obj X) _⦋0⦌)} (hP : ∀ x, x ∈ P)
    (k : (nerve B) _⦋0⦌) : IsRightMap.{w} (fullSectionsValue p (𝟙 (nerve B)) P k) := by
  obtain ⟨o, rfl⟩ := nerveEquiv.symm.surjective k
  obtain ⟨hA, hB, F, ⟨adj⟩⟩ := exists_adjunction_fullSectionsValue.{w} o hp
    (fun s L hL => (hfib s).elim fun _ hs => hs.hasColimitsOfShape hL)
    (fun f T hT L hL => preservesColimitsOfShape_associatedFunctor hp hF f T hT L hL) hP
  obtain ⟨_, hΓ⟩ := exists_isPresentable_fullSections hp hfib hF hP e
  obtain ⟨_, hs⟩ := hfib (nerveEquiv.symm o)
  exact isRightMap_of_adjunction hs hΓ adj

include hp hfib hF e in
/-- Over a morphism of the base, being Cartesian is the invertibility of a transformation between
morphisms of `PrR` out of all sections. -/
theorem exists_cartesianness_transformation {a b : B} (g : a ⟶ b) :
    ∃ η : (sectionsWith p (𝟙 (nerve B)) fun _ => True : SSet.{u}) ⊗ Δ[1] ⟶
        fibre p (nerveEquiv.symm a),
      IsRightMap.{w} (ι₀ ≫ η) ∧ IsRightMap.{w} (ι₁ ≫ η) ∧ ∀ x, (IsInvertibleEdge
          (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ η))) ↔
        SSet.IsCartesianEdge p
          (((homVertexEquiv (nerve B) X).symm x.1).app _ (nerve.edgeMk g).edge)) := by
  let Γ : SSet.{u} := (sectionsWith p (𝟙 (nerve B)) fun _ => True : SSet.{u})
  let P : Set (((ihom (nerve B)).obj X) _⦋0⦌) := {_x | True}
  have hP : ∀ x, x ∈ P := fun _ => trivial
  obtain ⟨G, h, hG, hhp, hh₀, hh₁, hh⟩ :=
    exists_cartesian_transformation hp hfib hF (nerve.edgeMk g)
  let incl : Γ ⟶ (ihom (nerve B)).obj X :=
    (sectionsWith p (𝟙 (nerve B)) fun _ => True).ι
  have hincl : MonoidalClosed.uncurry incl ≫ p = fst _ _ ≫ 𝟙 _ :=
    uncurry_sections_comp (Subcomplex.homOfLE
      (inf_le_left : (sectionsWith p (𝟙 (nerve B)) fun _ => True) ≤ sections p (𝟙 (nerve B))))
  let edge : (Δ[1] : SSet.{u}) ⟶ nerve B := SSet.yonedaEquiv.symm (nerve.edgeMk g).edge
  let c : Γ ⊗ Δ[1] ⟶ X := lift (snd Γ Δ[1] ≫ edge) (fst Γ Δ[1]) ≫ MonoidalClosed.uncurry incl
  have hcp : c ≫ p = snd _ _ ≫ edge := by
    rw [Category.assoc, hincl, lift_fst_assoc, Category.assoc, Category.comp_id]
  have hev : ∀ k, fullSectionsValue p (𝟙 (nerve B)) P k ≫ (fibre p _).ι =
      lift (SSet.const k) (𝟙 Γ) ≫ MonoidalClosed.uncurry incl := fun k => by
    ext d z
    rfl
  have hc₀ : ι₀ ≫ c =
      fullSectionsValue p (𝟙 (nerve B)) P (nerveEquiv.symm a) ≫ (fibre p _).ι := by
    refine Eq.trans ?_ (hev _).symm
    rw [← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp))
    rw [Category.assoc, lift_fst, ι₀_snd_assoc, const_comp, lift_fst,
      yonedaEquiv_symm_app_zero, (nerve.edgeMk _).src_eq]
  have hc₁ : ι₁ ≫ c =
      fullSectionsValue p (𝟙 (nerve B)) P (nerveEquiv.symm b) ≫ (fibre p _).ι := by
    refine Eq.trans ?_ (hev _).symm
    rw [← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp))
    rw [Category.assoc, lift_fst, ι₁_snd_assoc, const_comp, lift_fst,
      yonedaEquiv_symm_app_one, (nerve.edgeMk _).tgt_eq]
  obtain ⟨η, hη₀, hη₁, hη⟩ :=
    exists_cartesian_comparison (nerve.edgeMk g) G h hhp hh₀ hh₁ hh c hcp _ hc₁ _ hc₀
  have hr := isRightMap_fullSectionsValue hp hfib hF e hP
  refine ⟨η, hη₀ ▸ hr _, hη₁ ▸ isRightMap_comp (hr _) hG, fun x => ?_⟩
  have hx : (homVertexEquiv (nerve B) X).symm x.1 =
      lift (𝟙 _) (SSet.const x) ≫ MonoidalClosed.uncurry incl :=
    homVertexEquiv_symm_app_eq_lift_comp_uncurry incl x
  have hce : lift (SSet.const x) (𝟙 Δ[1]) ≫ c =
      edge ≫ lift (𝟙 _) (SSet.const x) ≫ MonoidalClosed.uncurry incl := by
    simp only [c, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, lift_fst, lift_snd_assoc, Category.id_comp, Category.assoc, lift_fst,
        Category.comp_id]
    · rw [Category.assoc, lift_snd, lift_fst, Category.assoc, lift_snd, comp_const]
  rw [hη x, hce, ← hx, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

include hp hfib hF e in
/-- The Cartesian sections form a presentable infinity-category, included in all sections by a
morphism of `PrR`. -/
theorem isPresentable_cartesianSections_and_isRightMap :
    IsPresentable.{w} (cartesianSectionsQCat p).obj ∧
      IsRightMap.{w} (cartesianSections p).ι := by
  let ι : Type u := Σ a : B', Σ b : B', ULift.{u} (e.functor.obj a ⟶ e.functor.obj b)
  let Z : ι → SSet.{u} := fun i => (fibre p (nerveEquiv.symm (e.functor.obj i.1)) : SSet.{u})
  have hq : ∀ i, Quasicategory (Z i) := fun i => (hfib _).elim fun h _ => h
  have hY : ∀ i, IsPresentable.{w} (Z i) := fun i => (hfib _).elim fun _ h => h
  choose η hη₀ hη₁ hη using fun i : ι =>
    exists_cartesianness_transformation hp hfib hF e i.2.2.down
  let Y : SSet.{u} := ∏ᶜ Z
  have : Quasicategory (Fan.mk Y (Pi.π Z)).pt := inferInstanceAs (Quasicategory (∏ᶜ Z))
  have : Quasicategory Y := inferInstanceAs (Quasicategory (∏ᶜ Z))
  have hc : IsLimit (Fan.mk Y (Pi.π Z)) := productIsProduct Z
  have hend : ∀ (k : (sectionsWith p (𝟙 (nerve B)) fun _ => True : SSet.{u}) ⟶
      (sectionsWith p (𝟙 (nerve B)) fun _ => True : SSet.{u}) ⊗ Δ[1]),
      (∀ i, IsRightMap.{w} (k ≫ η i)) → IsRightMap.{w} (k ≫ Pi.lift η) := fun k hk =>
    (isRightMap_iff_of_isLimit_fan (c := Fan.mk Y (Pi.π Z)) hc hY).2 fun i => by
      change IsRightMap.{w} ((k ≫ Pi.lift η) ≫ Pi.π Z i)
      rw [Category.assoc, Pi.lift_π]
      exact hk i
  obtain ⟨_, hΓ⟩ := exists_isPresentable_fullSections hp hfib hF
    (P := {_x | True}) (fun _ => trivial) e
  refine exists_isPresentable_inverter (P := {x | IsCartesianSection p x}) hΓ
    (isPresentable_of_isLimit_fan (c := Fan.mk Y (Pi.π Z)) hc hY) (Pi.lift η)
    (hend ι₀ hη₀) (hend ι₁ hη₁) fun x => ?_
  have hcomp : ∀ i, ((Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const x) (𝟙 Δ[1]) ≫ Pi.lift η))).map (Pi.π Z i)).edge =
        SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ η i) := fun i => by
    change (Pi.π Z i).app _ (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Pi.lift_π]
  constructor
  · intro hx
    refine IsInvertibleEdge.of_isLimit_fan (c := Fan.mk Y (Pi.π Z)) hc fun i => ?_
    exact isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ η i)))
      (hcomp i).symm ((hη i x).2 (hx _))
  · intro hx f
    refine isCartesianEdge_app_of_equivalence _ e (fun a b g => ?_) f
    exact (hη ⟨a, b, ⟨g⟩⟩ x).1 (isInvertibleEdge_of_edge_eq (hcomp _) (hx.map _))

include hp hfib hF e in
/-- **The Cartesian sections form a presentable infinity-category.** -/
theorem isPresentable_cartesianSections : IsPresentable.{w} (cartesianSectionsQCat p).obj :=
  (isPresentable_cartesianSections_and_isRightMap hp hfib hF e).1

include hp hfib hF e in
/-- **The values of Cartesian sections are morphisms of `PrR`.** -/
theorem isRightMap_cartesianSectionsValue (s : (nerve B) _⦋0⦌) :
    IsRightMap.{w} (cartesianSectionsValue p s) := by
  let P : Set (((ihom (nerve B)).obj X) _⦋0⦌) := {_x | True}
  have hv : cartesianSectionsValue p s =
      (cartesianSections p).ι ≫ fullSectionsValue p (𝟙 (nerve B)) P s :=
    (cancel_mono (fibre p s).ι).1 ((cartesianSectionsValue_ι p s).trans (by ext d z; rfl))
  exact hv ▸ isRightMap_comp (isPresentable_cartesianSections_and_isRightMap hp hfib hF e).2
    (isRightMap_fullSectionsValue hp hfib hF e (fun _ => trivial) s)

include hp hfib hF e in
/-- **The values of Cartesian sections are right adjoints.** -/
theorem exists_adjunction_cartesianSectionsValue (s : (nerve B) _⦋0⦌) :
    ∃ (hD : Quasicategory (fibre p s : SSet.{u}))
      (L : (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ cartesianSectionsQCat p),
      Nonempty (Adjunction L (ObjectProperty.homMk (cartesianSectionsValue p s))) := by
  obtain ⟨hD, hs⟩ := hfib s
  obtain ⟨L, -, ha⟩ := IsRightMap.exists_leftAdjoint hs
    (isPresentable_cartesianSections hp hfib hF e)
    (isRightMap_cartesianSectionsValue hp hfib hF e s)
  exact ⟨hD, ObjectProperty.homMk L, ha⟩

end InfinityCat
