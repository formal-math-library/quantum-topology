import Canon.Lemmas.FurtherTheorems.FunctorFamilies.Proofs.Cartesian
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Transport in a family of functors

Let `t : T ⟶ S` be a Cartesian fibration.  Along a coCartesian edge of the family of functors from
its fibres to `E` a functor is pulled back along a Cartesian transformation of the fibres.  So
classes of functors that are kept by such pullbacks are closed under the ends of coCartesian edges.

See more: Lurie, *Higher topos theory*, Corollary 3.2.2.13.

## Main definitions and results

* `FurtherTheorems.FunctorFamilies.edgeValues`: the values of an edge along a transformation.
* `FurtherTheorems.FunctorFamilies.IsPullbackClosed`: classes of functors kept by pullback.
* `FurtherTheorems.FunctorFamilies.isPushforwardClosed_members`: they are closed in the family.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open MonoidalClosed (pre curry uncurry)

noncomputable section

namespace FurtherTheorems.FunctorFamilies

open SatakeTheory SatakeTheory.SectionFamily FurtherNotions.SectionsAlong FurtherNotions.InvertingSections

variable {S T E K : SSet.{u}} {t : T ⟶ S}

/-- The values of a member of the family over a vertex. -/
theorem homOfVertex_toFunctors {s : S _⦋0⦌} (x : (fibre (proj t (snd E T)) s : SSet.{u}) _⦋0⦌) :
    homOfVertex ((toFunctors t E s).app _ x) =
      lift (SSet.const x) (𝟙 _) ≫ fibreEval t (snd E T) s ≫ fst E T := by
  rw [toFunctors, homOfVertex_curry_app, ← Category.assoc, lift_braiding_hom]

variable {e : (sectionFamily t (snd E T)) _⦋1⦌} {h : K ⊗ Δ[1] ⟶ T}

/-- An edge of the family and a transformation over it. -/
theorem edgeValues_aux
    (hh : h ≫ t = snd _ _ ≫ SSet.yonedaEquiv.symm ((proj t (snd E T)).app _ e)) :
    (snd K Δ[1] ≫ SSet.yonedaEquiv.symm e) ≫ proj t (snd E T) = h ≫ t := by
  rw [hh, Category.assoc, SSet.yonedaEquiv_symm_comp]

/-- The values of an edge of the family along a transformation. -/
def edgeValues (e : (sectionFamily t (snd E T)) _⦋1⦌) (h : K ⊗ Δ[1] ⟶ T)
    (hh : h ≫ t = snd _ _ ≫ SSet.yonedaEquiv.symm ((proj t (snd E T)).app _ e)) :
    K ⊗ Δ[1] ⟶ E :=
  valueMap (snd _ _ ≫ SSet.yonedaEquiv.symm e) h (edgeValues_aux hh) ≫ fst E T

variable (hh : h ≫ t = snd _ _ ≫ SSet.yonedaEquiv.symm ((proj t (snd E T)).app _ e))

/-- The values over one end. -/
theorem ι_edgeValues {i : K ⟶ K ⊗ Δ[1]} {s : S _⦋0⦌}
    {x : (fibre (proj t (snd E T)) s : SSet.{u}) _⦋0⦌} {F : K ⟶ (fibre t s : SSet.{u})}
    (hi : i ≫ snd _ _ ≫ SSet.yonedaEquiv.symm e = SSet.const x.1)
    (hF : i ≫ h = F ≫ (fibre t s).ι) :
    i ≫ edgeValues e h hh = F ≫ homOfVertex ((toFunctors t E s).app _ x) := by
  rw [homOfVertex_toFunctors]
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hi n) z
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hF n) z
  have h₀ : t.app n ((i ≫ h).app n z) =
      (proj t (snd E T)).app n ((i ≫ snd _ _ ≫ SSet.yonedaEquiv.symm e).app n z) :=
    app_eq_of_comp_eq (edgeValues_aux hh) (i.app n z)
  exact congrArg Prod.fst (eval_congr h₁ h₂ h₀
    ((congrArg (t.app n) h₂).symm.trans (h₀.trans (congrArg ((proj t (snd E T)).app n) h₁))))

/-- Values along Cartesian edges of a coCartesian edge are invertible. -/
theorem isInvertibleTransformation_edgeValues [Quasicategory S] [Quasicategory T] [Quasicategory E]
    (ht : InfinityCat.IsCartesianFibration t) (he : IsCoCartesianEdge (proj t (snd E T)) e)
    (hc : ∀ k, SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) ∈ cartesianEdges t) :
    IsInvertibleTransformation (edgeValues e h hh) := by
  intro k
  let z : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]))
  have e₁ : SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) = h.app _ z :=
    SSet.yonedaEquiv_comp _ _
  have e₂ : (snd K Δ[1] ≫ SSet.yonedaEquiv.symm e).app _ z = e :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (component_snd_yonedaEquiv_symm e k)
  have h₀ : t.app _ (h.app _ z) = _ := app_eq_of_comp_eq (edgeValues_aux hh) z
  have h₁ := h₀.trans (congrArg ((proj t (snd E T)).app _) e₂)
  have h₂ := isInvertibleEdge_fst_of_isCoCartesianEdge
    (isTransport_of_isCoCartesianEdge ht (isCoCartesianFibration_snd E T) he _ h₁ (e₁ ▸ hc k))
  have h₃ : SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ edgeValues e h hh) =
      (eval e (h.app _ z) h₁).1 :=
    (SSet.yonedaEquiv_comp _ _).trans (congrArg Prod.fst (eval_congr e₂ rfl h₀ h₁))
  rw [h₃]
  exact (isInvertibleEdge_iff_edge _).2 h₂

variable {P : ∀ s : S _⦋0⦌, Set (((ihom (fibre t s : SSet.{u})).obj E) _⦋0⦌)}

/-- Classes of functors on the fibres that are kept by pullback along Cartesian transformations. -/
def IsPullbackClosed (t : T ⟶ S)
    (P : ∀ s : S _⦋0⦌, Set (((ihom (fibre t s : SSet.{u})).obj E) _⦋0⦌)) : Prop :=
  ∀ ⦃a b : S _⦋0⦌⦄ (f : Edge a b) (F : (fibre t b : SSet.{u}) ⟶ (fibre t a : SSet.{u}))
    (h : (fibre t b : SSet.{u}) ⊗ Δ[1] ⟶ T), h ≫ t = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge →
    ι₀ ≫ h = F ≫ (fibre t a).ι → ι₁ ≫ h = (fibre t b).ι →
    (∀ k, SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) ∈ cartesianEdges t) →
    ∀ G ∈ P a, ∀ G', AreNaturallyEquivalent (F ≫ homOfVertex G) (homOfVertex G') → G' ∈ P b

/-- Such classes are closed under the ends of coCartesian edges of the family. -/
theorem isPushforwardClosed_members [Quasicategory S] [Quasicategory T] [Quasicategory E]
    (ht : InfinityCat.IsCartesianFibration t) (hP : IsPullbackClosed t P) :
    IsPushforwardClosed (proj t (snd E T)) (members t E P) := by
  intro e he h₁ b hb
  let a := (proj t (snd E T)).app _ ((sectionFamily t (snd E T)).δ 1 e)
  have ha : (sectionFamily t (snd E T)).δ 1 e ∈ (fibre (proj t (snd E T)) a).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 rfl
  have hb' := (vertex_mem_fibre_iff _ _ _).1 hb
  let f : Edge a b := ⟨(proj t (snd E T)).app _ e, (δ_naturality_apply _ 1 _).symm,
    ((δ_naturality_apply _ 0 _).symm.trans hb')⟩
  obtain ⟨h, hh, hh₁, hc⟩ := exists_cartesian_transport
    (isCoCartesianFibration_op_of_isCartesianFibration ht) (fibre t b).ι
    (snd _ _ ≫ SSet.yonedaEquiv.symm f.edge) (by
      rw [ι₁_snd_yonedaEquiv_symm, f.tgt_eq, fibre_ι_comp])
  let F : (fibre t b : SSet.{u}) ⟶ (fibre t a : SSet.{u}) := Subcomplex.lift (ι₀ ≫ h)
    (range_le_fibre _ _ _ (by rw [Category.assoc, hh, ι₀_snd_yonedaEquiv_symm, f.src_eq]))
  refine hP f F h hh rfl hh₁ hc _ (h₁ a ha) _ ⟨edgeValues e h hh,
    ι_edgeValues (x := ⟨_, ha⟩) hh (ι₀_snd_yonedaEquiv_symm e) rfl,
    (ι_edgeValues (x := ⟨_, hb⟩) (F := 𝟙 _) hh (ι₁_snd_yonedaEquiv_symm e) ?_).trans
      (Category.id_comp _), isInvertibleTransformation_edgeValues hh ht he hc⟩
  rw [hh₁, Category.id_comp]

end FurtherTheorems.FunctorFamilies
