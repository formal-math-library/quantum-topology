import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.CoCartesianSameSource
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.SatakeTheory.Tori.Lift.Fibration

/-!
# CoCartesian sections along a fibred category

Let `π : D ⥤ O` be a fibred category and `p` a coCartesian fibration over `N(D)`.  The coCartesian
sections of `p` over the fibres of `π` form a coCartesian fibration over `N(O)`, in which an edge is
coCartesian if all its values are (compare Lurie, *Higher topos theory*, Corollary 3.2.2.13).

## Main definitions and results

* `InfinityCat.fibredSections π p`: the family, with its projection `fibredSectionsProj π p`.
* `InfinityCat.isCoCartesianFibration_fibredSections`: it is a coCartesian fibration.
* `InfinityCat.isCoCartesianEdge_fibredSections`,
  `InfinityCat.hasCoCartesianValues_of_isCoCartesianEdge`: its coCartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SatakeTheory (sectionFamily)
open SatakeTheory.SectionFamily (eval map_eval IsTransport isCartesian_map)

noncomputable section

namespace InfinityCat

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {π : D ⥤ O} {E K : SSet.{u}}
  {p : E ⟶ nerve D}

omit [Category.{0} O] [Category.{0} D] in
/-- The pairs of simplices with the same image form a fibre product. -/
theorem isPullback_matchedPairs {X S : SSet.{u}} (f : X ⟶ S) (g : K ⟶ S) :
    IsPullback ((matchedPairs f g).ι ≫ fst X K) ((matchedPairs f g).ι ≫ snd X K) f g where
  w := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2
  isLimit' := ⟨PullbackCone.IsLimit.mk _ (fun s => Subcomplex.lift
      (CartesianMonoidalCategory.lift s.fst s.snd) (by
        rintro n _ ⟨z, rfl⟩
        exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) z))
    (fun _ => rfl) (fun _ => rfl) fun s m h₁ h₂ => (cancel_mono (matchedPairs f g).ι).1
      (CartesianMonoidalCategory.hom_ext _ _ ((Category.assoc _ _ _).trans h₁)
        ((Category.assoc _ _ _).trans h₂))⟩

/-- All values of an edge of the family of sections are coCartesian. -/
def HasCoCartesianValues (e : (sectionFamily (nerveMap π) p) _⦋1⦌) : Prop :=
  ∀ (y : (nerve D) _⦋1⦌) (h), IsCoCartesianEdge p (eval e y h)

/-- The image of the edge of a lift. -/
theorem nerveMap_app_mk₁_of_isHomLift (π : D ⥤ O) {R S : O} (f : R ⟶ S) {a b : D} (φ : a ⟶ b)
    [π.IsHomLift f φ] : (nerveMap π).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
      ComposableArrows.mk₁ f := by
  rw [nerveMap_app_mk₁]
  subst_hom_lift π f φ
  rfl

section Values

/-- The values of the faces of a triangle are the faces of its value. -/
theorem isCoCartesianEdge_δ_eval_iff {z : (sectionFamily (nerveMap π) p) _⦋2⦌} {t : (nerve D) _⦋2⦌}
    (h : (nerveMap π).app _ t = (SatakeTheory.SectionFamily.proj _ _).app _ z) (i : Fin 3)
    {z' : (sectionFamily (nerveMap π) p) _⦋1⦌} {t' : (nerve D) _⦋1⦌}
    (hz : (sectionFamily (nerveMap π) p).δ i z = z') (ht : (nerve D).δ i t = t') (h') :
    IsCoCartesianEdge p (E.δ i (eval z t h)) ↔ IsCoCartesianEdge p (eval z' t' h') := by
  subst hz ht
  exact iff_of_eq (congrArg (IsCoCartesianEdge p) (map_eval z _ t h h'))

variable [π.IsFibered] (hp : IsCoCartesianFibration p) {e : (sectionFamily (nerveMap π) p) _⦋1⦌}

include hp

/-- A transport of a coCartesian section has coCartesian values. -/
theorem hasCoCartesianValues_of_isTransport (he : IsTransport e)
    (hs : HasCoCartesianValues ((sectionFamily (nerveMap π) p).σ 0
      ((sectionFamily (nerveMap π) p).δ 1 e))) : HasCoCartesianValues e := by
  intro y h
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective y
  obtain ⟨c, χ, hχ⟩ := IsPreFibered.exists_isCartesian π (a := b) rfl (π.map f)
  let ψ : a ⟶ c := Functor.IsCartesian.map π (π.map f) χ f
  have hψ : ψ ≫ χ = f := Functor.IsCartesian.fac π (π.map f) χ f
  have h₀ : (nerveMap π).app (op ⦋1⦌) (ComposableArrows.mk₁ χ) =
      (SatakeTheory.SectionFamily.proj _ _).app _ e :=
    (nerveMap_app_mk₁_of_isHomLift π (π.map f) χ).trans ((nerveMap_app_mk₁ π f).symm.trans h)
  have h₂ : (sectionFamily (nerveMap π) p).δ 2 ((sectionFamily (nerveMap π) p).σ 0 e) =
      (sectionFamily (nerveMap π) p).σ 0 ((sectionFamily (nerveMap π) p).δ 1 e) :=
    δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e
  have h₂' : (nerveMap π).app (op ⦋1⦌) (ComposableArrows.mk₁ ψ) =
      (SatakeTheory.SectionFamily.proj _ _).app _ ((sectionFamily (nerveMap π) p).σ 0
        ((sectionFamily (nerveMap π) p).δ 1 e)) := by
    refine (nerveMap_app_mk₁_of_isHomLift π (𝟙 (π.obj a)) ψ).trans ((nerve.σ₀_mk₀_eq _).symm.trans
      ((congrArg ((nerve O).σ 0) ?_).trans (σ_naturality_apply _ 0 _).symm))
    refine Eq.trans ?_ ((congrArg ((nerve O).δ 1) h).trans (δ_naturality_apply _ 1 e).symm)
    exact ComposableArrows.ext₀ rfl
  have ht : (nerveMap π).app (op ⦋2⦌) (ComposableArrows.mk₂ ψ χ) =
      (SatakeTheory.SectionFamily.proj _ _).app _ ((sectionFamily (nerveMap π) p).σ 0 e) := by
    refine nerve_ext_two ((δ_naturality_apply _ 2 _).symm.trans ?_)
      ((δ_naturality_apply _ 0 _).symm.trans ?_)
    · exact (congrArg _ (nerve.δ₂_mk₂_eq ψ χ)).trans
        (h₂'.trans ((congrArg _ h₂.symm).trans (δ_naturality_apply _ 2 _)))
    · exact (congrArg _ (nerve.δ₀_mk₂_eq ψ χ)).trans
        (h₀.trans ((congrArg _ (δ_comp_σ_self_apply 0 e).symm).trans (δ_naturality_apply _ 0 _)))
  refine (isCoCartesianEdge_δ_eval_iff ht 1 (δ_comp_σ_succ_apply (i := 0) e)
    ((nerve.δ₁_mk₂_eq ψ χ).trans (congrArg ComposableArrows.mk₁ hψ)) h).1
      (IsCoCartesianEdge.long_of_triangle hp.1 _ ?_ ?_)
  · exact (isCoCartesianEdge_δ_eval_iff ht 2 h₂ (nerve.δ₂_mk₂_eq ψ χ) h₂').2 (hs _ _)
  · exact (isCoCartesianEdge_δ_eval_iff ht 0 (δ_comp_σ_self_apply 0 e)
      (nerve.δ₀_mk₂_eq ψ χ) h₀).2 (he _ _ (isCartesian_map _ _ hχ))

/-- The target of an edge with coCartesian values is a coCartesian section. -/
theorem HasCoCartesianValues.target (he : HasCoCartesianValues e) :
    HasCoCartesianValues ((sectionFamily (nerveMap π) p).σ 0
      ((sectionFamily (nerveMap π) p).δ 0 e)) := by
  intro y h
  obtain ⟨b, b', f, rfl⟩ := ComposableArrows.mk₁_surjective y
  obtain ⟨R, S, g, hg⟩ :=
    ComposableArrows.mk₁_surjective ((SatakeTheory.SectionFamily.proj _ _).app (op ⦋1⦌) e)
  have hb : π.obj b = S := by
    have h₁ := (congrArg ((nerve O).δ 1) h).trans ((δ_naturality_apply _ 1 _).symm.trans
      ((congrArg _ (δ_comp_σ_succ_apply (i := 0) _)).trans ((δ_naturality_apply _ 0 _).trans
        (congrArg ((nerve O).δ 0) hg))))
    exact congrArg nerveEquiv h₁
  obtain ⟨c, χ, hχ⟩ := IsPreFibered.exists_isCartesian π hb g
  have h₂ : (nerveMap π).app (op ⦋1⦌) (ComposableArrows.mk₁ χ) =
      (SatakeTheory.SectionFamily.proj _ _).app _ e :=
    (nerveMap_app_mk₁_of_isHomLift π g χ).trans hg.symm
  have h₀ : (sectionFamily (nerveMap π) p).δ 0 ((sectionFamily (nerveMap π) p).σ 1 e) =
      (sectionFamily (nerveMap π) p).σ 0 ((sectionFamily (nerveMap π) p).δ 0 e) :=
    δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e
  have ht : (nerveMap π).app (op ⦋2⦌) (ComposableArrows.mk₂ χ f) =
      (SatakeTheory.SectionFamily.proj _ _).app _ ((sectionFamily (nerveMap π) p).σ 1 e) := by
    refine nerve_ext_two ((δ_naturality_apply _ 2 _).symm.trans ?_)
      ((δ_naturality_apply _ 0 _).symm.trans ?_)
    · exact (congrArg _ (nerve.δ₂_mk₂_eq χ f)).trans
        (h₂.trans ((congrArg _ (δ_comp_σ_succ_apply (i := 1) e).symm).trans
          (δ_naturality_apply _ 2 _)))
    · exact (congrArg _ (nerve.δ₀_mk₂_eq χ f)).trans
        (h.trans ((congrArg _ h₀.symm).trans (δ_naturality_apply _ 0 _)))
  refine (isCoCartesianEdge_δ_eval_iff ht 0 h₀ (nerve.δ₀_mk₂_eq χ f) h).1
    (IsCoCartesianEdge.second_of_triangle hp.1 _ ?_ ?_)
  · exact (isCoCartesianEdge_δ_eval_iff ht 2 (δ_comp_σ_succ_apply (i := 1) e)
      (nerve.δ₂_mk₂_eq χ f) h₂).2 (he _ _)
  · refine (isCoCartesianEdge_δ_eval_iff ht 1 (δ_comp_σ_self_apply (i := 1) e) rfl ?_).2 (he _ _)
    exact (δ_naturality_apply _ 1 _).trans ((congrArg ((nerve O).δ 1) ht).trans
      ((δ_naturality_apply _ 1 _).symm.trans (congrArg _ (δ_comp_σ_self_apply (i := 1) e))))

end Values

variable (π p) in
/-- The family of coCartesian sections over the fibres of a fibred category. -/
def fibredSections : (sectionFamily (nerveMap π) p).Subcomplex :=
  fullSubcomplex _ {s | HasCoCartesianValues ((sectionFamily (nerveMap π) p).σ 0 s)}

variable (π p) in
/-- The projection of the family of coCartesian sections. -/
abbrev fibredSectionsProj : (fibredSections π p : SSet.{u}) ⟶ nerve O :=
  (fibredSections π p).ι ≫ SatakeTheory.SectionFamily.proj _ _

variable [π.IsFibered] (hp : IsCoCartesianFibration p)

include hp

/-- An edge of the family of coCartesian sections is coCartesian if its values are. -/
theorem isCoCartesianEdge_fibredSections (e : (fibredSections π p : SSet.{u}) _⦋1⦌)
    (he : HasCoCartesianValues e.1) : IsCoCartesianEdge (fibredSectionsProj π p) e :=
  isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _
    (IsTransport.isCoCartesianEdge hp fun _ h _ => he _ h)

/-- Edges with coCartesian values exist. -/
theorem exists_hasCoCartesianValues (s : (fibredSections π p : SSet.{u}) _⦋0⦌)
    (f : (nerve O) _⦋1⦌) (hf : (nerve O).δ 1 f = (fibredSectionsProj π p).app _ s) :
    ∃ e : (fibredSections π p : SSet.{u}) _⦋1⦌, (fibredSections π p : SSet.{u}).δ 1 e = s ∧
      (fibredSectionsProj π p).app _ e = f ∧ HasCoCartesianValues e.1 := by
  obtain ⟨e, h₁, h₂, he⟩ := SatakeTheory.SectionFamily.exists_isTransport hp s.1 f hf
  have hs := (vertex_mem_fullSubcomplex_iff _).1 s.2
  have he' := hasCoCartesianValues_of_isTransport hp he (h₁.symm ▸ hs)
  exact ⟨⟨e, mem_fullSubcomplex_of_edge (Edge.mk' e) (h₁.symm ▸ hs) (he'.target hp)⟩,
    Subtype.ext h₁, h₂, he'⟩

/-- **The coCartesian sections along a fibred category** form a coCartesian fibration. -/
theorem isCoCartesianFibration_fibredSections :
    IsCoCartesianFibration (fibredSectionsProj π p) :=
  ⟨⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι _).mem
      (SatakeTheory.SectionFamily.innerFibration_proj hp.1).mem⟩, fun s f hf => by
    obtain ⟨e, h₁, h₂, he⟩ := exists_hasCoCartesianValues hp s f hf
    exact ⟨e, h₁, h₂, isCoCartesianEdge_fibredSections hp e he⟩⟩

/-- **CoCartesian edges have coCartesian values.** -/
theorem hasCoCartesianValues_of_isCoCartesianEdge {e : (fibredSections π p : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (fibredSectionsProj π p) e) : HasCoCartesianValues e.1 := by
  intro y h
  obtain ⟨w, h₁, h₂, hw⟩ := exists_hasCoCartesianValues hp ((fibredSections π p : SSet.{u}).δ 1 e)
    ((fibredSectionsProj π p).app _ e) (δ_naturality_apply _ 1 e).symm
  have sq := isPullback_matchedPairs (fibredSectionsProj π p) (nerveMap π)
  have hv : ((matchedPairs (fibredSectionsProj π p) (nerveMap π)).ι ≫ fst _ _ ≫
      (fibredSections π p).ι) ≫ SatakeTheory.SectionFamily.proj _ _ =
        ((matchedPairs _ _).ι ≫ snd _ _) ≫ nerveMap π := sq.w
  refine IsCoCartesianEdge.app_of_same_source
    ((isCoCartesianFibration_fibredSections hp).of_isPullback sq).1 hp.1
    (SatakeTheory.SectionFamily.valueMap _ _ hv) (e := ⟨(e, y), h.symm⟩)
    (w := ⟨(w, y), h₂.trans h.symm⟩) (.of_isPullback sq he)
    (.of_isPullback sq (isCoCartesianEdge_fibredSections hp w hw))
    (Subtype.ext (Prod.ext h₁.symm rfl)) rfl (hw y (h.trans h₂.symm))

end InfinityCat
