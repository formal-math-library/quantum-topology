import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.FibrewiseEquivalenceSections
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Transport of coCartesian sections along equivalences of families

An equivalence `j` of coCartesian fibrations over an equivalence of their bases, together with an
equivalence of the indices compatible with it, gives an equivalence of coCartesian sections over
the parameters.  It preserves coCartesian edges and commutes with evaluation up to natural
equivalence over the base: coCartesian sections are independent of the model of the family.

## Main results

* `InfinityCat.exists_isEquivalence_coCartesianSections_postcomp`: composition with `j`.
* `InfinityCat.exists_coCartesianSections_transport`: the transport.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {M X B B' T K K' : SSet.{u}}

/-- CoCartesian sections of a base change are coCartesian sections over the composite. -/
theorem exists_isIso_coCartesianSections_of_isPullback {θ : M ⟶ X} {p : M ⟶ B'} {q : X ⟶ B}
    {t : B' ⟶ B} (sq : IsPullback θ p q t) (hq : IsCoCartesianFibration q) (g : K ⊗ T ⟶ B') :
    ∃ ψ : (coCartesianSections p g : SSet.{u}) ⟶ coCartesianSections q (g ≫ t),
      IsIso ψ ∧ ψ ≫ (coCartesianSections q (g ≫ t)).ι =
        (coCartesianSections p g).ι ≫ (ihom K).map θ ▷ T := by
  have sqK := sq.map (ihom K)
  have hr : Subcomplex.range ((coCartesianSections p g).ι ≫ (ihom K).map θ ▷ T) ≤
      coCartesianSections q (g ≫ t) := by
    rintro d _ ⟨x, rfl⟩
    refine ⟨?_, fun v e => ?_⟩
    · have h := x.2.1
      change ((ihom K).map q).app d (((ihom K).map θ).app d x.1.1) =
        (MonoidalClosed.curry (g ≫ t)).app d x.1.2
      rw [MonoidalClosed.curry_natural_right]
      refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app sqK.w d) x.1.1) ?_
      exact congrArg (((ihom K).map t).app d) (show ((ihom K).map p).app d x.1.1 =
        (MonoidalClosed.curry g).app d x.1.2 from h)
    · have h := (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).2 (x.2.2 v e)
      change IsCoCartesianEdge q (((homVertexEquiv K X).symm (((ihom K).obj X).map _
        (((ihom K).map θ).app d ((fst _ T).app d x.1)))).app _ e)
      rw [← NatTrans.naturality_apply]
      exact h
  refine ⟨Subcomplex.lift _ hr, ?_, Subcomplex.lift_ι _ _⟩
  suffices ∀ d, Function.Bijective ((Subcomplex.lift _ hr).app d) by
    have : ∀ d, IsIso ((Subcomplex.lift _ hr).app d) := fun d => (isIso_iff_bijective _).2 (this d)
    exact NatIso.isIso_of_isIso_app _
  intro d
  refine ⟨fun a b hab => Subtype.ext (Prod.ext (app_ext_of_isPullback sqK ?_ ?_) ?_), fun b => ?_⟩
  · exact congrArg (fun z => z.1.1) hab
  · have ha := a.2.1
    have hb := b.2.1
    have h₂ : a.1.2 = b.1.2 := congrArg (fun z => z.1.2) hab
    exact ha.trans ((congrArg ((MonoidalClosed.curry g).app d) h₂).trans hb.symm)
  · exact congrArg (fun z => z.1.2) hab
  obtain ⟨a, ha₁, ha₂⟩ := exists_app_of_isPullback sqK b.1.1
    ((MonoidalClosed.curry g).app d b.1.2) (by
      have h := b.2.1
      rw [MonoidalClosed.curry_natural_right] at h
      exact h)
  refine ⟨⟨(a, b.1.2), ha₂, fun v e => ?_⟩, Subtype.ext (Prod.ext ha₁ rfl)⟩
  refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).1 ?_
  have h := b.2.2 v e
  change IsCoCartesianEdge q (((homVertexEquiv K X).symm (((ihom K).obj X).map _ b.1.1)).app _ e)
    at h
  rw [← ha₁, ← NatTrans.naturality_apply] at h
  exact h

/-- Composition with an equivalence of coCartesian fibrations over an equivalence of the bases is
an equivalence of coCartesian sections. -/
theorem exists_isEquivalence_coCartesianSections_postcomp [Quasicategory T] {p : M ⟶ B'}
    {q : X ⟶ B} {t : B' ⟶ B} {j : M ⟶ X} (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) (ht : IsEquivalence t) (hj : IsEquivalence j)
    (hw : j ≫ q = p ≫ t) (g : K ⊗ T ⟶ B') :
    ∃ Φ : (coCartesianSections p g : SSet.{u}) ⟶ coCartesianSections q (g ≫ t),
      IsEquivalence Φ ∧ Φ ≫ (coCartesianSections q (g ≫ t)).ι =
        (coCartesianSections p g).ι ≫ (ihom K).map j ▷ T := by
  obtain ⟨hB', hB, t', h₁, h₂⟩ := id ht
  let sq := IsPullback.of_hasPullback q t
  have hθ := (hq.exists_isEquivalence_lift_of_isPullback sq ht h₂.symm).1
  obtain ⟨F, hFθ, hFp⟩ : ∃ F, F ≫ pullback.fst q t = j ∧ F ≫ pullback.snd q t = p :=
    ⟨sq.lift j p hw, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  have hr := hq.of_isPullback sq
  subst hFp
  have hF := (IsEquivalence.of_comp_right hθ (hFθ.symm ▸ hj)).isEquivalenceOver hp hr rfl
  have hFc := (CatTransfer.exists_inverse_preserving hp hr hF).2.1
  have := hp.1
  have := hr.1
  obtain ⟨Ψ, hΨ⟩ := exists_coCartesianSections_map (g := g) hFc
  obtain ⟨ψ, hψ, hψι⟩ := exists_isIso_coCartesianSections_of_isPullback sq hq g
  have hE := isEquivalence_coCartesianSections_map hr hp hFc hF.isEquivalence_fibreMap hΨ
  have := hq.1
  have := quasicategory_coCartesianSections_of_innerFibration q (g ≫ t)
  have := quasicategory_coCartesianSections_of_innerFibration (pullback.snd q t) g
  refine ⟨Ψ ≫ ψ, hE.comp (isEquivalence_of_isIso_map ψ), ?_⟩
  rw [Category.assoc, hψι, reassoc_of% hΨ, ← comp_whiskerRight, ← Functor.map_comp, hFθ]

/-- Composition of natural equivalences over a base with maps over a change of base. -/
theorem AreNaturallyEquivalentOver.comp_of_comm {C D Z S S' : SSet.{u}} {r : D ⟶ S}
    {q : Z ⟶ S'} [InnerFibration q] {F G : C ⟶ D} (h : AreNaturallyEquivalentOver r F G)
    (φ : D ⟶ Z) (γ : S ⟶ S') (hφ : φ ≫ q = r ≫ γ) :
    AreNaturallyEquivalentOver q (F ≫ φ) (G ≫ φ) := by
  obtain ⟨h, h₀, h₁, hhq, hh⟩ := h.exists_invertibleTransformation
  refine areNaturallyEquivalentOver_of_transformation (h ≫ φ) (by rw [reassoc_of% h₀])
    (by rw [reassoc_of% h₁]) ?_ fun k => ?_
  · rw [Category.assoc, Category.assoc, hφ, reassoc_of% hhq]
  · exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map φ) (SSet.yonedaEquiv_comp _ _).symm
      ((hh k).map φ)

/-- Restriction followed by evaluation is evaluation at the image. -/
theorem coCartesianSectionsRestrict_comp_eval (q : X ⟶ B) (g : K' ⊗ T ⟶ B) (a : K ⟶ K')
    (k : K _⦋0⦌) :
    coCartesianSectionsRestrict q g a ≫ coCartesianSectionsEval q (a ▷ T ≫ g) k =
      coCartesianSectionsEval q g (a.app _ k) := by
  rw [coCartesianSectionsEval, comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left,
    coCartesianSectionsRestrict, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst,
    ← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    whisker_exchange_assoc, coCartesianSectionsEval, MonoidalClosed.uncurry_eq, ← Category.assoc,
    lift_whiskerRight, const_comp]

/-- CoCartesian sections of equivalent families over equivalent indices are equivalent over the
parameters, compatibly with evaluation. -/
theorem exists_coCartesianSections_transport [Quasicategory T] {p : M ⟶ B'} {q : X ⟶ B}
    {t : B' ⟶ B} {j : M ⟶ X} (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (ht : IsEquivalence t) (hj : IsEquivalence j) (hw : j ≫ q = p ≫ t) {g : K ⊗ T ⟶ B'}
    {g' : K' ⊗ T ⟶ B} {a : K ⟶ K'} (ha : IsEquivalence a) (hg : a ▷ T ≫ g' = g ≫ t) :
    ∃ Φ : (coCartesianSections p g : SSet.{u}) ⟶ coCartesianSections q g',
      IsEquivalence Φ ∧ Φ ≫ coCartesianSectionsProj q g' = coCartesianSectionsProj p g ∧
      (∀ e, IsCoCartesianEdge (coCartesianSectionsProj p g) e →
        IsCoCartesianEdge (coCartesianSectionsProj q g') (Φ.app _ e)) ∧
      ∀ k : K _⦋0⦌, AreNaturallyEquivalentOver q (coCartesianSectionsEval p g k ≫ j)
        (Φ ≫ coCartesianSectionsEval q g' (a.app _ k)) := by
  obtain ⟨hB', hB, -⟩ := id ht
  have := hp.1
  have := hq.1
  obtain ⟨J, hJ, hJι⟩ := exists_isEquivalence_coCartesianSections_postcomp hp hq ht hj hw g
  have hR := isEquivalenceOver_coCartesianSectionsRestrict_of_isEquivalence hq g' ha
  have hev := coCartesianSectionsRestrict_comp_eval q g' a
  revert hR hev
  generalize coCartesianSectionsRestrict q g' a = R
  revert R
  rw [hg]
  intro R hR hev
  have := quasicategory_coCartesianSections_of_innerFibration q g'
  have := quasicategory_coCartesianSections_of_innerFibration q (g ≫ t)
  have hRe := hR.isEquivalence
  have hpr := hp.isCoCartesianFibration_familiesProj (g := g)
  have hqr := hq.isCoCartesianFibration_familiesProj (g := g ≫ t)
  obtain ⟨hRp, -, G, hG, hGc, -, hGR⟩ :=
    CatTransfer.exists_inverse_preserving hq.isCoCartesianFibration_familiesProj hqr hR
  have hJp : J ≫ coCartesianSectionsProj q (g ≫ t) = coCartesianSectionsProj p g := by
    rw [coCartesianSectionsProj, reassoc_of% hJι, whiskerRight_snd]
  have hJe : ∀ k, J ≫ coCartesianSectionsEval q (g ≫ t) k =
      coCartesianSectionsEval p g k ≫ j := fun k => by
    rw [coCartesianSectionsEval, coCartesianSectionsEval, comp_lift_const_assoc,
      ← MonoidalClosed.uncurry_natural_left, reassoc_of% hJι, whiskerRight_fst,
      Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.assoc]
  obtain ⟨-, hJc, -⟩ := CatTransfer.exists_inverse_preserving hpr hqr
    (hJ.isEquivalenceOver hpr hqr hJp)
  have hGe : IsEquivalence G := by
    obtain ⟨hA, hC, -⟩ := id hRe
    refine hRe.of_comp_right (IsEquivalence.of_areNaturallyEquivalent ?_
      hGR.areNaturallyEquivalent.symm)
    exact ⟨hC, hC, 𝟙 _, by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _,
      by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _⟩
  refine ⟨J ≫ G, hJ.comp hGe, by rw [Category.assoc, hG, hJp], fun e he => hGc _ (hJc e he),
    fun k => ?_⟩
  have h := CatTransfer.areNaturallyEquivalentOver_symm hq
    ((CatTransfer.areNaturallyEquivalentOver_comp_left J hGR).comp_of_comm
      (coCartesianSectionsEval q (g ≫ t) k) (lift (SSet.const k) (𝟙 T) ≫ g ≫ t) (by
        rw [coCartesianSectionsEval_comp]
        simp only [← Category.assoc, comp_lift, Category.comp_id, comp_const]))
  rw [Category.comp_id, hJe, Category.assoc, Category.assoc, hev] at h
  exact h

end InfinityCat
