import Canon.InfinityCat.RelativeLocalization
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.RelativeLocalization.CoherentIso

/-!
# The relative localization is a localization

Over a quasicategory the localization of `q : C ⟶ S` relative to the base is a localization of
`C` at the edges of the class that lie over degenerate edges: gluing a coherent isomorphism to an
edge has the lifting property over the maps that invert it, and so does the inner anodyne map of
the replacement (Lurie, *Higher algebra*, 1.3.4).

## Main results

* `InfinityCat.liftsInverting_withInverses`: gluing coherent isomorphisms.
* `InfinityCat.isLocalizationAt_relativeLocalization_unit`: the unit is a localization.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet

namespace InfinityCat

open LocalizationExistence

variable {C S : SSet.{u}} (q : C ⟶ S) (W : Set (C _⦋1⦌))

/-- The edges of a class over degenerate edges of the base. -/
abbrev verticalClass : C _⦋1⦌ → Prop :=
  fun e => e ∈ W ∧ q.app _ e = S.σ 0 (q.app _ (C.δ 1 e))

/-- A glued edge is the forward edge of its coherent isomorphism. -/
theorem verticalEdge_comp_inl (e : VerticalEdge q W) :
    SSet.yonedaEquiv.symm e.1 ≫ pushout.inl (verticalEdges q W) (intervalsToIsos q W) =
      forwardEdge ≫ Sigma.ι (fun _ : VerticalEdge q W => (coherentIso.{u} : SSet.{u})) e ≫
        pushout.inr (verticalEdges q W) (intervalsToIsos q W) := by
  have h₁ : Sigma.ι (fun _ : VerticalEdge q W => (Δ[1] : SSet.{u})) e ≫ verticalEdges q W =
      SSet.yonedaEquiv.symm e.1 := Sigma.ι_desc _ _
  have h₂ : Sigma.ι (fun _ : VerticalEdge q W => (Δ[1] : SSet.{u})) e ≫ intervalsToIsos q W =
      forwardEdge ≫ Sigma.ι (fun _ : VerticalEdge q W => (coherentIso.{u} : SSet.{u})) e :=
    Limits.Sigma.ι_map _ _
  rw [← h₁, Category.assoc, pushout.condition, reassoc_of% h₂]

/-- Gluing coherent isomorphisms to edges has the lifting property over the maps that invert
them. -/
theorem liftsInverting_withInverses :
    LiftsInverting (verticalClass q W)
      (pushout.inl (verticalEdges q W) (intervalsToIsos q W)) := by
  intro E _ n u v huv hv
  let inl : C ⟶ withInverses q W := pushout.inl _ _
  let inr : (∐ fun _ : VerticalEdge q W => (coherentIso.{u} : SSet.{u})) ⟶ withInverses q W :=
    pushout.inr _ _
  have huv' : C ◁ ∂Δ[n].ι ≫ uncurry v = inl ▷ _ ≫ uncurry u := by
    rw [← uncurry_natural_left, ← huv, uncurry_pre_app]
  have hedge : ∀ e : VerticalEdge q W,
      SSet.yonedaEquiv.symm e.1 ≫ inl = forwardEdge ≫ Sigma.ι (fun _ : VerticalEdge q W =>
        (coherentIso.{u} : SSet.{u})) e ≫ inr := verticalEdge_comp_inl q W
  have key : ∀ e : VerticalEdge q W, ∃ b : coherentIso.{u} ⟶ (ihom (Δ[n] : SSet.{u})).obj E,
      forwardEdge ≫ b = SSet.yonedaEquiv.symm e.1 ≫ curry ((β_ _ _).hom ≫ uncurry v) ∧
        b ≫ (pre ∂Δ[n].ι).app E = Sigma.ι (fun _ : VerticalEdge q W =>
          (coherentIso.{u} : SSet.{u})) e ≫ inr ≫ curry ((β_ _ _).hom ≫ uncurry u) := fun e => by
    obtain ⟨G, hGU, hGV⟩ := exists_extension_coherentIso ∂Δ[n]
      ((Sigma.ι (fun _ : VerticalEdge q W => (coherentIso.{u} : SSet.{u})) e ≫ inr) ▷ _ ≫ uncurry u)
      (SSet.yonedaEquiv.symm e.1 ▷ _ ≫ uncurry v)
      (by rw [whisker_exchange_assoc, huv', ← comp_whiskerRight_assoc, hedge,
        comp_whiskerRight_assoc])
      (fun k => by
        have h := hv k e.1 e.2
        rw [homOfVertex, SSet.yonedaEquiv_symm_zero, ← const_comp, uncurry_natural_left] at h
        simp only [lift_whiskerLeft_assoc, comp_const] at h
        refine cast (congrArg E.IsInvertibleEdge ?_) h
        have e' : lift (SSet.yonedaEquiv.symm e.1) (const k) =
            SSet.yonedaEquiv.symm e.1 ≫ lift (𝟙 C) (const k) := by simp
        rw [lift_whiskerRight_assoc, Category.id_comp, e', Category.assoc, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply])
    refine ⟨curry ((β_ _ _).hom ≫ G), ?_, ?_⟩
    · rw [← curry_natural_left, ← curry_natural_left,
        BraidedCategory.braiding_naturality_right_assoc, hGV,
        BraidedCategory.braiding_naturality_right_assoc]
    · rw [curry_pre_app, ← Category.assoc (Sigma.ι _ e), ← curry_natural_left,
        BraidedCategory.braiding_naturality_left_assoc, hGU,
        BraidedCategory.braiding_naturality_right_assoc]
  choose b hb₁ hb₂ using key
  let w : withInverses q W ⟶ (ihom (Δ[n] : SSet.{u})).obj E :=
    pushout.desc (curry ((β_ _ _).hom ≫ uncurry v)) (Sigma.desc b) (Sigma.hom_ext _ _ fun e => by
      have h₁ : Sigma.ι (fun _ : VerticalEdge q W => (Δ[1] : SSet.{u})) e ≫ verticalEdges q W =
          SSet.yonedaEquiv.symm e.1 := Sigma.ι_desc _ _
      have h₂ : Sigma.ι (fun _ : VerticalEdge q W => (Δ[1] : SSet.{u})) e ≫ intervalsToIsos q W =
          forwardEdge ≫ Sigma.ι (fun _ : VerticalEdge q W => (coherentIso.{u} : SSet.{u})) e :=
        Limits.Sigma.ι_map _ _
      rw [reassoc_of% h₁, reassoc_of% h₂, Sigma.ι_desc]
      exact (hb₁ e).symm)
  refine ⟨curry ((β_ _ _).hom ≫ uncurry w), uncurry_injective ?_, uncurry_injective ?_⟩
  · have h : w ≫ (pre ∂Δ[n].ι).app E = curry ((β_ _ _).hom ≫ uncurry u) := by
      refine pushout.hom_ext ?_ (Sigma.hom_ext _ _ fun e => ?_)
      · rw [pushout.inl_desc_assoc, curry_pre_app, ← curry_natural_left]
        change curry _ = curry _
        rw [BraidedCategory.braiding_naturality_left_assoc, huv',
          BraidedCategory.braiding_naturality_right_assoc]
      · rw [pushout.inr_desc_assoc, Sigma.ι_desc_assoc]
        exact hb₂ e
    have h' := congrArg uncurry h
    rw [uncurry_pre_app, uncurry_curry] at h'
    rw [uncurry_natural_left, uncurry_curry, BraidedCategory.braiding_naturality_right_assoc, h',
      SymmetricCategory.symmetry_assoc]
  · rw [uncurry_pre_app, uncurry_curry, BraidedCategory.braiding_naturality_left_assoc,
      ← uncurry_natural_left]
    erw [pushout.inl_desc]
    rw [uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- The unit inverts the edges of the class over degenerate edges. -/
theorem invertsEdges_relativeLocalization_unit :
    InvertsEdges (verticalClass q W) (relativeLocalization.unit q W) := by
  intro e he
  let g : coherentIso.{u} ⟶ relativeLocalization q W :=
    Sigma.ι (fun _ : VerticalEdge q W => (coherentIso.{u} : SSet.{u})) ⟨e, he⟩ ≫
      pushout.inr (verticalEdges q W) (intervalsToIsos q W) ≫ (relativeLocalizationData q W).i
  refine ⟨(coherentIso.invStructHom.map g).ofEq ?_⟩
  change g.app _ coherentIso.hom.edge = _
  have h := congrArg SSet.yonedaEquiv
    (verticalEdge_comp_inl q W ⟨e, he⟩ =≫ (relativeLocalizationData q W).i)
  rw [Category.assoc, Category.assoc, Category.assoc, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  exact h.symm

/-- **The relative localization is a localization.** -/
theorem isLocalizationAt_relativeLocalization_unit [Quasicategory S] :
    IsLocalizationAt (verticalClass q W) (relativeLocalization.unit q W) := by
  have : InnerFibration (relativeLocalization.toBase q W) := ⟨(relativeLocalizationData q W).hp⟩
  have := quasicategory_of_innerFibration (relativeLocalization.toBase q W)
  refine isLocalizationAt_of_liftsInverting _ (invertsEdges_relativeLocalization_unit q W)
    ((liftsInverting_withInverses q W).comp (liftsInverting_of_innerAnodyne (fun _ => False) _ ?_)
      fun _ _ _ _ _ h => h.elim)
  rw [innerAnodyneExtensions_eq_llp_rlp]
  exact (relativeLocalizationData q W).hi

end InfinityCat
