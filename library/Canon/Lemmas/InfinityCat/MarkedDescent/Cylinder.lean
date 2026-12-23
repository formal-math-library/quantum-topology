import Canon.Lemmas.InfinityCat.MarkedCylinder
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp

/-!
# Descent along a map through its mapping cylinder

For `r : W ⟶ B` and `y : K ⟶ B` the cylinder of the pullback of `W` to `K` retracts onto `K`
over `K`, along homotopies over `K`.  So coCartesian sections descend along the projection of
the pullback exactly when they extend from the end `1` of the cylinder to all of it.

## Main results

* `InfinityCat.MappingFamily.cylinderBase`: the retraction onto the base.
* `InfinityCat.MappingFamily.descends_cylinderBase`.
* `InfinityCat.MappingFamily.descends_iff_extends_top`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.MarkedPair

namespace InfinityCat.MappingFamily

variable {X S W B K : SSet.{u}} {q : X ⟶ S}

/-- The retraction of the cylinder onto the base. -/
noncomputable def cylinderBase (r : W ⟶ B) (y : K ⟶ B) : cylinder r y ⟶ K :=
  pushout.desc (fst _ _ ≫ toBase r y) (𝟙 K) (by rw [ι₀_fst_assoc, Category.comp_id])

variable (r : W ⟶ B) (y : K ⟶ B)

@[reassoc]
theorem inl_cylinderBase : inl r y ≫ cylinderBase r y = fst _ _ ≫ toBase r y :=
  pushout.inl_desc _ _ _

@[reassoc]
theorem inr_cylinderBase : inr r y ≫ cylinderBase r y = 𝟙 K := pushout.inr_desc _ _ _

/-- The maps of cylinders lie over the maps of bases. -/
theorem cylinderMap_cylinderBase {K' : SSet.{u}} (g : K' ⟶ K) :
    cylinderMap r y g ≫ cylinderBase r y = cylinderBase r (g ≫ y) ≫ g := by
  apply pushout.hom_ext
  · change inl r (g ≫ y) ≫ _ = inl r (g ≫ y) ≫ _
    rw [inl_cylinderMap_assoc, inl_cylinderBase, inl_cylinderBase_assoc, whiskerRight_fst_assoc]
    rfl
  · change inr r (g ≫ y) ≫ _ = inr r (g ≫ y) ≫ _
    rw [inr_cylinderMap_assoc, inr_cylinderBase, inr_cylinderBase_assoc, Category.comp_id]

/-- A simplex of the cylinder over `K'` is determined by its image and its point of the base. -/
theorem eq_of_cylinderMap_eq {K' : SSet.{u}} (g : K' ⟶ K) {Δ : SimplexCategoryᵒᵖ}
    (d d' : (cylinder r (g ≫ y)).obj Δ)
    (h : (cylinderMap r y g).app Δ d = (cylinderMap r y g).app Δ d')
    (hb : (cylinderBase r (g ≫ y)).app Δ d = (cylinderBase r (g ≫ y)).app Δ d') : d = d' := by
  have hinl : ∀ z, (cylinderBase r (g ≫ y)).app Δ ((inl r (g ≫ y)).app Δ z) =
      (toBase r (g ≫ y)).app Δ z.1 := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (inl_cylinderBase r (g ≫ y)) Δ) z
  have hinr : ∀ k, (cylinderBase r (g ≫ y)).app Δ ((inr r (g ≫ y)).app Δ k) = k := fun k =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (inr_cylinderBase r (g ≫ y)) Δ) k
  have norm : ∀ e : (cylinder r (g ≫ y)).obj Δ,
      (∃ z, z.2 ≠ endSimplex Δ 0 ∧ (inl r (g ≫ y)).app Δ z = e) ∨
        ∃ k, (inr r (g ≫ y)).app Δ k = e := fun e => by
    rcases eq_inl_or_eq_inr e with ⟨z, rfl⟩ | hk
    · by_cases hz : z.2 = endSimplex Δ 0
      · exact Or.inr ⟨_, ((inl_eq_inr_iff z _).2 ⟨hz, rfl⟩).symm⟩
      · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr hk
  rcases norm d with ⟨z, hz, rfl⟩ | ⟨k, rfl⟩ <;> rcases norm d' with ⟨z', hz', rfl⟩ | ⟨k', rfl⟩
  · rw [cylinderMap_app_inl, cylinderMap_app_inl] at h
    rw [hinl, hinl] at hb
    have h' := eq_of_inl_eq h hz
    refine congrArg _ (Prod.ext (Subtype.ext (Prod.ext ?_ hb)) (congrArg Prod.snd h' :))
    exact congrArg (fun w : ((family r y : SSet.{u}) ⊗ Δ[1]).obj Δ => w.1.1.1) h'
  · rw [cylinderMap_app_inl, cylinderMap_app_inr] at h
    exact absurd ((inl_eq_inr_iff _ _).1 h).1 hz
  · rw [cylinderMap_app_inl, cylinderMap_app_inr] at h
    exact absurd ((inl_eq_inr_iff _ _).1 h.symm).1 hz'
  · rw [hinr, hinr] at hb
    rw [hb]

/-- A simplex of the cylinder over `K` with a lift of its point of the base comes from the
cylinder over `K'`. -/
theorem exists_cylinderMap_eq {K' : SSet.{u}} (g : K' ⟶ K) {Δ : SimplexCategoryᵒᵖ}
    (z : (cylinder r y).obj Δ) (k' : K'.obj Δ)
    (h : (cylinderBase r y).app Δ z = g.app Δ k') :
    ∃ d, (cylinderMap r y g).app Δ d = z ∧ (cylinderBase r (g ≫ y)).app Δ d = k' := by
  rcases eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨k, rfl⟩
  · have ha : a.1.1.2 = g.app Δ k' := by
      refine Eq.trans ?_ h
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (inl_cylinderBase r y) Δ) a).symm
    have hm : (a.1.1.1, k') ∈ (family r (g ≫ y)).obj Δ :=
      (a.1.2 : r.app Δ a.1.1.1 = y.app Δ a.1.1.2).trans (congrArg (y.app Δ) ha)
    refine ⟨(inl r (g ≫ y)).app Δ (⟨_, hm⟩, a.2), (cylinderMap_app_inl r y g _).trans ?_,
      ConcreteCategory.congr_hom (NatTrans.congr_app (inl_cylinderBase r _) Δ) _⟩
    exact congrArg _ (Prod.ext (Subtype.ext (Prod.ext rfl ha.symm)) rfl)
  · have hk : k = g.app Δ k' := by
      refine Eq.trans ?_ h
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (inr_cylinderBase r y) Δ) k).symm
    exact ⟨(inr r (g ≫ y)).app Δ k', (cylinderMap_app_inr r y g _).trans (congrArg _ hk.symm),
      ConcreteCategory.congr_hom (NatTrans.congr_app (inr_cylinderBase r _) Δ) _⟩

/-- The homotopy from the retraction to the identity: the infimum in the interval. -/
theorem exists_shrink :
    ∃ H : cylinder r y ⊗ Δ[1] ⟶ cylinder r y,
      H ≫ cylinderBase r y = fst _ _ ≫ cylinderBase r y ∧
        ι₀ ≫ H = cylinderBase r y ≫ inr r y ∧ ι₁ ≫ H = 𝟙 _ := by
  let F := (family r y : SSet.{u})
  have sq : IsPushout ((ι₀ : F ⟶ F ⊗ Δ[1]) ▷ Δ[1]) (toBase r y ▷ Δ[1])
      (inl r y ▷ Δ[1]) (inr r y ▷ Δ[1]) :=
    (IsPushout.of_hasPushout (ι₀ : F ⟶ F ⊗ Δ[1]) (toBase r y)).map (tensorRight (Δ[1] : SSet.{u}))
  let a : (F ⊗ Δ[1]) ⊗ Δ[1] ⟶ cylinder r y :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ infSquare) ≫ inl r y
  let b : K ⊗ Δ[1] ⟶ cylinder r y := fst _ _ ≫ inr r y
  have hab : (ι₀ : F ⟶ F ⊗ Δ[1]) ▷ Δ[1] ≫ a = toBase r y ▷ Δ[1] ≫ b := by
    simp only [a, b, whiskerRight_fst_assoc, ← ι₀_inl]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  obtain ⟨H, hHa, hHb⟩ : ∃ H : cylinder r y ⊗ Δ[1] ⟶ cylinder r y,
      inl r y ▷ Δ[1] ≫ H = a ∧ inr r y ▷ Δ[1] ≫ H = b :=
    ⟨sq.desc a b hab, sq.inl_desc _ _ _, sq.inr_desc _ _ _⟩
  have key : ∀ (j : Fin 2) (f : cylinder r y ⟶ cylinder r y),
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ a = inl r y ≫ f →
      inr r y = inr r y ≫ f →
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ H = f := by
    intro j f hl hr
    refine pushout.hom_ext ?_ ?_
    · refine Eq.trans ?_ hl
      change inl r y ≫ _ = _
      rw [← hHa, ← Category.assoc, ← Category.assoc]
      rfl
    · refine Eq.trans ?_ hr
      change inr r y ≫ _ = _
      refine Eq.trans (congrArg (· ≫ H) (?_ : inr r y ≫ lift (𝟙 _) (SSet.const _) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ inr r y ▷ Δ[1])) ?_
      · rfl
      · rw [Category.assoc, hHb, lift_fst_assoc, Category.id_comp]
  refine ⟨H, ?_, key 0 _ ?_ ?_, key 1 _ ?_ (Category.comp_id _).symm⟩
  · refine sq.hom_ext ?_ ?_
    · rw [reassoc_of% hHa, whiskerRight_fst_assoc, inl_cylinderBase]
      simp only [a, Category.assoc, inl_cylinderBase]
      exact lift_fst_assoc _ _ _
    · rw [reassoc_of% hHb, whiskerRight_fst_assoc, inr_cylinderBase]
      simp only [b, Category.assoc, inr_cylinderBase]
  · simp only [a, comp_lift_assoc, lift_fst_assoc, Category.id_comp, lift_snd,
      inl_cylinderBase_assoc]
    refine Eq.trans ?_ (congrArg (fst _ _ ≫ ·) (ι₀_inl r y))
    rw [← Category.assoc]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [lift_snd, Category.assoc, SSet.ι₀_snd, comp_const]
    ext Δ x
    exact SSet.stdSimplex.ext _ _ fun i => inf_eq_right.2 (Fin.zero_le _)
  · rw [inr_cylinderBase_assoc]
  · simp only [a, comp_lift_assoc, lift_fst_assoc, Category.id_comp, lift_snd,
      Category.comp_id]
    refine (congrArg (· ≫ inl r y) ?_).trans (Category.id_comp _)
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [lift_snd, Category.id_comp]
    exact lift_const_one_infSquare _

variable [Quasicategory S]

/-- Sections descend along the retraction of the cylinder. -/
theorem descends_cylinderBase (hq : InnerFibration q) (w : K ⟶ S) :
    Descends q w (cylinderBase r y) := by
  obtain ⟨H, hH, h₀, h₁⟩ := exists_shrink r y
  refine descends_of_section hq _ (inr r y) (inr_cylinderBase r y) (𝟙 _) (fst _ _) H rfl ?_
    (ι₀_fst _) (ι₁_fst _) h₀ h₁
  rw [reassoc_of% hH]

/-- **Sections descend along the projection of the pullback exactly when they extend from the
end `1` of its cylinder.** -/
theorem descends_iff_extends_top (hq : IsCoCartesianFibration q) (w : K ⟶ S) :
    Descends q w (toBase r y) ↔ Extends q (cylinderBase r y ≫ w) (top r y) ⊤ := by
  have hmono : Mono (ι₁ ≫ inl r y) := (NatTrans.mono_iff_mono_app _).2 fun Δ =>
    (mono_iff_injective _).2 fun a b h => by
      have := eq_of_inl_eq h (endSimplex_zero_ne_one Δ).symm
      exact congrArg Prod.fst this
  have hj : (ι₁ ≫ inl r y) ≫ cylinderBase r y = toBase r y := by
    rw [Category.assoc, inl_cylinderBase, ι₁_fst_assoc]
  have h : Descends q (cylinderBase r y ≫ w) (ι₁ ≫ inl r y) ↔
      Extends q (cylinderBase r y ≫ w) (top r y) ⊤ := descends_iff_extends hq
  rw [← h, ← hj]
  exact ⟨(descends_cylinderBase r y hq.1 w).of_comp_left, (descends_cylinderBase r y hq.1 w).comp⟩

end InfinityCat.MappingFamily
