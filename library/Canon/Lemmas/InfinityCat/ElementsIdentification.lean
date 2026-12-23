import Canon.Lemmas.DerivedGeometry.IndProper.ProductRestrictedPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ReducedCocone
import Canon.Lemmas.DerivedGeometry.SpecRestrictedPoints
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.InfinityCat.Transport.TrivialFibrationLift
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Left fibrations equivalent to the elements of a functor

A left fibration over a category that is equivalent to the elements of a set-valued functor `F` maps
to the elements of another functor as `F` does: by exactly one natural transformation.

## Main results

* `InfinityCat.exists_natTrans_nerveMap_elements`: maps over the base of nerves of elements.
* `InfinityCat.existsUnique_natTrans_of_isEquivalence`: maps out of such a left fibration.
* `InfinityCat.exists_natIso_of_isEquivalence`: uniqueness of the functor.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace InfinityCat

variable {C : Type (u + 1)} [Category.{u} C] {F G : C ⥤ Type u}

/-- A map over `C` of nerves of categories of elements comes from a natural transformation. -/
theorem exists_natTrans_nerveMap_elements
    (σ : (nerve F.Elements : SSet.{u + 1}) ⟶ nerve G.Elements)
    (hσ : σ ≫ nerveMap (CategoryOfElements.π G) = nerveMap (CategoryOfElements.π F)) :
    ∃ τ : F ⟶ G, σ = nerveMap (CategoryOfElements.map τ) := by
  have hv : ∀ (c : C) (x : F.obj c), ∃ y : G.obj c,
      σ.app (op ⦋0⦌) (ComposableArrows.mk₀ (F.elementsMk c x)) =
        ComposableArrows.mk₀ (G.elementsMk c y) := fun c x => by
    let z : ComposableArrows G.Elements 0 :=
      σ.app (op ⦋0⦌) (ComposableArrows.mk₀ (F.elementsMk c x))
    have hz : (z.obj 0).1 = c := congrArg (fun w : ComposableArrows C 0 => w.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋0⦌)) _)
    exact ⟨hz ▸ (z.obj 0).2, ComposableArrows.ext₀
      (Sigma.ext hz (eqRec_heq hz (z.obj 0).2).symm)⟩
  choose y hy using hv
  have hnat : ∀ (c d : C) (m : c ⟶ d) (x : F.obj c), G.map m (y c x) = y d (F.map m x) := by
    intro c d m x
    let a : (F.elementsMk c x) ⟶ ⟨d, F.map m x⟩ := CategoryOfElements.homMk _ _ m rfl
    let b : G.elementsMk c (y c x) ⟶ G.elementsMk d (G.map m (y c x)) :=
      CategoryOfElements.homMk _ _ m rfl
    have hend : ∀ i : Fin 2, (σ.app (op ⦋1⦌) (ComposableArrows.mk₁ a) :
        ComposableArrows G.Elements 1).obj i =
        (σ.app (op ⦋0⦌) (ComposableArrows.mk₀ ((ComposableArrows.mk₁ a).obj i)) :
          ComposableArrows G.Elements 0).obj 0 := fun i => by
      have h := NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
        (ComposableArrows.mk₁ a)
      exact (congrArg (fun w : ComposableArrows G.Elements 0 => w.obj 0) h).symm.trans
        (congrArg (fun w => (σ.app (op ⦋0⦌) w : ComposableArrows G.Elements 0).obj 0)
          (ComposableArrows.ext₀ rfl))
    have h : (σ.app (op ⦋1⦌) (ComposableArrows.mk₁ a) : ComposableArrows G.Elements 1) =
        ComposableArrows.mk₁ b := by
      refine elementsChain_ext _ _ ?_ ((hend 0).trans
        (congrArg (fun w : ComposableArrows G.Elements 0 => w.obj 0) (hy c x)))
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋1⦌)) _).trans ?_
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    have h₁ := (congrArg (fun w : ComposableArrows G.Elements 1 => w.obj 1) h).symm.trans
      ((hend 1).trans (congrArg (fun w : ComposableArrows G.Elements 0 => w.obj 0) (hy d _)))
    exact eq_of_heq (Sigma.mk.inj h₁).2
  let τ : F ⟶ G :=
    { app c := ↾y c
      naturality c d m := ConcreteCategory.hom_ext _ _ fun x => (hnat c d m x).symm }
  refine ⟨τ, (ReducedPoints.isDiscreteLeftFibration_elements_small G).hom_ext hσ fun v => ?_⟩
  obtain ⟨⟨c, x⟩, rfl⟩ : ∃ z : F.Elements, ComposableArrows.mk₀ z = v :=
    ⟨v.obj 0, ComposableArrows.ext₀ rfl⟩
  exact (hy c x).trans (ComposableArrows.ext₀ rfl)

variable {T : SSet.{u + 1}} {p : T ⟶ nerve C} {e : T ⟶ nerve F.Elements}
  {g : T ⟶ nerve G.Elements}

/-- An equivalence over the base to the elements of a functor is a trivial fibration. -/
theorem trivialFibrations_of_isEquivalence (hp : leftFibrations p)
    (he : e ≫ nerveMap (CategoryOfElements.π F) = p) (h : IsEquivalence e) : trivialFibrations e :=
  (ReducedPoints.isDiscreteLeftFibration_elements_small _).rlp_monomorphisms_of_isEquivalence
    (DerivedGeometry.leftFibrations_nerveMap_π_small _) he hp h

/-- **Maps from a left fibration equivalent to the elements of `F` to the elements of another
functor come from exactly one natural transformation.** -/
theorem existsUnique_natTrans_of_isEquivalence (hp : leftFibrations p)
    (he : e ≫ nerveMap (CategoryOfElements.π F) = p) (h : IsEquivalence e)
    (hg : g ≫ nerveMap (CategoryOfElements.π G) = p) :
    ∃! τ : F ⟶ G, e ≫ nerveMap (CategoryOfElements.map τ) = g := by
  have ht := trivialFibrations_of_isEquivalence hp he h
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations ht
  obtain ⟨τ, hτ⟩ := exists_natTrans_nerveMap_elements (s ≫ g) (by
    rw [Category.assoc, hg, ← he, reassoc_of% hs])
  refine ⟨τ, ?_, fun σ hσ => ?_⟩
  · obtain ⟨H, hH, h₀, h₁, -⟩ := exists_cylinder_lift_of_trivialFibrations ht (⊥ : T.Subcomplex)
      (CartesianMonoidalCategory.fst _ _ ≫ (⊥ : Subcomplex _).ι)
      (e ≫ s) (𝟙 _) (CartesianMonoidalCategory.fst _ _ ≫ e)
      (by ext d b; exact b.2.elim) (by ext d b; exact b.2.elim)
      (by ext d b; exact b.1.2.elim) (by rw [Category.assoc, hs, Category.comp_id, ι₀_fst_assoc])
      (by rw [ι₁_fst_assoc, Category.id_comp])
    have hc := congrArg (ι₁ ≫ ·)
      ((ReducedPoints.isDiscreteLeftFibration_elements_small _).cylinder_eq
        (H ≫ g) (h := p) (by rw [Category.assoc, hg, ← he, reassoc_of% hH]))
    simp only [← Category.assoc, ι₁_fst, h₁, Category.id_comp] at hc
    exact (congrArg (e ≫ ·) hτ.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g) h₀.symm).trans hc.symm))
  · have h' : nerveMap (CategoryOfElements.map σ) = nerveMap (CategoryOfElements.map τ) := by
      rw [← hτ, ← hσ, reassoc_of% hs]
    refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have hx := congrArg (fun w : ComposableArrows G.Elements 0 => w.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌))
        (ComposableArrows.mk₀ (F.elementsMk c x)))
    exact eq_of_heq (Sigma.mk.inj hx).2

/-- **The functor is determined up to an isomorphism compatible with the equivalences.** -/
theorem exists_natIso_of_isEquivalence (hp : leftFibrations p)
    (he : e ≫ nerveMap (CategoryOfElements.π F) = p) (h : IsEquivalence e)
    (hg : g ≫ nerveMap (CategoryOfElements.π G) = p) (h' : IsEquivalence g) :
    ∃ τ : F ≅ G, e ≫ nerveMap (CategoryOfElements.map τ.hom) = g := by
  obtain ⟨σ, hσ, -⟩ := existsUnique_natTrans_of_isEquivalence hp he h hg
  obtain ⟨τ, hτ, -⟩ := existsUnique_natTrans_of_isEquivalence hp hg h' he
  refine ⟨⟨σ, τ, (existsUnique_natTrans_of_isEquivalence hp he h he).unique ?_
    (Category.comp_id e), (existsUnique_natTrans_of_isEquivalence hp hg h' hg).unique ?_
    (Category.comp_id g)⟩, hσ⟩
  · exact (Category.assoc e (nerveMap (CategoryOfElements.map σ))
      (nerveMap (CategoryOfElements.map τ))).symm.trans ((congrArg (· ≫ _) hσ).trans hτ)
  · exact (Category.assoc g (nerveMap (CategoryOfElements.map τ))
      (nerveMap (CategoryOfElements.map σ))).symm.trans ((congrArg (· ≫ _) hτ).trans hσ)

end InfinityCat

end
