import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.CartesianFunctorEdge
import Canon.Lemmas.InfinityCat.CartesianHomotopy
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.MixedSections.Extension
import Canon.Lemmas.InfinityCat.RestrictionDescent

/-!
# Cartesian edges between coCartesian sections

An edge between coCartesian sections is Cartesian if its values are.  The converse holds if the
Cartesian transport of a section is a coCartesian section.  Restriction along a map along which
sections descend keeps and reflects Cartesian edges, so Cartesian values spread from one part of
the diagram to another.

## Main results

* `InfinityCat.isCartesianEdge_coCartesianSectionsProj`
* `InfinityCat.isCartesianEdge_value_of_descends`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S A T : SSet.{u}} {q : X ⟶ S} {g : A ⊗ T ⟶ S}

/-- An edge of families of coCartesian sections with Cartesian values is Cartesian. -/
theorem isCartesianEdge_coCartesianSectionsProj [Quasicategory S] (hq : InnerFibration q)
    (e : (coCartesianSections q g : SSet.{u}) _⦋1⦌)
    (he : ∀ k : A _⦋0⦌, SSet.IsCartesianEdge q ((familiesMap q g).app _ (A.σ 0 k, e))) :
    SSet.IsCartesianEdge (coCartesianSectionsProj q g) e := by
  have := hq
  have hfun : SSet.IsCartesianEdge ((ihom A).map q) e.1.1 := by
    rw [isCartesianEdge_iff_isCoCartesianEdge_op]
    refine isCoCartesianEdge_op_ihom_map SSet.JoyalHorn.innerFibration_op _ fun k => ?_
    rw [← isCartesianEdge_iff_isCoCartesianEdge_op]
    exact he k
  intro n σ τ hσ sq
  obtain ⟨⟨l⟩⟩ := hfun n (σ ≫ (coCartesianSections q g).ι ≫ fst _ _)
    (τ ≫ MonoidalClosed.curry g) (congrArg (fun z => z.1.1) hσ) ⟨by
      rw [Category.assoc, Category.assoc, coCartesianSections_ι_fst_comp, ← Category.assoc _ τ,
        ← sq.w]
      simp only [Category.assoc]⟩
  have hlq : MonoidalClosed.uncurry l.l ≫ q = A ◁ τ ≫ g := by
    rw [← MonoidalClosed.uncurry_natural_right, l.fac_right, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
  obtain ⟨h, hh, hhc⟩ := exists_hom_coCartesianSections (MonoidalClosed.uncurry l.l) τ hlq
    fun a y => by
      have hy : y ∈
          (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        rw [horn_obj_eq_univ _ 0]
        exact Set.mem_univ _
      have h := isCoCartesianEdge_uncurry_coCartesianSections σ a ⟨y, hy⟩
      rw [← l.fac_left, MonoidalClosed.uncurry_natural_left] at h
      exact h
  refine ⟨⟨⟨h, coCartesianSections_hom_ext ?_ ?_, hhc⟩⟩⟩
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hh,
      ← MonoidalClosed.uncurry_natural_left, l.fac_left]
  · rw [Category.assoc, hhc]
    exact sq.w.symm

/-- The value at a vertex of an edge of families of coCartesian sections. -/
theorem familiesMap_app_yonedaEquiv (l : Δ[1] ⟶ (coCartesianSections q g : SSet.{u}))
    (k : A _⦋0⦌) : (familiesMap q g).app _ (A.σ 0 k, SSet.yonedaEquiv l) =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ A ◁ l ≫ familiesMap q g) := by
  rw [lift_whiskerLeft_assoc, Category.id_comp, SSet.yonedaEquiv_comp]
  exact congrArg (fun z => (familiesMap q g).app _ (z, SSet.yonedaEquiv l))
    (const_app_one (A := Δ[1]) k _).symm

/-- The family of the end of an edge of families of sections. -/
theorem δ_eq_of_family_eq {h h' : Δ[1] ⟶ (coCartesianSections q g : SSet.{u})}
    (hc : h ≫ coCartesianSectionsProj q g = h' ≫ coCartesianSectionsProj q g)
    (hf : ι₁ ≫ A ◁ h ≫ familiesMap q g = ι₁ ≫ A ◁ h' ≫ familiesMap q g) :
    (coCartesianSections q g : SSet.{u}).δ 0 (SSet.yonedaEquiv h) =
      (coCartesianSections q g : SSet.{u}).δ 0 (SSet.yonedaEquiv h') := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
  refine congrArg SSet.yonedaEquiv (coCartesianSections_hom_ext ?_ ?_)
  · rw [uncurry_eq_familiesMap, uncurry_eq_familiesMap, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      whiskerLeft_δ_eq_fst_ι 0 1 (by decide), Category.assoc, Category.assoc]
    exact congrArg (fst A Δ[0] ≫ ·) hf
  · rw [Category.assoc, Category.assoc]
    exact congrArg (stdSimplex.δ 0 ≫ ·) hc

/-- **A Cartesian edge of families of coCartesian sections has Cartesian values**, if the Cartesian
transport of its end along the base is a coCartesian section. -/
theorem isCartesianEdge_familiesMap_app [Quasicategory S] [Quasicategory T] (hq : InnerFibration q)
    (hq' : IsCoCartesianFibration (opFunctor.map q))
    (h : Δ[1] ⟶ (coCartesianSections q g : SSet.{u}))
    (hh : SSet.IsCartesianEdge (coCartesianSectionsProj q g) (SSet.yonedaEquiv h))
    (H : ∀ u : A ⊗ Δ[1] ⟶ X, u ≫ q = A ◁ (h ≫ coCartesianSectionsProj q g) ≫ g →
      ι₁ ≫ u = ι₁ ≫ A ◁ h ≫ familiesMap q g →
      (∀ k : A _⦋0⦌, SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ u))) →
        ∀ a : A _⦋1⦌, IsCoCartesianEdge q ((ι₀ ≫ u).app _ a)) (k : A _⦋0⦌) :
    SSet.IsCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ A ◁ h ≫ familiesMap q g)) := by
  have := hq
  have hp := innerFibration_familiesProj (g := g) hq
  let f := A ◁ h ≫ familiesMap q g
  have hfq : f ≫ q = A ◁ (h ≫ coCartesianSectionsProj q g) ≫ g := by
    rw [Category.assoc, familiesMap_comp, ← MonoidalCategory.whiskerLeft_comp_assoc]
  have hf : IsCoCartesianAlong q f := fun a w => by
    have := isCoCartesianEdge_familiesMap (q := q) (g := g) a (h.app _ w)
    rw [← σ_naturality_apply] at this
    exact this
  -- the Cartesian transport of the end
  obtain ⟨u, huq, hu₁, hue⟩ := exists_cartesian_transport hq' (ι₁ ≫ f) (f ≫ q)
    (Category.assoc _ _ _).symm
  replace hue : ∀ k : A _⦋0⦌,
      SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ u)) := fun k =>
    (isCartesianEdge_iff_isCoCartesianEdge_op _).2 (hue k)
  have hu : IsCoCartesianAlong q u := fun a w => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    rw [← lift_id_const_app_one]
    fin_cases i
    · exact H u (huq.trans hfq) hu₁ hue a
    · refine (congrArg (fun φ : A ⟶ X => IsCoCartesianEdge q (φ.app _ a)) hu₁).mpr ?_
      have := hf a (stdSimplex.obj₀Equiv.symm 1)
      rw [← lift_id_const_app_one] at this
      exact this
  obtain ⟨h', hh', hc'⟩ := exists_hom_coCartesianSections u (h ≫ coCartesianSectionsProj q g)
    (huq.trans hfq) hu
  rw [uncurry_eq_familiesMap] at hh'
  have he' : SSet.IsCartesianEdge (coCartesianSectionsProj q g) (SSet.yonedaEquiv h') :=
    isCartesianEdge_coCartesianSectionsProj hq _ fun k => by
      rw [familiesMap_app_yonedaEquiv, hh']
      exact hue k
  -- the comparison with the transport
  let τ : T _⦋1⦌ := (coCartesianSectionsProj q g).app _ (SSet.yonedaEquiv h)
  have hτ : (coCartesianSectionsProj q g).app _ (SSet.yonedaEquiv h') = τ := by
    rw [← SSet.yonedaEquiv_comp]
    exact (congrArg SSet.yonedaEquiv hc').trans (SSet.yonedaEquiv_comp _ _)
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := IsCartesianEdge.exists_two_simplex he' (SSet.yonedaEquiv h)
    (δ_eq_of_family_eq hc'.symm (by rw [hh', hu₁])) (T.σ 0 τ)
    ((δ_comp_σ_self_apply 0 _).trans hτ.symm) (δ_comp_σ_succ_apply 0 _)
  let r : Edge ((coCartesianSections q g : SSet.{u}).δ 1
      ((coCartesianSections q g : SSet.{u}).δ 2 σ)) _ := Edge.mk' _
  have hr : IsInvertibleEdge r := IsCartesianEdge.isInvertibleEdge_of_degenerate hp r
    (IsCartesianEdge.first_of_triangle hp σ (hσ₀ ▸ he') (hσ₁ ▸ hh)) (s := T.δ 1 τ) (by
      change (coCartesianSectionsProj q g).app _ ((coCartesianSections q g : SSet.{u}).δ 2 σ) = _
      rw [δ_naturality_apply, hσ]
      exact δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) _)
  let c : (coCartesianSections q g : SSet.{u}) ⟶ X := lift (SSet.const k) (𝟙 _) ≫ familiesMap q g
  have hc : ∀ w, c.app _ w = (familiesMap q g).app _ (A.σ 0 k, w) := fun w =>
    congrArg (fun z => (familiesMap q g).app _ (z, w)) (const_app_one k w)
  rw [← familiesMap_app_yonedaEquiv, ← hc, ← hσ₁, δ_naturality_apply]
  refine IsCartesianEdge.long_of_triangle hq _ ?_ ?_
  · rw [← δ_naturality_apply, hσ₀, hc, familiesMap_app_yonedaEquiv, hh']
    exact hue k
  · rw [← δ_naturality_apply]
    exact isCartesianEdge_of_isInvertibleEdge hq (r.map c) (hr.map c)

variable {B C : SSet.{u}}

/-- Restriction along a map of descent keeps and reflects Cartesian edges of families of
coCartesian sections. -/
theorem isCartesianEdge_coCartesianSectionsRestrict_iff [Quasicategory S] [Quasicategory T]
    (hq : IsCoCartesianFibration q) (i : B ⟶ A)
    (hi : ∀ t : T _⦋0⦌, MarkedPair.Descends q (MarkedPair.baseAt g t) i)
    (e : (coCartesianSections q g : SSet.{u}) _⦋1⦌) :
    SSet.IsCartesianEdge (coCartesianSectionsProj q (i ▷ T ≫ g))
        ((coCartesianSectionsRestrict q g i).app _ e) ↔
      SSet.IsCartesianEdge (coCartesianSectionsProj q g) e :=
  CatTransfer.isCartesianEdge_app_iff hq.isCoCartesianFibration_familiesProj
    hq.isCoCartesianFibration_familiesProj
    ((isEquivalence_coCartesianSectionsRestrict_of_descends hq g i hi).isEquivalenceOver
      hq.isCoCartesianFibration_familiesProj hq.isCoCartesianFibration_familiesProj
      (coCartesianSectionsRestrict_proj q g i)) e

/-- **Cartesian values spread.** Let `f` be a homotopy between coCartesian sections on `A` and let
sections descend along `B ⟶ A` and `C ⟶ A` at both ends.  If the values of `f` on `B` are
Cartesian, so are those on `C`, as soon as the Cartesian transport on `C` of the end of `f` is a
coCartesian section. -/
theorem isCartesianEdge_value_of_descends [Quasicategory S] (hq : IsCoCartesianFibration q)
    (hq' : IsCoCartesianFibration (opFunctor.map q)) (i : B ⟶ A) (j : C ⟶ A) {f : A ⊗ Δ[1] ⟶ X}
    (hf : IsCoCartesianAlong q f)
    (hi : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, MarkedPair.Descends q (MarkedPair.baseAt (f ≫ q) t) i)
    (hj : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, MarkedPair.Descends q (MarkedPair.baseAt (f ≫ q) t) j)
    (hB : ∀ b : B _⦋0⦌, SSet.IsCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const (i.app _ b)) (𝟙 Δ[1]) ≫ f)))
    (H : ∀ u : C ⊗ Δ[1] ⟶ X, u ≫ q = j ▷ Δ[1] ≫ f ≫ q → ι₁ ≫ u = j ≫ ι₁ ≫ f →
      (∀ k : C _⦋0⦌, SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ u))) →
        ∀ a : C _⦋1⦌, IsCoCartesianEdge q ((ι₀ ≫ u).app _ a)) (c : C _⦋0⦌) :
    SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const (j.app _ c)) (𝟙 Δ[1]) ≫ f)) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 1
  obtain ⟨h, hh, hc⟩ := exists_hom_coCartesianSections (g := f ≫ q) f (𝟙 _) (by
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]) hf
  have hres : ∀ {D : SSet.{u}} (a : D ⟶ A),
      D ◁ (h ≫ coCartesianSectionsRestrict q (f ≫ q) a) ≫ familiesMap q (a ▷ Δ[1] ≫ f ≫ q) =
        a ▷ Δ[1] ≫ f := fun a => by
    rw [← uncurry_eq_familiesMap, uncurry_comp_coCartesianSectionsRestrict, hh]
  have hB' : SSet.IsCartesianEdge (coCartesianSectionsProj q (i ▷ Δ[1] ≫ f ≫ q))
      (SSet.yonedaEquiv (h ≫ coCartesianSectionsRestrict q (f ≫ q) i)) :=
    isCartesianEdge_coCartesianSectionsProj hq.1 _ fun b => by
      rw [familiesMap_app_yonedaEquiv, hres, lift_whiskerRight_assoc, const_comp]
      exact hB b
  rw [SSet.yonedaEquiv_comp, isCartesianEdge_coCartesianSectionsRestrict_iff hq i hi,
    ← isCartesianEdge_coCartesianSectionsRestrict_iff hq j hj, ← SSet.yonedaEquiv_comp] at hB'
  have hproj : (h ≫ coCartesianSectionsRestrict q (f ≫ q) j) ≫
      coCartesianSectionsProj q (j ▷ Δ[1] ≫ f ≫ q) = 𝟙 _ := by
    rw [Category.assoc, coCartesianSectionsRestrict_proj]
    exact hc
  have key := isCartesianEdge_familiesMap_app hq.1 hq' _ hB' (fun u hu hu₁ hue a => by
    rw [hproj, MonoidalCategory.whiskerLeft_id, Category.id_comp] at hu
    rw [hres, ι₁_comp_assoc] at hu₁
    exact H u hu hu₁ hue a) c
  rw [hres, lift_whiskerRight_assoc, const_comp] at key
  exact key

end InfinityCat
