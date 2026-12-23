import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.CoherentRestrictedApex
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.LocalObjects.UnderNerve

/-!
# Colimits under an object whose legs factor through a subobject

If the values of a colimit cocone under an object factor through a subobject of the apex, the apex
is a retract of this subobject.

## Main results

* `InfinityCat.IsColimitCocone.exists_section`
* `CoherentNerve.exists_section_of_isColimitCocone`
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite

noncomputable section

namespace InfinityCat.altSliceUnder

variable {C : SSet.{u}} {Z : SSet.{u}} {x : C _⦋0⦌}

/-- The homotopy of a map starts at the object. -/
theorem ι₀_whiskerRight_cylinder (f : Z ⟶ altSliceUnder x) :
    ι₀ ≫ (f ▷ Δ[1]) ≫ altSlice.cylinder x = SSet.const x := by
  rw [ι₀_comp_assoc, altSlice.ι₀_cylinder, comp_const]

/-- A map is given by its homotopy. -/
theorem mk_comp_cylinder (f : Z ⟶ altSliceUnder x) :
    mk ((f ▷ Δ[1]) ≫ altSlice.cylinder x) (ι₀_whiskerRight_cylinder f) = f := by
  obtain ⟨G, h, rfl⟩ := exists_mk_eq f
  simp only [mk_cylinder]

/-- Homotopies that agree give the same map. -/
theorem mk_congr {G G' : Z ⊗ Δ[1] ⟶ C} (e : G = G') (h : ι₀ ≫ G = SSet.const x) :
    mk G h = mk G' (e ▸ h) := by
  subst e
  rfl

end InfinityCat.altSliceUnder

namespace InfinityCat.IsColimitCocone

variable {D K : SSet.{u}} [Quasicategory D] {h : K ⊗ Δ[1] ⟶ D} {v v' : D _⦋0⦌}

/-- If a colimit cocone is the end of a homotopy of cocones that is an edge at the apex, then this
edge has a section. -/
theorem exists_section (hh : IsColimitCocone h v) {Γ : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ D} (h₁ : ι₁ ≫ Γ = h)
    (h₂ : (ι₀ ▷ Δ[1]) ≫ Γ = fst K Δ[1] ≫ ι₀ ≫ h) {a : Edge v' v}
    (h₃ : (ι₁ ▷ Δ[1]) ≫ Γ = constEdge K a) :
    ∃ t : Edge v v', Truncated.HomotopyCategory.homMk t.toTruncated ≫
      Truncated.HomotopyCategory.homMk a.toTruncated = 𝟙 _ := by
  have hv : ι₁ ≫ h = SSet.const v := hh.1
  have hv' : ι₁ ≫ ι₀ ≫ Γ = SSet.const v' := by
    rw [← ι₀_comp_assoc, h₃, ι₀_constEdge]
  have hp : ι₀ ≫ ι₀ ≫ Γ = ι₀ ≫ h := by
    rw [← ι₀_comp_assoc, h₂, ι₀_fst_assoc]
  have sq := MapEdge.cls_square Γ (ι₀ ≫ Γ) (constEdge K a) (fst K Δ[1] ≫ ι₀ ≫ h) h hp hv'
    (ι₀_constEdge a) (ι₁_constEdge a) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) rfl hv rfl h₃ h₂ h₁
  rw [MapEdge.cls_fst, Category.id_comp] at sq
  obtain ⟨t, ht⟩ := hh.exists_cls_comp_constCls_eq rfl hv (MapEdge.cls (ι₀ ≫ Γ) hp hv')
  obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk t.toTruncated ≫
    Truncated.HomotopyCategory.homMk a.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff t a r).2 hr.symm
  refine ⟨t, hr.symm.trans ((hh.homMk_eq_of_cls_comp_eq rfl hv r (Edge.id v) ?_).trans
    (Truncated.HomotopyCategory.homMk_id _))⟩
  rw [constCls_id, Category.comp_id, ← constCls_comp s, ← Category.assoc, ht]
  exact sq

end InfinityCat.IsColimitCocone

namespace CoherentNerve

open InfinityCat

/-- The exchange of the last two factors. -/
def swapLast (Z : SSet.{u}) : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Z ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- The exchange is natural. -/
theorem whiskerRight_swapLast {Z Z' : SSet.{u}} (f : Z ⟶ Z') :
    ((f ▷ Δ[1]) ▷ Δ[1]) ≫ swapLast Z' = swapLast Z ≫ ((f ▷ Δ[1]) ▷ Δ[1]) :=
  rfl

/-- The part of the square that takes the new apex. -/
abbrev apexMark (K : SSet.{u}) : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ Δ[1] :=
  (snd K Δ[1] ▷ Δ[1]) ≫ altSliceUnder.intervalMeet

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {s e m : C} {K : SSet.{max u v}}
  {j : e ⟶ m} {h : K ⊗ Δ[1] ⟶ altSliceUnder (vertexOf s)}
  {v : (altSliceUnder (vertexOf s)) _⦋0⦌}

/-- The homotopy of the restricted square starts at the object. -/
theorem ι₀_swapLast_restrictApex
    (H : IsApexedMap j ((h ▷ Δ[1]) ≫ altSlice.cylinder (vertexOf s)) (apexMark K))
    (hj : IsStrictMono j) :
    ι₀ ≫ swapLast (K ⊗ Δ[1]) ≫ restrictApex H hj = SSet.const (vertexOf s) := by
  have e : ι₀ ≫ swapLast (K ⊗ Δ[1]) ≫ restrictApex H hj =
      fst _ _ ≫ ι₀ ≫ (h ▷ Δ[1]) ≫ altSlice.cylinder (vertexOf s) := by
    ext d x
    exact restrictApex_app_of_zero H hj _ fun a => min_eq_right (Fin.zero_le _)
  rw [e, altSliceUnder.ι₀_whiskerRight_cylinder, comp_const]

/-- The homotopy of a cocone with the restricted apex. -/
def restrictedSquare
    (H : IsApexedMap j ((h ▷ Δ[1]) ≫ altSlice.cylinder (vertexOf s)) (apexMark K))
    (hj : IsStrictMono j) : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ altSliceUnder (vertexOf s) :=
  altSliceUnder.mk (swapLast (K ⊗ Δ[1]) ≫ restrictApex H hj) (ι₀_swapLast_restrictApex H hj)

/-- It ends at the cocone. -/
theorem ι₁_restrictedSquare
    (H : IsApexedMap j ((h ▷ Δ[1]) ≫ altSlice.cylinder (vertexOf s)) (apexMark K))
    (hj : IsStrictMono j) : ι₁ ≫ restrictedSquare H hj = h := by
  refine (altSliceUnder.comp_mk _ _ _).trans ((altSliceUnder.mk_congr ?_ _).trans
    (altSliceUnder.mk_comp_cylinder h))
  exact ι₁_comp_restrictApex H hj

/-- It is constant at the diagram. -/
theorem ι₀_whiskerRight_restrictedSquare
    (H : IsApexedMap j ((h ▷ Δ[1]) ≫ altSlice.cylinder (vertexOf s)) (apexMark K))
    (hj : IsStrictMono j) : (ι₀ ▷ Δ[1]) ≫ restrictedSquare H hj = fst K Δ[1] ≫ ι₀ ≫ h := by
  refine (altSliceUnder.comp_mk _ _ _).trans ((altSliceUnder.mk_congr ?_ _).trans
    (altSliceUnder.mk_comp_cylinder _))
  ext d x
  exact restrictApex_app_of_zero H hj _ fun a => min_eq_left (Fin.zero_le _)

/-- At the apex it does not depend on the diagram. -/
theorem ι₁_whiskerRight_restrictedSquare
    (H : IsApexedMap j ((h ▷ Δ[1]) ≫ altSlice.cylinder (vertexOf s)) (apexMark K))
    (hj : IsStrictMono j) (hv : ι₁ ≫ h = SSet.const v) (k₀ : K _⦋0⦌) :
    (ι₁ ▷ Δ[1]) ≫ restrictedSquare H hj =
      snd K Δ[1] ≫ lift (SSet.const k₀) (𝟙 Δ[1]) ≫ (ι₁ ▷ Δ[1]) ≫ restrictedSquare H hj := by
  have hc : ((ι₁ ▷ Δ[1]) ▷ Δ[1]) ≫ restrictApex H hj =
      (((SSet.const k₀ : K ⟶ K) ▷ Δ[1]) ▷ Δ[1]) ≫ ((ι₁ ▷ Δ[1]) ▷ Δ[1]) ≫ restrictApex H hj := by
    refine (whiskerRight_restrictApex H hj (ι₁ ▷ Δ[1])).trans
      ((restrictApex_congr ?_ rfl _ _ hj).trans
        (whiskerRight_restrictApex H hj (((SSet.const k₀ : K ⟶ K) ▷ Δ[1]) ≫ (ι₁ ▷ Δ[1]))).symm)
    rw [Category.assoc, ← comp_whiskerRight_assoc ι₁, hv, ← comp_whiskerRight_assoc, comp_const]
  have e : snd K Δ[1] ≫ lift (SSet.const k₀) (𝟙 Δ[1]) = (SSet.const k₀ : K ⟶ K) ▷ Δ[1] :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [reassoc_of% e, restrictedSquare, altSliceUnder.comp_mk, altSliceUnder.comp_mk]
  exact altSliceUnder.mk_congr (congrArg (swapLast K ≫ ·) hc) _

/-- At the apex it is the edge of `j`. -/
theorem restrictedSquare_forget
    (H : IsApexedMap j ((h ▷ Δ[1]) ≫ altSlice.cylinder (vertexOf s)) (apexMark K))
    (hj : IsStrictMono j) (k₀ : K _⦋0⦌) :
    (lift (SSet.const k₀) (𝟙 Δ[1]) ≫ (ι₁ ▷ Δ[1]) ≫ restrictedSquare H hj) ≫ altSlice.forget _ =
      yonedaEquiv.symm (nerveEdge j).edge := by
  have e : restrictedSquare H hj ≫ altSlice.forget _ =
      ι₁ ≫ swapLast (K ⊗ Δ[1]) ≫ restrictApex H hj := altSliceUnder.mk_forget _ _
  rw [Category.assoc, Category.assoc, e]
  ext d x
  exact restrictApex_app_of_one H hj _ fun a => min_self _

/-- **A colimit whose legs factor through a subobject is a retract of it.** -/
theorem exists_section_of_isColimitCocone [Quasicategory (SimplicialNerve C)]
    (hh : IsColimitCocone h v) (k₀ : K _⦋0⦌)
    (H : IsApexedMap j ((h ▷ Δ[1]) ≫ altSlice.cylinder (vertexOf s)) (apexMark K))
    (hj : IsStrictMono j) :
    ∃ t : m ⟶ e, Truncated.HomotopyCategory.homMk (nerveEdge t).toTruncated ≫
      Truncated.HomotopyCategory.homMk (nerveEdge j).toTruncated = 𝟙 _ := by
  have h₁ := ι₁_restrictedSquare H hj
  have h₃ := ι₁_whiskerRight_restrictedSquare H hj hh.1 k₀
  have hw := restrictedSquare_forget H hj k₀
  have ht : (lift (SSet.const k₀) (𝟙 Δ[1]) ≫ (ι₁ ▷ Δ[1]) ≫ restrictedSquare H hj).app _
      (stdSimplex.obj₀Equiv.symm 1) = v := by
    have hΓ : ∀ Γ : K ⊗ Δ[1] ⟶ altSliceUnder (vertexOf s),
        (lift (SSet.const k₀) (𝟙 Δ[1]) ≫ Γ).app _ (stdSimplex.obj₀Equiv.symm 1) =
          (ι₁ ≫ Γ).app _ k₀ := fun Γ =>
      congrArg (fun k => Γ.app _ (k, stdSimplex.obj₀Equiv.symm 1))
        (SSet.const_app_vertex k₀ (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet) _⦋0⦌))
    rw [hΓ, ι₁_comp_assoc, h₁, hh.1]
    exact SSet.const_app_vertex v k₀
  generalize lift (SSet.const k₀) (𝟙 Δ[1]) ≫ (ι₁ ▷ Δ[1]) ≫ restrictedSquare H hj = w at *
  let a : Edge (w.app _ (stdSimplex.obj₀Equiv.symm 0)) v :=
    Edge.mk (yonedaEquiv w) (InfinityCat.δ_one_yonedaEquiv w)
      ((InfinityCat.δ_zero_yonedaEquiv w).trans ht)
  obtain ⟨t, hta⟩ := hh.exists_section h₁ (ι₀_whiskerRight_restrictedSquare H hj) (a := a)
    (h₃.trans (congrArg (snd K Δ[1] ≫ ·) (Equiv.symm_apply_apply _ w).symm))
  let p := altSlice.forget (SSet.const (vertexOf s) : Δ[0] ⟶ SimplicialNerve C)
  have ha : p.app _ a.edge = (nerveEdge j).edge :=
    (yonedaEquiv_comp w p).symm.trans ((congrArg yonedaEquiv hw).trans (Equiv.apply_symm_apply _ _))
  have hv : p.app _ v = vertexOf m :=
    (congrArg (p.app _) a.tgt_eq).symm.trans ((SSet.δ_naturality_apply p 0 a.edge).trans
      ((congrArg ((SimplicialNerve C).δ 0) ha).trans (nerveEdge j).tgt_eq))
  have hv' : p.app _ (w.app _ (stdSimplex.obj₀Equiv.symm 0)) = vertexOf e :=
    (congrArg (p.app _) a.src_eq).symm.trans ((SSet.δ_naturality_apply p 1 a.edge).trans
      ((congrArg ((SimplicialNerve C).δ 1) ha).trans (nerveEdge j).src_eq))
  obtain ⟨g, hg⟩ := exists_nerveEdge_eq ((t.map p).ofEq hv hv')
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff t a (Edge.id v)).2
    (hta.trans (Truncated.HomotopyCategory.homMk_id _).symm)
  refine ⟨g, ((TwoCells.nonempty_compStruct_iff _ _ (Edge.id (vertexOf m))).1
    ⟨(c.map p).ofEq hg.symm ha ?_⟩).trans (Truncated.HomotopyCategory.homMk_id _)⟩
  exact (SSet.σ_naturality_apply p 0 v).trans (congrArg ((SimplicialNerve C).σ 0) hv)

end CoherentNerve

end
