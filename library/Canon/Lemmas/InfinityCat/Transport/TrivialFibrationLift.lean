import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.SSet.CompactIso
import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# Cylinders, comma objects and mapping spaces along a trivial fibration

A cylinder whose ends and whose restriction to a simplicial subset lift along a trivial fibration
lifts.  So a trivial fibration induces trivial fibrations of comma objects over one product and
of mapping spaces.

## Main results

* `InfinityCat.exists_cylinder_lift_of_trivialFibrations`
* `InfinityCat.trivialFibrations_commaMap`, `InfinityCat.trivialFibrations_homSpaceCongrHom`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {X Y B E F : SSet.{u}} {π : X ⟶ Y}

/-- A cylinder lifts along a trivial fibration with given ends and given restriction to a
simplicial subset. -/
theorem exists_cylinder_lift_of_trivialFibrations (hπ : trivialFibrations π) (S : B.Subcomplex)
    (G : (S : SSet.{u}) ⊗ Δ[1] ⟶ X) (g₀ g₁ : B ⟶ X) (H : B ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ G = S.ι ≫ g₀) (h₁ : ι₁ ≫ G = S.ι ≫ g₁) (hG : G ≫ π = (S.ι ▷ Δ[1]) ≫ H)
    (hg₀ : g₀ ≫ π = ι₀ ≫ H) (hg₁ : g₁ ≫ π = ι₁ ≫ H) :
    ∃ L : B ⊗ Δ[1] ⟶ X, L ≫ π = H ∧ ι₀ ≫ L = g₀ ∧ ι₁ ≫ L = g₁ ∧ (S.ι ▷ Δ[1]) ≫ L = G := by
  obtain ⟨f, hf₀, hf₁, hfS⟩ := exists_glueEnds S G g₀ g₁ h₀ h₁
  have := hπ (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have hcomm : f ≫ π = (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι ≫ H := by
    ext d y
    obtain ⟨⟨b, t⟩, hy⟩ := y
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with ht | hb
    · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · exact (congrArg (π.app d) (hf₀ d _ rfl)).trans
          (congrArg (fun φ : B ⟶ Y ↦ φ.app d b) hg₀)
      · exact (congrArg (π.app d) (hf₁ d _ rfl)).trans
          (congrArg (fun φ : B ⟶ Y ↦ φ.app d b) hg₁)
    · exact (congrArg (π.app d) (hfS d _ hb)).trans
        (congrArg (fun φ ↦ φ.app d (⟨b, hb⟩, t)) hG)
  have sq : CommSq f (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι π H := ⟨hcomm⟩
  refine ⟨sq.lift, sq.fac_right, ?_, ?_, ?_⟩
  · ext d b
    exact (congrArg (fun φ ↦ φ.app d ⟨(b, endSimplex d 0), (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))⟩)
        sq.fac_left).trans (hf₀ d _ rfl)
  · ext d b
    exact (congrArg (fun φ ↦ φ.app d ⟨(b, endSimplex d 1), (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))⟩)
        sq.fac_left).trans (hf₁ d _ rfl)
  · ext d ⟨b, t⟩
    exact (congrArg (fun φ ↦ φ.app d ⟨(b.1, t), (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inr b.2)⟩) sq.fac_left).trans (hfS d _ b.2)

/-- A cocone lifts along a trivial fibration over a lift of its diagram, to every vertex over its
apex. -/
theorem exists_cocone_lift_of_trivialFibrations (hπ : trivialFibrations π) {p : B ⟶ X}
    {h : B ⊗ Δ[1] ⟶ Y} {x : X _⦋0⦌} (hp : ι₀ ≫ h = p ≫ π) (hy : ι₁ ≫ h = const (π.app _ x)) :
    ∃ h' : B ⊗ Δ[1] ⟶ X, ι₀ ≫ h' = p ∧ ι₁ ≫ h' = const x ∧ h' ≫ π = h := by
  obtain ⟨L, hL, hL₀, hL₁, -⟩ := exists_cylinder_lift_of_trivialFibrations hπ (⊥ : B.Subcomplex)
    (fst _ _ ≫ (⊥ : B.Subcomplex).ι ≫ p) p (const x) h (by rw [ι₀_fst_assoc])
    (by
      ext d b
      exact absurd b.2 (by simp))
    (by
      ext d b
      exact absurd b.1.2 (by simp)) hp.symm (by rw [const_comp, hy])
  exact ⟨L, hL₀, hL₁, hL⟩

/-- The cylinder of the image of a map to a comma object. -/
theorem commaCylinder_comp_commaMap (f : X ⟶ Y) {p : E ⟶ X} {q : F ⟶ X}
    (g : B ⟶ comma p q) : commaCylinder (g ≫ commaMap f p q) = commaCylinder g ≫ f := by
  rw [commaCylinder, commaCylinder, Category.assoc _ _ f, ← uncurry_natural_right]
  congr 2
  exact (Category.assoc _ _ _).trans ((g ≫= Limits.pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm)

/-- A trivial fibration induces trivial fibrations of comma objects over the product of the
sources. -/
theorem trivialFibrations_commaMap (hπ : trivialFibrations π) (p : E ⟶ X) (q : F ⟶ X) :
    trivialFibrations (commaMap π p q) := by
  change (MorphismProperty.monomorphisms SSet.{u}).rlp _
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {g τ} sq ↦ ?_⟩
  let e := τ ≫ comma.toProd (p ≫ π) (q ≫ π)
  have he : g ≫ comma.toProd p q = ∂Δ[n].ι ≫ e := by
    rw [← commaMap_toProd π p q, reassoc_of% sq.w]
  obtain ⟨L, hL, hL₀, hL₁, hLA⟩ := exists_cylinder_lift_of_trivialFibrations hπ
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) (commaCylinder g) (e ≫ fst E F ≫ p)
    (e ≫ snd E F ≫ q) (commaCylinder τ)
    (by rw [ι₀_commaCylinder, reassoc_of% he])
    (by rw [ι₁_commaCylinder, reassoc_of% he])
    (by rw [← commaCylinder_comp_commaMap, sq.w, commaCylinder_comp])
    (by simp only [ι₀_commaCylinder, Category.assoc, e])
    (by simp only [ι₁_commaCylinder, Category.assoc, e])
  obtain ⟨l, hl, hl'⟩ := exists_commaCylinder_eq (p := p) (q := q) e L hL₀ hL₁
  refine ⟨⟨⟨l, comma_hom_ext ?_ ?_, comma_hom_ext ?_ ?_⟩⟩⟩
  · rw [commaCylinder_comp, hl, hLA]
  · rw [Category.assoc, hl', he]
  · rw [commaCylinder_comp_commaMap, hl, hL]
  · rw [Category.assoc, commaMap_toProd, hl']

/-- The cylinder of the image of a map to a mapping space. -/
theorem homSpaceCylinder_comp_congrHom (f : X ⟶ Y) {a b : X _⦋0⦌}
    (g : B ⟶ homSpace X a b) :
    homSpaceCylinder (g ≫ homSpaceCongrHom f a b) = homSpaceCylinder g ≫ f := by
  rw [homSpaceCylinder, homSpaceCylinder, ← uncurry_natural_right]
  congr 1
  exact (Category.assoc _ _ _).trans ((g ≫= Limits.pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm)

/-- A trivial fibration induces trivial fibrations of mapping spaces. -/
theorem trivialFibrations_homSpaceCongrHom (hπ : trivialFibrations π) (a b : X _⦋0⦌) :
    trivialFibrations (homSpaceCongrHom π a b) := by
  change (MorphismProperty.monomorphisms SSet.{u}).rlp _
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {g τ} sq ↦ ?_⟩
  have hτ₀ : (ι₀ : (Δ[n] : SSet.{u}) ⟶ _) ≫ (β_ _ _).hom ≫ homSpaceCylinder τ =
      const (π.app _ a) := by
    rw [← lift_const_zero_homSpaceCylinder τ, ← Category.assoc]
    rfl
  have hτ₁ : (ι₁ : (Δ[n] : SSet.{u}) ⟶ _) ≫ (β_ _ _).hom ≫ homSpaceCylinder τ =
      const (π.app _ b) := by
    rw [← lift_const_one_homSpaceCylinder τ, ← Category.assoc]
    rfl
  obtain ⟨L, hL, hL₀, hL₁, hLA⟩ := exists_cylinder_lift_of_trivialFibrations hπ
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) ((β_ _ _).hom ≫ homSpaceCylinder g) (const a) (const b)
    ((β_ _ _).hom ≫ homSpaceCylinder τ)
    (by rw [comp_const, ← lift_const_zero_homSpaceCylinder g, ← Category.assoc]; rfl)
    (by rw [comp_const, ← lift_const_one_homSpaceCylinder g, ← Category.assoc]; rfl)
    (by
      rw [Category.assoc, ← homSpaceCylinder_comp_congrHom, sq.w, homSpaceCylinder_comp,
        ← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_left])
    (by rw [const_comp, hτ₀]) (by rw [const_comp, hτ₁])
  obtain ⟨l, hl⟩ := exists_homSpaceCylinder_eq (x := a) (y := b) ((β_ _ _).hom ≫ L)
    (by rw [← hL₀, ← Category.assoc]; rfl) (by rw [← hL₁, ← Category.assoc]; rfl)
  refine ⟨⟨⟨l, homSpaceCylinder_injective ?_, homSpaceCylinder_injective ?_⟩⟩⟩
  · rw [homSpaceCylinder_comp, hl, ← Category.assoc, BraidedCategory.braiding_naturality_right,
      Category.assoc, hLA, SymmetricCategory.symmetry_assoc]
  · rw [homSpaceCylinder_comp_congrHom, hl, Category.assoc, hL,
      SymmetricCategory.symmetry_assoc]

end InfinityCat
