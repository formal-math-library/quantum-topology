import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Edges whose initial horns fill are universal arrows

Let `P` be a set of objects of a quasicategory `X` and `e : c ⟶ d` an edge with `d` in `P`.  If
every horn at the vertex `0` on `e` with all other vertices in `P` has a filler, then `e` is a
universal arrow from `c` to the full subcategory on `P`.  In the part of `X × Δ[1]` whose objects
at the end `1` lie in `P`, the edge `e` is coCartesian over `Δ[1]`, so cylinders extend along it.

See more: Lurie, *Higher topos theory*, Proposition 5.2.7.8.

## Main definitions and results

* `FurtherNotions.DerivedReflection.FillsInitialHorns P e`: the condition on the edge.
* `FurtherNotions.DerivedReflection.FillsInitialHorns.isUniversalArrow`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FurtherNotions.DerivedReflection

variable {X : SSet.{u}} {P : Set (X _⦋0⦌)}

/-- Every horn at the vertex `0` on the edge `e` whose other vertices lie in `P` has a filler. -/
def FillsInitialHorns (P : Set (X _⦋0⦌)) (e : X _⦋1⦌) : Prop :=
  ∀ (n : ℕ) (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X), σ.app _ (hornInitialEdge n) = e →
    (∀ v : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌, v.1 ≠ stdSimplex.obj₀Equiv.symm 0 → σ.app _ v ∈ P) →
      ∃ τ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ τ = σ

/-- The part of the cylinder on `X` whose objects at the end `1` lie in `P`. -/
def cylinderPart (P : Set (X _⦋0⦌)) : (X ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  InfinityCat.fullSubcomplex (X ⊗ Δ[1]) {z | z.2 = stdSimplex.obj₀Equiv.symm 0 ∨ z.1 ∈ P}

/-- The part of the cylinder is an inner fibration over the interval. -/
instance innerFibration_cylinderPart [Quasicategory X] :
    InnerFibration ((cylinderPart P).ι ≫ snd X Δ[1]) := by
  have h := (quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from X)
    stdSimplex.isTerminalObj₀).1 inferInstance
  have : InnerFibration (cylinderPart P).ι := innerFibration_fullSubcomplex_ι _
  exact ⟨MorphismProperty.comp_mem innerFibrations.{u} _ _ (mem_innerFibrations _)
    (innerFibrations.of_isPullback (IsPullback.of_is_product
      (tensorProductIsBinaryProduct X Δ[1]) stdSimplex.isTerminalObj₀) h.mem)⟩

/-- A map to the cylinder that sends all objects into the part does so for all simplices. -/
theorem range_le_cylinderPart {Y : SSet.{u}} (f : Y ⟶ X ⊗ Δ[1])
    (h : ∀ y : Y _⦋0⦌, (f.app _ y).2 = stdSimplex.obj₀Equiv.symm 0 ∨ (f.app _ y).1 ∈ P) :
    Subcomplex.range f ≤ cylinderPart P :=
  range_le_fullSubcomplex f h

/-- Over the interval the edge is coCartesian in the part of the cylinder. -/
theorem FillsInitialHorns.isCoCartesianEdge {e : X _⦋1⦌} (he : FillsInitialHorns P e)
    {z : (cylinderPart P : SSet.{u}) _⦋1⦌} (hz : z.1 = (e, SSet.yonedaEquiv (𝟙 Δ[1]))) :
    IsCoCartesianEdge ((cylinderPart P).ι ≫ snd X Δ[1]) z := by
  intro n σ τ hστ hσ
  obtain ⟨t, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  have hval : ∀ {d : SimplexCategoryᵒᵖ} (x : (Λ[n + 2, 0] : SSet.{u}).obj d) i,
      stdSimplex.asOrderHom (σ.app d x).1.2 i =
        stdSimplex.asOrderHom t (stdSimplex.asOrderHom x.1 i) := fun {d} x i =>
    congrArg (fun f : (Λ[n + 2, 0] : SSet.{u}) ⟶ Δ[1] => stdSimplex.asOrderHom (f.app d x) i) hστ
  have h1 : stdSimplex.asOrderHom t 1 = 1 := by
    have h := hval (hornInitialEdge n) 1
    rw [hσ, hz] at h
    exact h.symm
  obtain ⟨ρ, hρ⟩ := he n (σ ≫ (cylinderPart P).ι ≫ fst _ _)
    ((congrArg (fun x => x.1.1) hσ).trans (congrArg Prod.fst hz)) fun v hv =>
      ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ v).2).resolve_left fun h0 => by
        have h : (0 : Fin 2) = stdSimplex.asOrderHom t (stdSimplex.asOrderHom v.1 0) := by
          rw [← hval v 0, h0]
          rfl
        have hi : stdSimplex.asOrderHom v.1 0 ≠ 0 := fun hi => hv (SSet.stdSimplex.ext _ _ fun i => by
          obtain rfl := Fin.fin_one_eq_zero i
          exact hi)
        have := (stdSimplex.asOrderHom t).monotone (Fin.one_le_of_ne_zero hi)
        rw [h1, ← h] at this
        exact absurd this (by decide)
  have hm : Subcomplex.range (lift ρ (SSet.yonedaEquiv.symm t)) ≤ cylinderPart P :=
    range_le_cylinderPart _ fun y => by
      have hy : y ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        simp [horn_obj_eq_univ]
      have e : (lift ρ (SSet.yonedaEquiv.symm t)).app _ y = (σ.app _ ⟨y, hy⟩).1 := Prod.ext
        (congrArg (fun f : (Λ[n + 2, 0] : SSet.{u}) ⟶ X => f.app _ ⟨y, hy⟩) hρ)
        (congrArg (fun f : (Λ[n + 2, 0] : SSet.{u}) ⟶ Δ[1] => f.app _ ⟨y, hy⟩) hστ).symm
      rw [e]
      exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨y, hy⟩).2
  refine ⟨Subcomplex.lift (lift ρ (SSet.yonedaEquiv.symm t)) hm, ?_, ?_⟩
  · rw [← cancel_mono (cylinderPart P).ι, Category.assoc, Subcomplex.lift_ι, comp_lift, hρ, ← hστ]
    exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)
  · rw [← Category.assoc, Subcomplex.lift_ι, lift_snd]

/-- **Initial horns detect universal arrows.**  If every horn at the vertex `0` on `e` with all
other vertices in `P` fills, then `e` is a universal arrow to the full subcategory on `P`. -/
theorem FillsInitialHorns.isUniversalArrow [Quasicategory X] {c : X _⦋0⦌}
    {d : (InfinityCat.fullSubcomplex X P : SSet.{u}) _⦋0⦌}
    {e : Edge c ((InfinityCat.fullSubcomplex X P).ι.app _ d)} (he : FillsInitialHorns P e.edge) :
    IsUniversalArrow (InfinityCat.fullSubcomplex X P).ι e := by
  have := quasicategory_fullSubcomplex P
  refine underObjects.isUniversalArrow_of_isStronglyInitial fun n σ hσ => ?_
  obtain ⟨h₀, h₁⟩ := underObjects.homotopy_ends σ
  have hedge : (underObjects.homotopy σ).app _ ((SSet.const (boundaryVertex n 0) :
      Δ[1] ⟶ (∂Δ[n + 1] : SSet.{u})).app _ (SSet.yonedaEquiv (𝟙 Δ[1])),
        SSet.yonedaEquiv (𝟙 Δ[1])) = e.edge := by
    have h := underObjects.homotopy_comp (SSet.const (boundaryVertex n 0) : Δ[1] ⟶ _) σ
    rw [const_comp, hσ, underObjects.homotopy_const_ofEdge] at h
    refine (congrArg (fun f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X =>
      f.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), SSet.yonedaEquiv (𝟙 Δ[1]))) h).symm.trans ?_
    exact SSet.yonedaEquiv.apply_symm_apply e.edge
  let z₀ : (cylinderPart P : SSet.{u}) _⦋0⦌ :=
    ⟨(c, stdSimplex.obj₀Equiv.symm 0), (vertex_mem_fullSubcomplex_iff _).2 (Or.inl rfl)⟩
  let g : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ (cylinderPart P : SSet.{u}) :=
    Subcomplex.lift (lift (lift (snd _ _) (fst _ _) ≫ underObjects.homotopy σ) (fst _ _))
      (range_le_cylinderPart _ fun ⟨t, b⟩ => by
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
        fin_cases i
        · exact Or.inl rfl
        · have h : (ι₁ ≫ underObjects.homotopy σ).app _ b ∈ P := by
            rw [h₁]
            exact (vertex_mem_fullSubcomplex_iff _).1 ((σ ≫ underObjects.base _ _).app _ b).2
          exact Or.inr h)
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_homotopy_zero
    (p := (cylinderPart P).ι ≫ snd X Δ[1]) ∂Δ[n + 1] (fun b => by simp [boundary_obj_eq_univ]) g
    (SSet.const z₀) (fst _ _)
    ((cancel_mono (cylinderPart P).ι).1 (CartesianMonoidalCategory.hom_ext _ _ (by
      ext d b
      exact congrArg (fun f : (∂Δ[n + 1] : SSet.{u}) ⟶ X => f.app d b) h₀) rfl))
    (by rw [← Category.assoc, Subcomplex.lift_ι, lift_snd, whiskerLeft_fst])
    (by rw [const_comp, lift_fst]; rfl)
    (fun m b _ hb => he.isCoCartesianEdge (Prod.ext (by
      have hv : (⟨_, by simp [boundary_obj_eq_univ]⟩ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) =
        boundaryVertex n 0 := Subtype.ext (map_const_zero_eq b hb)
      rw [hv]
      exact hedge) rfl))
  let G : Δ[n + 1] ⊗ Δ[1] ⟶ X := lift (snd _ _) (fst _ _) ≫ l ≫ (cylinderPart P).ι ≫ fst _ _
  have hG : ∂Δ[n + 1].ι ▷ Δ[1] ≫ G = underObjects.homotopy σ := by
    ext d ⟨b, t⟩
    exact congrArg (fun f : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ (cylinderPart P : SSet.{u}) =>
      (f.app d (t, b)).1.1) hl₁
  have hG₀ : ι₀ ≫ G = SSet.const c := by
    ext d b
    exact congrArg (fun f : (Δ[n + 1] : SSet.{u}) ⟶ (cylinderPart P : SSet.{u}) =>
      (f.app d b).1.1) hl₂
  have hG₁ : Subcomplex.range (ι₁ ≫ G) ≤ InfinityCat.fullSubcomplex X P :=
    range_le_fullSubcomplex _ fun y => by
      have hy : y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        simp [boundary_obj_eq_univ]
      have h : (ι₁ ≫ underObjects.homotopy σ).app _ ⟨y, hy⟩ ∈ P := by
        rw [h₁]
        exact (vertex_mem_fullSubcomplex_iff _).1 ((σ ≫ underObjects.base _ _).app _ ⟨y, hy⟩).2
      rw [← hG] at h
      exact h
  refine ⟨underObjects.mk (Subcomplex.lift (ι₁ ≫ G) hG₁) G hG₀ (Subcomplex.lift_ι _ _).symm,
    underObjects.hom_ext ?_ ?_⟩
  · rw [Category.assoc, underObjects.mk_base, ← cancel_mono (InfinityCat.fullSubcomplex X P).ι,
      ← h₁, Category.assoc, Subcomplex.lift_ι, ← hG, ι₁_comp_assoc]
  · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, hG]

end FurtherNotions.DerivedReflection
