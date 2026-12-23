import Canon.Lemmas.InfinityCat.CoherentEquivalence
import Canon.Lemmas.SSet.BoundaryLifting
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Homotopy coCartesian morphisms by lifting against boundaries

Let `G` be a functor, constant on edges, out of a simplicial category whose mapping objects are
Kan complexes, and let `e : X ⟶ Y` be a morphism.  If composition with `e`, from the simplices
over a morphism `β` to those over `G e ≫ β`, lifts against the boundary inclusions of the
simplices, then `e` is homotopy coCartesian for `G`: the homotopy given on a subcomplex extends
because the mapping object out of `X` is a Kan complex, and its end lifts because a map that
lifts against boundaries lifts against every monomorphism.

* `CoherentNerve.liftsUpToHomotopy_of_boundary_lift`
* `CoherentNerve.isHomotopyCoCartesian_of_boundary_lift`
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet MonoidalCategory

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {D : Type w} [Category D]

/-- The simplices of a mapping object over a morphism, as a subcomplex. -/
def overComplex (G : C ⥤ D) {X Y : C} (γ : G.obj X ⟶ G.obj Y) : (sHom X Y).Subcomplex where
  obj _ := {x | Over G γ x}
  map θ _ hx := hx.map θ

/-- Composition with a morphism lifts up to homotopy over `β` against the subsets of `K` when it
lifts against boundary inclusions over `β` in the dimensions of the nondegenerate simplices of
`K`, and the mapping object out of its source is a Kan complex. -/
theorem liftsUpToHomotopy_of_boundary_lift (G : C ⥤ D) (hG : IsConstantOnEdges G) {X Y Z : C}
    (e : X ⟶ Y) (β : G.obj Y ⟶ G.obj Z) [KanComplex (sHom X Z)] (K : SSet.{v})
    (hlift : ∀ (n : ℕ), (K.nonDegenerate n).Nonempty → ∀ (g : (∂Δ[n] : SSet.{v}) ⟶ sHom Y Z)
      (σ : Δ[n] ⟶ sHom X Z), (∀ d s, Over G β (g.app d s)) →
      (∀ d s, Over G (G.map e ≫ β) (σ.app d s)) → g ≫ sPrecomp e Z = ∂Δ[n].ι ≫ σ →
        ∃ τ : Δ[n] ⟶ sHom Y Z, ∂Δ[n].ι ≫ τ = g ∧ τ ≫ sPrecomp e Z = σ ∧
          ∀ d s, Over G β (τ.app d s)) :
    LiftsUpToHomotopy G e β K := by
  intro S a b₀ bS ha hb₀ hbS h0 h1
  have hfst₀ : ι₀ ≫ CartesianMonoidalCategory.fst (sHom X Z) Δ[1] = 𝟙 _ := rfl
  have hfst₁ : ι₁ ≫ CartesianMonoidalCategory.fst (sHom X Z) Δ[1] = 𝟙 _ ≫ 𝟙 _ := rfl
  obtain ⟨z, b, hz, hb0, hbS', hb1⟩ := InfinityCat.exists_extension_of_homotopyEquiv
    (𝟙 (sHom X Z)) (𝟙 (sHom X Z)) _ hfst₀ hfst₁ _ hfst₀ hfst₁ S (ι₁ ≫ bS) b₀ bS h0
    (Category.comp_id _).symm
  rw [Category.comp_id] at hb1
  have hzo : ∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d), Over G (G.map e ≫ β) (z.app d k) := by
    intro d k
    refine (over_iff_vertices G _ _).2 fun i => (over_zero_iff G _ _).2 ?_
    rw [← NatTrans.naturality_apply z]
    have h := hG (yonedaEquiv (CartesianMonoidalCategory.lift
      (SSet.const (K.map (SimplexCategory.const ⦋0⦌ d.unop i).op k)) (𝟙 Δ[1]) ≫ b))
    rw [InfinityCat.δ_one_component, InfinityCat.δ_zero_component, hb0, hb1] at h
    exact h.symm.trans ((over_zero_iff G _ _).1 (hb₀ _ _))
  let p : (overComplex G β : SSet.{v}) ⟶ (overComplex G (G.map e ≫ β) : SSet.{v}) :=
    Subcomplex.lift ((overComplex G β).ι ≫ sPrecomp e Z) (by
      rintro d _ ⟨s, rfl⟩
      exact (over_constSimplex G e d).sComp s.2)
  have hp : ∀ (n : ℕ), (K.nonDegenerate n).Nonempty → HasLiftingProperty ∂Δ[n].ι p := by
    refine fun n hn => ⟨fun {g σ} sq => ?_⟩
    obtain ⟨τ, hτg, hτσ, hτo⟩ := hlift n hn (g ≫ (overComplex G β).ι)
      (σ ≫ (overComplex G (G.map e ≫ β)).ι) (fun d s => (g.app d s).2)
      (fun d s => (σ.app d s).2) (congrArg (· ≫ (overComplex G (G.map e ≫ β)).ι) sq.w)
    refine ⟨⟨{ l := Subcomplex.lift τ (by rintro d _ ⟨s, rfl⟩; exact hτo d s)
               fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [← cancel_mono (overComplex G β).ι]
      exact hτg
    · rw [← cancel_mono (overComplex G (G.map e ≫ β)).ι]
      exact hτσ
  have sq : CommSq (Subcomplex.lift a (by rintro d _ ⟨s, rfl⟩; exact ha d s)) S.ι p
      (Subcomplex.lift z (by rintro d _ ⟨s, rfl⟩; exact hzo d s)) := by
    constructor
    rw [← cancel_mono (overComplex G (G.map e ≫ β)).ι]
    refine Eq.trans ?_ hz.symm
    ext d s
    exact (h1 d s).symm
  obtain ⟨F, hF, hFp⟩ := SSet.exists_lift_of_nonDegenerate p S _ _ sq.w fun n b hb _ g hg => by
    have := hp n ⟨b, hb⟩
    have sq' : CommSq g ∂Δ[n].ι p (yonedaEquiv.symm b ≫ _) := ⟨hg⟩
    exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  refine ⟨F ≫ (overComplex G β).ι, b, fun d k => (F.app d k).2, ?_, hb0, hbS',
    fun d k => ?_⟩
  · rw [← Category.assoc, hF]
    rfl
  · exact (congrArg (fun φ : K ⟶ sHom X Z => φ.app d k) hb1).trans
      (congrArg (fun φ : K ⟶ (overComplex G (G.map e ≫ β) : SSet.{v}) => (φ.app d k).1)
        hFp).symm

/-- A morphism whose composition lifts against boundary inclusions over every morphism is
homotopy coCartesian, when the mapping objects out of its source are Kan complexes. -/
theorem isHomotopyCoCartesian_of_boundary_lift (G : C ⥤ D) (hG : IsConstantOnEdges G) {X Y : C}
    (e : X ⟶ Y) [∀ Z, KanComplex (sHom X Z)]
    (hlift : ∀ (Z : C) (β : G.obj Y ⟶ G.obj Z) (n : ℕ) (g : (∂Δ[n] : SSet.{v}) ⟶ sHom Y Z)
      (σ : Δ[n] ⟶ sHom X Z), (∀ d s, Over G β (g.app d s)) →
      (∀ d s, Over G (G.map e ≫ β) (σ.app d s)) → g ≫ sPrecomp e Z = ∂Δ[n].ι ≫ σ →
        ∃ τ : Δ[n] ⟶ sHom Y Z, ∂Δ[n].ι ≫ τ = g ∧ τ ≫ sPrecomp e Z = σ ∧
          ∀ d s, Over G β (τ.app d s)) :
    IsHomotopyCoCartesian G e :=
  fun Z β K => liftsUpToHomotopy_of_boundary_lift G hG e β K fun n _ => hlift Z β n

end CoherentNerve
