/-
Homotopy fibres of a map over two points of its target.
-/
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Moving a homotopy fibre to another point

A family of paths with given ends extends along an injective weak equivalence of its parameters.
So two homotopy fibres of one map into a Kan complex are related by a map over the source which
takes a given point of the first to a given point of the second over the same point of the source,
and the component of a point of a homotopy fibre meets the fibre over every point joined to its
image in the source.

## Main results

* `FusionFieldTheory.exists_pathSpace_extension`: extension of a family of paths.
* `FusionFieldTheory.exists_hoFiber_rebase`: **the map of homotopy fibres.**
* `FusionFieldTheory.exists_π₀_mk_eq_of_fibration`: the points of a component over a component.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  MonoidalClosed HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

noncomputable section

namespace FusionFieldTheory

variable {A D W X Y E B : SSet.{u}}

/-- A family of paths in a Kan complex with given ends extends along an injective weak
equivalence of its parameters. -/
theorem exists_pathSpace_extension [SSet.KanComplex W] {j : A ⟶ D} [Mono j]
    (hj : HigherCat.IsWeakEquivalence j) (b₀ b₁ : D ⟶ W) (a : A ⟶ pathSpace W)
    (h₀ : a ≫ pathSpace.ev W 0 = j ≫ b₀) (h₁ : a ≫ pathSpace.ev W 1 = j ≫ b₁) :
    ∃ g : D ⟶ pathSpace W,
      j ≫ g = a ∧ g ≫ pathSpace.ev W 0 = b₀ ∧ g ≫ pathSpace.ev W 1 = b₁ := by
  have := hj.hasLiftingProperty_pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι W
  have sq : CommSq a j ((MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app W)
      (curry (boundaryOneTensorDesc b₀ b₁)) := ⟨uncurry_injective (by
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_pre,
      whisker_exchange_assoc, ← uncurry_eq, boundary_ι_whiskerRight_comp,
      whiskerLeft_boundaryOneTensorDesc, ← pathSpace.comp_ev, ← pathSpace.comp_ev, h₀, h₁])⟩
  refine ⟨sq.lift, sq.fac_left, ?_⟩
  have h := congrArg uncurry sq.fac_right
  rw [uncurry_natural_left, uncurry_curry, uncurry_pre, whisker_exchange_assoc,
    ← uncurry_eq] at h
  obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq h
  exact ⟨(pathSpace.comp_ev _ 0).trans e₀, (pathSpace.comp_ev _ 1).trans e₁⟩

/-- **The map of homotopy fibres.** The homotopy fibre over one point maps to that over another,
over the source, taking a point to a given one over the same point of the source. -/
theorem exists_hoFiber_rebase [SSet.KanComplex Y] (f : X ⟶ Y) {a b : Y _⦋0⦌}
    (z : Δ[0] ⟶ hoPullback f (SSet.const b : Δ[0] ⟶ Y))
    (z' : Δ[0] ⟶ hoPullback f (SSet.const a : Δ[0] ⟶ Y))
    (h : z ≫ hoPullback.fst _ _ = z' ≫ hoPullback.fst _ _) :
    ∃ M : hoPullback f (SSet.const b : Δ[0] ⟶ Y) ⟶ hoPullback f (SSet.const a : Δ[0] ⟶ Y),
      M ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ∧ z ≫ M = z' := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  let P := hoPullback (𝟙 Y) (SSet.const b : Δ[0] ⟶ Y)
  let π : hoPullback f (SSet.const b : Δ[0] ⟶ Y) ⟶ P := hoPullback.map f (𝟙 _) (𝟙 _) (by simp) (by simp)
  let j : Δ[0] ⟶ P := z ≫ π
  have : Mono j := SplitMono.mono ⟨SSet.stdSimplex.isTerminalObj₀.from _,
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hj : HigherCat.IsWeakEquivalence j :=
    (isWeakEquivalence_hoPullback_snd_id (SSet.const b : Δ[0] ⟶ Y)).of_comp_right
      ((SSet.stdSimplex.isTerminalObj₀.hom_ext (𝟙 _) (j ≫ hoPullback.snd _ _)) ▸
        isWeakEquivalence_id _)
  obtain ⟨g, hg, hg₀, hg₁⟩ := exists_pathSpace_extension hj (hoPullback.fst _ _)
    (SSet.const a) (z' ≫ hoPullback.path _ _)
    (by
      rw [Category.assoc, ← hoPullback.condition₀, Category.assoc, hoPullback.map_fst,
        ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ f) h.symm)
    (by
      rw [Category.assoc, ← hoPullback.condition₁, ← Category.assoc, SSet.comp_const,
        SSet.comp_const])
  refine ⟨hoPullback.mk (hoPullback.fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _) (π ≫ g)
    (by rw [Category.assoc, hg₀, hoPullback.map_fst])
    (by rw [Category.assoc, hg₁, SSet.comp_const, SSet.comp_const]), ?_, ?_⟩
  · exact hoPullback.mk_fst _ _ _ _ _
  · refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · rw [Category.assoc, hoPullback.mk_fst]
      exact h
    · rw [Category.assoc, hoPullback.mk_path, ← hg]
      exact (Category.assoc _ _ _).symm

/-- An edge of the base of a Kan fibration lifts from a point over either end, with the lift of
the other end in the component of that point. -/
theorem exists_π₀_mk_eq_of_edge (p : E ⟶ B) [Fibration p] (y : E _⦋0⦌) {x : Fin 2 → B _⦋0⦌}
    (e : SSet.Edge (x 0) (x 1)) (i j : Fin 2) (h : p.app (op ⦋0⦌) y = x i) :
    ∃ y' : E _⦋0⦌, p.app (op ⦋0⦌) y' = x j ∧ SSet.π₀.mk y = SSet.π₀.mk y' := by
  have he : ∀ k, intervalVertex k ≫ SSet.yonedaEquiv.symm e.edge = SSet.const (x k) := fun k => by
    fin_cases k
    · exact intervalVertex_zero_comp_edge e
    · exact intervalVertex_one_comp_edge e
  obtain ⟨G, hG, -, hG₀⟩ := exists_lift_cylinder_of_mono
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (p := p)
    (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (fst _ _ ≫ SSet.Subcomplex.isInitialBot.to E) i
    (SSet.const y)
    (by ext n ⟨⟨_, hx⟩, _⟩; simp at hx)
    (by rw [SSet.const_comp, ← Category.assoc, lift_snd, h]; exact (he i).symm)
    (by ext n ⟨_, hx⟩; simp at hx)
  let γ : Δ[1] ⟶ E := lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ G
  have hγ : ∀ k, intervalVertex k ≫ γ =
      lift (𝟙 Δ[0]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm k)) ≫ G := fun k => by
    rw [← Category.assoc, comp_lift, Category.comp_id]
    exact congrArg (fun t => lift t (intervalVertex k) ≫ G)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let z : Fin 2 → E _⦋0⦌ := fun k => SSet.yonedaEquiv (intervalVertex k ≫ γ)
  have hz : ∀ k, intervalVertex k ≫ γ = SSet.const (z k) := fun k =>
    (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hzi : z i = y := (congrArg SSet.yonedaEquiv ((hγ i).trans hG₀)).trans
    (SSet.yonedaEquiv_const y)
  obtain ⟨ed⟩ := (pathSpace.exists_hom_iff_nonempty_edge (z 0) (z 1)).1 ⟨pathSpace.ofHom γ,
    (pathSpace.ofHom_ev γ 0).trans (hz 0), (pathSpace.ofHom_ev γ 1).trans (hz 1)⟩
  have hcomp : ∀ k, SSet.π₀.mk (z k) = SSet.π₀.mk (z 0) := fun k => by
    fin_cases k
    exacts [rfl, (SSet.π₀.sound ed).symm]
  refine ⟨z j, ?_, ((congrArg SSet.π₀.mk hzi).symm.trans (hcomp i)).trans (hcomp j).symm⟩
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  rw [hγ, Category.assoc, hG, ← Category.assoc, lift_snd, ← SSet.yonedaEquiv_const (x j)]
  exact congrArg SSet.yonedaEquiv (he j)

/-- Along a Kan fibration every point in the component of the image of `y` is the image of a
point in the component of `y`. -/
theorem exists_π₀_mk_eq_of_fibration (p : E ⟶ B) [Fibration p] (y : E _⦋0⦌) {x : B _⦋0⦌}
    (h : SSet.π₀.mk (p.app (op ⦋0⦌) y) = SSet.π₀.mk x) :
    ∃ y' : E _⦋0⦌, p.app (op ⦋0⦌) y' = x ∧ SSet.π₀.mk y = SSet.π₀.mk y' := by
  suffices H : ∀ a b : B _⦋0⦌, Relation.EqvGen SSet.π₀Rel a b →
      ((∃ z, p.app (op ⦋0⦌) z = a ∧ SSet.π₀.mk y = SSet.π₀.mk z) ↔
        ∃ z, p.app (op ⦋0⦌) z = b ∧ SSet.π₀.mk y = SSet.π₀.mk z) from
    (H _ _ ((SSet.π₀.mk_eq_mk_iff _ _).1 h)).1 ⟨y, rfl, rfl⟩
  intro a b hab
  induction hab with
  | rel a b e =>
    obtain ⟨e⟩ := e
    constructor
    · rintro ⟨z, hz, hyz⟩
      obtain ⟨z', hz', hzz'⟩ := exists_π₀_mk_eq_of_edge p z (x := ![a, b]) e 0 1 hz
      exact ⟨z', hz', hyz.trans hzz'⟩
    · rintro ⟨z, hz, hyz⟩
      obtain ⟨z', hz', hzz'⟩ := exists_π₀_mk_eq_of_edge p z (x := ![a, b]) e 1 0 hz
      exact ⟨z', hz', hyz.trans hzz'⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end FusionFieldTheory
