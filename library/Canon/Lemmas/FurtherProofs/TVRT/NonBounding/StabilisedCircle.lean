/-
The framed unit circle times a plane.
-/
import Canon.HigherFusion.GappedBoundary.FramedCircle
import Canon.Lemmas.FusionFieldTheory.Stabilisation.StrStabilisation
import Canon.Lemmas.FurtherProofs.TVRT.NonBounding.CutCircle
import Canon.Lemmas.FurtherProofs.TVRT.NonBounding.TurningAnnulus

/-!
# The unit circle, stabilised twice

The framed unit circle times a line is a 2-framed bordism, and times a plane a 3-framed one.  Its
intervals in the new directions are the unit interval, and its framing consists of the speed along
the circle and the two new directions.

## Main definitions

* `FurtherProofs.TVRT.lieCircle`: the unit circle times a plane, as a 1-morphism of the framed
  bordisms of dimension 3.

## Main results

* `FurtherProofs.TVRT.mem_lieCircle_iff`: its points, tangent vectors and the values of these.
* `FurtherProofs.TVRT.intervals_lieCircle`: its intervals.
-/

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherBord HigherBord.Torus
open FusionFieldTheory.Stabilise
open scoped ContDiff

noncomputable section

namespace FurtherProofs.TVRT

section Graph

variable {X X' : Type} {F F' : Type} {E : X → Type} {E' : X' → Type} {n d l : ℕ}
  [TopologicalSpace X] [TopologicalSpace X'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)] [TopologicalSpace (TotalSpace F' E')]
  [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']

/-- Isomorphisms of levels keep the graphs. -/
theorem graph_map_of_isIso {K K' : (Fin d → SimplexCategory)ᵒᵖ} (g : K ⟶ K') [IsIso g]
    (p : (((PBordStrGamma F E n d).obj (1 : ℕ)).obj K) _⦋l⦌) :
    ((((PBordStrGamma F E n d).obj (1 : ℕ)).map g).app (op ⦋l⦌) p).1.2 0 = p.1.2 0 := by
  have hle : ∀ {K K' : (Fin d → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
      (p : (((PBordStrGamma F E n d).obj (1 : ℕ)).obj K) _⦋l⦌),
      ((((PBordStrGamma F E n d).obj (1 : ℕ)).map g).app (op ⦋l⦌) p).1.2 0 ⊆ p.1.2 0 :=
    fun g p z hz => hz.1
  refine (hle g p).antisymm ?_
  have e : (((PBordStrGamma F E n d).obj (1 : ℕ)).map (inv g)).app (op ⦋l⦌)
      ((((PBordStrGamma F E n d).obj (1 : ℕ)).map g).app (op ⦋l⦌) p) = p := by
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id]
    rfl
  conv_lhs => rw [← e]
  exact hle _ _

/-- The graph of a stabilised bordism. -/
theorem graph_stabiliseTruncated {Φ : TotalSpace F E × ℝ → TotalSpace F' E'}
    (hΦ : IsStabilisingIso Φ) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (p : (((PBordStrGamma F E n d).obj (1 : ℕ)).obj K) _⦋l⦌) :
    ((((stabiliseTruncated n d Φ hΦ).app (1 : ℕ)).app K).app (op ⦋l⦌) p).1.2 0 =
      stabiliseGraph Φ (p.1.2 0) :=
  congrArg (stabiliseGraph Φ) (graph_map_of_isIso _ p)

end Graph

/-- The circle times a line, as a 2-framed bordism. -/
def planeCircle := (((stabiliseTruncated 1 1 (appendSpeed 1)
  (isStabilisingIso_appendSpeed 1)).app (1 : ℕ)).app (op fun _ => ⦋1⦌)).app (op ⦋0⦌) cutCircle

/-- The circle times a plane, as a 3-framed bordism. -/
def spaceCircle := (((stabiliseTruncated 2 2 (appendSpeed 2)
  (isStabilisingIso_appendSpeed 2)).app (1 : ℕ)).app _).app (op ⦋0⦌) planeCircle

/-- The level of the 1-morphisms, compared with the one with two zeros appended. -/
def levelHom : HigherFusion.arrowLevel ⟶
    (appendZeroFunctor 2 1).obj ((appendZeroFunctor 1 1).obj fun _ => ⦋1⦌) :=
  fun j => match j with
    | ⟨0, _⟩ => 𝟙 ⦋1⦌
    | ⟨1, _⟩ => 𝟙 ⦋0⦌
    | ⟨2, _⟩ => 𝟙 ⦋0⦌

/-- The comparison of the two levels is the identity in every direction. -/
instance : IsIso levelHom :=
  (isIso_pi_iff _).2 fun j => match j with
    | ⟨0, _⟩ => inferInstanceAs (IsIso (𝟙 ⦋1⦌))
    | ⟨1, _⟩ => inferInstanceAs (IsIso (𝟙 ⦋0⦌))
    | ⟨2, _⟩ => inferInstanceAs (IsIso (𝟙 ⦋0⦌))

/-- The circle times a plane at the level of the 1-morphisms. -/
def lieCircle : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op HigherFusion.arrowLevel)) _⦋0⦌ :=
  (((PBordFrGamma 3 3).obj (1 : ℕ)).map levelHom.op).app (op ⦋0⦌) spaceCircle

/-- The graph of the circle times a plane. -/
theorem graph_lieCircle : lieCircle.1.2 0 =
    stabiliseGraph (appendSpeed 2) (stabiliseGraph (appendSpeed 1) (cutCircle.1.2 0)) :=
  (graph_map_of_isIso levelHom.op spaceCircle).trans
    ((graph_stabiliseTruncated (isStabilisingIso_appendSpeed 2) _ planeCircle).trans
      (congrArg (stabiliseGraph (appendSpeed 2))
        (graph_stabiliseTruncated (isStabilisingIso_appendSpeed 1) _ cutCircle)))

/-- The points of the circle times a plane, their tangent vectors and the values of these. -/
theorem mem_lieCircle_iff (z : GraphInf (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 0) :
    z ∈ lieCircle.1.2 0 ↔ ∃ x t x' t' : ℝ, x ^ 2 + t ^ 2 = 1 ∧ x * x' + t * t' = 0 ∧
      ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ t₂ ∈ Ioo (0 : ℝ) 1, ∃ τ₁ τ₂ : ℝ,
        z = (((extendZero 1 fun _ => x, ![t, t₁, t₂], ExtSimplex.vertex 0),
          (extendZero 1 fun _ => x', ![t', τ₁, τ₂])),
            ⟨PUnit.unit, WithLp.toLp 2 ![x * t' - t * x', τ₁, τ₂]⟩) := by
  have key : ∀ x t x' t' t₁ t₂ τ₁ τ₂ : ℝ,
      stabilisePoint (appendSpeed 2) (stabilisePoint (appendSpeed 1)
        (((extendZero 1 fun _ => x, fun _ => t, ExtSimplex.vertex 0),
          (extendZero 1 fun _ => x', fun _ => t')),
            ⟨PUnit.unit, WithLp.toLp 2 fun _ => x * t' - t * x'⟩) t₁ τ₁) t₂ τ₂ =
      (((extendZero 1 fun _ => x, ![t, t₁, t₂], ExtSimplex.vertex (0 : Fin (0 + 1))),
          (extendZero 1 fun _ => x', ![t', τ₁, τ₂])),
            ⟨PUnit.unit, WithLp.toLp 2 ![x * t' - t * x', τ₁, τ₂]⟩) := by
    intro x t x' t' t₁ t₂ τ₁ τ₂
    refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext rfl ?_))
      (congrArg (fun w => (⟨PUnit.unit, w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) ?_)
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
    · ext i
      fin_cases i <;> rfl
  rw [graph_lieCircle]
  constructor
  · rintro ⟨z₀, ⟨z₁, hz₁, t₁, ht₁, τ₁, rfl⟩, t₂, ht₂, τ₂, rfl⟩
    obtain ⟨x, t, x', t', h, h', rfl⟩ := (mem_cutCircle_iff z₁).1 hz₁
    exact ⟨x, t, x', t', h, h', t₁, ht₁, t₂, ht₂, τ₁, τ₂, key ..⟩
  · rintro ⟨x, t, x', t', h, h', t₁, ht₁, t₂, ht₂, τ₁, τ₂, rfl⟩
    exact ⟨_, ⟨_, (mem_cutCircle_iff _).2 ⟨x, t, x', t', h, h', rfl⟩, t₁, ht₁, τ₁, rfl⟩,
      t₂, ht₂, τ₂, (key ..).symm⟩

/-- The intervals of the circle times a plane: `[-3, -2]` and `[2, 3]` in the first direction, the
unit interval in the other two. -/
theorem intervals_lieCircle (s : ExtSimplex 0) :
    (∀ j, (lieCircle.1.1 0).b j s = -2 ∨ (lieCircle.1.1 0).a j s = 2) ∧
      (lieCircle.1.1 1).a 0 s = 0 ∧ (lieCircle.1.1 1).b (Fin.last _) s = 1 ∧
        (lieCircle.1.1 2).a 0 s = 0 ∧ (lieCircle.1.1 2).b (Fin.last _) s = 1 := by
  have h : ∀ j : Fin 2, (cutIntervals 0).b j s = -2 ∨ (cutIntervals 0).a j s = 2 := fun j => by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact ⟨fun j => h _, rfl, rfl, rfl, rfl⟩

end FurtherProofs.TVRT
