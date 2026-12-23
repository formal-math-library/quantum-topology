/-
The classes on the space of the fixed maps to a toric threefold that enter the virtual localisation
formula.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.MarkFibre
import Canon.Lemmas.GromovWitten.ToricMaps.ClassFibres
import Canon.Lemmas.GromovWitten.ToricMaps.FixedEvaluation
import Canon.Lemmas.GromovWitten.ToricMaps.FixedPullback
import Canon.Lemmas.GromovWitten.ToricMaps.MarkClasses
import Canon.Lemmas.GromovWitten.ToricMaps.RenumberedNormal
import Canon.Lemmas.GromovWitten.ToricMaps.UnmovedObstructions

/-!
# Classes on the space of the fixed maps to a toric threefold

The stable maps to a toric threefold that the torus fixes are glued from the curves at the vertices
of their graphs.  A class on the space of these maps is given by its pullbacks along the gluing
maps.  In this way we define the virtual class, the Euler class of the virtual normal bundle, the
cotangent line classes and the classes that are pulled back by the evaluation maps: each is the only
class that is, for every graph, the Euler class of the bundle with the right fibres.

## Main definitions

* `GromovWitten.ToricMaps.FixedSpace.virtualClass`: the virtual class.
* `GromovWitten.ToricMaps.FixedSpace.normalClass`: the Euler class of the virtual normal bundle.
* `GromovWitten.ToricMaps.FixedSpace.psi`: the cotangent line classes.
* `GromovWitten.ToricMaps.FixedSpace.ev`: the pullbacks along the evaluation maps.

## Main results

* `GromovWitten.ToricMaps.FixedSpace.virtualClass_eq_one`
* `GromovWitten.ToricMaps.FixedSpace.isUnit_normalClass`
* `GromovWitten.ToricMaps.FixedSpace.pullback_glue_integrand`: the integrand of the virtual
  localisation formula.
-/

open Finset FurtherNotions StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.ToricMaps

open CurveGraph (automorphisms hasBundle_tangentLine movingDeformations tangentLine)
open FixedMaps (TorusBundle)
open ToricTriangulation.MapGraph (IsRenumbering exists_normalClass)

variable {X : ToricTriangulation} {g n : ℕ} {β : ℤ × ℤ →₀ ℤ}

namespace NumberedGraph

variable (Γ : NumberedGraph X g n β)

instance : Nonempty (Fin Γ.a) :=
  ⟨⟨0, Γ.pos⟩⟩

/-- All curves at the vertices of a numbered graph occur in the fixed maps. -/
theorem isFull_joinedCurves : Γ.graph.joinedCurves.IsFull :=
  CurveGraph.isFull_joinedCurves Γ.isConnected Γ.exists_slotVertex_eq (by simpa using Γ.genus_eq)

instance : Nonempty Γ.Space :=
  ⟨fun v => (nonempty_moduli (Γ.graph.two_lt_numPoints v)).some⟩

end NumberedGraph

namespace FixedSpace

/-- New numbers of a graph do not matter for the pullback of a class. -/
theorem pullback_pullback_glue {Γ Γ' : NumberedGraph X g n β}
    {ρ : CurveGraph.Renumbering (Fin Γ.a) (Fin Γ.e) (Fin Γ'.a) (Fin Γ'.e)}
    (h : IsRenumbering ρ Γ.graph Γ'.graph) (x : ComplexCohomology (FixedSpace X g n β)) :
    ComplexCohomology.pullback (h.homeomorph : C(_, _)) (ComplexCohomology.pullback Γ'.glue x) =
      ComplexCohomology.pullback Γ.glue x :=
  (AlgebraicTopology.singularCohomologyRingMap_map ℂ _ _ x).trans
    (congrArg (ComplexCohomology.pullback · x) (ContinuousMap.ext fun _ =>
      (NumberedGraph.glue_eq_glue_iff.2 ⟨_, h, rfl⟩).symm))

/-- A class on the space of fixed maps is determined by its pullbacks. -/
theorem ext_pullback {x y : ComplexCohomology (FixedSpace X g n β)}
    (h : ∀ Γ : NumberedGraph X g n β, ComplexCohomology.pullback Γ.glue x =
      ComplexCohomology.pullback Γ.glue y) : x = y :=
  (existsUnique_pullback_glue fun _ _ _ hρ => pullback_pullback_glue hρ y).unique h fun _ => rfl

/-- A class on the space of fixed maps is invertible if its pullbacks are. -/
theorem isUnit_of_pullback {x : ComplexCohomology (FixedSpace X g n β)}
    (h : ∀ Γ : NumberedGraph X g n β, IsUnit (ComplexCohomology.pullback Γ.glue x)) : IsUnit x := by
  obtain ⟨y, hy, -⟩ := existsUnique_pullback_glue
    (c := fun Γ => Ring.inverse (ComplexCohomology.pullback Γ.glue x)) fun Γ Γ' ρ hρ => by
      refine left_inv_eq_right_inv (a := ComplexCohomology.pullback Γ.glue x) ?_
        (Ring.mul_inverse_cancel _ (h Γ))
      rw [← pullback_pullback_glue hρ, ← map_mul, Ring.inverse_mul_cancel _ (h Γ'), map_one]
  refine ⟨⟨x, y, ext_pullback fun Γ => ?_, ext_pullback fun Γ => ?_⟩, rfl⟩
  · rw [map_mul, map_one, hy, Ring.mul_inverse_cancel _ (h Γ)]
  · rw [map_mul, map_one, hy, Ring.inverse_mul_cancel _ (h Γ)]

/-- The pullback of an inverse. -/
theorem pullback_glue_inverse {x : ComplexCohomology (FixedSpace X g n β)} (hx : IsUnit x)
    {Γ : NumberedGraph X g n β} {y : evenRing Γ.Space} (hy : IsUnit y)
    (h : ComplexCohomology.pullback Γ.glue x = y.1) :
    ComplexCohomology.pullback Γ.glue (Ring.inverse x) = (Ring.inverse y).1 := by
  refine left_inv_eq_right_inv (a := y.1) ?_ (congrArg Subtype.val (Ring.mul_inverse_cancel _ hy))
  rw [← h, ← map_mul, Ring.inverse_mul_cancel _ hx, map_one]

variable {u : Fin 3 → ℂ} (hu : X.IsGeneric u)

include hu in
/-- There is exactly one class on the space of fixed maps that is, on the maps with one graph, the
Euler class of the part of `H¹(C, f^*TX)` that the torus does not move. -/
theorem existsUnique_virtualClass : ∃! x : ComplexCohomology (FixedSpace X g n β),
    ∀ (Γ : NumberedGraph X g n β) (B : TorusBundle Γ.graph.genus Γ.graph.numPoints),
      (Γ.graph.obstructions Γ.isConnected u).fixed.HasBundle B →
        ComplexCohomology.pullback Γ.glue x = (B.eulerClass Γ.graph.two_lt_numPoints).1 := by
  refine ⟨1, fun Γ B hB => ?_, fun y hy => ext_pullback fun Γ => ?_⟩
  all_goals obtain ⟨B₀, hB₀, h⟩ := Γ.exists_virtualClass hu
  · exact (map_one _).trans
      (congrArg Subtype.val (h.symm.trans (hB₀.eulerClass_eq Γ.isFull_joinedCurves hB _)))
  · rw [hy Γ B₀ hB₀, h, map_one]
    rfl

include hu in
/-- There is exactly one class on the space of fixed maps that is, on the maps with one graph, the
Euler class of the part of `H⁰(C, f^*TX) + Def C - H¹(C, f^*TX) - Aut C` that the torus moves. -/
theorem existsUnique_normalClass : ∃! x : ComplexCohomology (FixedSpace X g n β),
    ∀ (Γ : NumberedGraph X g n β) (B B' : TorusBundle Γ.graph.genus Γ.graph.numPoints),
      ((Γ.graph.sections Γ.isConnected u).moving.prod
        (movingDeformations Γ.isConnected (Γ.graph.speed u))).HasBundle B →
      ((Γ.graph.obstructions Γ.isConnected u).moving.prod
        (automorphisms Γ.isConnected (Γ.graph.speed u)).moving).HasBundle B' →
      ComplexCohomology.pullback Γ.glue x = (B.eulerClass Γ.graph.two_lt_numPoints *
        Ring.inverse (B'.eulerClass Γ.graph.two_lt_numPoints)).1 := by
  obtain ⟨x, hx, hx'⟩ := existsUnique_pullback_glue (g := g) (n := n) (β := β)
    (c := fun Γ => (Γ.graph.normalClass u).1)
    fun _ _ _ hρ => congrArg Subtype.val (hρ.pullback_normalClass u)
  refine ⟨x, fun Γ B B' hB hB' => ?_, fun y hy => hx' y fun Γ => ?_⟩
  all_goals
    obtain ⟨B₀, B₁, hB₀, hB₁, h⟩ := exists_normalClass Γ.exists_slotVertex_eq Γ.isConnected hu
  · rw [hx, ← h, hB₀.eulerClass_eq Γ.isFull_joinedCurves hB,
      hB₁.eulerClass_eq Γ.isFull_joinedCurves hB']
  · rw [hy Γ B₀ B₁ hB₀ hB₁, h]

variable (u) in
/-- There is exactly one class on the space of fixed maps that is, on the maps with one graph, the
Euler class of the tangent lines at the `k`-th marked point with the opposite sign. -/
theorem existsUnique_psi (k : Fin n) : ∃! x : ComplexCohomology (FixedSpace X g n β),
    ∀ (Γ : NumberedGraph X g n β) (B : TorusBundle Γ.graph.genus Γ.graph.numPoints),
      (tangentLine Γ.isConnected (Γ.graph.speed u) k).HasBundle B →
        ComplexCohomology.pullback Γ.glue x = (-B.eulerClass Γ.graph.two_lt_numPoints).1 := by
  obtain ⟨x, hx, hx'⟩ := existsUnique_pullback_glue (g := g) (β := β) (c := fun Γ =>
    (-(Γ.graph.markBundle (Γ.graph.speed u) k).eulerClass Γ.graph.two_lt_numPoints).1)
    fun _ _ _ hρ => congrArg Subtype.val
      ((map_neg _ _).trans (congrArg Neg.neg (hρ.pullback_eulerClass_markBundle k)))
  have hT (Γ : NumberedGraph X g n β) := hasBundle_tangentLine Γ.isConnected
    (c := Γ.graph.speed u) (y := k)
  refine ⟨x, fun Γ B hB => ?_, fun y hy => hx' y fun Γ => hy Γ _ (hT Γ)⟩
  rw [hx, (hT Γ).eulerClass_eq Γ.isFull_joinedCurves hB]

/-- There is exactly one class on the space of fixed maps that is `c σ` on the maps which carry the
`k`-th marked point to the fixed point of the triangle `σ`. -/
theorem existsUnique_ev (k : Fin n) (c : Fin X.numTriangles → ℂ) :
    ∃! x : ComplexCohomology (FixedSpace X g n β), ∀ (Γ : NumberedGraph X g n β) (σ),
      (∀ y, evaluation k (Γ.glue y) = X.fixedPoint σ) →
        ComplexCohomology.pullback Γ.glue x = algebraMap ℂ _ (c σ) := by
  obtain ⟨x, hx, hx'⟩ := existsUnique_pullback_glue (g := g) (β := β)
    (c := fun Γ => algebraMap ℂ _ (c (Γ.graph.place (Γ.graph.mark k)))) fun _ Γ' _ hρ =>
      (AlgHom.commutes _ _).trans (congrArg (fun σ => algebraMap ℂ _ (c σ))
        ((congrArg Γ'.graph.place (hρ.slotVertex (.inr k))).trans (hρ.place _)))
  refine ⟨x, fun Γ σ hσ => ?_, fun y hy => hx' y fun Γ => hy Γ _ (evaluation_glue k Γ)⟩
  rw [hx, X.injective_fixedPoint ((evaluation_glue k Γ (Classical.arbitrary _)).symm.trans (hσ _))]

variable (g n β) in
/-- The **virtual class** of the space `F` of the fixed maps `f : C → X`, as a class on `F`: the
Euler class of the bundle of the obstructions `H¹(C, f^*TX)` that the torus does not move.  For
generic parameters it moves them all, the deformations of `f` that it does not move are the tangent
vectors of `F` (`GromovWitten.ToricTriangulation.MapGraph.virtualTangent_weight_zero`), and this
class is `1` (`virtualClass_eq_one`).

See more: fang-zong-topological-recursion-conifold p.9 -/
def virtualClass : ComplexCohomology (FixedSpace X g n β) :=
  (existsUnique_virtualClass hu).choose

variable (g n β) in
/-- The Euler class of the **virtual normal bundle** of the space of the fixed maps `f : C → X`.
This bundle is the part of `H⁰(C, f^*TX) + Def C - H¹(C, f^*TX) - Aut C` that the torus moves, for
the deformations and the infinitesimal automorphisms of the marked curve `C`.  The elements of
`H⁰(C, f^*TX)` are the holomorphic vector fields along `f`
(`GromovWitten.ToricTriangulation.tangentSectionEquiv`), and `H¹(C, f^*TX)` is, by Serre duality,
the Čech cohomology (`GromovWitten.ToricTriangulation.tangentDuality`).

See more: fang-zong-topological-recursion-conifold p.9 -/
def normalClass : ComplexCohomology (FixedSpace X g n β) :=
  (existsUnique_normalClass hu).choose

variable (X g β u) in
/-- The **cotangent line class** at the `k`-th marked point, with the action of the torus.

See more: fang-zong-topological-recursion-conifold p.9 -/
def psi (k : Fin n) : ComplexCohomology (FixedSpace X g n β) :=
  (existsUnique_psi u k).choose

variable (g β) in
/-- The **pullback along the evaluation map** at the `k`-th marked point of the class on `X` that
restricts to `c σ` at the fixed point of the triangle `σ`.

See more: fang-zong-topological-recursion-conifold p.9 -/
def ev (k : Fin n) (c : Fin X.numTriangles → ℂ) : ComplexCohomology (FixedSpace X g n β) :=
  (existsUnique_ev k c).choose

/-- For generic parameters the torus moves all obstructions, and **the virtual class is `1`**. -/
theorem virtualClass_eq_one : virtualClass g n β hu = 1 :=
  ext_pullback fun Γ => by
    obtain ⟨B, hB, h⟩ := Γ.exists_virtualClass hu
    rw [virtualClass, (existsUnique_virtualClass hu).choose_spec.1 Γ B hB, h, map_one]
    rfl

variable (Γ : NumberedGraph X g n β)

/-- The virtual normal bundle of the maps with one graph. -/
theorem pullback_glue_normalClass :
    ComplexCohomology.pullback Γ.glue (normalClass g n β hu) = (Γ.graph.normalClass u).1 := by
  obtain ⟨B, B', hB, hB', h⟩ := exists_normalClass Γ.exists_slotVertex_eq Γ.isConnected hu
  rw [← h]
  exact (existsUnique_normalClass hu).choose_spec.1 Γ B B' hB hB'

variable (u) in
theorem pullback_glue_psi (k : Fin n) : ComplexCohomology.pullback Γ.glue (psi X g β u k) =
    (-(Γ.graph.markBundle (Γ.graph.speed u) k).eulerClass Γ.graph.two_lt_numPoints).1 :=
  (existsUnique_psi u k).choose_spec.1 Γ _ (hasBundle_tangentLine Γ.isConnected)

theorem pullback_glue_ev (k : Fin n) (c : Fin X.numTriangles → ℂ) :
    ComplexCohomology.pullback Γ.glue (ev g β k c) =
      algebraMap ℂ _ (c (Γ.graph.place (Γ.graph.mark k))) :=
  (existsUnique_ev k c).choose_spec.1 Γ _ (evaluation_glue k Γ)

/-- **The Euler class of the virtual normal bundle is invertible.** -/
theorem isUnit_normalClass : IsUnit (normalClass g n β hu) :=
  isUnit_of_pullback fun Γ => pullback_glue_normalClass hu Γ ▸
    (Γ.graph.isUnit_normalClass u).map (evenRing Γ.Space).val

/-- The **integrand of the virtual localisation formula** on the maps with one graph. -/
theorem pullback_glue_integrand (a : Fin n → ℕ) (c : Fin n → Fin X.numTriangles → ℂ) :
    ComplexCohomology.pullback Γ.glue
      (virtualClass g n β hu * Ring.inverse (normalClass g n β hu) *
        (List.ofFn fun k => psi X g β u k ^ a k * ev g β k (c k)).prod) =
    (∏ k, c k (Γ.graph.place (Γ.graph.mark k))) • (Ring.inverse (Γ.graph.normalClass u) *
      ∏ k, (-(Γ.graph.markBundle (Γ.graph.speed u) k).eulerClass
        Γ.graph.two_lt_numPoints) ^ a k).1 := by
  let ψ (k : Fin n) := -(Γ.graph.markBundle (Γ.graph.speed u) k).eulerClass Γ.graph.two_lt_numPoints
  have h1 : ComplexCohomology.pullback Γ.glue
      (List.ofFn fun k => psi X g β u k ^ a k * ev g β k (c k)).prod =
        (∏ k, ψ k ^ a k * algebraMap ℂ _ (c k (Γ.graph.place (Γ.graph.mark k)))).1 := by
    rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
    refine Eq.trans ?_ (map_list_prod (Subalgebra.val _) _).symm
    rw [List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_pow _ _ _).trans
      (congrArg (· ^ a k) (pullback_glue_psi u Γ k))) (pullback_glue_ev Γ k (c k)))
  rw [virtualClass_eq_one, one_mul, map_mul, pullback_glue_inverse (isUnit_normalClass hu)
    (Γ.graph.isUnit_normalClass u) (pullback_glue_normalClass hu Γ), h1, prod_mul_distrib,
    ← map_prod, ← Subalgebra.coe_mul, ← Subalgebra.coe_smul, Algebra.smul_def,
    mul_comm (algebraMap ℂ _ _), mul_assoc _ (∏ k, ψ k ^ a k)]

end FixedSpace

end GromovWitten.ToricMaps

end
