/-
The module of Vogel's algebra in the two forms.
-/
import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.Jacobi.Vogel
import Canon.Lemmas.Jacobi.Connected
import Canon.Other.Proofs.Lemmas.FiniteType.Vogel.Insertion

/-!
# The module of Vogel's algebra

`Canon.FiniteType.vogelSubmodule R` consists of the antisymmetric elements of the space of connected
diagrams on three fixed points modulo AS and IHX, with coefficients in `R`.  `Jacobi.Lambda` is made
of the antisymmetric elements of the connected part of the space of all graphs with three named legs
modulo AS and IHX, with rational coefficients.  For `R = ℚ` the two agree: the first space is the
connected part of the second, a diagram going to the graph with the same vertices, edges and cyclic
orders, and the permutations of the three points act in the same way.

## Main definitions

* `Published2.Links.Vogel.toSpace R`: the inclusion of the first space in the second.
* `Published2.Links.Vogel.lambdaEquiv`: the isomorphism of the two modules.

## Main statements

* `Published2.Links.Vogel.range_toSpace`: the image is the connected part.
* `Published2.Links.Vogel.toSpace_permutePoints`: the permutations of the points.
* `Published2.Links.Vogel.map_vogelSubmodule`: the inclusion carries the one module onto the other.
-/

noncomputable section

namespace Published2.Links.Vogel

open Canon.FiniteType (JacobiDiagram JacobiModule LeggedGraph Skeleton ThreePointSpace
  permutePoints threePointLegged vogelSubmodule)
open Canon.FiniteType.LeggedGraph (ofDiagram portEquiv)
open Jacobi (Diagram Space)

section Connected

variable {L : Type} [Finite L] (P : JacobiDiagram (Skeleton.circles 0) L)
  (h : Function.Bijective P.colour)

/-- The edges of a diagram without skeleton are those of the graph with legs named by the
colours. -/
theorem pair_ofDiagram (a : P.Ends) :
    (Diagram.ofLegged (ofDiagram P h)).pair (portEquiv P h a) = portEquiv P h (P.mate a) :=
  LeggedGraph.ofDiagram_mate P h a

/-- A diagram without skeleton whose legs are named by their colours is connected exactly when the
graph with these legs is. -/
theorem connected_ofLegged_ofDiagram_iff :
    (Diagram.ofLegged (ofDiagram P h)).Connected ↔ P.IsConnected := by
  constructor
  · rintro ⟨⟨a⟩, hD⟩
    refine ⟨?_, ?_⟩
    · rcases a with v | l
      · exact ⟨(portEquiv P h).symm (Sum.inl (v, 0))⟩
      · exact ⟨(portEquiv P h).symm (Sum.inr l)⟩
    have same : ∀ x y : P.Ends, Diagram.vertexOf (portEquiv P h x) =
        Diagram.vertexOf (portEquiv P h y) → P.Reach x y := by
      rintro (⟨v, i⟩ | ⟨c, p⟩ | j) (⟨w, k⟩ | ⟨d, p'⟩ | j') hxy
      · obtain rfl : v = w := Sum.inl.inj hxy
        exact JacobiDiagram.reach_vertexEnd _ _ _
      · exact d.elim Fin.elim0 Fin.elim0
      · cases hxy
      · exact c.elim Fin.elim0 Fin.elim0
      · exact c.elim Fin.elim0 Fin.elim0
      · exact c.elim Fin.elim0 Fin.elim0
      · cases hxy
      · exact d.elim Fin.elim0 Fin.elim0
      · obtain rfl : j = j' := h.1 (Sum.inr.inj hxy)
        exact .refl
    have key : ∀ u w, (Diagram.ofLegged (ofDiagram P h)).Linked u w → ∀ x y : P.Ends,
        Diagram.vertexOf (portEquiv P h x) = u → Diagram.vertexOf (portEquiv P h y) = w →
          P.Reach x y := by
      intro u w huw
      induction huw with
      | refl => rintro x y rfl hy; exact same x y hy.symm
      | @tail b c _ hbc ih =>
        rintro x y hx hy
        obtain ⟨z, hzb, hzc⟩ := hbc
        obtain ⟨z, rfl⟩ := (portEquiv P h).surjective z
        rw [pair_ofDiagram] at hzc
        exact (ih x z hx hzb).trans ((JacobiDiagram.reach_mate z).trans
          (same (P.mate z) y (hzc.trans hy.symm)))
    exact fun x y => key _ _ (hD _ _) x y rfl rfl
  · rintro ⟨⟨a⟩, hP⟩
    refine ⟨⟨Diagram.vertexOf (portEquiv P h a)⟩, ?_⟩
    have key : ∀ x y, P.Reach x y → (Diagram.ofLegged (ofDiagram P h)).Linked
        (Diagram.vertexOf (portEquiv P h x)) (Diagram.vertexOf (portEquiv P h y)) := by
      intro x y hxy
      induction hxy with
      | refl => exact Diagram.Linked.refl _ _
      | @tail b c _ hbc ih =>
        rcases hbc with rfl | ⟨w, i, j, rfl, rfl⟩
        · exact ih.tail ⟨portEquiv P h b, rfl, by rw [pair_ofDiagram]⟩
        · exact ih
    have surj : ∀ u : Fin P.numVertices ⊕ L, ∃ x, Diagram.vertexOf (portEquiv P h x) = u := by
      rintro (v | l)
      · exact ⟨(portEquiv P h).symm (Sum.inl (v, 0)), by rw [Equiv.apply_symm_apply]; rfl⟩
      · exact ⟨(portEquiv P h).symm (Sum.inr l), by rw [Equiv.apply_symm_apply]; rfl⟩
    intro u w
    obtain ⟨x, rfl⟩ := surj u
    obtain ⟨y, rfl⟩ := surj w
    exact key x y (hP x y)

end Connected

variable (R : Type) [CommRing R]

/-- The space of connected diagrams on three fixed points modulo AS and IHX, in the space of all
graphs with three named legs modulo AS and IHX: a diagram goes to the graph with the same vertices,
edges and cyclic orders, whose leg `i` is the one at the point `i`. -/
def toSpace : ThreePointSpace R →ₗ[R] Space R (Fin 3) :=
  (Space.legged R (Fin 3)).symm.toLinearMap ∘ₗ threePointLegged R

/-- On classes of diagrams the map from connected diagrams to all diagrams keeps the diagram. -/
theorem threePointLegged_mk (P : JacobiDiagram (Skeleton.circles 0) (Fin 3))
    (hP : P.IsThreePointDiagram) :
    threePointLegged R (JacobiModule.mk P hP) = JacobiModule.mk P hP.2 :=
  Canon.FiniteType.weaken_mk _ _ _ _

/-- The class of a connected diagram on three points goes to the class of the same graph. -/
theorem toSpace_mk (P : JacobiDiagram (Skeleton.circles 0) (Fin 3))
    (hP : P.IsThreePointDiagram) :
    toSpace R (JacobiModule.mk P hP) =
      Space.of R P.numVertices (Diagram.ofLegged (ofDiagram P hP.2)) := by
  rw [toSpace, LinearMap.comp_apply, threePointLegged_mk, ← LeggedGraph.cls_ofDiagram,
    LinearEquiv.coe_coe, Space.legged_symm_cls, Diagram.cls_fin]

/-- The space of connected diagrams on three points sits in the space of all graphs. -/
theorem toSpace_injective : Function.Injective (toSpace R) :=
  (Space.legged R (Fin 3)).symm.injective.comp
    (Canon.FiniteType.weaken_injective JacobiDiagram.isStablePredicate_isThreePointDiagram
      Canon.FiniteType.isStablePredicate_bijective _)

/-- The image of the space of connected diagrams on three points is the connected part of the space
of graphs with three named legs. -/
theorem range_toSpace : LinearMap.range (toSpace R) = Jacobi.connSubmodule R (Fin 3) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨u, rfl⟩
    obtain ⟨r, rfl⟩ : ∃ r, JacobiModule.ofCombination r = u := Submodule.Quotient.mk_surjective _ u
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add r s hr hs => simpa using add_mem hr hs
    | single P c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨_, _,
        (connected_ofLegged_ofDiagram_iff P.1 P.2.2).2 P.2.1, toSpace_mk R P.1 P.2⟩)
  · rintro _ ⟨n, D, hD, rfl⟩
    have h : D.toLegged.toDiagram.IsThreePointDiagram := by
      refine ⟨(connected_ofLegged_ofDiagram_iff _ D.toLegged.toDiagram_colour).1 ?_,
        D.toLegged.toDiagram_colour⟩
      rw [LeggedGraph.ofDiagram_toDiagram, Diagram.ofLegged_mapVertices]
      exact hD.relabel _
    refine ⟨JacobiModule.mk _ h, ?_⟩
    rw [toSpace, LinearMap.comp_apply, threePointLegged_mk, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_eq, ← Diagram.cls_fin, Space.legged_cls]
    rfl

/-- The permutations of the three points act in the same way on the two spaces. -/
theorem toSpace_permutePoints (σ : Equiv.Perm (Fin 3)) (u : ThreePointSpace R) :
    toSpace R (permutePoints R σ u) = Space.relabelLegs R σ (toSpace R u) := by
  refine LinearMap.congr_fun (f := toSpace R ∘ₗ permutePoints R σ)
    (g := Space.relabelLegs R σ ∘ₗ toSpace R) (JacobiModule.linearMap_ext fun P hP => ?_) u
  have h : permutePoints R σ (JacobiModule.mk P hP) =
      JacobiModule.mk (P.mapColour σ) (hP.mapColour σ) := JacobiModule.lift_mk _ _ _ _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h, toSpace_mk, toSpace_mk,
    Space.relabelLegs_of, Canon.FiniteType.ofDiagram_mapColour]
  rfl

/-- Over the rational numbers the inclusion carries the antisymmetric elements of the space of
connected diagrams on three points onto Vogel's module `Λ`. -/
theorem map_vogelSubmodule : (vogelSubmodule ℚ).map (toSpace ℚ) = Jacobi.Lambda := by
  have hsign : ∀ (σ : Equiv.Perm (Fin 3)) (x : Space ℚ (Fin 3)),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) • x = Equiv.Perm.sign σ • x := fun σ x => by
    rw [Int.cast_smul_eq_zsmul, Units.smul_def]
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨range_toSpace ℚ ▸ ⟨u, rfl⟩, fun σ => ?_⟩
    rw [← toSpace_permutePoints, hu σ, map_smul, hsign]
  · rintro ⟨hx, hσ⟩
    obtain ⟨u, rfl⟩ := (range_toSpace ℚ).ge hx
    refine ⟨u, fun σ => toSpace_injective ℚ ?_, rfl⟩
    rw [toSpace_permutePoints, hσ σ, map_smul, hsign]

/-- The two forms of the module `Λ` of Vogel's algebra are isomorphic, by the map that keeps every
diagram. -/
def lambdaEquiv : vogelSubmodule ℚ ≃ₗ[ℚ] Jacobi.Lambda :=
  ((vogelSubmodule ℚ).equivMapOfInjective (toSpace ℚ) (toSpace_injective ℚ)).trans
    (LinearEquiv.ofEq _ _ map_vogelSubmodule)

/-- The isomorphism of the two forms of `Λ` is the inclusion of the connected diagrams on three
points in the space of all graphs. -/
theorem coe_lambdaEquiv (u : vogelSubmodule ℚ) :
    (lambdaEquiv u : Space ℚ (Fin 3)) = toSpace ℚ u :=
  rfl

end Published2.Links.Vogel
