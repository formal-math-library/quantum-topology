/-
The data of the state sum of an H-triangulation: directions, representatives, finite states.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.BasicData
import Canon.Lemmas.SpineCalculus.QuasiRegular.Corners
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# The data of the state sum exist

An edge of an H-triangulation has two distinct ends, so an order of the points of the manifold
directs the edges, and an admissible colouring has then finitely many states.

## Main results

* `SpineCalculus.nonempty_edgeDirection`.
* `SpineCalculus.finite_states`.
-/

open CategoryTheory MonoidalCategory TuraevViro

universe w₁ w v u

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {L : Set M} (H : HTriangulation M L)

/-- An order of the points directs every edge from one end to the other. -/
theorem nonempty_edgeDirection : Nonempty H.EdgeDirection := by
  classical
  let r : M → M → Prop := WellOrderingRel
  have : IsWellOrder M r := WellOrderingRel.isWellOrder
  let c := cornerPoint H.quasiRegular
  refine ⟨⟨fun t a b => decide (r (c t a) (c t b)), fun t a => ?_, fun t a b hab => ?_,
    fun f a b ha hb => ?_⟩⟩
  · simp [irrefl (r := r)]
  · have hne : c t a ≠ c t b := (cornerPoint_injective H.quasiRegular t).ne hab
    rcases trichotomous_of r (c t a) (c t b) with h | h | h
    · simp [h, asymm h]
    · exact absurd h hne
    · simp [h, asymm h]
  · simp only [c, cornerPoint_perm H.quasiRegular f ha, cornerPoint_perm H.quasiRegular f hb]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}

omit [Category.{v} C] in
/-- Every edge is directed from one corner to another in some tetrahedron. -/
theorem exists_forward (ε : H.EdgeDirection) (e : H.tri.Edge) :
    ∃ (t : H.tri.Tet) (a b : Fin 4) (h : a ≠ b),
      ε.forward t a b = true ∧ H.edgeBetween t a b h = e := by
  obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
  by_cases hf : ε.forward t a b = true
  · exact ⟨t, a, b, hab, hf, (edgeOf_eq hab).symm⟩
  · refine ⟨t, b, a, hab.symm, by rw [ε.forward_swap t a b hab]; simp [hf], ?_⟩
    rw [← edgeOf_swap, edgeOf_eq hab.symm]
    rfl

/-- An admissible colouring has finitely many states. -/
theorem finite_states {Φ : H.Colouring G} (hΦ : Φ.IsAdmissible X) (ε : H.EdgeDirection)
    (A : RelativeModular.RepresentativeSystem k 𝒞 X) : (H.states Φ ε A).Finite := by
  choose t a b hab hfwd he using exists_forward H ε
  refine (Set.Finite.pi fun e =>
    (degreeLabels A (Φ.value (t e) (a e) (b e))).finite_toSet).subset ?_
  intro c hc e _
  have h := (mem_states_iff_degreeLabels hΦ).1 hc (t e) (a e) (b e) (hab e) (hfwd e)
  rwa [he e] at h

end SpineCalculus
