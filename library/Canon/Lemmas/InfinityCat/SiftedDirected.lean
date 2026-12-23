import Canon.Lemmas.InfinityCat.DiscreteRightFibration
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.NerveLift

/-!
# Diagrams of a sifted shape in a preorder are directed

Let `K` be a sifted simplicial set and let a preorder-valued function on the vertices of `K`
increase along the edges of `K`, as the vertices of a diagram of shape `K` in the nerve of the
preorder do.  Then any two of its values lie below a third one.  The pairs of vertices whose
values have such a common upper bound span a full simplicial subset of `K ⊗ K` whose
inclusion is a discrete right fibration; it contains the diagonal, and the diagonal of `K` is
cofinal, so that the inclusion has a section and the simplicial subset is all of `K ⊗ K`.

## Main results

* `InfinityCat.isDiscreteRightFibration_fullSubcomplex_ι`: the inclusion of the full
  simplicial subset spanned by a set of vertices closed under passing to the source of an edge
  is a discrete right fibration.
* `InfinityCat.IsSifted.exists_le_le`: the values of an increasing function on the vertices of
  a sifted simplicial set are directed.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {T : SSet.{u}}

/-- The inclusion of the full simplicial subset spanned by a set `U` of vertices that
contains the source of every edge whose target it contains is a discrete right fibration: a
simplex with last vertex in `U` has all its vertices in `U`. -/
theorem isDiscreteRightFibration_fullSubcomplex_ι {U : Set (T _⦋0⦌)}
    (hU : ∀ e : T _⦋1⦌, T.δ 0 e ∈ U → T.δ 1 e ∈ U) :
    IsDiscreteRightFibration (fullSubcomplex T U).ι := by
  intro n t x hx
  have hlast : vertexOf t (Fin.last n) ∈ U := by
    rw [← hx]
    exact (vertex_mem_fullSubcomplex_iff _).1 x.2
  have ht : t ∈ (fullSubcomplex T U).obj (op ⦋n⦌) := by
    intro v
    have hv : T.map v.op t = vertexOf t (v.toOrderHom 0) :=
      congrArg (fun w : (⦋0⦌ : SimplexCategory) ⟶ ⦋n⦌ => T.map w.op t)
        (SimplexCategory.Hom.ext_zero_left _ _)
    rw [hv]
    have e := edgeOf t (v.toOrderHom 0) (Fin.last n) (Fin.le_last _)
    have h := hU e.edge (by rw [e.tgt_eq]; exact hlast)
    rwa [e.src_eq] at h
  refine ⟨⟨t, ht⟩, ⟨rfl, Subtype.ext hx.symm⟩, ?_⟩
  rintro y ⟨hy, -⟩
  exact Subtype.ext hy

/-- The values of an increasing function on the vertices of a sifted simplicial set are
directed: any two of them lie below a third one. -/
theorem IsSifted.exists_le_le {K : SSet.{u}} (hK : IsSifted K) {P : Type v} [Preorder P]
    (f : K _⦋0⦌ → P) (hf : ∀ e : K _⦋1⦌, f (K.δ 1 e) ≤ f (K.δ 0 e)) (a b : K _⦋0⦌) :
    ∃ j : K _⦋0⦌, f a ≤ f j ∧ f b ≤ f j := by
  let U : Set ((K ⊗ K) _⦋0⦌) := {x | ∃ j : K _⦋0⦌, f x.1 ≤ f j ∧ f x.2 ≤ f j}
  have hU : ∀ e : (K ⊗ K) _⦋1⦌, (K ⊗ K).δ 0 e ∈ U → (K ⊗ K).δ 1 e ∈ U := by
    rintro e ⟨j, h1, h2⟩
    exact ⟨j, (hf e.1).trans h1, (hf e.2).trans h2⟩
  have hdiag : ∀ k : K _⦋0⦌, (lift (𝟙 K) (𝟙 K)).app _ k ∈ U :=
    fun k => ⟨k, le_rfl, le_rfl⟩
  obtain ⟨s, hs, -⟩ :=
    (isDiscreteRightFibration_fullSubcomplex_ι hU).exists_section_of_isCofinal
      hK.2 (Subcomplex.lift (lift (𝟙 K) (𝟙 K)) (range_le_fullSubcomplex _ hdiag))
      (Subcomplex.lift_ι _ _)
  have h1 :=
    (vertex_mem_fullSubcomplex_iff _).1 (s.app _ ((a, b) : (K ⊗ K) _⦋0⦌)).2
  have h2 : (s.app _ ((a, b) : (K ⊗ K) _⦋0⦌)).1 = (a, b) :=
    congrArg (fun φ : K ⊗ K ⟶ K ⊗ K => φ.app (op ⦋0⦌) (a, b)) hs
  rw [h2] at h1
  exact h1

end InfinityCat
