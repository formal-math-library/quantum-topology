/-
The signs of a connected ordered triangulation in an oriented 3-manifold.
-/
import Canon.Lemmas.FurtherTheory.KnotTriangulations.FaceSigns
import Canon.Lemmas.FurtherTheory.KnotTriangulations.Gluing

/-!
# Signs of ordered triangulations

The signs of an ordered triangulation and the local signs of its tetrahedra in an oriented
3-manifold change in the same way across every face.  So if the tetrahedra are linked by glued
sides, the gluing of a triangulation decides its signs up to one common change: the triangulation
or its reverse is a triangulation of the oriented manifold.

## Main results

* `FurtherTheory.TriangulationSigns.isTriangulationOf_or_reverse`.
-/

noncomputable section

open Set SpineCalculus QuantumTeichmuller
open scoped Manifold

namespace FurtherTheory.TriangulationSigns

open TuraevViro (GluedTetrahedra)

/-- Any two tetrahedra of `X` are linked by glued sides. -/
def IsLinked (X : OrderedTriangulation) : Prop :=
  ∀ t t' : X.Tet, Relation.ReflTransGen (fun a b => ∃ i, (X.partner (a, i)).1 = b) t t'

variable {X : OrderedTriangulation} {M : Type*} [TopologicalSpace M] {S : Set M}
  {T : GluedTetrahedra ↥S} {φ : X.Tet ≃ T.Tet}

/-- The gluing maps keep the order of the vertices of the faces. -/
theorem HasGluing.perm_lt (h : HasGluing X T φ) {f : T.Face} {b c : Fin 4}
    (hb : b ≠ (T.side (f, false)).2) (hc : c ≠ (T.side (f, false)).2) (hbc : b < c) :
    T.perm f b < T.perm f c := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hb
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hc
  rw [(h f).2, (h f).2]
  exact (Fin.strictMono_succAbove _) ((Fin.strictMono_succAbove _).lt_iff_lt.1 hbc)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The local signs of two tetrahedra with a common face differ as their signs in `X`. -/
theorem HasGluing.mul_sign_eq (h : HasGluing X T φ) {ε : X.Tet → ℤ}
    (hε : ∀ t, o.HasLocalSign (pieceMap T (φ t)) centre (ε t)) (s : X.Tet × Fin 4) :
    ε (X.partner s).1 * X.sign (X.partner s).1 = ε s.1 * X.sign s.1 := by
  have key : ∀ f : T.Face, ε (φ.symm (T.side (f, true)).1) * X.sign (φ.symm (T.side (f, true)).1) =
      ε (φ.symm (T.side (f, false)).1) * X.sign (φ.symm (T.side (f, false)).1) := by
    intro f
    have h1 := sign_side_true T (f := f) (fun b c hb hc hbc => h.perm_lt hb hc hbc)
      (by simpa using hε (φ.symm (T.side (f, false)).1))
      (by simpa using hε (φ.symm (T.side (f, true)).1))
    have hne : X.partner (φ.symm (T.side (f, false)).1, (T.side (f, false)).2) ≠
        (φ.symm (T.side (f, false)).1, (T.side (f, false)).2) := by
      rw [(h f).1]
      intro e
      have : T.side (f, true) = T.side (f, false) :=
        Prod.ext (φ.symm.injective (congrArg Prod.fst e))
          (congrArg (fun z : X.Tet × Fin 4 => z.2) e)
      simpa using T.side.injective this
    have h2 := congrArg (Units.val : ℤˣ → ℤ) (X.sign_partner _ hne)
    rw [(h f).1] at h2
    push_cast at h2
    set a : ℤ := (-1) ^ ((T.side (f, false)).2 : ℕ) with ha
    set a' : ℤ := (-1) ^ ((T.side (f, true)).2 : ℕ) with ha'
    have hs' : a' * a' = 1 := by rw [ha', ← mul_pow]; simp
    have hs : a * a = 1 := by rw [ha, ← mul_pow]; simp
    set e := ε (φ.symm (T.side (f, false)).1)
    set e' := ε (φ.symm (T.side (f, true)).1)
    set x : ℤ := (X.sign (φ.symm (T.side (f, false)).1) : ℤ)
    set x' : ℤ := (X.sign (φ.symm (T.side (f, true)).1) : ℤ)
    calc e' * x' = (e' * a') * (a' * x') := by linear_combination (-(e' * x')) * hs'
      _ = (e * a) * (a * x) := by rw [h1, h2]; ring
      _ = e * x := by linear_combination (e * x) * hs
  obtain ⟨⟨f, b⟩, hf⟩ := T.side.surjective (φ s.1, s.2)
  have hs : s = (φ.symm (T.side (f, b)).1, (T.side (f, b)).2) := by rw [hf]; simp
  cases b
  · have := (h f).1
    rw [← hs] at this
    rw [this]
    simpa [hf] using key f
  · have := congrArg X.partner (h f).1
    rw [X.partner_involutive, ← hs] at this
    rw [← this]
    simpa [hf] using (key f).symm

/-- **The gluing decides the signs up to one common change.**  If `X` has the gluing of a
triangulation of a subset of the oriented 3-manifold and its tetrahedra are linked by glued sides,
then `X` or its reverse is a triangulation of that subset. -/
theorem isTriangulationOf_or_reverse (hX : IsLinked X) (h : HasGluing X T φ)
    (o : Manifold.Orientation (𝓡 3) M) :
    X.IsTriangulationOf o T φ ∨ X.reverse.IsTriangulationOf o T φ := by
  choose ε hε using fun t => exists_hasLocalSign_pieceMap T o (φ t)
  have hstep : ∀ t t' : X.Tet, ε t' * X.sign t' = ε t * X.sign t := fun t t' => by
    induction hX t t' with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨i, rfl⟩ := hbc
      exact (h.mul_sign_eq hε (_, i)).trans ih
  have hone : ∀ t, ε t = X.sign t ∨ ε t = -X.sign t := fun t => by
    rcases (hε t).eq_one_or_neg_one with h1 | h1 <;>
      rcases Int.units_eq_one_or (X.sign t) with h2 | h2 <;> simp [h1, h2]
  have hsq : ∀ t, (X.sign t : ℤ) * X.sign t = 1 := fun t => by
    rcases Int.units_eq_one_or (X.sign t) with h2 | h2 <;> simp [h2]
  by_cases hall : ∀ t, ε t = X.sign t
  · exact Or.inl ⟨h, fun t => exists_hasLocalSign_of_pieceMap (hall t ▸ hε t)⟩
  · push Not at hall
    obtain ⟨t₀, ht₀⟩ := hall
    have h0 := (hone t₀).resolve_left ht₀
    refine Or.inr ⟨h, fun t => exists_hasLocalSign_of_pieceMap ?_⟩
    have ht : ε t = ((-X.sign t : ℤˣ) : ℤ) := by
      have := hstep t₀ t
      rw [h0] at this
      push_cast
      linear_combination (X.sign t : ℤ) * this - ε t * hsq t - (X.sign t : ℤ) * hsq t₀
    exact ht ▸ hε t

end FurtherTheory.TriangulationSigns

end
