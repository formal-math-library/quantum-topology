import Canon.Bridge.Proofs.CGP.State.SphereAdaptor.Rows
import Canon.CGP.StandardSphere

/-!
# The grading spheres are standard spheres

The spheres that grade the non-semisimple field theory are standard decorated spheres `S²_U`: the
grading sphere of degree `k` is the copy of the sphere of the sequence of `V₀`, `σ^k` and `V₀`
with the signs `-`, `-`, `+`, up to a diffeomorphism that carries the decorations. The signs of the
two presentations are opposite.
-/

open scoped Manifold ContDiff
open CGP QuantumGroup.UnrolledSl2 Canon
open Canon.DecoratedSurface (Relabelling gradingSphere)
open Canon.UnrolledWeightModule (gradingEnds highestWeightModule periodicity)

noncomputable section

namespace Published3.Links.GradingSphere

variable {r : ℕ} [r.AtLeastTwo]

/-- Rows with the same ends at the same places are equal when their colours determine the
degrees. -/
theorem sphereRow_eq {R R' : SphereRow r} (h : R.ends = R'.ends)
    (hp : ∀ j, R.place j = R'.place (Fin.cast (congrArg List.length h) j))
    (hd : ∀ j g, Canon.UnrolledWeightModule.weightDegree g (R.ends.get j).1 → g = R.degree j) :
    R = R' := by
  obtain ⟨e, p, _, d, _, _⟩ := R
  obtain ⟨e', p', _, d', hd', _⟩ := R'
  obtain rfl : e = e' := h
  obtain rfl : p = p' := funext hp
  obtain rfl : d = d' := funext fun j => (hd j _ (hd' j)).symm
  rfl

/-- The copy of the standard sphere of a sequence is relabelled to the sphere of the row of its
colours and signs, at any increasing places. -/
theorem exists_row_standardSphere (U : List (WeightModuleB r × Bool)) {S : CGP.DecoratedSurface r}
    (hS : CGP.DecoratedSurface.IsStandardSphere U S) {x : Fin U.length → ℝ} (hx : StrictMono x) :
    ∃ (R : SphereRow r) (h : R.ends = U.map fun p => (Bridge.toOtherObj p.1, p.2)),
      (∀ j, R.place j =
        x (Fin.cast ((congrArg List.length h).trans (List.length_map ..)) j)) ∧
        Nonempty (Relabelling S.toOther R.sphere) := by
  obtain ⟨d, hd, h0, rfl⟩ := hS
  set S := CGP.DecoratedSurface.standardSphere U d hd h0
  have hinj : Function.Injective (CGP.DecoratedSurface.IsStandardSphere.mark U d hd) :=
    fun k j h => Fin.ext (CGP.DecoratedSurface.IsStandardSphere.point_injective _
      (congrArg MarkedPoint.pt h))
  let f : Fin U.length ≃ S.marks := Equiv.ofInjective _ hinj
  have hn : Nat.card S.marks = U.length := (Nat.card_congr f.symm).trans (Nat.card_fin _)
  let e : Fin S.toOther.numPoints ≃ Fin S.toOther.numPoints :=
    (finCongr hn).trans (f.trans S.markEquiv.symm)
  have : SimplyConnectedSpace S.toOther.surface.carrier :=
    Canon.simplyConnectedSpace_sphere (by simp)
  obtain ⟨R, h, L, hplace, hL⟩ :=
    S.toOther.exists_relabelling_rowSphere (x ∘ Fin.cast hn) (hx.comp fun _ _ hij => hij) e
  have hget : ∀ i, R.ends.get i = (Bridge.toOtherObj (U.get (Fin.cast (h.trans hn) i)).1,
      (U.get (Fin.cast (h.trans hn) i)).2) := fun i => by
    have hm : S.mark (e (Fin.cast h i)) = CGP.DecoratedSurface.IsStandardSphere.mark U d hd
        (Fin.cast (h.trans hn) i) := by
      show Subtype.val (S.markEquiv (S.markEquiv.symm (f (Fin.cast hn (Fin.cast h i))))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    have hj := hL i
    have hc := L.colour_eq (e (Fin.cast h i))
    have hs := L.sign_eq (e (Fin.cast h i))
    rw [hj] at hc hs
    refine Prod.ext ?_ ?_
    · exact hc.trans (congrArg (fun p => Bridge.toOtherObj p.colour) hm)
    · have hs' : (!(R.ends.get i).2) = !(S.mark (e (Fin.cast h i))).positive := hs
      rw [hm] at hs'
      exact Bool.not_inj hs'
  refine ⟨R, List.ext_get ((h.trans hn).trans (List.length_map ..).symm) fun n h₁ h₂ => ?_,
    fun j => hplace j, ⟨L⟩⟩
  rw [hget ⟨n, h₁⟩]
  simp

/-- A row whose ends are the colours and signs of a sequence gives a standard sphere of it. -/
theorem exists_isStandardSphere_of_row (U : List (WeightModuleB r × Bool)) (R : SphereRow r)
    (h : R.ends = U.map fun p => (Bridge.toOtherObj p.1, p.2)) :
    ∃ S, CGP.DecoratedSurface.IsStandardSphere U S := by
  have hl : U.length = R.ends.length := ((congrArg List.length h).trans (List.length_map ..)).symm
  have hget : ∀ j : Fin U.length, R.ends.get (Fin.cast hl j) = (Bridge.toOtherObj U[j].1, U[j].2) :=
    fun j => by simp [h]
  refine ⟨_, fun j => R.degree (Fin.cast hl j), fun j => ?_, ?_, rfl⟩
  · have hj := R.weightDegree_degree (Fin.cast hl j)
    rw [hget] at hj
    exact (Bridge.weightDegree_toOtherObj _ _).1 hj
  · rw [← R.sum_signedDegree, ← (finCongr hl).sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = if (R.ends.get (Fin.cast hl j)).2 then _ else _
    rw [hget]
    rfl

variable (r) in
/-- The colours and signs of the grading sphere of degree `k`: `V₀` with the sign `-`, for `k ≠ 0`
the module `σ^k` with the sign `-`, and `V₀` with the sign `+`. -/
def gradingSequence (k : ℤ) : List (WeightModuleB r × Bool) :=
  if k = 0 then [(typicalModule r 0, false), (typicalModule r 0, true)]
  else [(typicalModule r 0, false), (Bridge.ofOtherObj ((periodicity r).obj ⟨k⟩), false),
    (typicalModule r 0, true)]

/-- The sequence, read in the other presentation. -/
theorem map_gradingSequence (k : ℤ) :
    gradingEnds r k = (gradingSequence r k).map fun p => (Bridge.toOtherObj p.1, p.2) := by
  rw [CGP.SphereAdaptor.gradingEnds_eq, gradingSequence]
  split_ifs <;> simp [Bridge.toOtherObj_typicalModule, Bridge.toOtherObj_ofOtherObj]

/-- **The grading sphere of degree `k` is the standard sphere of the sequence of `V₀`, `σ^k` and
`V₀`** with the signs `-`, `-`, `+`: such a standard sphere exists, and a diffeomorphism carries
the decorations of its copy to those of the grading sphere. -/
theorem isStandardSphere_gradingSphere (k : ℤ) :
    (∃ S, CGP.DecoratedSurface.IsStandardSphere (gradingSequence r k) S) ∧
      ∀ S, CGP.DecoratedSurface.IsStandardSphere (gradingSequence r k) S →
        Nonempty (Relabelling S.toOther (gradingSphere r k)) := by
  obtain ⟨R, h, hplace, hdeg, ⟨L⟩⟩ := SphereRow.exists_gradingRow (r := r) k
    (b := fun j => (j : ℝ)) fun i j hij => Nat.cast_lt.2 hij
  refine ⟨exists_isStandardSphere_of_row _ R (h.trans (map_gradingSequence k)), fun S hS => ?_⟩
  obtain ⟨R', h', hplace', ⟨L'⟩⟩ := exists_row_standardSphere _ hS (x := fun j => (j : ℝ))
    fun i j hij => Nat.cast_lt.2 hij
  obtain rfl : R = R' := sphereRow_eq (h.trans ((map_gradingSequence k).trans h'.symm))
    (fun j => (hplace j).trans (hplace' (Fin.cast _ j)).symm) hdeg
  exact ⟨L'.trans L⟩

/-- The module `σ^k` of the grading sphere is the official one, up to isomorphism. -/
theorem nonempty_iso_sigmaModule (k : ℤ) :
    Nonempty (Bridge.ofOtherObj ((periodicity r).obj ⟨k⟩) ≅ sigmaModule r k) := by
  obtain ⟨e⟩ := Bridge.nonempty_toOtherObj_sigmaModule (r := r) k
  exact ⟨(Bridge.toOtherModule r).preimageIso
    (CategoryTheory.eqToIso (Bridge.toOtherObj_ofOtherObj _) ≪≫ e.symm)⟩

end Published3.Links.GradingSphere
