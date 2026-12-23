/-
The moves on classes of string links and on classes of configurations.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Moves
import Canon.Knot.DiscStringLink.Markov

/-!
# The two forms of the moves

Finitely many moves of Habegger and Lin along the radial arcs lead from one class of string links
to another exactly when a member of the group of moves carries the first class of configurations
to the second.

## Main results

* `LinkHomotopy.radialRetract_eq_one_iff`.
* `LinkHomotopy.reflTransGen_isMove_iff`.
-/

open Set Function
open DiscStringLink (openDisc centres HomotopyClass)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc} (hp : OnCircle p)

/-- The retraction kills exactly what the deletion kills. -/
theorem radialRetract_eq_one_iff (i : Fin (n + 1)) (x : ConfigClass p) :
    radialRetract hp i x = 1 ↔ restrictHom i.succAboveEmb x = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← restrictHom_succAboveEmb_retract (hp.isEscapeArc_radialArc i) x,
      show retract _ x = 1 from h, map_one]
  · show insertHom (hp.isEscapeArc_radialArc i) (restrictHom _ x) = 1
    rw [h, map_one]

/-- The retraction is the straight insertion of the deletion. -/
theorem radialRetract_classEquiv (i : Fin (n + 1)) {x u : HomotopyClass p}
    (h : HomotopyClass.IsStraightInsertion i (radialArc (centres p i))
      (HomotopyClass.sublinkHom i.succAboveEmb x) u) :
    radialRetract hp i (classEquiv p x) = classEquiv p u := by
  rw [radialRetract, retract, MonoidHom.comp_apply, restrictHom_classEquiv]
  exact insertHom_classEquiv _ h

/-- A move is the action of a generator of the group of moves. -/
theorem isMove_iff (x x' : HomotopyClass p) :
    HomotopyClass.IsMove (fun i => radialArc (centres p i)) x x' ↔
      ∃ π ∈ moveSet hp, π (classEquiv p x) = classEquiv p x' := by
  have hu : ∀ (y : (HomotopyClass p)ˣ),
      classEquiv p (↑y⁻¹ : HomotopyClass p) = (classEquiv p (y : HomotopyClass p))⁻¹ := fun y =>
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  constructor
  · rintro ⟨-, ⟨g, rfl⟩ | ⟨i, -, k, u, y, hk, hy, hu', rfl, rfl⟩⟩
    · refine ⟨(MulAut.conj (classEquiv p (g : HomotopyClass p))).toEquiv,
        Or.inl ⟨_, fun z => MulAut.conj_apply _ z⟩, ?_⟩
      simp [hu]
    · have hy' : radialRetract hp i (classEquiv p (y : HomotopyClass p)) = 1 := by
        rw [radialRetract_eq_one_iff, restrictHom_classEquiv, hy, map_one]
      refine ⟨partialConj hp i _ hy', Or.inr ⟨i, _, hy', rfl⟩, ?_⟩
      rw [partialConj_apply, radialRetract_classEquiv hp i hu', map_mul, mul_inv_cancel_right,
        map_mul, map_mul, map_mul, hu]
  · rintro ⟨π, hπ, hx'⟩
    refine ⟨hp.isEscapeArc_radialArc, ?_⟩
    rcases hπ with ⟨g, hg⟩ | ⟨i, y, hy, rfl⟩
    · obtain ⟨g₀, rfl⟩ := (classEquiv p).surjective g
      obtain ⟨v, rfl⟩ := isUnit_homotopyClass g₀
      refine Or.inl ⟨v, (classEquiv p).injective ?_⟩
      rw [← hx', hg, map_mul, map_mul, hu]
    · obtain ⟨y₀, rfl⟩ := (classEquiv p).surjective y
      obtain ⟨v, rfl⟩ := isUnit_homotopyClass y₀
      obtain ⟨u, hu'⟩ := exists_isStraightInsertion (hp.isEscapeArc_radialArc i)
        (HomotopyClass.sublinkHom i.succAboveEmb x)
      obtain ⟨w, hw⟩ := isUnit_homotopyClass u
      have hδ : ∀ z : HomotopyClass p, radialRetract hp i (classEquiv p z) = 1 →
          HomotopyClass.sublinkHom i.succAboveEmb z = 1 := fun z hz => by
        rw [radialRetract_eq_one_iff, restrictHom_classEquiv] at hz
        exact (classEquiv _).map_eq_one_iff.1 hz
      refine Or.inr ⟨i, hp.isEscapeArc_radialArc i, x * ↑w⁻¹, u, v, hδ _ ?_, hδ _ hy, hu',
        by rw [← hw, Units.inv_mul_cancel_right], (classEquiv p).injective ?_⟩
      · have h := radialRetract_classEquiv hp i hu'
        rw [map_mul, hu, hw, ← h, map_mul, map_inv, radialRetract, retract_retract,
          mul_inv_cancel]
      · rw [← hx', partialConj_apply, radialRetract_classEquiv hp i hu', map_mul, map_mul,
          map_mul, map_mul, hu, hu, hw]

/-- **The two forms of the moves.** -/
theorem reflTransGen_isMove_iff (x x' : HomotopyClass p) :
    Relation.ReflTransGen (HomotopyClass.IsMove fun i => radialArc (centres p i)) x x' ↔
      ∃ π ∈ moveGroup hp, π (classEquiv p x) = classEquiv p x' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨1, one_mem _, rfl⟩
    | tail _ h ih =>
      obtain ⟨π, hπ, e⟩ := ih
      obtain ⟨σ, hσ, e'⟩ := (isMove_iff hp _ _).1 h
      exact ⟨σ * π, mul_mem (Subgroup.subset_closure hσ) hπ, by
        rw [Equiv.Perm.mul_apply, e, e']⟩
  · rintro ⟨π, hπ, e⟩
    induction hπ using Subgroup.closure_induction'' generalizing x x' with
    | mem π hπ => exact Relation.ReflTransGen.single ((isMove_iff hp _ _).2 ⟨π, hπ, e⟩)
    | inv_mem π hπ =>
      exact Relation.ReflTransGen.single ((isMove_iff hp _ _).2 ⟨π⁻¹, inv_mem_moveSet hp hπ, e⟩)
    | one => exact (classEquiv p).injective e ▸ Relation.ReflTransGen.refl
    | mul π σ _ _ h1 h2 =>
      obtain ⟨y, hy⟩ := (classEquiv p).surjective (σ (classEquiv p x))
      exact (h2 x y hy.symm).trans (h1 y x' (by rw [hy]; exact e))

end LinkHomotopy

end
