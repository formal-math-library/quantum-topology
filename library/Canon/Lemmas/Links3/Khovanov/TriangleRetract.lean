/-
The subcomplexes of a third Reidemeister move are deformation retracts.
-/
import Canon.Lemmas.Links3.Khovanov.BracketRetract
import Canon.Lemmas.Links3.Khovanov.TriangleHomology

/-!
# The subcomplexes of a third Reidemeister move

## Main results

* `Published3.Khovanov.exists_isRetract_triangleMap`: the isomorphism of subcomplexes of a third
  Reidemeister move identifies a deformation retract of one Khovanov complex with a deformation
  retract of the other.
-/

namespace Published3.Khovanov

open Diagram KhovanovB KhovanovR3 StatementNotions

universe u

variable {R : Type u} [CommRing R] {D D' : PD} {a b c : D.Crossing} {x y z : D.Dart}
  {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart}

/-- **The isomorphism of subcomplexes of a third Reidemeister move** is defined on a deformation
retract of the first Khovanov complex, and its range is a deformation retract of the second. -/
theorem exists_isRetract_triangleMap (h : IsTriangle D D' a b c x y z e r Ψ) :
    ∃ δ : Module.End R (triangleMap R h).domain,
      IsRetract δ (differential R D) (triangleMap R h).domain.subtype ∧
        IsRetract δ (differential R D') (triangleMap R h).toFun := by
  obtain ⟨hL, hΨ⟩ := isLeePosition_of_isOmega3At h.val_a h.val_b h.val_c h.val_apply h.fst_x
    h.fst_y_z h.isOver_x h.isOver_y h.isOver_z h.isOmega3At
  have ht : splitOff R D' (e a) (e b, x.2 + 2 + r b) false =
      splitOff R D' (e a) (dartEquiv e r (D.opp x)) false := by
    rw [← h.fst_x]
    rfl
  obtain ⟨X, Y, J', ρ, hX₀, -, hX, hY, hXi, hYi, hXa, hYa, -, -, hJS, hρ, hmap, hinj, -,
    hcomm⟩ := hL.exists_splitting
      (LinearMap.range (partOver R D fun s => s a = true ∧ s b = false ∧ s c = false))
      (LinearMap.range (partOver R D fun s => s c = true))
      (LinearMap.range (partOver R D' fun s => s (e c) = false ∧ s (e a) = true ∧ s (e b) = false))
      (LinearMap.range (partOver R D' fun s => s (e c) = true))
      (fun f => mem_range_partOver.trans (forall₂_congr fun S _ => by tauto))
      (fun f => mem_range_partOver) (fun f => mem_range_partOver) (fun f => mem_range_partOver)
      _ _ _ rfl rfl rfl _ _ _ rfl rfl ht
  -- the identification of the chains of the splitting is the one by planar isotopies
  have hJ : ∀ v : EnhancedState D → R,
      (∀ S, v S ≠ 0 → S.state c = true ∨ S.state a = true ∧ S.state b = false) →
        triangleIdentification R h.fst_x h.fst_y_z h.isOver_x h.isOver_y h.isOver_z rfl rfl rfl
          h.isOmega3At v = J' v := fun v hv => by
    subst hΨ
    exact triangleIdentification_apply_eq h.fst_x h.fst_y_z h.isOver_x h.isOver_y h.isOver_z
      rfl rfl rfl h.isOmega3At (fun S hS => (hJS S hS).imp fun S' h' =>
        ⟨h'.1, (isCarriedTo_iff (ne_of_isOmega3At h.fst_x h.fst_y_z h.isOmega3At)
          rfl rfl rfl S S').2 ⟨hS, h'.2⟩⟩) hv
  have hP : ∀ u ∈ X 0, ∃ hu, triangleMap R h ⟨u, hu⟩ = ρ u := by
    intro u hu
    rw [hX₀] at hu
    obtain ⟨_, ⟨v, hv, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 hu
    have hv' := mem_range_partOver.1 hv
    have hw' := mem_range_partOver.1 hw
    obtain ⟨hu', he⟩ := triangleMap_apply h hv' hw' _ rfl
    refine ⟨hu', he.trans ?_⟩
    rw [hJ v fun S hS => Or.inr ⟨(hv' S hS).1, (hv' S hS).2.1⟩, hJ w fun S hS => Or.inl (hw' S hS)]
    exact (hρ v hv w hw).symm
  have hP' : ∀ u ∈ (triangleMap R h).domain, u ∈ X 0 := by
    rintro _ ⟨u, rfl⟩
    rw [hX₀]
    exact Submodule.add_mem_sup ⟨_, ⟨u, rfl⟩, rfl⟩ ⟨u, rfl⟩
  have hdom : (triangleMap R h).domain = X 0 := le_antisymm hP' fun u hu => (hP u hu).1
  have hd : ∀ u ∈ (triangleMap R h).domain, differential R D u ∈ (triangleMap R h).domain := by
    rw [hdom]
    exact (hX 0).1
  have hval : ∀ u : (triangleMap R h).domain, (triangleMap R h).toFun u = ρ u := fun u =>
    (hP u (hP' u u.2)).2
  obtain ⟨hc, hB, hac⟩ := isCompl_sup_of_isInternal hXi (fun k => (hX k).1) hXa
  obtain ⟨hc', hB', hac'⟩ := isCompl_sup_of_isInternal hYi (fun k => (hY k).1) hYa
  refine ⟨(differential R D).restrict hd, isRetract_of_isCompl Subtype.val_injective (fun _ => rfl)
    (by rwa [Submodule.range_subtype, hdom]) hB hac, isRetract_of_isCompl
      ((injective_iff_map_eq_zero _).2 fun u hu => Subtype.ext (hinj u (hP' u u.2) ?_))
      (fun u => ?_) ?_ hB' hac'⟩
  · rw [← hval, hu]
  · rw [hval, hval, ← hcomm u (hP' u u.2)]
    rfl
  · convert hc'
    rw [← hmap]
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, hP' u u.2, (hval u).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, (hP u hu).1⟩, hval _⟩

end Published3.Khovanov
