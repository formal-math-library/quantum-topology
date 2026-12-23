/-
Khovanov's isomorphism of a third Reidemeister move in homology.
-/
import Canon.Lemmas.Khovanov.Transverse.SplittingClass
import Canon.Lemmas.KhovanovR3.LeeSplitting
import Canon.Lemmas.StatementNotions.TriangleIdentification
import Canon.Published3.Khovanov.TriangleMap

/-!
# The isomorphism of a third Reidemeister move in homology

## Main results

* `Published3.Khovanov.triangleMap_apply`: the value of the isomorphism on a chain `v + β v + w`.
* `Published3.Khovanov.exists_homologyEquiv_triangleMap`: the isomorphism of subcomplexes of a third
  Reidemeister move induces an isomorphism of Khovanov homology.
-/

namespace Published3.Khovanov

open Diagram KhovanovB KhovanovR3 StatementNotions

universe u

variable {R : Type u} [CommRing R] {D D' : PD} {a b c : D.Crossing} {x y z : D.Dart}
  {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart}

/-- The chains in the range of `partOver` are those over the states that satisfy the condition. -/
theorem mem_range_partOver {P : D.State → Prop} [DecidablePred P] {f : EnhancedState D → R} :
    f ∈ LinearMap.range (partOver R D P) ↔ ∀ S, f S ≠ 0 → P S.state := by
  refine ⟨?_, fun hf => ⟨f, funext fun S => ?_⟩⟩
  · rintro ⟨v, rfl⟩ S hS
    by_contra hP
    exact hS (by simp [partOver, hP])
  · by_cases hS : P S.state
    · simp [partOver, hS]
    · simp [partOver, hS, not_not.1 fun h => hS (hf S h)]

/-- The map `β` leads to states with the `0`-smoothing at `a` and keeps the smoothing of `c`. -/
theorem edgeCap_apply_ne_zero (hca : c ≠ a) (hcb : c ≠ b) {v : EnhancedState D → R} {t : Bool}
    (hv : ∀ S, v S ≠ 0 → S.state c = t) {S : EnhancedState D} (hS : edgeCap R D a b x v S ≠ 0) :
    S.state a = false ∧ S.state c = t := by
  have h1 : edgeCap R D a b x v S =
      ∑ T, edgeMap R D b v T * if IsSplitOff D a x false T S then (1 : R) else 0 := rfl
  rw [h1] at hS
  obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  have hTS : IsSplitOff D a x false T S := by
    by_contra hno
    exact hT (by rw [if_neg hno, mul_zero])
  have h2 : edgeMap R D b v T = ∑ U, v U * (edgeIncidence mulCoeff comulCoeff D b U T : R) := rfl
  have h3 : edgeMap R D b v T ≠ 0 := fun h0 => hT (by rw [h0, zero_mul])
  rw [h2] at h3
  obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
  have hv' : v U ≠ 0 := fun h0 => hU (by rw [h0, zero_mul])
  have hinc : edgeIncidence mulCoeff comulCoeff D b U T ≠ 0 := fun h0 => hU (by rw [h0]; simp)
  have hTU := (edgeIncidence_ne_zero hinc).2
  refine ⟨by rw [hTS.2.1, Function.update_self], ?_⟩
  rw [hTS.2.1, Function.update_of_ne hca, hTU, Function.update_of_ne hcb, hv U hv']

/-- A chain over some of the states that satisfy `P` is its part over these states. -/
theorem partOver_eq_self {P : D.State → Prop} [DecidablePred P] {v : EnhancedState D → R}
    (hv : ∀ S, v S ≠ 0 → P S.state) : partOver R D P v = v := by
  funext S
  by_cases hS : P S.state
  · simp [partOver, hS]
  · simp [partOver, hS, not_not.1 fun h => hS (hv S h)]

/-- A chain over states that do not satisfy `P` has no part over those that do. -/
theorem partOver_eq_zero {P : D.State → Prop} [DecidablePred P] {v : EnhancedState D → R}
    (hv : ∀ S, v S ≠ 0 → ¬ P S.state) : partOver R D P v = 0 := by
  funext S
  by_cases hS : P S.state
  · simp [partOver, hS, not_not.1 fun h => hv S h hS]
  · simp [partOver, hS]

/-- The parts of the chain `v + β v + w` are `v` and `w`. -/
theorem parts_eq (hca : c ≠ a) (hcb : c ≠ b) {v w : EnhancedState D → R}
    (hv : ∀ S, v S ≠ 0 → S.state a = true ∧ S.state b = false ∧ S.state c = false)
    (hw : ∀ S, w S ≠ 0 → S.state c = true) :
    partOver R D (fun s => s a = true ∧ s b = false ∧ s c = false)
        (v + edgeCap R D a b x v + w) = v ∧
      partOver R D (fun s => s c = true) (v + edgeCap R D a b x v + w) = w := by
  have hβ := fun S (hS : edgeCap R D a b x v S ≠ 0) =>
    edgeCap_apply_ne_zero hca hcb (fun S hS => (hv S hS).2.2) hS
  have h₁ := partOver_eq_self (P := fun s => s a = true ∧ s b = false ∧ s c = false) hv
  have h₂ := partOver_eq_zero (P := fun s => s a = true ∧ s b = false ∧ s c = false)
    fun S hS h => Bool.false_ne_true ((hβ S hS).1.symm.trans h.1)
  have h₃ := partOver_eq_zero (P := fun s => s a = true ∧ s b = false ∧ s c = false)
    fun S hS h => Bool.false_ne_true (h.2.2.symm.trans (hw S hS))
  have h₄ := partOver_eq_zero (P := fun s => s c = true)
    fun S hS h => Bool.false_ne_true ((hv S hS).2.2.symm.trans h)
  have h₅ := partOver_eq_zero (P := fun s => s c = true)
    fun S hS h => Bool.false_ne_true ((hβ S hS).2.symm.trans h)
  have h₆ := partOver_eq_self (P := fun s => s c = true) hw
  exact ⟨by rw [map_add, map_add, h₁, h₂, h₃, add_zero, add_zero],
    by rw [map_add, map_add, h₄, h₅, h₆, zero_add, zero_add]⟩

/-- The crossing `c` differs from `a` and `b`. -/
theorem IsTriangle.ne (h : IsTriangle D D' a b c x y z e r Ψ) : c ≠ a ∧ c ≠ b := by
  have ha := h.val_a
  have hb := h.val_b
  have hc := h.val_c
  exact ⟨fun hh => by rw [hh] at hc; omega, fun hh => by rw [hh] at hc; omega⟩

/-- A chain `v` over the states with the smoothings `1`, `0`, `0` at `a`, `b`, `c` and a chain `w`
over those with the `1`-smoothing at `c` give a chain `v + β v + w` of the domain, and its image
is `J v + β' (J v) + J w`. -/
theorem triangleMap_apply (h : IsTriangle D D' a b c x y z e r Ψ) {v w : EnhancedState D → R}
    (hv : ∀ S, v S ≠ 0 → S.state a = true ∧ S.state b = false ∧ S.state c = false)
    (hw : ∀ S, w S ≠ 0 → S.state c = true) (J : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R))
    (hJ : J = triangleIdentification R h.fst_x h.fst_y_z h.isOver_x h.isOver_y h.isOver_z
      rfl rfl rfl h.isOmega3At) :
    ∃ hu, triangleMap R h ⟨v + edgeCap R D a b x v + w, hu⟩ =
      J v + edgeCap R D' (e a) (e b) (e b, x.2 + 2 + r b) (J v) + J w := by
  obtain ⟨h₀, h₁⟩ := parts_eq (x := x) h.ne.1 h.ne.2 hv hw
  have hu : v + edgeCap R D a b x v + w ∈ (triangleMap R h).domain := by
    refine ⟨v + edgeCap R D a b x v + w, ?_⟩
    simp only [LinearMap.add_apply, LinearMap.comp_apply, h₀, h₁]
  subst hJ
  have key : ∀ (u : EnhancedState D → R) (hu : u ∈ (triangleMap R h).domain),
      triangleMap R h ⟨u, hu⟩ =
        triangleIdentification R h.fst_x h.fst_y_z h.isOver_x h.isOver_y h.isOver_z rfl rfl rfl
            h.isOmega3At (partOver R D (fun s => s a = true ∧ s b = false ∧ s c = false) u) +
          edgeCap R D' (e a) (e b) (e b, x.2 + 2 + r b)
            (triangleIdentification R h.fst_x h.fst_y_z h.isOver_x h.isOver_y h.isOver_z
              rfl rfl rfl h.isOmega3At
              (partOver R D (fun s => s a = true ∧ s b = false ∧ s c = false) u)) +
          triangleIdentification R h.fst_x h.fst_y_z h.isOver_x h.isOver_y h.isOver_z rfl rfl rfl
            h.isOmega3At (partOver R D (fun s => s c = true) u) :=
    fun _ _ => rfl
  refine ⟨hu, (key _ hu).trans ?_⟩
  rw [h₀, h₁]

/-- The isomorphism of subcomplexes sends cycles to cycles of the same height and degree, and it
induces an isomorphism of the homology of `D` with that of `D'`: every class of `D` contains a cycle
of the domain. -/
theorem exists_homologyEquiv_triangleMap (h : IsTriangle D D' a b c x y z e r Ψ) (i j : ℤ) :
    ∃ f : bracketHomology R D i j ≃ₗ[R] bracketHomology R D' i j,
      (∀ (u : (triangleMap R h).domain)
        (hu : u.1 ∈ LinearMap.ker (differential R D) ⊓ bracketPiece R D i j), ∃ hu',
          f (Submodule.Quotient.mk ⟨u, hu⟩) = Submodule.Quotient.mk ⟨triangleMap R h u, hu'⟩) ∧
      ∀ q : bracketHomology R D i j, ∃ (u : (triangleMap R h).domain)
        (hu : u.1 ∈ LinearMap.ker (differential R D) ⊓ bracketPiece R D i j),
          Submodule.Quotient.mk ⟨u, hu⟩ = q := by
  obtain ⟨hL, hΨ⟩ := isLeePosition_of_isOmega3At h.val_a h.val_b h.val_c h.val_apply h.fst_x
    h.fst_y_z h.isOver_x h.isOver_y h.isOver_z h.isOmega3At
  have ht : splitOff R D' (e a) (e b, x.2 + 2 + r b) false =
      splitOff R D' (e a) (dartEquiv e r (D.opp x)) false := by
    rw [← h.fst_x]
    rfl
  obtain ⟨X, Y, J', ρ, hX₀, -, hX, hY, hXi, hYi, hXa, hYa, -, -, hJS, hρ, hmap, hinj, hdeg,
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
  obtain ⟨f, hf⟩ := exists_bracketHomologyEquiv_of_splitting hX hY hXi hYi hXa hYa ρ hmap hinj hdeg
    hcomm i j
  refine ⟨f, fun u hu => ?_, fun q => ?_⟩
  · have hu₀ := hP' u u.2
    have hρu : triangleMap R h u = ρ u := (hP u hu₀).2
    have hmem : ρ u ∈ LinearMap.ker (differential R D') ⊓ bracketPiece R D' i j := by
      refine ⟨LinearMap.mem_ker.2 ?_, hdeg i j _ ⟨hu₀, hu.2⟩⟩
      rw [← hcomm _ hu₀, LinearMap.mem_ker.1 hu.1, map_zero]
    refine ⟨hρu ▸ hmem, (hf ⟨u, hu⟩ hmem hu₀).trans ?_⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext hρu.symm)
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨z₀, hz₀, hz⟩ := exists_mem_first_of_splitting hX hXi hXa z
    exact ⟨⟨z₀, (hP _ hz₀).1⟩, z₀.2, hz⟩

end Published3.Khovanov
