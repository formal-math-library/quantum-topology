/-
Families of perturbations on related bundles over an orbifold with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylindrical

/-!
# Families on the ends of related bundles

Two bundles are the same near a closed set which contains the ends.  A family of perturbations which
is that of the slices far out is carried from one bundle to the other, and is then again that of the
slices.

## Main result

* `FurtherProofs.Orbifold.Family.IsCylindrical.carry_of_isRelative`.
-/

open Set
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {T T' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {P : Family F Λ} {W : F.Ends N ε} {C : Set M}

/-- **Families which are those of the slices far out** are so on related bundles. -/
theorem Family.IsCylindrical.carry_of_isRelative (hP : P.IsCylindrical W) (h : F'.IsRelative F C)
    (hC : IsClosed C) (hPC : P.IsWithin C) (hW : ∀ x, 0 < W.time x → x ∈ C) :
    (h.carryFamily hC hPC).IsCylindrical (h.ends W hW) := by
  have key {Q : Perturbation F} (hQ : Q.IsWithin C) {π : M → ℝ} (hQπ : Q.IsLocalOver π) :
      (h.carryTerm hC hQ).IsLocalOver π := fun f g x hfg => by
    rw [h.majorant_carryTerm, h.majorant_carryTerm]
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      exact hQπ _ _ x fun y hy => indicator_eq_indicator Iff.rfl (hfg y hy)
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  obtain ⟨R, hR⟩ := hP.isAdapted
  obtain ⟨S, h1, h2⟩ := hP.exists_isLocalOver
  refine ⟨hP.isStraight, ⟨max R 0, fun k A hA t y ht => ?_⟩, S, key hPC.fixedTerm h1,
    fun m => key (hPC.localTerm m) (h2 m)⟩
  obtain ⟨B, hB, hBA⟩ := h.exists_eqOn hC hA
  have h3 (y : (N k).Slice) : B ((W.endAt k).map (t, y)) = A ((W.endAt k).map (t, y)) :=
    hBA (hW _ ((W.isEndSystem.apply_map k (t, y) (((W.endAt k).mem_source_map _).2
      ((le_max_right _ _).trans_lt ht))).symm ▸ (le_max_right _ _).trans_lt ht))
  have h4 : (W.toEnd k).slice B t = ((h.ends W hW).toEnd k).slice A t :=
    funext fun y => congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) (h3 y)
  refine (congrFun (h.carryTerm_eq hC hPC.fixedTerm hB hA hBA) _).trans ?_
  exact (hR k B hB t y ((le_max_left _ _).trans_lt ht)).trans (h4 ▸ rfl)

end FurtherProofs.Orbifold
