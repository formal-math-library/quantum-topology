/-
The dimensions of solutions for perturbations which are changed in some directions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Dimensions
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Dimensions
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Directions
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds

/-!
# Dimensions of solutions for perturbations in given directions

A perturbation of the equation on a four-orbifold is changed in finitely many directions.  If the
solutions of small dimension are regular on all bundles which are the same near a closed set, then
the solutions of the family of the changed equations have at least the dimension of the space of
parameters, or not much less.

## Main results

* `FurtherProofs.Orbifold.Family.IsRegularBelow.late`,
  `FurtherProofs.Orbifold.Family.HasDimensionsBelow.of_late`: the ends may begin later.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreDirections.hasDimensionsBelow`
-/

open Module Set
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {W : F.Ends N ε} {C : Set M}

namespace Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {U : Set Λ} {β : ℝ}

/-- **Regular families** are regular if the ends begin later. -/
theorem IsRegularBelow.late [Finite κ] {k : ℤ} (h : P.IsRegularBelow W C U k) (hβ : 0 ≤ β) :
    P.IsRegularBelow (W.late hβ) C U k where
  isClosed := h.isClosed
  mem x hx := h.mem x (hx.trans_le (sub_le_self _ hβ))
  isWithin := h.isWithin
  isRegularTo h' x := by
    refine (h.isRegularTo h' x).mono fun z hz => ⟨?_, hz.2⟩
    exact ((h'.ends W h.mem).isShift_late hβ).withLimits_eq x ▸ hz.1

/-- **The dimensions** do not depend on the start of the ends. -/
theorem HasDimensionsBelow.of_late [Finite κ] {m : ℤ} {hβ : 0 ≤ β}
    (h : P.HasDimensionsBelow (W.late hβ) C U m) (hW : ∀ x, 0 < W.time x → x ∈ C) :
    P.HasDimensionsBelow W C U m where
  isClosed := h.isClosed
  mem := hW
  isWithin := h.isWithin
  hasDimensionsFrom h' x _ z hz hzU := h.hasDimensionsFrom h' (x := x) z ⟨hz.1,
    (((h'.ends W hW).isShift_late hβ).withLimits_eq x).ge hz.2.1, hz.2.2⟩ hzU

end Family

/-- The dimension of a solution with more parameters. -/
private theorem hasDimension_sub [Finite κ] [∀ k, ConnectedSpace (N k).Slice]
    {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] {P : Family F Λ}
    {P' : Family F Λ'} (hN : ∀ k, (N k).term.IsRegular) (hP : P.IsCylindrical W)
    (hP' : P'.IsCylindrical W) (h : P'.fixedTerm = P.fixedTerm) {l : Λ} {l' : Λ'}
    {A : M → FormSpace} {x : ∀ k, (N k).CriticalClass}
    (hs : (P.problem fun _ _ => ()).IsSolution (l, A))
    (he : (P'.problem fun _ _ => ()).equation (l', A) = 0) (hx : A ∈ W.withLimits x) {d : ℤ}
    (hd : (P.problem fun _ _ => ()).HasDimension (l, A) d) :
    (P'.problem fun _ _ => ()).HasDimension (l', A) (d - finrank ℝ Λ + finrank ℝ Λ') := by
  obtain ⟨c₀, -, h₀, -⟩ := W.exists_hasIndices hN hP.isAdapted
    (Q := fun k => (N k).perturbation) fun k => ⟨0, fun i A _ t y _ => by
      rcases i with i | i <;> exact one_smul ℝ _⟩
  obtain ⟨d₁, h1, h2⟩ := h₀.exists_hasDimension (z := (l, A)) hN hP.isAdapted
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) (hP.isStraight l) hs.isField
      hs.equation_eq_zero hx
  rw [← h] at h₀
  obtain ⟨d₂, h3, h4⟩ := h₀.exists_hasDimension (z := (l', A)) hN hP'.isAdapted
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) (hP'.isStraight l') hs.isField he hx
  obtain rfl := QuaternionBundle.Ends.hasDimension_eq hd h1
  have h5 : d₂ = d - finrank ℝ Λ + finrank ℝ Λ' := by
    have h5 : (d₂ : ℝ) = ((d - finrank ℝ Λ + finrank ℝ Λ' : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h5
  rwa [← h5]

/-- **Families of directions**: each direction adds one to the dimension. -/
theorem QuaternionBundle.Ends.AreDirections.hasDimensionsBelow [Finite κ]
    [∀ k, ConnectedSpace (N k).Slice] {𝒟 : Type} [Fintype 𝒟] {K : Set M} {R : 𝒟 → Perturbation F}
    (h : W.AreDirections K R) (hN : ∀ k, (N k).term.IsRegular) (hR : ∀ D, (R D).IsWithin C)
    {Q : Perturbation F} (hQ : (Q.family Unit).IsCylindricalAfter W 0) {k : ℤ}
    (hQk : (Q.family Unit).IsRegularBelow W C univ k) :
    (h.family Q).HasDimensionsBelow W C {0} (Fintype.card 𝒟 + min (k + 1) 0) := by
  have hC := hQk.isClosed
  have hP : (h.family Q).IsWithin C := ⟨hQk.isWithin.fixedTerm, Sum.rec (fun m => m.elim) hR⟩
  refine ⟨hC, hQk.mem, hP, fun {T' F'} h' x d z hz hz0 => ?_⟩
  obtain ⟨l, A⟩ := z
  obtain rfl : l = 0 := hz0
  obtain ⟨hs, hx, hd⟩ := hz
  have h1 := (h.isCylindricalAfter Q le_rfl hQ).isCylindrical.carry_of_isRelative h' hC hP hQk.mem
  have h2 := hQ.isCylindrical.carry_of_isRelative h' hC hQk.isWithin hQk.mem
  obtain ⟨B, hB, hBA⟩ := h'.exists_eqOn hC hs.isField.1
  have h3 : (h'.carryFamily hC hQk.isWithin).term () A = (h'.carryFamily hC hP).term 0 A := by
    rw [h'.term_carryFamily hC hP hB hs.isField.1 hBA, h'.term_carryFamily hC _ hB hs.isField.1 hBA,
      h.family_term, Q.family_term]
    simp
  have he : ((h'.carryFamily hC hQk.isWithin).problem fun _ _ => ()).equation ((), A) = 0 := by
    refine Eq.trans (funext fun y => ?_) hs.equation_eq_zero
    exact congrArg (F'.theory.equation _ A y + ·) (congrFun h3 y)
  have h4 := hasDimension_sub (l := 0) (l' := ()) (A := A) hN h1 h2 rfl hs he hx hd
  rw [finrank_fintype_fun_eq_card, finrank_zero_of_subsingleton (M := Unit)] at h4
  by_contra hd'
  have h5 := (hQk.isRegularTo h' x).nonneg (z := ((), A)) ⟨⟨hs.isField, he, rfl⟩, hx, mem_univ _⟩ h4
    (by omega)
  omega

end FurtherProofs.Orbifold
