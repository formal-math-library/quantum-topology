/-
Families of equations which are carried to another bundle over a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Dimensions
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Transitive

/-!
# Families on related bundles

If the solutions of a family are regular on all bundles which are the same near a closed set, then
each of these bundles may be taken as the given one.  The same holds for lower bounds of the
dimension.

## Main results

* `FurtherProofs.Orbifold.Family.coincides_carryFamily`: families carried over in two steps.
* `FurtherProofs.Orbifold.Family.IsRegularBelow.carryFamily`
* `FurtherProofs.Orbifold.Family.HasDimensionsBelow.carryFamily`
-/


namespace FurtherProofs.Orbifold.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {T T' : MetricFrame I M 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {P : Family F Λ} {W : F.Ends N ε} {C : Set M}
  {K : Set Λ}

/-- **Families which are carried over in two steps** have the same equations as if they are carried
over at once. -/
theorem coincides_carryFamily {T'' : MetricFrame I M 4} {F'' : QuaternionBundle T''}
    (h : F''.IsRelative F' C) (h' : F'.IsRelative F C) (hC : IsClosed C) (hP : P.IsWithin C) :
    (((h.trans h' subset_rfl).carryFamily hC hP).problem fun _ _ => ()).Coincides
      ((h.carryFamily hC (h'.isWithin_carryFamily hC hP)).problem fun _ _ => ()) := by
  refine ⟨rfl, rfl, fun l hA hw => ?_⟩
  have h1 := hA.1.add (QuaternionBundle.isConnection_toForm hw)
  obtain ⟨B, hB, hBA⟩ := h.exists_eqOn hC h1
  obtain ⟨B', hB', hBB⟩ := h'.exists_eqOn hC hB
  exact (h.term_carryFamily hC _ hB h1 hBA l).trans ((h'.term_carryFamily hC hP hB' hB hBB l).trans
    ((h.trans h' subset_rfl).term_carryFamily hC hP hB' h1 (hBB.trans hBA) l).symm)

/-- **Regular families** are regular on each bundle which is the same near `C`. -/
theorem IsRegularBelow.carryFamily {k : ℤ} (h : P.IsRegularBelow W C K k)
    (hF : F'.IsRelative F C) :
    (hF.carryFamily h.isClosed h.isWithin).IsRegularBelow (hF.ends W h.mem) C K k where
  isClosed := h.isClosed
  mem := h.mem
  isWithin := hF.isWithin_carryFamily h.isClosed h.isWithin
  isRegularTo h' x := (coincides_carryFamily h' hF h.isClosed h.isWithin).isRegularTo_iff.2
    (h.isRegularTo (h'.trans hF subset_rfl) x)

/-- **Bounds of the dimension** hold on each bundle which is the same near `C`. -/
theorem HasDimensionsBelow.carryFamily {m : ℤ} (h : P.HasDimensionsBelow W C K m)
    (hF : F'.IsRelative F C) :
    (hF.carryFamily h.isClosed h.isWithin).HasDimensionsBelow (hF.ends W h.mem) C K m where
  isClosed := h.isClosed
  mem := h.mem
  isWithin := hF.isWithin_carryFamily h.isClosed h.isWithin
  hasDimensionsFrom h' x d z := fun ⟨hz, hx, L, hL, hd⟩ hzK => by
    have h1 := coincides_carryFamily h' hF h.isClosed h.isWithin
    exact h.hasDimensionsFrom (h'.trans hF subset_rfl) z ⟨h1.isSolution_iff.1 hz, hx, L,
      (h1.isLinearization_iff hz.isField).1 hL, hd⟩ hzK

end FurtherProofs.Orbifold.Family
