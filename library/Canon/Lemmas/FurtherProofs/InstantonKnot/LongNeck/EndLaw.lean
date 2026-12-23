/-
Signs and integrals at a neck in an end of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FunctionIntegrand
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.WedgeOrder

/-!
# Signs and integrals at a neck in an end

A far part of an end of a four-manifold is a long neck between the manifold and the cylinder over
the end.  Coherent signs for the equation on the manifold are glued there from those on the two
halves.  The integrals over the solutions with given limits do not depend on the names and the times
of the ends.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.integral_mono`: integrals for other ends with
  the same limits.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.integral_wedge_comm`: products in the other
  order.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasParity.eq_of_integral_ne_zero`: the parity
  of the dimension.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsCoherent.isGlued_endNeck_unit`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsCoherent.isGlued_swap_endNeck_unit`: the
  signs are glued.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)
open FurtherProofs.InstantonKnot.SliceDatum (limits)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ κ' : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ} {W : F.Ends N ε} {W' : F.Ends N' ε'}
  {P : Perturbation F} {x : ∀ k, (N k).CriticalClass} {x' : ∀ k, (N' k).CriticalClass} {i j : ℕ}

/-- **The integrals** for other ends with the same limits. -/
theorem integral_mono (hW : W'.withLimits x' = W.withLimits x)
    (o : (P.family Unit).Signs (W.withLimits x))
    {h : {z : Unit × (M → FormSpace) | z.2 ∈ W'.withLimits x'} ⊆ {z | z.2 ∈ W.withLimits x}}
    (Ω : SectionForm M FormSpace i) :
    W'.integral (P := P) (Problem.Signs.mono o h) Ω = W.integral o Ω := by
  have key {S S' : Set (M → FormSpace)} (hS : S' = S) (o : (P.family Unit).Signs S)
      (h : {z : Unit × (M → FormSpace) | z.2 ∈ S'} ⊆ {z | z.2 ∈ S})
      (_ : P.problem.IsInvariant {z : Unit × (M → FormSpace) |
        z.2 ∈ S ∧ P.problem.HasDimension z i})
      (_ : P.problem.IsInvariant {z : Unit × (M → FormSpace) |
        z.2 ∈ S' ∧ P.problem.HasDimension z i}) :
      P.problem.integral {z : Unit × (M → FormSpace) | z.2 ∈ S' ∧ P.problem.HasDimension z i}
        (Problem.Signs.mono o h).sgn (Ω.onPairs Unit) =
      P.problem.integral {z : Unit × (M → FormSpace) | z.2 ∈ S ∧ P.problem.HasDimension z i}
        o.sgn (Ω.onPairs Unit) := by
    subst hS
    rfl
  exact congrArg Complex.ofReal (key hW o h
    (inferInstanceAs (P.problem.IsInvariant (W.ofDimension P.problem x i)))
    (inferInstanceAs (P.problem.IsInvariant (W'.ofDimension P.problem x' i))))

/-- **The integrals of products** in the other order. -/
theorem integral_wedge_comm (o : (P.family Unit).Signs (W.withLimits x))
    (Ω : SectionForm M FormSpace i) (Ω' : SectionForm M FormSpace j) :
    W.integral o (Ω.wedge Ω') = (-1) ^ (i * j) * W.integral o (Ω'.wedge Ω) := by
  have h {m n : ℕ} (hm : m = n) (Ω : SectionForm M FormSpace n) (Ω' : SectionForm M FormSpace m)
      (c : ℝ) (h : ∀ A a, Ω' A a = c * Ω A (a ∘ finCongr hm.symm)) :
      W.integral o Ω' = c * W.integral o Ω := by
    subst hm
    rw [← integral_const_smul]
    exact congrArg (W.integral o) (funext fun A => AlternatingMap.ext fun a => h A a)
  exact (h (add_comm i j) (Ω'.wedge Ω) (Ω.wedge Ω') ((-1) ^ (i * j)) fun A a =>
    Ω.wedge_comm_apply Ω' A a).trans (by push_cast; rfl)

variable [J.Boundaryless] [SigmaCompactSpace M] [Finite κ]

/-- **The parity of the dimension** of solutions over which some form has an integral. -/
theorem HasParity.eq_of_integral_ne_zero {e : (∀ k, (N k).CriticalClass) → ZMod 2}
    (he : W.HasParity (P.family Unit) e) (hW : W.IsRegularUpTo P i)
    {o : (P.family Unit).Signs (W.withLimits x)} {Ω : SectionForm M FormSpace i}
    (h : W.integral o Ω ≠ 0) : e x = i := by
  obtain ⟨z⟩ : Nonempty (P.problem.SolutionSpace (W.ofDimension P.problem x i)) := by
    by_contra h0
    have : IsEmpty (OrbitSpace F.boundedGaugeGroup
      (P.problem.SolutionSpace (W.ofDimension P.problem x i))) :=
        ⟨fun q => h0 ⟨q.exists_mk_eq.choose⟩⟩
    exact h ((congrArg Complex.ofReal integral_of_isEmpty).trans Complex.ofReal_zero)
  have hz := hW.isRegularPoint le_rfl z
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC' := F.imaginaryForms.isEmbedded hC
  have h1 := isInvertible_bordered (hz.isInvertible z.isSolution.isField hC')
  obtain ⟨L, hL, -⟩ := id hz
  have h2 := he (x := x) (z := ((), z.field)) z.mem.1 ((corner_bordered _).trans ?_) h1
  · rw [← h2]
    simp [finrank_zero_of_subsingleton]
  · refine Eq.trans ?_ (hL.fieldOperator_eq z.isSolution.isField).symm
    rw [← hL.linearization_eq]
    rfl

variable {k : κ} {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
  {o : ∀ x, (P.family Unit).Signs (W.withLimits x)} {a : (∀ k, (N k).CriticalClass) → ZMod 2}
  {a₀ : (∀ i, (Sum.elim (fun _ : Fin 1 => N k) (fun _ : Fin 1 => N k) i).CriticalClass) → ZMod 2}
  (ho : W.IsCoherent r d o₀ (P.family Unit) o) (ha : W.HasParity (P.family Unit) a)
  (ha₀ : (N k).cylinder.HasParity ((N k).family Unit) a₀)
include ho ha ha₀

set_option linter.unusedSectionVars false in
open Classical in
/-- **Coherent signs at a neck in an outgoing end**, for the equation without parameters. -/
theorem IsCoherent.isGlued_endNeck_unit (hk : ε k = 1)
    {W₁ : Ioi (0 : ℝ) → F.Ends (Sum.elim (fun j : {j // j ≠ k} => N j) fun _ : Fin 1 => N k)
      (Sum.elim (fun j => ε j) fun _ => 1)} (hW₁ : ∀ r, (W.split k hk).swap.IsShift (W₁ r))
    (h' : ∀ r : Ioi (0 : ℝ), F.imaginaryForms.IsIdentification F.imaginaryForms
      (W.endNeck k r.2).left)
    (h'' : ∀ r : Ioi (0 : ℝ), (N k).bundle.cylinder.imaginaryForms.IsIdentification
      F.imaginaryForms (W.endNeck k r.2).right)
    (x : ∀ j, (N j).CriticalClass) (B : ∀ i, {B // (Sum.elim (fun _ : Fin 1 => N k)
      (fun j : {j // j ≠ k} => N j) i).term.IsCritical B}) (B' : ∀ i, {B // (Sum.elim
        (fun _ : Fin 1 => N k) (fun _ : Fin 1 => N k) i).term.IsCritical B})
    (h : ∀ i, B (.inl i) = B' (.inl i))
    (hx : ∀ j : {j // j ≠ k}, (⟦B (.inr j)⟧ : (N j).CriticalClass) = x j)
    (hx' : ∀ i, (⟦B' (.inr i)⟧ : (N k).CriticalClass) = x k) :
    Orientation.IsGlued atTop
      (fun r : Ioi (0 : ℝ) => (W.endNeck k r.2).pieces (ImaginaryForm 4) (h' r) (h'' r))
      (fun _ _ _ => (-1) ^ (a₀ (limits ⟦B (.inl 0)⟧ (x k)) * a (update x k ⟦B (.inl 0)⟧)).val *
        W.changeSign r d x k ⟦B (.inl 0)⟧)
      (fun r => (W₁ r).nearSigns ((hW₁ r).signs (swapSigns (W.splitSigns hk o))) univ
        (LongNeck.outerLimits B B'))
      ((W.split k hk).nearSigns (W.splitSigns hk o) univ B)
      (((N k).laterCylinder 4).nearSigns (((N k).isShift_laterCylinder 4).signs (o₀ k)) univ
        B') := by
  obtain ⟨U, hU, h1⟩ := ho.isGlued_endNeck ha ha₀ hk le_rfl hW₁ h' h'' x () B B' h hx hx'
  let f (r : Ioi (0 : ℝ)) (z : T.FieldSpace {z : Unit × (M → FormSpace) |
      z.1 ∈ univ ∧ z.2 ∈ (W₁ r).near (LongNeck.outerLimits B B')}) :
      T.FieldSpace {z : (Unit × Unit) × (M → FormSpace) |
        z.1 ∈ U ×ˢ univ ∧ z.2 ∈ (W₁ r).near (LongNeck.outerLimits B B')} :=
    ⟨(((), ()), z.1.2), ⟨mem_of_mem_nhds hU, _root_.trivial⟩, z.2.2⟩
  let f₁ (z : T.FieldSpace {z : Unit × (M → FormSpace) |
      z.1 ∈ univ ∧ z.2 ∈ (W.split k hk).near B}) :
      T.FieldSpace {z : Unit × (M → FormSpace) | z.1 ∈ U ∧ z.2 ∈ (W.split k hk).near B} :=
    ⟨z.1, mem_of_mem_nhds hU, z.2.2⟩
  refine Orientation.IsGlued.comap (φ := id) h1 (f := f) (f₁ := f₁) (f₂ := id) tendsto_id
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ => rfl
  · exact fun _ _ _ => rfl
  · exact fun r z => (Problem.fieldOperator_change (P := (P.family Unit).problem fun _ _ => ())
      (.prodUnique ℝ Unit Unit) (.refl ℝ Unit) (z := (((), ()), z.1.2))).symm
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact fun r z _ _ S => rfl
  · exact fun z _ _ S => rfl
  · exact fun z _ _ S => rfl

set_option linter.unusedSectionVars false in
open Classical in
/-- **Coherent signs at a neck in an incoming end**, for the equation without parameters. -/
theorem IsCoherent.isGlued_swap_endNeck_unit (hk : ε k = -1)
    {W₁ : Ioi (0 : ℝ) → F.Ends (Sum.elim (fun _ : Fin 1 => N k) fun j : {j // j ≠ k} => N j)
      (Sum.elim (fun _ => -1) fun j => ε j)} (hW₁ : ∀ r, (W.split k hk).IsShift (W₁ r))
    (h' : ∀ r : Ioi (0 : ℝ), (N k).bundle.cylinder.imaginaryForms.IsIdentification F.imaginaryForms
      (W.endNeck k r.2).swap.left)
    (h'' : ∀ r : Ioi (0 : ℝ), F.imaginaryForms.IsIdentification F.imaginaryForms
      (W.endNeck k r.2).swap.right)
    (x : ∀ j, (N j).CriticalClass) (B : ∀ i, {B // (Sum.elim (fun _ : Fin 1 => N k)
      (fun _ : Fin 1 => N k) i).term.IsCritical B}) (B' : ∀ i, {B // (Sum.elim
        (fun _ : Fin 1 => N k) (fun j : {j // j ≠ k} => N j) i).term.IsCritical B})
    (h : ∀ i, B (.inl i) = B' (.inl i)) (hx : ∀ i, (⟦B (.inr i)⟧ : (N k).CriticalClass) = x k)
    (hx' : ∀ j : {j // j ≠ k}, (⟦B' (.inr j)⟧ : (N j).CriticalClass) = x j) :
    Orientation.IsGlued atTop
      (fun r : Ioi (0 : ℝ) => (W.endNeck k r.2).swap.pieces (ImaginaryForm 4) (h' r) (h'' r))
      (fun _ _ _ => (-1) ^ (a (update x k ⟦B (.inl 0)⟧) * a₀ (limits (x k) ⟦B (.inl 0)⟧)).val *
        W.changeSign r d x k ⟦B (.inl 0)⟧)
      (fun r => (W₁ r).nearSigns ((hW₁ r).signs (W.splitSigns hk o)) univ
        (LongNeck.outerLimits B B'))
      (((N k).laterCylinder (-4)).swap.nearSigns
        (swapSigns (((N k).isShift_laterCylinder (-4)).signs (o₀ k))) univ B)
      ((W.split k hk).nearSigns (W.splitSigns hk o) univ B') := by
  obtain ⟨U, hU, h1⟩ := ho.isGlued_swap_endNeck ha ha₀ hk le_rfl hW₁ h' h'' x () B B' h hx hx'
  let f (r : Ioi (0 : ℝ)) (z : T.FieldSpace {z : Unit × (M → FormSpace) |
      z.1 ∈ univ ∧ z.2 ∈ (W₁ r).near (LongNeck.outerLimits B B')}) :
      T.FieldSpace {z : (Unit × Unit) × (M → FormSpace) |
        z.1 ∈ univ ×ˢ U ∧ z.2 ∈ (W₁ r).near (LongNeck.outerLimits B B')} :=
    ⟨(((), ()), z.1.2), ⟨_root_.trivial, mem_of_mem_nhds hU⟩, z.2.2⟩
  let f₂ (z : T.FieldSpace {z : Unit × (M → FormSpace) |
      z.1 ∈ univ ∧ z.2 ∈ (W.split k hk).near B'}) :
      T.FieldSpace {z : Unit × (M → FormSpace) | z.1 ∈ U ∧ z.2 ∈ (W.split k hk).near B'} :=
    ⟨z.1, mem_of_mem_nhds hU, z.2.2⟩
  refine Orientation.IsGlued.comap (φ := id) h1 (f := f) (f₁ := id) (f₂ := f₂) tendsto_id
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ => rfl
  · exact fun _ _ _ => rfl
  · exact fun r z => (Problem.fieldOperator_change (P := (P.family Unit).problem fun _ _ => ())
      (.uniqueProd ℝ Unit Unit) (.refl ℝ Unit) (z := (((), ()), z.1.2))).symm
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact fun r z _ _ S => rfl
  · exact fun z _ _ S => rfl
  · exact fun z _ _ S => rfl

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
