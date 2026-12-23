/-
The parities of bordisms over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Invariance
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.StretchedComposite
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Parities
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Matrix

/-!
# Parities of bordisms over orbifolds

The indices of the linearised equations on a bordism have the parity of the degrees of their limits,
up to a constant.  This constant does not depend on the metric and on the perturbation.  It is the
same for isomorphic bordisms, and the constants of the two parts of a composite add up.

## Main definition

* `FurtherProofs.Orbifold.Bordism.HasParity X c`: the constant is `c`.

## Main results

* `FurtherProofs.Orbifold.Bordism.exists_hasParity`: every bordism has a parity.
* `FurtherProofs.Orbifold.Bordism.IsIsomorphism.hasParity`: isomorphic bordisms.
* `FurtherProofs.Orbifold.Bordism.IsComposite.hasParity`: **composites**.
* `FurtherProofs.Orbifold.Bordism.IsCount.sum_degrees_eq`: the numbers of solutions.
-/

open scoped Manifold
open Manifold Module Set
open FurtherProofs.InstantonKnot (ImaginaryForm isInvertible_carried)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I' N] [MeasurableSpace N] [BorelSpace N] [T2Space N] {T : MetricFrame I M 4}
  {T' : MetricFrame I' N 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'} {E₀ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀]
  [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless]
  {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

/-- Families which correspond have the same parity. -/
private theorem QuaternionBundle.Ends.IsMatching.hasParity {W : F.Ends S ε} {W' : F'.Ends S ε}
    {P : Family F Λ} {P' : Family F' Λ} {φ a b G a₀ b₀}
    (h : IsMatching W W' P P' φ a b (fun _ => id) G a₀ b₀) {e : (∀ k, (S k).CriticalClass) → ZMod 2}
    (he : W'.HasParity P' e) : W.HasParity P e :=
  fun _ z hz _ _ _ hS hi => he (z := (z.1, φ z.2)) (h.mem_withLimits hz)
    (InstantonKnot.Orientation.corner_carried_eq (h.fieldOperator_apply z) hS)
      (isInvertible_carried hi)

end

namespace Bordism

variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {X X' : Bordism N N'} {j U} {c c' : ZMod 2}

variable (X c) in
/-- The parity of the linearised equations on the bordism `X` is `c` plus the sum of the degrees of
the limits. -/
def HasParity : Prop :=
  ∀ (m : X.Model) ⦃Λ : Type⦄ [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    ⦃P : Family m.bundle Λ⦄, P.IsCylindrical m.ends →
      m.ends.HasParity P fun x => c + ∑ e, (Sum.elim N N' e).degree (x e)

omit [Fintype ι] [Fintype κ] in
private theorem isRegular_slice (e : ι ⊕ κ) : (slice N N' e).term.IsRegular :=
  (Sum.elim N N' e).isRegular

/-- Families on isomorphic bordisms with the same parity. -/
private theorem IsIsomorphism.exists_parity_eq (h : X.IsIsomorphism X' j U) (m : X.Model)
    (m' : X'.Model) : ∃ (P : Family m.bundle Unit) (P' : Family m'.bundle Unit),
      P.IsCylindrical m.ends ∧ P'.IsCylindrical m'.ends ∧
        ∀ ⦃e⦄, m'.ends.HasParity P' e → m.ends.HasParity P e := by
  obtain ⟨ρ, hρ, hj, hE⟩ := h.exists_isEquivalence m m'
  obtain ⟨P, h0, hPw, -, hP⟩ := m'.exists_isRegularOver (R := ρ + 2) (by linarith)
  have hG (l x) : ((P.metric l).toFun x).PosDef := by
    have h1 : ((P.metric l).toFun x) = 1 := congrArg (fun G => G.toFun x) h0
    exact h1 ▸ Matrix.PosDef.one
  have hC : IsClosed {x | ρ + 2 ≤ m'.ends.time x} :=
    isClosed_le continuous_const m'.ends.isEndSystem.contMDiff.continuous
  have hK (x) (hx : m.ends.time x ≤ ρ) : ¬ρ + 2 ≤ m'.ends.time (j x) := fun h1 => by
    have h2 := hE.max_time_eq hj le_rfl hρ x
    rw [max_eq_left hx, max_eq_right (by linarith)] at h2
    linarith
  have h3 := Family.isImage_carry hPw hE hC hK hG (c := fun _ _ => ())
    (c' := fun _ _ => ()) fun _ _ => rfl
  exact ⟨_, P, hP.isCylindrical.carry hPw hE hC hK hj, hP.isCylindrical, fun e he =>
    (h3.isMatching_symm (W := m'.ends) (W' := m.ends) hj (fun _ _ _ _ => rfl) 0).hasParity he⟩

/-- One family on one of two isomorphic bordisms gives the parity of the other one. -/
private theorem IsIsomorphism.hasParity_of_model (h : X.IsIsomorphism X' j U) {m : X.Model}
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {P : Family m.bundle Λ} (hP : P.IsCylindrical m.ends)
    (he : m.ends.HasParity P fun x => c + ∑ e, (Sum.elim N N' e).degree (x e)) :
    X'.HasParity c := by
  intro m' Λ' _ _ _ P' hP'
  obtain ⟨Q, Q', hQ, hQ', h1⟩ := h.exists_parity_eq m m'
  obtain ⟨e', he'⟩ := m'.ends.exists_hasParity isRegular_slice hP'.isAdapted hP'.isStraight
  exact (h1 (he'.congr hP' hQ' isRegular_slice)).eq he hQ hP isRegular_slice ▸ he'

/-- **Every bordism has a parity.** -/
theorem exists_hasParity (X : Bordism N N') : ∃ c, X.HasParity c := by
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨P, -, -, -, hP⟩ := m.exists_isRegularOver one_pos
  obtain ⟨c, hc⟩ := m.ends.exists_hasParity_sum hP.isCylindrical isRegular_slice
    fun e => (Sum.elim N N' e).hasParity_cylinder
  exact ⟨c, X.isIsomorphism_refl.hasParity_of_model hP.isCylindrical hc⟩

/-- **Isomorphic bordisms** have the same parity. -/
theorem IsIsomorphism.hasParity (h : X.IsIsomorphism X' j U) (hX : X.HasParity c) :
    X'.HasParity c := by
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨P, -, -, -, hP⟩ := m.exists_isRegularOver one_pos
  exact h.hasParity_of_model hP.isCylindrical (hX m hP.isCylindrical)

/-- The parity is unique if there are generators at all ends. -/
theorem HasParity.eq (h : X.HasParity c) (h' : X.HasParity c') (hN : ∀ i, Nonempty (N i).Generator)
    (hN' : ∀ k, Nonempty (N' k).Generator) : c = c' := by
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨P, -, -, -, hP⟩ := m.exists_isRegularOver one_pos
  have h1 := (h m hP.isCylindrical).eq (h' m hP.isCylindrical) hP.isCylindrical hP.isCylindrical
    isRegular_slice
  exact add_right_cancel (congrFun h1
    (limits (fun i => Classical.arbitrary (N i).Generator) fun k => Classical.arbitrary _))

/-- The limits of solutions of dimension zero in a family with parameters in `Λ`. -/
theorem HasParity.sum_degrees_eq (hX : X.HasParity c) {m : X.Model} {Λ : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family m.bundle Λ}
    (hP : P.IsCylindrical m.ends) {x : ∀ i, (N i).Generator} {y : ∀ k, (N' k).Generator}
    {K : Set (Λ × (X.Space → FormSpace))} (hK : ∀ z ∈ K, z.2 ∈ m.ends.withLimits (limits x y)) {sgn}
    (h0 : (P.problem fun _ _ => ()).number K sgn ≠ 0) :
    ∑ i, degrees x i + ∑ k, degrees y k = c + finrank ℝ Λ := by
  have h1 := (hX m hP).eq_of_number_ne_zero hK h0
  rw [finrank_zero_of_subsingleton (M := Unit), add_zero] at h1
  replace h1 : c + (∑ i, degrees x i + ∑ k, degrees y k) = finrank ℝ Λ :=
    (congrArg (c + ·) (Fintype.sum_sum_type _)).symm.trans h1
  linear_combination h1 - CharTwo.add_self_eq_zero c

/-- **The numbers of solutions** vanish if the sum of the degrees is not the parity. -/
theorem IsCount.sum_degrees_eq {r r'} {a : Entries N N'} (h : IsCount X r r' a)
    (hX : X.HasParity c) {x : ∀ i, (N i).Generator} {y : ∀ k, (N' k).Generator}
    (hxy : a x y ≠ 0) : ∑ i, degrees x i + ∑ k, degrees y k = c := by
  obtain ⟨-, -, m, P, o, -, -, hP, -, rfl⟩ := h
  have h1 := hX.sum_degrees_eq hP.isCylindrical (fun z hz => hz.1) hxy
  rwa [finrank_zero_of_subsingleton, Nat.cast_zero, add_zero] at h1

/-- **The parities of the parts** of a composite add up. -/
theorem IsComposite.hasParity {ι₁ ι₂ κ₁ κ₂ η η' : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
    [Fintype κ₂] [Fintype η] [Fintype η'] [IsEmpty η'] {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice}
    {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
    {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
    {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)} {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')}
    {left right e e'} [Nonempty L.Space] [Nonempty R.Space]
    (h : X.IsComposite L R left right e e') (hL : L.HasParity c) (hR : R.HasParity c')
    (hK : ∀ k, Nonempty (K k).Generator) : X.HasParity (c + c') := by
  have hKc (k : η) : ConnectedSpace (SliceType.datum (K k)).Slice := (K k).connectedSpace
  obtain ⟨m₁⟩ := L.nonempty_model
  obtain ⟨m₂⟩ := R.nonempty_model
  obtain ⟨P', h1', -, hs', hP'⟩ := m₁.exists_isRegularOver one_pos
  obtain ⟨P'', h1'', -, hs'', hP''⟩ := m₂.exists_isRegularOver one_pos
  obtain ⟨t, ht, s, s', ρ, m, Y, Q, hst, hQ, -⟩ := h.exists_isStretching hP'.isCylindrical
    hP''.isCylindrical h1' h1'' one_pos one_pos hs' hs''
  -- the parities for the ends of the halves of a long neck
  have hl : (m₁.leftEnds.late ht).HasParity P' fun x =>
      c + (∑ k, (K k).degree (x (.inl k)) + ∑ k, (Sum.elim N₁ N₁' k).degree (x (.inr k))) := by
    refine (hL m₁ hP'.isCylindrical).of_withLimits fun x => ⟨Sum.rec
      (Sum.rec (fun i => x (.inr (.inl i))) isEmptyElim)
      (Sum.rec (fun k => x (.inr (.inr k))) fun k => x (.inl k)), ?_, ?_⟩
    · rw [(m₁.leftEnds.isShift_late ht).withLimits_eq]
      exact (m₁.isReindexed_leftEnds.withLimits_eq (by rintro (k | k | k) <;> rfl)).subset
    · simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, Sum.elim_inl,
        Sum.elim_inr]
      ring
  have hr : (m₂.rightEnds.late ht).HasParity P'' fun x =>
      c' + (∑ k, (K k).degree (x (.inl k)) + ∑ k, (Sum.elim N₂ N₂' k).degree (x (.inr k))) := by
    refine (hR m₂ hP''.isCylindrical).of_withLimits fun x => ⟨Sum.rec
      (Sum.rec (fun i => x (.inr (.inl i))) fun k => x (.inl k))
      (Sum.rec (fun k => x (.inr (.inr k))) isEmptyElim), ?_, ?_⟩
    · rw [(m₂.rightEnds.isShift_late ht).withLimits_eq]
      exact (m₂.isReindexed_rightEnds.withLimits_eq (by rintro (k | k | k) <;> rfl)).subset
    · simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, Sum.elim_inl,
        Sum.elim_inr]
      ring
  have hN (e : _ ⊕ _) : (Sum.elim (slice N₁ N₁') (slice N₂ N₂') e).term.IsRegular := by
    rcases e with e | e
    exacts [isRegular_slice e, isRegular_slice e]
  have hQ₀ := (hQ 0).2.1
  obtain ⟨a, ha⟩ := ((m 0).outerEnds.late ht).exists_hasParity hN hQ₀.isAdapted hQ₀.isStraight
  refine X.isIsomorphism_refl.hasParity_of_model (P := Q 0)
    ((m 0).isReindexed_ends.isCylindrical (hQ₀.of_late ht)) (ha.of_withLimits fun x => ⟨Sum.rec
      (Sum.rec (fun i => x (.inl (.inl i))) fun k => x (.inr (.inl k)))
      (Sum.rec (fun i => x (.inl (.inr i))) fun k => x (.inr (.inr k))), ?_, ?_⟩)
  · rw [((m 0).outerEnds.isShift_late ht).withLimits_eq]
    exact ((m 0).isReindexed_ends.withLimits_eq
      (by rintro ((k | k) | (k | k)) <;> rfl)).subset
  · have h1 := (hst.joinsEnds 0).parity_eq_add (hst.hasOuterEnds 0) (fun k => (K k).isRegular)
      isRegular_slice isRegular_slice hQ₀ hst.isCylindrical_left hst.isCylindrical_right ha hl hr
      (fun k => Classical.arbitrary (K k).Generator)
    refine Eq.trans ?_ (h1 _ _).symm
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    linear_combination -CharTwo.add_self_eq_zero (∑ k, (K k).degree (Classical.arbitrary _))

end Bordism

end FurtherProofs.Orbifold
