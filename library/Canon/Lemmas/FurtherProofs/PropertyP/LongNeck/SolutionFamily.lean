/-
Finite families of solutions on halves of twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignedNumber

/-!
# Families of solutions on halves

On a half in general position there are finitely many solutions of the smallest index for each limit
on the neck.  The number of solutions on a union of two halves is the sum of the signs of the pairs
of solutions with the same limit.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.IsSolutionFamily`: a half in general position with its
  solutions.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsRegularData.exists_isSolutionFamily`
* `FurtherProofs.PropertyP.TwistedHalf.IsSolutionFamily.exists_eventually_number_eq`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {ϑ : Type}
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [Fintype ϑ]
  {hf : IsLocalFrameOn J E' ∞ f univ} {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ}

open scoped Classical in
/-- The data `P` and `C` on a half are in general position, and `z s` are the solutions of the
smallest index, one of each class.  On the neck `z s` tends to the transform of `x (k s)` by `w s`,
and `ξ s` is its limit. -/
structure IsSolutionFamily (L : TwistedHalf f A c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] (S : SliceTerm hf pairTwist) (V : Set N) {κ : Type*}
    (x : κ → Fin 3 → N → ℍ[ℝ]) (m : κ → ℝ) (a : ℝ) {l : List (Place L.toPiece)}
    (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
    (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ) {Z : Type*} [Fintype Z]
    (k : Z → κ) (z : Z → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece))
    (ξ : Z → Fin 4 → L.toPiece → ℍ[ℝ]) (w : Z → N → ℍ[ℝ]) : Prop where
  isRegularData : L.IsRegularData S V x m a l P C
  injective {s s' : Z} : k s = k s' → z s = z s' → s = s'
  isSolutionSystem : L.IsSolutionSystem hf x m a P C fun k' => ({s | k s = k'} : Finset Z).image z
  mem_gaugeGroup (s : Z) : w s ∈ gaugeGroup J pairTwist
  hasRegularLimit (s : Z) :
    L.HasRegularLimit P C (gaugeTransform f (w s) (x (k s))) (ξ s) (z s).1 (z s).2

omit [J.Boundaryless] [T2Space N] [CompactSpace N] in
open scoped Classical in
/-- Other names of the limits. -/
theorem IsSolutionFamily.reindex {L : TwistedHalf f A c} [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] {S : SliceTerm hf pairTwist} {V : Set N} {κ κ' : Type*}
    {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {a : ℝ} {l : List (Place L.toPiece)}
    {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
    {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ} {Z : Type*} [Fintype Z]
    {k : Z → κ} {z : Z → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)}
    {ξ : Z → Fin 4 → L.toPiece → ℍ[ℝ]} {w : Z → N → ℍ[ℝ]}
    (h : L.IsSolutionFamily S V x m a P C k z ξ w) (σ : κ' ≃ κ) :
    L.IsSolutionFamily S V (fun k => x (σ k)) (fun k => m (σ k)) a P C (fun s => σ.symm (k s)) z ξ
      w where
  isRegularData := ⟨h.isRegularData.isCountData, ⟨h.isRegularData.isGenericHalf.isAdmissible,
    h.isRegularData.isGenericHalf.isCompact, h.isRegularData.isGenericHalf.ncard_lt,
    h.isRegularData.isGenericHalf.two_mul_card_le⟩, h.isRegularData.isRegularInsertion⟩
  injective hs := h.injective (σ.symm.injective hs)
  isSolutionSystem := by
    have h1 : (fun k' => ({s | σ.symm (k s) = k'} : Finset Z).image z) =
        fun k' => ({s | k s = σ k'} : Finset Z).image z := by
      simp only [Equiv.symm_apply_eq]
    rw [h1]
    exact fun k' => h.isSolutionSystem (σ k')
  mem_gaugeGroup := h.mem_gaugeGroup
  hasRegularLimit s := by
    simpa only [Equiv.apply_symm_apply] using h.hasRegularLimit s

variable {L : TwistedHalf f A c} {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] {κ : Type} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {V : Set N}
  {S : SliceTerm hf pairTwist} {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
  {l : List (Place L.toPiece)} {l' : List (Place R.toPiece)}
  {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ}
  {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin l'.length) ϑ ℂ}
  {X : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
  {k₀ : OpenPartialHomeomorph R.toPiece X} {T : ℝ} {a₁ a₂ : ℝ}

/-- **The solutions on a half in general position.** -/
theorem IsRegularData.exists_isSolutionFamily [Finite κ] (hL : L.IsRegularData S V x m a₁ l P₁ C₁)
    (hS : S.IsNeckSystem V x m) (ht : IsTwist f pairTwist)
    (hL' : ∀ U : Set L.toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < L.endTime y) :
    ∃ (Z : Type) (_ : Fintype Z) (k : Z → κ) (z : _) (ξ : _) (w : _),
      L.IsSolutionFamily S V x m a₁ P₁ C₁ k z ξ w := by
  obtain ⟨F, hF, hF'⟩ := hL.exists_isSolutionSystem hS ht hL'
  have := Fintype.ofFinite κ
  choose w hw ξ hξ using hF'
  refine ⟨Σ k, F k, inferInstance, Sigma.fst, fun s => s.2, fun s => ξ s.1 _ s.2.2,
    fun s => w s.1 _ s.2.2, hL, ?_, ?_, fun s => hw _ _ _, fun s => hξ _ _ _⟩
  · rintro ⟨k, s⟩ ⟨k', s'⟩ (rfl : k = k') h
    exact congrArg _ (Subtype.ext h)
  · convert hF using 2 with k
    ext z
    simp

open scoped Classical in
private theorem sum_image_eq {κ Z Y : Type*} [Fintype Z] [DecidableEq Y] {k : Z → κ} {z : Z → Y}
    (h : ∀ s s', k s = k s' → z s = z s' → s = s') (p : Y → Prop) (k' : κ) (g : Y → ℤ) :
    ∑ y ∈ ({s | k s = k'} : Finset Z).image z with p y, g y =
      ∑ s with p (z s), if k s = k' then g (z s) else 0 := by
  rw [Finset.sum_filter, Finset.sum_image fun s hs s' hs' => h s s' ?_, Finset.sum_filter,
    Finset.sum_filter]
  · exact Finset.sum_congr rfl fun s _ => by split_ifs <;> rfl
  · exact (Finset.mem_filter.1 hs).2.trans (Finset.mem_filter.1 hs').2.symm

variable {Z Z' : Type} [Fintype Z] [Fintype Z'] {k : Z → κ} {k' : Z' → κ}
  {z : Z → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)}
  {z' : Z' → (Fin 4 → R.toPiece → ℍ[ℝ]) × (Fin l'.length → R.toPiece)}
  {ξ : Z → Fin 4 → L.toPiece → ℍ[ℝ]} {ξ' : Z' → Fin 4 → R.toPiece → ℍ[ℝ]} {w : Z → N → ℍ[ℝ]}
  {w' : Z' → N → ℍ[ℝ]}

omit [J.Boundaryless] [T2Space N] [CompactSpace N] in
/-- The solutions of a family are regular. -/
theorem IsSolutionFamily.isRegular (hL : L.IsSolutionFamily S V x m a₁ P₁ C₁ k z ξ w) (s : Z) :
    (L.solved P₁ C₁ (z s) (ξ s) (w s)).IsRegular S V where
  isCountData := hL.isRegularData.isCountData
  isRegularToward := (hL.hasRegularLimit s).isRegularToward
  gauge_ne_zero y := norm_ne_zero_iff.1 (by
    rw [(hL.mem_gaugeGroup s).2.1 y]
    exact one_ne_zero)

open scoped Classical in
/-- **The number of solutions on a union** along a long neck is the sum of the signs of the pairs of
solutions with trivial torus ends which have the same limit, times a number which is given by the
components. -/
theorem IsSolutionFamily.exists_eventually_number_eq [Fintype κ] [Nonempty N]
    (hL : L.IsSolutionFamily S V x m a₁ P₁ C₁ k z ξ w)
    (hR : R.IsSolutionFamily (S.reverse hf') V (fun k => -x k) (fun k => -m k) a₂ P₂ C₂ k' z' ξ' w')
    (hS : S.IsNeckSystem V x m) (ht : IsTwist f pairTwist) (h : L.IsUnion R X i k₀ T)
    (hX : X.IsConnected)
    (hL' : ∀ U : Set L.toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < L.endTime y)
    (hR' : ∀ U : Set R.toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < R.endTime y)
    (hi : L.HasUnionIndex R a₁ a₂) {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop) :
    ∃ (σ : Z → Z' → ℤ) (d : ℕ), (∀ s s', k s = k' s' → (σ s s' = 1 ∨ σ s s' = -1) ∧
        (L.solved P₁ C₁ (z s) (ξ s) (w s)).Glues (R.solved P₂ C₂ (z' s') (ξ' s') (w' s')) ∧
        SolvedHalf.HasSign U (L.solved P₁ C₁ (z s) (ξ s) (w s))
          (R.solved P₂ C₂ (z' s') (ξ' s') (w' s')) (σ s s')) ∧
      (∀ s s', k s ≠ k' s' → σ s s' = 0) ∧
      d * Nat.card (signFunctions L.toPiece) * Nat.card (signFunctions R.toPiece) =
        2 * Nat.card (signFunctions N) ∧
      ∀ᶠ T in (U : Filter ℝ), ∀ (X : TwistedSpace) (i : OpenPartialHomeomorph L.toPiece X)
        (k₀ : OpenPartialHomeomorph R.toPiece X), L.IsUnion R X i k₀ T → X.IsConnected →
        ∀ n n' : List (Place X.toPiece), List.Forall₂ (Place.IsImage i) l n →
          List.Forall₂ (Place.IsImage k₀) l' n' → IsSeparated (n ++ n') → number X (n ++ n') =
            d * ∑ s with HasTrivialEnds L.toPiece.frame pairTwist L.time (z s).1,
              ∑ s' with HasTrivialEnds R.toPiece.frame pairTwist R.time (z' s').1, σ s s' := by
  have h1 : ∀ s s', ∃ σ : ℤ, (k s = k' s' → (σ = 1 ∨ σ = -1) ∧
      (L.solved P₁ C₁ (z s) (ξ s) (w s)).Glues (R.solved P₂ C₂ (z' s') (ξ' s') (w' s')) ∧
      SolvedHalf.HasSign U (L.solved P₁ C₁ (z s) (ξ s) (w s))
        (R.solved P₂ C₂ (z' s') (ξ' s') (w' s')) σ) ∧ (k s ≠ k' s' → σ = 0) := fun s s' => by
    by_cases hs : k s = k' s'
    · have h2 : (L.solved P₁ C₁ (z s) (ξ s) (w s)).Glues
          (R.solved P₂ C₂ (z' s') (ξ' s') (w' s')) := by
        refine h.glues hX hS ht hL.isRegularData.isCountData hR.isRegularData.isCountData hL' hR'
          (hS.isQuietSystem.isCritical _).1 (hL.mem_gaugeGroup s) (hR.mem_gaugeGroup s')
          (hL.hasRegularLimit s) ?_
        have h3 := hR.hasRegularLimit s'
        rwa [gaugeTransform_neg_frame, ← hs] at h3
      obtain ⟨σ, σ', h3, h4, h5⟩ := SolvedHalf.exists_hasSign hU (fun _ : Unit => hL.isRegular s)
        (fun _ : Unit => hR.isRegular s') fun _ _ => h2
      refine ⟨σ () * σ' (), fun _ => ⟨?_, h2, h5 () ()⟩, fun h => (h hs).elim⟩
      rcases h3 () with h3 | h3 <;> rcases h4 () with h4 | h4 <;> simp [h3, h4]
    · exact ⟨0, fun h => (hs h).elim, fun _ => rfl⟩
  choose σ hσ hσ' using h1
  have h2 : ∀ {Y Z : Type} {k : Z → κ} {z : Z → Y}, (∀ {s s'}, k s = k s' → z s = z s' → s = s') →
      ∃ e : κ → Y → Option Z, ∀ s, e (k s) (z s) = some s := fun {Y Z k z} h => by
    refine ⟨fun k' y => if h : ∃ s, k s = k' ∧ z s = y then some h.choose else none, fun s => ?_⟩
    have h1 : ∃ s', k s' = k s ∧ z s' = z s := ⟨s, rfl, rfl⟩
    exact (dif_pos h1).trans (congrArg some (h h1.choose_spec.1 h1.choose_spec.2))
  obtain ⟨e, he⟩ := h2 hL.injective
  obtain ⟨e', he'⟩ := h2 hR.injective
  obtain ⟨d, hd, h3⟩ := TwistedHalf.exists_eventually_number_eq h hX hS ht hL.isRegularData
    hR.isRegularData hL' hR' hi hL.isSolutionSystem hR.isSolutionSystem
    (w₁ := fun k z => (e k z).elim 0 w) (w₂ := fun k z => (e' k z).elim 0 w')
    (ξ := fun k z => (e k z).elim 0 ξ) (η := fun k z => (e' k z).elim 0 ξ')
    (s := fun k z z' => (e k z).elim 0 fun s => (e' k z').elim 0 fun s' => σ s s')
    (fun k' z₀ hz => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
      obtain rfl := (Finset.mem_filter.1 hs).2
      rw [he]
      exact ⟨hL.mem_gaugeGroup s, hL.hasRegularLimit s⟩)
    (fun k' z₀ hz => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
      obtain rfl := (Finset.mem_filter.1 hs).2
      rw [he']
      have h4 := hR.hasRegularLimit s
      rw [gaugeTransform_neg_frame] at h4
      exact ⟨hR.mem_gaugeGroup s, h4⟩) hU fun k' z₀ hz z₀' hz' => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hz'
      obtain rfl := (Finset.mem_filter.1 hs).2
      have h4 := (Finset.mem_filter.1 hs').2
      rw [he, ← h4, he']
      exact (hσ s s' h4.symm).2.2
  refine ⟨σ, d, fun s s' => hσ s s', fun s s' => hσ' s s', hd, ?_⟩
  filter_upwards [h3] with T hT X i k₀ hk hX n n' hn hn' hnn
  rw [hT X i k₀ hk hX n n' hn hn' hnn]
  simp only [sum_image_eq fun _ _ => hL.injective, sum_image_eq fun _ _ => hR.injective]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, he, Option.elim_some]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_)
  split_ifs with hs
  · rw [← hs, he', Option.elim_some]
  · exact (hσ' s s' (Ne.symm hs)).symm

end FurtherProofs.PropertyP.TwistedHalf
