/-
The pairing is invariant for the brackets of a classical theory.
-/
import Canon.Lemmas.FurtherNotions.ClassicalObservables.Brackets

/-!
# Invariance of the pairing

Pairing the Hamiltonian field of the interaction of a classical theory with one more field gives
back the interaction, up to its sign and the place of the new field.  So the pairing functionals of
the brackets are symmetric.

## Main statements

* `FurtherNotions.ClassicalObservables.pairingFunctional_interactionField`: the interaction from its
  field.
* `FurtherNotions.ClassicalObservables.isSymmetric_pairingFunctional_bracket`: the symmetry.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter BVTheory

noncomputable section

universe u

namespace FurtherNotions.ClassicalObservables

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] (T : ClassicalTheory n M)
  {k : ℕ}

/-- The derivatives of the interaction at a point are coefficients of the degrees of their indices
and see only the projection in the index. -/
theorem firstDerivative_interaction_spec (x : M) (c : Fin T.bundle.size) :
    firstDerivative T.density (T.interaction (1 + k)) x c ∈
        observableTerms T.bundle k univ (T.bundle.degree c) ∧
      ∀ w, IsTestKernel w →
        ∑ a, T.bundle.proj x a c * firstDerivative T.density (T.interaction (1 + k)) x a w =
          firstDerivative T.density (T.interaction (1 + k)) x c w := by
  obtain ⟨ψ, hψ, hψc, h1⟩ := exists_cutoff (n := n) (isCompact_singleton (x := x))
  have hμ := T.isSmoothPositiveDensity
  have hJ := ClassicalTheory.isClassicalObservable_cutInteraction (T := T) hψ hψc
    (subset_univ (tsupport ψ))
  have hδ := LInfinityTheory.isFirstDerivative_firstDerivative (T := T.linearTheory)
    (ClassicalTheory.hasSmoothFirstDerivative_cutInteraction (T := T) hψ hψc) k
  obtain ⟨C, -, hC, hJC⟩ := hJ.hasCompactSupportIn (1 + k)
  rw [← ClassicalTheory.firstDerivative_cutInteraction (T := T) hψ hψc (h1 x rfl) k]
  refine ⟨?_, fun w hw => hδ.apply_proj hC hJC hμ (hJ.isDistribution _) x c hw⟩
  simpa using hδ.mem_observableTerms hμ (hJ.coeff (1 + k)) x c

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Changing the length keeps test arrays. -/
theorem isTestKernel_castKernel {E : FieldBundle n M} {i j : ℕ} (h : i = j) {s : Kernel E i}
    (hs : IsTestKernel s) : IsTestKernel (castKernel h s) := by
  subst h
  exact hs

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Permuting the places keeps test arrays. -/
theorem isTestKernel_reindex {E : FieldBundle n M} (π : Equiv.Perm (Fin k)) {s : Kernel E k}
    (hs : IsTestKernel s) : IsTestKernel (reindex π s) :=
  ⟨hs.1.reindex π, (hs.2.image (f := fun y : Fin k → M => y ∘ (π⁻¹ : Equiv.Perm _))
    (continuous_pi fun i => continuous_apply _)).of_isClosed_subset (isClosed_tsupport _)
      fun x hx => ⟨x ∘ π, tsupport_reindex_subset π s hx, funext fun i => by simp⟩⟩

omit [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 n) ∞ M] in
/-- A slice of a test array is a test array. -/
theorem isTestKernel_sliceFirst {E : FieldBundle n M} {s : Kernel E (1 + k)} (hs : IsTestKernel s)
    (x : M) (c : Fin E.size) : IsTestKernel (sliceFirst x c s) := by
  have hc : IsCompact ((· ∘ Fin.natAdd 1 : (Fin (1 + k) → M) → Fin k → M) '' tsupport s) :=
    hs.2.image (continuous_pi fun i => continuous_apply _)
  refine ⟨hs.1.sliceFirst x c, HasCompactSupport.intro hc fun z hz => funext fun β => ?_⟩
  exact congrFun (image_eq_zero_of_notMem_tsupport fun h =>
    hz ⟨_, h, funext fun i => Fin.append_right ![x] z i⟩) _

/-- **The interaction from its field**: pairing the field with one more argument. -/
theorem pairingFunctional_interactionField {s : Kernel T.bundle (k + 1)} (hs : IsTestKernel s) :
    pairingFunctional T.density T.pairing (interactionField T k) s =
      -T.interaction (1 + k) (reindex (flipPerm k 1) (castKernel (Nat.add_comm k 1) s)) := by
  have hδ := (T.isLocalFunctional_interaction (1 + k)).isFirstDerivative_firstDerivative
    T.isSmoothPositiveDensity (T.isDistribution_interaction _)
  have ht := isTestKernel_reindex (flipPerm k 1) (isTestKernel_castKernel (Nat.add_comm k 1) hs)
  rw [hδ.apply_eq _ ht, pairingFunctional, ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  set δ := firstDerivative T.density (T.interaction (1 + k))
  set t := reindex (flipPerm k 1) (castKernel (Nat.add_comm k 1) s)
  let v : Fin T.bundle.size → Kernel T.bundle k := fun b => firstSlice (fun _ : Fin 1 => x) ![b] s
  have hv : ∀ b, IsSmoothKernel (v b) := fun b => hs.1.firstSlice _ _
  have hw : ∀ b, IsTestKernel (sliceFirst x b t) := fun b => isTestKernel_sliceFirst ht x b
  have hkey : ∀ b c, T.bundle.degree c = T.bundle.degree b →
      (-1 : ℝ) ^ T.bundle.degree c * δ x c (v b) = δ x c (sliceFirst x b t) := fun b c hcb => by
    obtain ⟨hd, hc, -, he⟩ := (firstDerivative_interaction_spec T (k := k) x c).1
    rw [← hd.map_smul _ _ ((isAdmissible_iff hc.isCompact_distSupport).2 (hv b))]
    refine he.apply_congr hd hc.isCompact_distSupport ((hv b).const_smul _) (hw b).1
      fun z α hα => ?_
    have hx1 : (fun _ : Fin 1 => x) = ![x] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    simp only [v, sliceFirst, t, reindex_flipPerm_apply, firstSlice, hx1, Pi.smul_apply,
      smul_eq_mul]
    refine congrArg (· * _) (neg_one_zpow_congr ?_)
    rw [show T.bundle.wordDegree α = -T.bundle.degree c by omega,
      show T.bundle.wordDegree ![b] = T.bundle.degree c by simp [FieldBundle.wordDegree, hcb]]
    push_cast
    generalize (T.bundle.degree c : ZMod 2) = d
    revert d
    decide
  have hfield : ∀ a b, applyFirst (interactionField T k) s (fun _ => x) (Fin.append ![a] ![b]) =
      -∑ c, T.coevaluation x c a * δ x c (v b) := fun a b => by
    have hb : Fin.append ![a] ![b] ∘ Fin.natAdd 1 = ![b] :=
      funext fun i => Fin.append_right ![a] ![b] i
    rw [applyFirst_eq, hb, Fin.append_left]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun c _ => ?_)
    rw [zero_mul, zpow_zero, one_mul]
    rfl
  have hpair : ∀ b c, ∑ a, T.pairing x a b * (T.coevaluation x c a * δ x c (v b)) =
      T.bundle.proj x c b * δ x c (sliceFirst x b t) := fun b c => by
    have h : ∑ a, T.pairing x a b * (T.coevaluation x c a * δ x c (v b)) =
        T.bundle.proj x c b * ((-1 : ℝ) ^ T.bundle.degree c * δ x c (v b)) := by
      rw [← T.coevaluation_pairing x c b, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      linear_combination -(T.pairing x a b * T.coevaluation x c a * δ x c (v b)) *
        neg_one_zpow_mul_self (T.bundle.degree c)
    by_cases hcb : T.bundle.degree c = T.bundle.degree b
    · rw [h, hkey b c hcb]
    · rw [h, T.bundle.proj_eq_zero x c b hcb, zero_mul, zero_mul]
  simp only [hfield, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, neg_inj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl fun c _ => hpair b c).trans
    ((firstDerivative_interaction_spec T x b).2 _ (hw b))

/-- **The pairing is invariant**: the pairing functionals of the brackets are symmetric. -/
theorem isSymmetric_pairingFunctional_bracket (k : ℕ) :
    IsSymmetric (pairingFunctional T.density T.pairing (bracket T k)) := by
  rcases lt_or_ge k 2 with hk | hk
  · rw [bracket_of_lt T hk]
    exact T.isSymmetric_pairingFunctional_linearBracket k
  · intro π s hs
    have hc := isTestKernel_castKernel (Nat.add_comm k 1) hs
    have hI := T.isSymmetric_interaction (1 + k)
    rw [bracket_of_le T hk, pairingFunctional_interactionField T (isTestKernel_reindex π hs),
      pairingFunctional_interactionField T hs, ← reindex_castKernel, reindex_reindex, hI _ _ hc,
      hI _ _ hc]

end FurtherNotions.ClassicalObservables
