/-
Some combination of directions makes all instantons of small index regular.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Constant
import Canon.Lemmas.FurtherProofs.Orbifold.Good.DirectionCongr
import Canon.Lemmas.FurtherProofs.Orbifold.Good.FiniteFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Good.GenericCombination
import Canon.Lemmas.FurtherProofs.Orbifold.Good.IndexEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Good.NearTerms

/-!
# Regular instantons for a changed perturbation

A set of directions detects the obstructions at all instantons of positive energy, also after
directions are added to the perturbation.  Then for some combination of these directions all
instantons of small index are regular: this is shown by induction over their energies.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.IsRefinement`: directions are added to a perturbation.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsRegular.exists_isRefinement_of_energy`: regular instantons
  of bounded energy.
* `FurtherProofs.Orbifold.SliceTerm.IsRegular.exists_isRefinement`: regular instantons of small
  index.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  [ConnectedSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S S' : SliceTerm F}
  {𝓓 : Set (SliceTerm F)}

omit [I.Boundaryless] [T2Space N] [CompactSpace N] [SecondCountableTopology N] [ConnectedSpace N] in
/-- Critical connections for terms with the same field. -/
theorem isCritical_congr (h : ∀ A, F.IsConnection A → S'.toFun A = S.toFun A)
    (X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : S'.IsCritical X ↔ S.IsCritical X :=
  and_congr_right fun hX => by rw [h X hX]

omit [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] in
/-- Two families of terms together. -/
private theorem toFun_append {m n : ℕ} (R : Fin m → SliceTerm F) (R' : Fin n → SliceTerm F)
    (c : Fin m → ℝ) (c' : Fin n → ℝ) (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    (S + combination (Fin.append R R') (Fin.append c c')).toFun A =
      (S + combination R c + combination R' c').toFun A := by
  refine (congrArg (S.toFun A + ·) ?_).trans (add_assoc _ _ _).symm
  rw [combination_toFun, combination_toFun, combination_toFun, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- The perturbation `S'` is `S` with a combination of directions in `𝓓`, and it has the same
critical connections. -/
structure IsRefinement (S : SliceTerm F) (𝓓 : Set (SliceTerm F)) (S' : SliceTerm F) : Prop where
  exists_eq : ∃ (n : ℕ) (R : Fin n → SliceTerm F) (c : Fin n → ℝ),
    (∀ j, R j ∈ 𝓓) ∧ S' = S + combination R c
  isRegular : S'.IsRegular
  isCritical_iff (X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : S'.IsCritical X ↔ S.IsCritical X

omit [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] in
/-- A refinement by elements of a larger set. -/
theorem IsRefinement.mono (h : S.IsRefinement 𝓓 S') {𝓓' : Set (SliceTerm F)} (h𝓓 : 𝓓 ⊆ 𝓓') :
    S.IsRefinement 𝓓' S' where
  exists_eq :=
    let ⟨n, R, c, hR, h'⟩ := h.exists_eq
    ⟨n, R, c, fun j => h𝓓 (hR j), h'⟩
  isRegular := h.isRegular
  isCritical_iff := h.isCritical_iff

variable [IsNearlyDouble I N] {p : SliceTerm F → Prop}

/-- The instantons of the changed perturbation with energy less than `e` can be made regular. -/
private theorem exists_isRefinement_of_lt (hE : finrank ℝ E = 3) (hS : S.IsRegular)
    (hS' : S.IsSmoothTerm) (h𝓓 : ∀ R ∈ 𝓓, S.IsDirection R) (hp : p S)
    (hp' : ∀ S₁ S₂ : SliceTerm F, (∀ A, S₁.toFun A = S₂.toFun A) → p S₁ → p S₂)
    (hpR : ∀ S', S.IsRefinement 𝓓 S' → p S' → ∀ (n : ℕ) (R : Fin n → SliceTerm F),
      (∀ j, R j ∈ 𝓓) → ∀ᶠ c in 𝓝 0, p (S' + combination R c))
    (h : ∀ S', S.IsRefinement 𝓓 S' → p S' → ∀ A, S'.IsInstanton A →
      ∫ t, F.sliceEnergy A t ≠ 0 → S'.IsRegularWith 𝓓 A) {𝓔 : Set ℝ} (h𝓔 : 𝓔.Finite) {e₀ : ℝ}
    (h𝓔' : ∀ S', S.IsRefinement 𝓓 S' → ∀ A, S'.IsInstanton A → ∫ t, F.sliceEnergy A t ≤ e₀ →
      ∫ t, F.sliceEnergy A t ∈ 𝓔) {e : ℝ} (he : e ≤ e₀) :
    ∃ S', S.IsRefinement 𝓓 S' ∧ p S' ∧ ∀ A, S'.IsInstanton A → ∫ t, F.sliceEnergy A t < e →
      S'.IsRegularWith ∅ A := by
  induction hm : (𝓔 ∩ Iio e).ncard using Nat.strong_induction_on generalizing e with
  | _ m ih =>
  rcases (𝓔 ∩ Iio e).eq_empty_or_nonempty with h0 | h0
  · -- there are no instantons with such energies
    have hf (A) : (S + combination (Fin.elim0 : Fin 0 → SliceTerm F) 0).toFun A = S.toFun A :=
      add_combination_toFun 0 fun j => j.elim0
    have hv : S.IsRefinement 𝓓 (S + combination Fin.elim0 0) :=
      ⟨⟨0, _, _, fun j => j.elim0, rfl⟩, hS.add_combination (fun j => j.elim0) fun X =>
        (isCritical_congr (fun A _ => hf A) X).1, isCritical_congr fun A _ => hf A⟩
    refine ⟨_, hv, hp' _ _ (fun A => (hf A).symm) hp, fun A hA hAe => ?_⟩
    exact absurd ⟨h𝓔' _ hv A hA (hAe.le.trans he), hAe⟩ (eq_empty_iff_forall_notMem.1 h0 _)
  -- the largest energy
  obtain ⟨e', he', hmax⟩ := exists_max_image _ id (h𝓔.inter_of_left (Iio e)) h0
  have hlt : (𝓔 ∩ Iio e').ncard < m := by
    rw [← hm]
    refine ncard_lt_ncard ⟨fun x hx => ⟨hx.1, lt_trans (mem_Iio.1 hx.2) he'.2⟩, fun h1 => ?_⟩
      (h𝓔.inter_of_left _)
    exact lt_irrefl e' (h1 he').2
  obtain ⟨_, hv, hpS, hA⟩ := ih _ hlt (he'.2.le.trans he) rfl
  obtain ⟨⟨n, R, c, hR, rfl⟩, hr, hc⟩ := id hv
  have h𝓓' : ∀ Q ∈ 𝓓, (S + combination R c).IsDirection Q := fun Q hQ => (h𝓓 Q hQ).congr hc
  obtain ⟨n', R', hR', hev⟩ := hr.exists_isRegularWith_range hE h𝓓' hA fun A hA hAe => by
    rcases eq_or_ne (∫ t, F.sliceEnergy A t) 0 with h1 | h1
    · exact (hA.isRegularWith_empty hr h1).mono (empty_subset _)
    · exact h _ hv hpS A hA h1
  have hs : (S + combination R c).IsSmoothTerm := isSmoothTerm_ofField
    (hS'.add (isSmoothTerm_combination c fun j => (h𝓓 _ (hR j)).isSmoothTerm))
  obtain ⟨c', ⟨h1, h2, ⟨-, h3⟩⟩, h4⟩ := hr.exists_isRegularWith_empty hs
    (fun j => h𝓓' _ (hR' j)) (hev.and ((hpR _ hv hpS n' R' hR').and
      (hr.eventually_isRegular_add fun j => h𝓓' _ (hR' j))))
  have hf := toFun_append (S := S) R R' c c'
  have hRR (j) : Fin.append R R' j ∈ 𝓓 := Fin.addCases (fun j => by simpa using hR j)
    (fun j => by simpa using hR' j) j
  have hcc (X) : (S + combination (Fin.append R R') (Fin.append c c')).IsCritical X ↔
      S.IsCritical X := (isCritical_congr (fun A _ => hf A) X).trans ((h3 X).trans (hc X))
  have hv' : S.IsRefinement 𝓓 (S + combination (Fin.append R R') (Fin.append c c')) :=
    ⟨⟨_, _, _, hRR, rfl⟩, hS.add_combination (fun j => h𝓓 _ (hRR j)) fun X => (hcc X).1, hcc⟩
  refine ⟨_, hv', hp' _ _ (fun A => (hf A).symm) h2, fun A hA hAe => ?_⟩
  have hA' := hA.congr_term fun A _ => (hf A).symm
  rw [isRegularWith_congr (fun A _ => hf A) hA.isConnection]
  exact h4 A hA' (h1 A hA' (hmax _ ⟨h𝓔' _ hv' A hA (hAe.le.trans he), hAe⟩))

/-- **Some combination of directions makes all instantons of bounded energy regular**, if the
directions detect the obstructions at instantons of positive energy.  The combination keeps an open
property `p` of the perturbation. -/
theorem IsRegular.exists_isRefinement_of_energy (hE : finrank ℝ E = 3) (hS : S.IsRegular)
    (hS' : S.IsSmoothTerm) (h𝓓 : ∀ R ∈ 𝓓, S.IsDirection R) (hp : p S)
    (hp' : ∀ S₁ S₂ : SliceTerm F, (∀ A, S₁.toFun A = S₂.toFun A) → p S₁ → p S₂)
    (hpR : ∀ S', S.IsRefinement 𝓓 S' → p S' → ∀ (n : ℕ) (R : Fin n → SliceTerm F),
      (∀ j, R j ∈ 𝓓) → ∀ᶠ c in 𝓝 0, p (S' + combination R c))
    (h : ∀ S', S.IsRefinement 𝓓 S' → p S' → ∀ A, S'.IsInstanton A →
      ∫ t, F.sliceEnergy A t ≠ 0 → S'.IsRegularWith 𝓓 A) (e : ℝ) :
    ∃ S', S.IsRefinement 𝓓 S' ∧ p S' ∧ ∀ A, S'.IsInstanton A → ∫ t, F.sliceEnergy A t < e →
      S'.IsRegularWith ∅ A := by
  obtain ⟨𝓔, h𝓔, h𝓔'⟩ := hS.exists_finite_energies e
  refine exists_isRefinement_of_lt hE hS hS' h𝓓 hp hp' hpR h h𝓔 (fun S' hv => ?_) le_rfl
  obtain ⟨⟨n, R, c, hR, rfl⟩, hr, hc⟩ := hv
  refine h𝓔' _ hr hc fun X Y hX hY => ?_
  have h1 : (combination R c).function X = (combination R c).function Y := by
    rw [combination_function, combination_function]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (c j * ·) ((h𝓓 _ (hR j)).function_eq X Y hX hY)
  exact (congrArg₂ (· - ·) (congrArg (S.function X + ·) h1) rfl).trans
    (add_sub_add_right_eq_sub _ _ _)

/-- **Some combination of directions makes all instantons of small index regular**, if the
directions detect the obstructions at instantons of positive energy.  The combination keeps an open
property `p` of the perturbation. -/
theorem IsRegular.exists_isRefinement (hE : finrank ℝ E = 3) (hS : S.IsRegular)
    (hS' : S.IsSmoothTerm) (h𝓓 : ∀ R ∈ 𝓓, S.IsDirection R) (hp : p S)
    (hp' : ∀ S₁ S₂ : SliceTerm F, (∀ A, S₁.toFun A = S₂.toFun A) → p S₁ → p S₂)
    (hpR : ∀ S', S.IsRefinement 𝓓 S' → p S' → ∀ (n : ℕ) (R : Fin n → SliceTerm F),
      (∀ j, R j ∈ 𝓓) → ∀ᶠ c in 𝓝 0, p (S' + combination R c))
    (h : ∀ S', S.IsRefinement 𝓓 S' → p S' → ∀ A, S'.IsInstanton A →
      ∫ t, F.sliceEnergy A t ≠ 0 → S'.IsRegularWith 𝓓 A) {C : ℝ≥0}
    (hC : F.cylinder.imaginaryForms.IsEmbedded C) (k : ℤ) :
    ∃ S', S.IsRefinement 𝓓 S' ∧ p S' ∧ ∀ A ∈ S'.smallInstantons hC k, S'.IsRegularWith ∅ A := by
  obtain ⟨e, he⟩ := hS.exists_sliceEnergy_le hC k
  obtain ⟨_, hv, hpS, hA⟩ := hS.exists_isRefinement_of_energy hE hS' h𝓓 hp hp' hpR h (e + 1)
  obtain ⟨⟨n, R, c, hR, rfl⟩, -, hc⟩ := id hv
  exact ⟨_, hv, hpS, fun A ⟨hA', hb, hk⟩ => hA A hA'
    ((he n R c (fun j => h𝓓 _ (hR j)) hc A hA' hb hk).trans_lt (lt_add_one e))⟩

end FurtherProofs.Orbifold.SliceTerm
