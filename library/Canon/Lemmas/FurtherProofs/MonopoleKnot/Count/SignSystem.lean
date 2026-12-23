/-
Signs for all families of metrics and perturbations on a four-manifold with a spin-c structure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Sides
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Subset
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Breaks
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family

/-!
# Systems of signs

To compare the numbers of monopoles of different families on a four-manifold with ends, the
linearised equations of all families are oriented together.  A homotopy `R` joins two families `P 1`
and `P (-1)` of metrics and perturbations.  The monopoles over its two sides are those of the two
families, and they count with opposite signs.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem W r d o₀`: coherent orientations for all
  families.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem.number`: the numbers of monopoles.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_number_level_eq`: the two sides of a
  homotopy.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem.exists_number_level_eq`: the same for a
  system of signs.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T}

/-- The number of monopoles depends only on the parameters of those of dimension zero. -/
theorem Family.number_congr {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
    {P : S.Family Λ} {C : Λ → (M → PairSpace) → Φ} (hC : S.theory.IsCondition C)
    {K : Set (M → PairSpace)} {o : P.Signs K} (ho : o.IsInvariant) {U U' : Set Λ}
    (h : ∀ z ∈ (P.problem C).solutions {z | z.2 ∈ K},
      (P.problem C).HasDimension z 0 → (z.1 ∈ U ↔ z.1 ∈ U')) :
    (P.problem C).number {z | z.2 ∈ K ∧ z.1 ∈ U} o.sgn =
      (P.problem C).number {z | z.2 ∈ K ∧ z.1 ∈ U'} o.sgn := by
  have h0 {U : Set Λ} {z} (hz : z ∈ (P.problem C).solutions {z | z.2 ∈ K ∧ z.1 ∈ U}) :
      z ∈ P.solutions K := ⟨⟨hz.1.1, hz.1.2, rfl⟩, hz.2.1⟩
  refine Problem.count_congr (fun z hz w hw => ho.sgn_eq hC (h0 hz) (h0 hw))
    (fun z hz w hw => ho.sgn_eq hC (h0 hz) (h0 hw)) (fun z hz hr => ?_) fun z hz hr => ?_
  · exact ⟨z, ⟨hz.1, hz.2.1, (h z ⟨hz.1, hz.2.1⟩ hr.hasDimension).1 hz.2.2⟩, rfl,
      S.theory.equivalence.refl _, hr, rfl⟩
  · exact ⟨z, ⟨hz.1, hz.2.1, (h z ⟨hz.1, hz.2.1⟩ hr.hasDimension).2 hz.2.2⟩, rfl,
      S.theory.equivalence.refl _, hr⟩

/-- **The number of monopoles over the sides of a homotopy** is the difference of the numbers for
the two families, if the orientations for the homotopy are theirs at the sides.  The two families
have finitely many regular monopoles if there are finitely many over the sides. -/
theorem Family.exists_number_level_eq (S : SpincBundle T) (Λ Φ : Type*) [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [FiniteDimensional ℝ Φ] : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    ∀ {R : S.Family (Λ × ℝ)} {P : ℤˣ → S.Family Λ} {C : Λ × ℝ → (M → PairSpace) → Φ}
      {c : ℤˣ → Λ → (M → PairSpace) → Φ}, (∀ i, S.theory.IsCondition (c i)) →
      (∀ i l, (R.problem C).AgreesNear (((P i).problem (c i)).comp Prod.fst) (l, ((i : ℤ) : ℝ))) →
      ∀ {K V : Set (M → PairSpace)}, K ⊆ V → ∀ {o : R.Signs V} {o' : ∀ i, (P i).Signs V},
      (∀ i, (o' i).IsInvariant) →
      (∀ (i : ℤˣ) l {v} (hv : ((l, ((i : ℤ) : ℝ)), v) ∈ R.solutions V)
        (hv' : (l, v) ∈ (P i).solutions V) {p q : ℕ}
        (L : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)),
        o.sign ⟨((l, ((i : ℤ) : ℝ)), v), hv⟩ L = (o' i).sign ⟨(l, v), hv'⟩ L) →
      ∀ {h : Λ → ℝ}, (∀ z ∈ (R.problem C).solutions {z | z.2 ∈ K}, ∀ d ≤ 1,
        (R.problem C).HasDimension z d → h =ᶠ[𝓝 z.1.1] 0) →
      let R' := (R.problem C).level (fun p _ => h p.1 + p.2 ^ 2 - 1) 0
      Finite (Quotient (R'.setoid {z | z.2 ∈ K ∧ (R.problem C).HasDimension z 1})) →
        (∀ i, ((P i).problem (c i)).IsCounted {z | z.2 ∈ K} fun z =>
          (o' i).sgn z (((P i).problem (c i)).linearization z)) ∧
        R'.number {z | z.2 ∈ K} o.sgn =
          s * (((P 1).problem (c 1)).number {z | z.2 ∈ K} (o' 1).sgn -
            ((P (-1)).problem (c (-1))).number {z | z.2 ∈ K} (o' (-1)).sgn) := by
  obtain ⟨s, hs, h⟩ := exists_signOf_withParameter S.pairs.jets (Lp PairSpace 2 T.volume) Λ Φ
  refine ⟨s, hs, ?_⟩
  intro R P C c hc h1 K V hKV o o' ho' hoo' h' hh R' hf
  let P' (i : ℤˣ) : Problem S.theory Λ Φ := (P i).problem (c i)
  let K' := {z : Λ × (M → PairSpace) | z.2 ∈ K}
  have hi (i : ℤˣ) : ((i : ℤ) : ℝ) ^ 2 = 1 ∧ SignType.sign (2 * ((i : ℤ) : ℝ)) = (i : ℤ) := by
    rcases Int.units_eq_one_or i with rfl | rfl
    · norm_num
    · refine ⟨by norm_num, ?_⟩
      rw [sign_neg (by norm_num)]
      rfl
  have h2 {i : ℤˣ} {z : Λ × (M → PairSpace)} (hz : z ∈ (P' i).solutions K')
      (hr : (P' i).IsRegular z) : ((z.1, ((i : ℤ) : ℝ)), z.2) ∈
        R'.solutions {z | z.2 ∈ K ∧ (R.problem C).HasDimension z 1} := by
    have h2 := (h1 i z.1).isSolution_iff.2 hz.1
    have h3 := (h1 i z.1).hasDimension_iff.2 hr.hasDimension
    refine Problem.mem_solutions_level.2 ⟨⟨h2, hz.2, h3⟩, ?_⟩
    simp only
    rw [(hh _ ⟨h2, hz.2⟩ 1 le_rfl h3).self_of_nhds, (hi i).1, Pi.zero_apply, zero_add, sub_self]
  have h0 {i : ℤˣ} {z : Λ × (M → PairSpace)} (hz : z ∈ (P' i).solutions K') :
      z ∈ (P i).solutions V := ⟨⟨hz.1.1, hz.1.2, rfl⟩, hKV hz.2⟩
  have h3 (i : ℤˣ) : (P' i).IsCounted K' fun z => (o' i).sgn z ((P' i).linearization z) := by
    refine Problem.isCounted_of_finite (fun z hz w hw h4 h5 hr =>
      (ho' i).sgn_eq (hc i) (h0 hz) (h0 hw) h4 h5 hr) ?_
    refine .of_injective (fun c => (⟦⟨_, h2 c.1.out.2 c.2⟩⟧ : Quotient (R'.setoid _)))
      fun c c' hc => Subtype.ext ?_
    obtain ⟨h4, h5⟩ := Quotient.exact (s := R'.setoid _) hc
    rw [← c.1.out_eq, ← c'.1.out_eq]
    exact Quotient.sound (s := (P' i).setoid K') ⟨(Prod.ext_iff.1 h4).1, h5⟩
  refine ⟨h3, (Problem.number_level_eq_sum h1 hh h3 (s := s) fun i z hz L hL hLi => ?_).trans ?_⟩
  · have h2 := (h1 i z.1).isSolution_iff.2 hz.1
    have hz' : ((z.1, ((i : ℤ) : ℝ)), z.2) ∈ R.solutions V := ⟨⟨h2.1, h2.2, rfl⟩, hKV hz.2⟩
    have h3 : (R.problem fun _ _ => ()).AgreesNear (((P i).problem fun _ _ => ()).comp Prod.fst)
        (z.1, ((i : ℤ) : ℝ)) := (h1 i z.1).mono fun m hm => ⟨hm.1, hm.2.1, rfl⟩
    have h4 := h o (L := L) (c := 2 * ((i : ℤ) : ℝ))
      (z := (⟨((z.1, ((i : ℤ) : ℝ)), z.2), hz'⟩ : T.FieldSpace (R.solutions V)))
      ((Family.fst_comp_eq_fieldOperator hL hz.1.isField).trans
        h3.fieldOperator_eq.symm) hLi
      (mul_ne_zero two_ne_zero fun h => by simpa [h] using (hi i).1)
    refine (dif_pos hz').trans (h4.trans ?_)
    rw [(hi i).2]
    refine congrArg _ (Eq.trans ?_ (dif_pos (h0 hz)).symm)
    exact hoo' i z.1 hz' (h0 hz) _
  · rw [UnitsInt.univ, Finset.sum_pair (by decide), Units.val_one, Units.val_neg, Units.val_one,
      one_mul, neg_one_mul, sub_eq_add_neg]

namespace Ends

variable [SigmaCompactSpace M] {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ}

/-- **Coherent orientations for all families** with the ends `W`.  The signs at a pair depend only
on the metric and on the perturbation, not on the family. -/
structure SignSystem (W : S.Ends N ε) (r : κ → ℕ) (d : ∀ k, (N k).CriticalClass → ZMod 2)
    (o₀ : ∀ k, (N k).Signs) where
  /-- The orientations. -/
  signs : ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {P : S.Family Λ}, P.IsCylindrical W → ∀ x, P.Signs (withLimits W.toEnd x)
  isCoherent : ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {P : S.Family Λ} (hP : P.IsCylindrical W), W.IsCoherent r d o₀ P (signs hP)
  sign_eq : ∀ {Λ Λ' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] {P : S.Family Λ}
    {P' : S.Family Λ'} (hP : P.IsCylindrical W) (hP' : P'.IsCylindrical W) {l : Λ} {l' : Λ'},
    P.AgreesAt l P' l' → ∀ x {v} (hv : (l, v) ∈ P.solutions (withLimits W.toEnd x))
      (hv' : (l', v) ∈ P'.solutions (withLimits W.toEnd x)) {p q : ℕ}
      (L : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)),
      (signs hP x).sign ⟨(l, v), hv⟩ L = (signs hP' x).sign ⟨(l', v), hv'⟩ L

namespace SignSystem

variable {W : S.Ends N ε} {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
  {o₀ : ∀ k, (N k).Signs} (σ : W.SignSystem r d o₀)

section

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : S.Family Λ} (hP : P.IsCylindrical W)

/-- **The number of monopoles** with the limits `x` and with parameters in `U`. -/
def number (U : Set Λ) (x : ∀ k, (N k).CriticalClass) : ℤ :=
  (P.problem fun _ _ => ()).number {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ U} (σ.signs hP x).sgn

/-- The number depends only on the parameters of monopoles of dimension zero. -/
theorem number_congr {U U' : Set Λ} {x : ∀ k, (N k).CriticalClass}
    (h : ∀ z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ withLimits W.toEnd x},
      (P.problem fun _ _ => ()).HasDimension z 0 → (z.1 ∈ U ↔ z.1 ∈ U')) :
    σ.number hP U x = σ.number hP U' x :=
  Family.number_congr (S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)
    ((σ.isCoherent hP).isInvariant x) h

end

variable (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- **The number of monopoles over the sides of a homotopy** is the difference of the numbers for
the two families.  These have finitely many regular monopoles if there are finitely many over the
sides. -/
theorem exists_number_level_eq : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    ∀ {R : S.Family (Λ × ℝ)} (hR : R.IsCylindrical W) {P : ℤˣ → S.Family Λ}
      (hP : ∀ i, (P i).IsCylindrical W),
      (∀ i l, ∀ᶠ m in 𝓝 (l, ((i : ℤ) : ℝ)), R.AgreesAt m (P i) m.1) →
      ∀ {h : Λ → ℝ} (x),
      (∀ z ∈ (R.problem fun _ _ => ()).solutions {z | z.2 ∈ withLimits W.toEnd x}, ∀ d ≤ 1,
        (R.problem fun _ _ => ()).HasDimension z d → h =ᶠ[𝓝 z.1.1] 0) →
      let R' := (R.problem fun _ _ => ()).level (fun p _ => h p.1 + p.2 ^ 2 - 1) 0
      Finite (Quotient (R'.setoid (W.ofDimension (R.problem fun _ _ => ()) x 1))) →
        (∀ i, ((P i).problem fun _ _ => ()).IsCounted {z | z.2 ∈ withLimits W.toEnd x} fun z =>
          (σ.signs (hP i) x).sgn z (((P i).problem fun _ _ => ()).linearization z)) ∧
        R'.number {z | z.2 ∈ withLimits W.toEnd x} (σ.signs hR x).sgn =
          s * (σ.number (hP 1) univ x - σ.number (hP (-1)) univ x) := by
  obtain ⟨s, hs, h⟩ := Family.exists_number_level_eq S Λ Unit
  refine ⟨s, hs, ?_⟩
  intro R hR P hP hRP h' x hh R' hf
  obtain ⟨h1, h2⟩ := h (c := fun _ _ _ => ())
    (fun _ => S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)
    (fun i l => (hRP i l).mono fun m hm => ⟨hm.1, hm.2, rfl⟩) subset_rfl (o := σ.signs hR x)
    (o' := fun i => σ.signs (hP i) x)
    (fun i => (σ.isCoherent (hP i)).isInvariant x)
    (fun i l _ hv hv' _ _ L => σ.sign_eq hR (hP i) (hRP i l).self_of_nhds x hv hv' L) hh hf
  refine ⟨h1, h2.trans ?_⟩
  have h3 (i : ℤˣ) : σ.number (hP i) univ x = ((P i).problem fun _ _ => ()).number
      {z | z.2 ∈ withLimits W.toEnd x} (σ.signs (hP i) x).sgn :=
    congrArg (((P i).problem fun _ _ => ()).number · _) (ext fun z => and_iff_left (mem_univ z.1))
  rw [h3, h3]

end SignSystem

end Ends

end FurtherProofs.MonopoleKnot.SpincBundle
