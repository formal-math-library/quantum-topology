/-
Instantons on one marked bundle over a cobordism of webs as a map of complexes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.SmallWeights
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FiniteZero
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.OrbitBoundary
import Canon.Lemmas.FurtherProofs.Webs.OrbitEntries
import Canon.Lemmas.FurtherProofs.Webs.OrbitNumbers
import Canon.Lemmas.FurtherProofs.Webs.RegularBelow

/-!
# The map of chains of one marked bundle

The instantons of index zero on one marked bundle over a cobordism of webs are the solutions over
the orbifold modulo automorphisms.  So the boundary of the set of solutions of dimension one gives
the law of a map of chains.

## Main results

* `InstantonWeb.CylinderCobordism.hasEntries_chainMapOn`: the entries of the map.
* `InstantonWeb.CylinderCobordism.finite_onBundle`: the instantons are finite in number.
* `InstantonWeb.CylinderCobordism.chainMapOn_comp_differential`: it is a map of chains.
-/

open scoped Manifold ContDiff Quaternion
open Set GaugeAnalysis GaugeAnalysis.BifoldConnection
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

/-- The values of a sum of multiples of generators. -/
private theorem finsum_single_apply {C R : Type*} [AddCommMonoid R] {n : C → R}
    (h : (Function.support n).Finite) (z : C) : (∑ᶠ y, Finsupp.single y (n y)) z = n z := by
  have h1 : (Function.support fun y => Finsupp.single y (n y)).Finite := h.subset fun y hy h0 =>
    hy ((congrArg (Finsupp.single y) h0).trans (Finsupp.single_zero y))
  refine ((Finsupp.applyAddHom z).map_finsum h1).trans
    ((finsum_eq_single _ z fun y hy => ?_).trans ?_)
  · exact Finsupp.single_eq_of_ne' hy
  · exact Finsupp.single_eq_same

section Level

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  (P : Problem 𝒯 Λ Φ) (K : Set (Λ × (M → V)))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedSpace ℝ Φ] in
/-- A problem with the further condition that `-1` vanishes has no solutions. -/
private theorem isEmpty_solutions_level : IsEmpty ((P.level (fun _ _ => -1) 0).solutions K) :=
  ⟨fun ⟨_, h, _⟩ => by
    have h1 := congrArg Prod.snd h.condition_eq_zero
    norm_num [Problem.level] at h1⟩

private theorem count_level (σ : Λ × (M → V) → ℤ) : (P.level (fun _ _ => -1) 0).count K σ = 0 :=
  have := isEmpty_solutions_level P K
  finsum_of_isEmpty _

end Level

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
  [ConnectedSpace M] {S U w S' U' w' : Set M} {a : FloerData (𝓡 3) S U w}
  {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {c : MarkedConnection X.atlas U₄ w₄}

local instance : BorelSpace M := ⟨rfl⟩

variable {hX : ∀ i, Convex ℝ (X.atlas.domain i)} (hα : X.left.IsAsymptotic c α (Iic (-1)))
  (hβ : X.right.IsAsymptotic c β (Ici 2))
  (hU : ∀ t : ℝ, ∃ h : ℝ × (ℝ × M) → ℝ × M, ContinuousOn h (Icc 0 1 ×ˢ (U₄ \ (S₄ ∪ w₄))) ∧
    MapsTo h (Icc 0 1 ×ˢ (U₄ \ (S₄ ∪ w₄))) (U₄ \ (S₄ ∪ w₄)) ∧
      ∀ p ∈ U₄ \ (S₄ ∪ w₄), h (0, p) = p ∧ (h (1, p)).1 = t)
  {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}
  (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
  (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')

include hα hβ in
omit [SecondCountableTopology M] in
/-- The limits of an instanton on the marked bundle of `c` live on those of `α` and `β`. -/
private theorem mem_range_toClass {x : a.CriticalClass} {y : b.CriticalClass}
    (q : {q : X.ModuliSpace x y // ∃ I, Quot.mk _ I = q ∧ X.IsOn c I.1}) :
    x ∈ range (toClass hT) ∧ y ∈ range (toClass hT') := by
  obtain ⟨-, ⟨I, h1, -, rfl, rfl⟩, -, h2 : X.IsOn c I⟩ := q
  obtain ⟨B, α₁, β₁, τ, σ, σ', h3⟩ := exists_isStaticIso ha hb hα hβ
    (HasLimits.isOverEnds ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩) h2
  obtain ⟨b, -, h4⟩ := exists_carries (c' := I.2.1) hT h3.symm.isIso_left.1
    h3.symm.isIso_left.2.2 h1.1
  obtain ⟨b', -, h5⟩ := exists_carries (c' := I.2.2) hT' h3.symm.isIso_right.1
    h3.symm.isIso_right.2.2 h1.2.1
  exact ⟨⟨_, h4⟩, _, h5⟩

variable
  (hN : ∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).IsRegularModTwo)
  {δ : ℝ} (hδ : 0 < δ)
  (h0 : ∀ s ≤ δ, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
    X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
  (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
  {Q : Family m.bundle Unit} (hQ1 : Q.metric () = 1) (hQ : Q.IsCylindrical m.ends)
  (hQt : m.IsTermOf (Q.term ()) (X.endTerm ha hb α β)) (haf : Official.IsFree a)
  (hbf : Official.IsFree b)
include hU hN hδ h0 hQ1 hQ hQt haf hbf

/-- **The instantons of index zero on one marked bundle** are counted by the numbers of solutions on
the orbifold modulo automorphisms. -/
theorem hasEntries_chainMapOn (hg : X.IsGoodUpTo 0) :
    HasEntries (toClass hT) (toClass hT') (X.chainMapOn c) fun x y =>
      (m.bundle.orbitNumber (m.ends.symmetries (X.endGroup ha hb α β)) (Q.problem fun _ _ => ())
        {z | z.2 ∈ m.ends.withOrbits (X.endGroup ha hb α β) (X.endOrbits ha hb x y)} 1 :
          ZMod 2) := by
  have : Finite T'.CriticalClass := inferInstanceAs (Finite (hN (.inr 0)).slice.Generator)
  have h1 (x : a.CriticalClass) (y : b.CriticalClass)
      (h : ¬(x ∈ range (toClass hT) ∧ y ∈ range (toClass hT'))) :
      ((Nat.card {q : X.ModuliSpace x y // ∃ I, Quot.mk _ I = q ∧ X.IsOn c I.1} : ℕ) :
        ZMod 2) = 0 :=
    have : IsEmpty {q : X.ModuliSpace x y // ∃ I, Quot.mk _ I = q ∧ X.IsOn c I.1} :=
      ⟨fun q => h (X.mem_range_toClass hα hβ hT hT' q)⟩
    congrArg Nat.cast Nat.card_of_isEmpty |>.trans Nat.cast_zero
  have h2 (x : a.CriticalClass) (y : b.CriticalClass) : X.chainMapOn c (.single x 1) y =
      (Nat.card {q : X.ModuliSpace x y // ∃ I, Quot.mk _ I = q ∧ X.IsOn c I.1} : ℕ) := by
    rw [chainMapOn, Finsupp.linearCombination_single, one_smul]
    exact finsum_single_apply ((finite_range (toClass hT')).subset fun y hy =>
      by_contra fun h => hy (h1 x y fun h' => h h'.2)) y
  refine ⟨fun x y => ?_, fun {x} hx => Finsupp.ext fun y => ?_, fun d y hy => ?_⟩
  · have h3 := X.natCard_eq_orbitNumber haf hbf hg hU hT hT' (hN (.inl 0)).isRegular
      (hN (.inr 0)).isRegular hδ h0 m hQ1 hQ hQt x y
    rw [h2, ← h3, Int.cast_natCast]
  · rw [h2, h1 x y fun h => hx h.1, Finsupp.zero_apply]
  · induction d using Finsupp.induction_linear with
    | zero => rw [map_zero, Finsupp.zero_apply]
    | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, add_zero]
    | single x r =>
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply, h2,
        h1 x y fun h => hy h.2, smul_zero]

include hT hT' in
omit hQ in
/-- **These instantons are finite in number** if the solutions over the orbifold are. -/
theorem finite_onBundle (hf : ∀ s, Finite (Quotient ((Q.problem fun _ _ => ()).setoid
      (m.ends.ofDimension (Q.problem fun _ _ => ()) s 0)))) (x : a.CriticalClass)
    (y : b.CriticalClass) :
    Finite {q : X.ModuliSpace x y // ∃ I, Quot.mk _ I = q ∧ X.IsOn c I.1} := by
  have (e : Fin 1 ⊕ Fin 1) : Finite ((X.slices ha hb α β e).datum
    (X.sliceTerm ha hb T T' e)).CriticalClass := (hN e).slice.isMorse.finite
  have h3 (q : {q : X.ModuliSpace x y // ∃ I, Quot.mk _ I = q ∧ X.IsOn c I.1}) :
      ∃ (s : _) (z : (Q.problem fun _ _ => ()).solutions
        (m.ends.ofDimension (Q.problem fun _ _ => ()) s 0)) (I : X.ZeroInstanton x y)
        (B : {B // c.bundle.IsConnection B}), Quot.mk _ I = q.1 ∧
          (∃ τ, (c.withForm B).IsIso I.1.1 τ) ∧ (∃ C, ∀ x, ‖m.read (B.1 - m.form) x‖ ≤ C) ∧
            z.1.2 = m.read (B.1 - m.form) := by
    obtain ⟨q, I, h3, h4⟩ := q
    obtain ⟨B, α₁, β₁, τ, σ, σ', h5⟩ := exists_isStaticIso ha hb hα hβ
      (HasLimits.isOverEnds ⟨I.2.1.1, I.2.1.2.1, I.2.1.2.2.1, I.2.1.2.2.2.1⟩) h4
    have h6 := h5.symm.isInstanton I.2.1
    have h7 : X.HasLimits _ := ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1⟩
    obtain ⟨hC, s, -, hs⟩ := X.exists_read_mem_withLimits ha hb hX hα hβ hT hT' m h7
    exact ⟨_, ⟨((), _), (X.isSolution_read_iff ha hb hX hα hβ hT hT' hδ h0 m h7 hQ1 hQt).2 h6, hs,
      (X.hasIndex_withForm_iff ha hb hX hα hβ hT hT' (hN (.inl 0)).isRegular (hN (.inr 0)).isRegular
        hδ h0 m hQ1 hQt h7).1 (h5.symm.hasIndex I.2.2.1)⟩, I, B, h3, ⟨τ, h5.isIso⟩, hC, rfl⟩
  choose s z I B hI hB hC hz using h3
  refine .of_injective (fun q => (⟨s q, ⟦z q⟧⟩ : (s : _) × Quotient ((Q.problem fun _ _ =>
    ()).setoid (m.ends.ofDimension (Q.problem fun _ _ => ()) s 0)))) fun q q' h => Subtype.ext ?_
  obtain ⟨τ, hτ⟩ := hB q
  obtain ⟨τ', hτ'⟩ := hB q'
  have h4 {s s'} (hs : s = s') (z : (Q.problem fun _ _ => ()).solutions
      (m.ends.ofDimension (Q.problem fun _ _ => ()) s 0)) (z' : (Q.problem fun _ _ => ()).solutions
        (m.ends.ofDimension (Q.problem fun _ _ => ()) s' 0)) (h : HEq (Quotient.mk ((Q.problem
          fun _ _ => ()).setoid _) z) (Quotient.mk ((Q.problem fun _ _ => ()).setoid _) z')) :
      m.bundle.IsGaugeEquivalent z.1.2 z'.1.2 := by
    subst hs
    exact (Quotient.exact (eq_of_heq h)).2
  have h5 := h4 (Sigma.mk.inj_iff.1 h).1 _ _ (Sigma.mk.inj_iff.1 h).2
  rw [hz, hz] at h5
  obtain ⟨σ, hσ⟩ := (X.exists_isIso_withForm_iff haf hbf m hU (hC q) (hC q')).2
    ((QuaternionBundle.isGaugeEquivalent_coarsen_iff
      (QuaternionBundle.innerAutomorphisms_le_symmetries fun e =>
        (X.isSymmetryGroup_endGroup haf hbf hT hT' e).innerAutomorphisms_le)
          ⟨m.isConnection_read (isOneForm_sub (B q').2 m.isConnection), hC q'⟩
            ⟨m.isConnection_read (isOneForm_sub (B q).2 m.isConnection), hC q⟩).1
              (.rel _ _ (.inl h5.symm)))
  rw [← hI q, ← hI q']
  exact Quot.sound ⟨_, isIso_trans (isIso_symm hτ) (isIso_trans hσ hτ')⟩

include hT hT' in
/-- **They are finite in number and give a chain map**, if solutions have limits without bubbles. -/
theorem chainMapOn_comp_differential (hg : X.IsGoodUpTo 1)
    (hL : Q.HasInnerLimits m.ends univ 2) :
    (∀ x y, Finite {q : X.ModuliSpace x y // ∃ I, Quot.mk _ I = q ∧ X.IsOn c I.1}) ∧
      X.chainMapOn c ∘ₗ a.differential = b.differential ∘ₗ X.chainMapOn c := by
  have : SigmaCompactSpace (Bifold X.atlas) := inferInstanceAs (SigmaCompactSpace (ℝ × M))
  have : PreconnectedSpace (Bifold X.atlas) := inferInstanceAs (PreconnectedSpace (ℝ × M))
  have h1 : Q.IsRegularBelow m.ends univ univ 1 :=
    X.isRegularBelow ha hb hX hg hα hβ hT hT' (hN (.inl 0)).isRegular (hN (.inr 0)).isRegular hδ h0
      m hQ1 hQt isClosed_univ (fun _ _ => trivial) (subset_univ _)
        ⟨⟨subset_univ _, fun h => by rw [(eqOn_univ _ _).1 h]; exact eqOn_refl _ _⟩,
          fun _ => ⟨subset_univ _, fun h => by rw [(eqOn_univ _ _).1 h]; exact eqOn_refl _ _⟩⟩
  have h2 (U : Set (Bifold X.atlas)) (hU : IsClopen U) (hU' : U.Nonempty) :
      ∃ y ∈ U, 0 < m.ends.time y := by
    obtain ⟨x⟩ : Nonempty M := inferInstance
    refine ⟨(2 + δ, x), hU.eq_univ hU' ▸ mem_univ _,
      (m.time_collar_pos_iff hδ.le (.inr 0) (p := (2 + δ, x)) ?_).2 ?_⟩
    · show 1 < 1 * (2 + δ)
      linarith
    · show 1 + δ < 1 * (2 + δ)
      linarith
  have h4 := ModTwoSlice.orbitNumber_level_eq (N := fun e => (hN e).slice) (P := Q) (W := m.ends)
    (X.isSymmetryGroup_endGroup haf hbf hT hT') hQ
      (fun _ => X.mem_commutingData haf hbf hT hT' hδ.le hQt _) h2 (φ := fun _ => -1) (c := 1)
        contDiff_const one_pos (toFinite _).isCompact (fun _ _ _ _ _ _ _ _ _ => hL _ trivial)
          (fun x => (h1.isRegularTo_self x).mono fun z hz => ⟨hz.1, trivial⟩)
            fun x z hz => ((isEmpty_solutions_level _ _).false ⟨z, hz⟩).elim
  have hg' : X.IsGoodUpTo 0 := fun I hI k hk => hg I hI k (hk.trans zero_le_one)
  have h5 := X.hasEntries_chainMapOn hα hβ hU hT hT' hN hδ h0 m hQ1 hQ hQt haf hbf hg'
  refine ⟨X.finite_onBundle hα hβ hU hT hT' hN hδ h0 m hQ1 hQt haf hbf fun s => ?_, ?_⟩
  · have h6 := Family.IsRegularBelow.isRegularOver ⟨h1.isClosed, h1.mem, h1.isWithin,
      fun h x z hz L hL hF hk => h1.isRegularTo h x z hz L hL hF (hk.trans zero_le_one)⟩ hQ
    have h7 := h6.finite_quotient le_rfl (fun e => (hN e).slice.isMorse) (ν := 2)
      (by rwa [closure_univ]) h2 (by rw [Module.finrank_zero_of_subsingleton]; norm_num) s
    have h8 : {z | z ∈ m.ends.ofDimension (Q.problem fun _ _ => ()) s 0 ∧ z.1 ∈ univ} =
        m.ends.ofDimension (Q.problem fun _ _ => ()) s 0 := ext fun z => and_iff_left (mem_univ z.1)
    exact h8 ▸ h7
  have h6 (s) := h4.2 s
  simp only [neg_lt_zero, zero_lt_one, and_true] at h6
  have h7 := X.eq_of_hasEntries_orbitBoundary haf hbf hT hT' hN (L' := 0) h5
    ⟨fun x y => Eq.trans ?_ (h6 _), fun _ => rfl, fun _ _ _ => rfl⟩
  · exact (eq_neg_of_add_eq_zero_left h7.symm).trans (ZModModule.neg_eq_self _)
  · exact ((congrArg (Int.cast (R := ZMod 2)) (count_level ((Q.problem fun _ _ => ()).coarsen
      (m.bundle.AreSymmetric (m.ends.symmetries (X.endGroup ha hb α β)))) _ 1)).trans
        Int.cast_zero).symm

end InstantonWeb.CylinderCobordism
