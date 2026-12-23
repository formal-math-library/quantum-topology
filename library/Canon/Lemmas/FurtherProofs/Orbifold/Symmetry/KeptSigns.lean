/-
Automorphisms keep the signs of solutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FamilyNumber
import Canon.Lemmas.FurtherProofs.Orbifold.Monopole.Transport.Orientations
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UniqueSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.KeptFormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.MovedLimits

/-!
# Automorphisms keep the signs of solutions

Let the linearised equations on a four-orbifold with ends have the signs which belong to a two-form.
Solutions which correspond under an automorphism of the bundle have the same sign, if the term of
the equations commutes with the automorphisms, and the signs over the cylinders are kept.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsOrientedBy.sgn_eq_of_areSymmetric`: **solutions
  which correspond** under an automorphism.
* `FurtherProofs.Orbifold.Bordism.solutionSign_eq_of_areSymmetric`: the same over a bordism.
-/

open scoped Manifold Quaternion
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm carried corner corner_carried
  isInvertible_carried)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends

section Turn

variable {W : F.Ends N ε} {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : M → FormSpace}
  (h : F.IsTurn F V c) {u : ∀ k, (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {d : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {hu : ∀ k, (N k).bundle.IsTurn (N k).bundle (u k) (d k)} {R : ℝ}
  (hW : W.IsSymmetry (fun _ : Unit => V) (fun _ => hu) R)
  {B B' : ∀ k, {B // (N k).term.IsCritical B}} (hB : ∀ k, (hu k).carry (B k).1 = (B' k).1)
include hW hB

omit [Fintype κ] in
/-- Connections which tend to `B` are carried to connections which tend to the image of `B`. -/
private theorem carry_mem_near {A : M → FormSpace} (hA : A ∈ W.near B) : h.carry A ∈ W.near B' := by
  obtain ⟨A₀, r, hA₀, hn, hr⟩ := hA
  refine ⟨h.carry A₀, max r R, h.isConnection_carry.2 hA₀, h.isNear_carry.2 hn, fun k t y ht => ?_⟩
  rw [h.carry_apply, hr k t y ((le_max_left _ _).trans_lt ht),
    hW.shift_map (fun _ => h) () k ((le_max_right _ _).trans_lt ht),
    show V ((W.endAt k).map (t, y)) = u k y from
      hW.apply_map () k ((le_max_right _ _).trans_lt ht), ← hB]
  refine PiLp.ext fun i => ?_
  rw [PiLp.add_apply, InstantonKnot.formMap_one_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · show (u k y).symm 0 + 0 = (0 : ℍ[ℝ])
    simp
  · exact congrArg (· + d k y i)
      (InstantonKnot.formMap_one_apply (u k y).symm ((B k).1 y) i).symm

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {l : Λ}

omit [J.Boundaryless] [Fintype κ] [FiniteDimensional ℝ Λ] hW hB in
/-- The linearised equations are carried along. -/
private theorem operator_carry
    (hI : h.IsImage (P.problem fun _ _ => ()) (P.problem fun _ _ => ())) {A : M → FormSpace}
    (hA : F.theory.IsField A) (K : F.imaginaryForms.jets) :
    P.operator l (h.carry A) (hI.transfer.jets K) = hI.transfer.values l (P.operator l A K) :=
  hI.transfer.fieldOperator_pairs hA (.of_forall fun _ _ _ => rfl) K

variable [DecidableEq κ] {r : κ → ℕ} {D : ∀ k, (N k).NormalSigns} {w : F.TwoForm}
  {o : ∀ x, P.Signs (W.withLimits x)}

/-- The signs at the connections which tend to `B` are kept. -/
private theorem sign_carried (ho : W.IsOrientedBy D r w o) (hP : P.IsCylindrical W)
    (hPm : ∃ l, P.metric l = 1) (hN : ∀ k, (N k).term.IsRegular)
    (hD : ∀ k, ∃ a b g, (D k).IsAction (hu k) a b g)
    {a : F.imaginaryForms.jets ≃L[ℝ] F.imaginaryForms.jets}
    {b : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (ha : ∀ K, F.imaginaryForms.jetValue (a K) = b (F.imaginaryForms.jetValue K))
    (hb : ∀ f, b f =ᵐ[T.volume] fun x => h.variation x (f x)) {A : M → FormSpace}
    (hA : F.theory.IsField A) (hAB : A ∈ W.near B)
    (hab : ∀ l K, P.operator l (h.carry A) (a K) = b (P.operator l A K)) {p q : ℕ}
    {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}
    (hS : corner S = P.operator l A) (i : S.IsInvertible) :
    (o fun k => ⟦B' k⟧).sign (⟨(l, h.carry A), W.near_subset B' (carry_mem_near h hW hB hAB)⟩ :
        T.FieldSpace {z | z.2 ∈ W.withLimits fun k => ⟦B' k⟧}) (carried a b S) =
      (o fun k => ⟦B k⟧).sign (⟨(l, A), W.near_subset B hAB⟩ :
        T.FieldSpace {z | z.2 ∈ W.withLimits fun k => ⟦B k⟧}) S := by
  choose a₀ b₀ g hD using hD
  obtain ⟨σ, hσ, h1⟩ := ho
  obtain ⟨l₀, hPm⟩ := hPm
  have hm : hP.metricAt l₀ = 1 := (MetricFrame.Metric.mk.injEq ..).mpr hPm
  have hA' := h.isField_carry.2 hA
  have hAB' := carry_mem_near h hW hB hAB
  have h2 (l : Λ) : b.toContinuousLinearMap ∘L P.operator l A ∘L a.symm.toContinuousLinearMap =
      P.operator l (h.carry A) := ContinuousLinearMap.ext fun K =>
    (hab l _).symm.trans (congrArg _ (a.apply_symm_apply K))
  have h3 := h1 l (hP.metricAt l) rfl B hA hAB S hS i
  have h4 := h1 l (hP.metricAt l) rfl B' hA' hAB' (carried a b S)
    (by rw [corner_carried, hS, h2]) (isInvertible_carried i)
  have hL (l : Λ) := hP.operator_mem_labelClass (v := fun k => (D k).unitForm) (l := l) hA hAB
  have hL' (l : Λ) := hP.operator_mem_labelClass (v := fun k => (D k).unitForm) (l := l) hA' hAB'
  have h5 := hσ.isMultiple_carried (x₀ := fun k => .inl (B k)) (x₁ := fun k => .inl (B' k))
    h hW ha hb hD hN (hm ▸ hL l₀) (h2 l₀ ▸ hm ▸ hL' l₀) (fun k => .inl (B k))
  have h6 : (fun k => g k (.inl (B k))) = fun k => .inl (B' k) := funext fun k => by
    obtain ⟨h6, h7⟩ := (hD k).apply_inl (B k)
    exact h7.trans (congrArg Sum.inl (Subtype.ext (hB k)))
  simp only [h6, ← hm] at h5
  -- the signs do not jump if the metric moves
  have hM (B : ∀ k, {B // (N k).term.IsCritical B}) :=
    (hσ.areLabelSigns.orientsMoving fun k => .inl (B k)).comap hP.continuous_metricAt
  have h7 := (hM B).isMultiple ((hM B').of_carried (hM B).toIsMoving fun l T hT => by
    have h8 := add_mem_labelClass (hL' l) (PropertyP.comp_mem_approximable b.toContinuousLinearMap
      (PropertyP.mem_approximable_comp (((hM B).isOperatorClass l).sub_mem (hL l) hT)
        a.symm.toContinuousLinearMap))
    rw [← h2] at h8
    convert h8 using 1
    ext K
    simp) h5 l S (hS ▸ hL l) i
  exact h4.symm.trans ((h7.trans (one_mul _)).trans h3)

/-- The signs of the solutions which tend to `B` are kept. -/
private theorem sgn_carry (ho : W.IsOrientedBy D r w o) (hP : P.IsCylindrical W)
    (hPm : ∃ l, P.metric l = 1) (hN : ∀ k, (N k).term.IsRegular)
    (hD : ∀ k, ∃ a b g, (D k).IsAction (hu k) a b g)
    (hI : h.IsImage (P.problem fun _ _ => ()) (P.problem fun _ _ => ())) {A : M → FormSpace}
    (hA : (P.problem fun _ _ => ()).IsSolution (l, A))
    (hR : (P.problem fun _ _ => ()).IsRegular (l, A)) (hAB : A ∈ W.near B) :
    (o fun k => ⟦B' k⟧).sgn (l, h.carry A)
        ((P.problem fun _ _ => ()).linearization (l, h.carry A)) =
      (o fun k => ⟦B k⟧).sgn (l, A) ((P.problem fun _ _ => ()).linearization (l, A)) := by
  have hb := h.exists_lpEquiv.choose_spec
  have h1 : hI.transfer.isomorphism.IsTurned (W.nearSigns o univ B) (W.nearSigns o univ B') 1 := by
    rintro z ⟨z', hz'⟩ hz rfl p q L hL i
    exact (sign_carried h hW hB ho hP hPm hN hD (a := hI.transfer.jets)
      (b := hI.transfer.values z.1.1)
      (fun K => Lp.ext ((h.exists_jetEquiv.choose_spec.2 K).trans (hb _).symm)) hb hz z.2.2
      (fun _ => operator_carry h hI hz) hL i).trans (one_mul _).symm
  have h2 := carry_mem_near h hW hB hAB
  exact (Problem.Signs.sgn_mono (K' := {z | z.1 ∈ univ ∧ z.2 ∈ W.near B'}) _ _
    ⟨mem_univ _, h2⟩ _).symm.trans ((h1.sgn_eq hA hR ⟨mem_univ _, hAB⟩ ⟨mem_univ _, h2⟩).trans
      ((one_mul _).trans (Problem.Signs.sgn_mono (K' := {z | z.1 ∈ univ ∧ z.2 ∈ W.near B}) _ _
        ⟨mem_univ _, hAB⟩ _)))

end Turn

variable {W : F.Ends N ε} {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} [DecidableEq κ]
  {r : κ → ℕ} {D : ∀ k, (N k).NormalSigns} {w : F.TwoForm} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ} {l : Λ}
  {o : ∀ x, P.Signs (W.withLimits x)} {A B : M → FormSpace} {x y : ∀ k, (N k).CriticalClass}

/-- **Solutions which correspond under an automorphism have the same sign.** -/
theorem IsOrientedBy.sgn_eq_of_areSymmetric (ho : W.IsOrientedBy D r w o)
    (hi : ∀ x, (o x).IsInvariant) (hP : P.IsCylindrical W) (hPm : ∃ l, P.metric l = 1)
    (hPG : ∀ l, (P.metric l, P.term l) ∈ F.commutingData (W.symmetries G))
    (hN : ∀ k, (N k).term.IsRegular) (hG : ∀ k, (N k).IsSymmetryGroup (G k))
    (hD : ∀ k, ∀ u ∈ G k, (D k).IsKeptBy u)
    (hA : (P.problem fun _ _ => ()).IsSolution (l, A))
    (hR : (P.problem fun _ _ => ()).IsRegular (l, A)) (hx : A ∈ W.withLimits x)
    (hy : B ∈ W.withLimits y) (hAB : F.AreSymmetric (W.symmetries G) A B) :
    (o x).sgn (l, A) ((P.problem fun _ _ => ()).linearization (l, A)) =
      (o y).sgn (l, B) ((P.problem fun _ _ => ()).linearization (l, B)) := by
  obtain ⟨U, hU, b, h, rfl⟩ := hAB
  obtain ⟨v, hv, V, hV, hUV⟩ :=
    exists_mem_staticSymmetries (fun k => (hG k).innerAutomorphisms_le) hU
  obtain ⟨b', h'⟩ := exists_isTurn hV
  have huG := sliceHom_mem hV
  choose c hc using fun k => (N k).bundle.exists_isTurn ((hG k).le_automorphisms (huG k))
  have hs k := (hG k).isFreeSymmetry (hc k) (huG k)
  have hW : W.IsSymmetry (fun _ : Unit => V) (fun _ => hc) 1 :=
    ⟨zero_le_one, fun _ k p hp => hV.2 k p.1 (ε k) p.2 hp.le (W.sign_mul_self k).ge, fun _ => hs⟩
  have hI : h'.IsImage (P.problem fun _ _ => ()) (P.problem fun _ _ => ()) :=
    ⟨fun _ _ => rfl, fun l A x hA => hPG l V hV.1 _ h' A hA x, fun _ _ => rfl⟩
  have hC := F.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const
  -- a transform which tends to critical connections
  obtain ⟨B₀, g, rfl, hF, hB₀⟩ := exists_gaugeTransform_mem_near hA.isField hx
  have hg : F.IsGaugeEquivalent A (F.gaugeTransform (fun y => (g.1.1 y)⁻¹) A) :=
    ⟨_, inv_mem_gaugeGroup g.1.2, rfl⟩
  obtain ⟨h1, h2⟩ := (hi _).sgn_eq (z := (l, A)) hC hA.isField
    (w := (l, F.gaugeTransform (fun y => (g.1.1 y)⁻¹) A)) hF hx (W.near_subset _ hB₀) rfl hg hR
  have hA' := Family.isSolution_of_isGaugeEquivalent hC hA hF hg
  generalize F.gaugeTransform (fun y => (g.1.1 y)⁻¹) A = A' at *
  let B' k : {B // (N k).term.IsCritical B} :=
    ⟨(hc k).carry (B₀ k).1, (hs k).isCritical_carry.2 (B₀ k).2⟩
  have h3 := sgn_carry h' hW (B' := B') (fun _ => rfl) ho hP hPm hN
    (fun k => (hs k).exists_isAction _ (hN k) (hD k _ (huG k))) hI hA' h1 hB₀
  have h4 : F.IsGaugeEquivalent (h'.carry A') (h.carry A) := (h'.isGaugeEquivalent_carry.2
    hg.symm).trans (h.isGaugeEquivalent_of_conj h' hv hUV hA.isField.1).symm
  have h5 := W.near_subset _ (carry_mem_near h' hW (B' := B') (fun _ => rfl) hB₀)
  obtain rfl : y = fun k => ⟦B' k⟧ := eq_of_mem_withLimits hy <| by
    obtain ⟨A₀, R, hA₀, h0, hR⟩ := h5
    exact ⟨A₀, R, hA₀, h0.of_isGaugeEquivalent h4, hR⟩
  exact h2.trans (h3.symm.trans ((hi _).sgn_eq (z := (l, h'.carry A')) (w := (l, h.carry A)) hC
    (h'.isField_carry.2 hF) (h.isField_carry.2 hA.isField) h5 hy rfl h4
      ((hI.transfer.isomorphism.isRegular_iff hA').2 h1)).2)

end QuaternionBundle.Ends

namespace Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {X : Bordism N N'} {S : ∀ i, (N i).Symmetry}
  {S' : ∀ k, (N' k).Symmetry} {r : ι → ℕ} {r' : κ → ℕ} {m : X.Model} {w : m.bundle.TwoForm}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family m.bundle Λ} {l : Λ} {o : ∀ x, P.Signs (m.ends.withLimits x)}

/-- **Solutions over a bordism which correspond under an automorphism have the same sign.** -/
theorem solutionSign_eq_of_areSymmetric (hP : P.IsCylindrical m.ends) (hPm : ∃ l, P.metric l = 1)
    (hPG : ∀ l, (P.metric l, P.term l) ∈
      m.bundle.commutingData (m.ends.symmetries (groups S S')))
    (hi : ∀ x, (o x).IsInvariant)
    (ho : m.ends.IsOrientedBy (normalSigns S S') (Sum.elim r r') w o) {A B : X.Space → FormSpace}
    (hA : (P.problem fun _ _ => ()).IsSolution (l, A))
    (hR : (P.problem fun _ _ => ()).IsRegular (l, A)) {x : ∀ e, (slice N N' e).CriticalClass}
    (hx : A ∈ m.ends.withLimits x)
    (hAB : m.bundle.AreSymmetric (m.ends.symmetries (groups S S')) A B) :
    solutionSign o (l, A) = solutionSign o (l, B) := by
  have hG : ∀ e, (slice N N' e).IsSymmetryGroup (groups S S' e) :=
    Sum.rec (fun i => (S i).isSymmetryGroup) fun k => (S' k).isSymmetryGroup
  have hx' : ∃ x, A ∈ m.ends.withLimits x := ⟨x, hx⟩
  have hy : ∃ y, B ∈ m.ends.withLimits y := by
    obtain ⟨U, hU, b, h, rfl⟩ := hAB
    obtain ⟨p, -, hp⟩ := QuaternionBundle.Ends.exists_permutations
      (fun e => (hG e).isUniformGroup) hU
    exact ⟨_, hp b h x A hx⟩
  rw [solutionSign, solutionSign, dif_pos hx', dif_pos hy]
  exact ho.sgn_eq_of_areSymmetric hi hP hPm hPG
    (Sum.rec (fun i => (N i).isRegular) fun k => (N' k).isRegular) hG
    (Sum.rec (fun i _ => (S i).isKeptBy) fun k _ => (S' k).isKeptBy) hA hR hx'.choose_spec
    hy.choose_spec hAB

end Bordism

end FurtherProofs.Orbifold
