/-
Numbers of solutions over orbifolds with automorphisms which move no limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.BoundaryFormula
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FamilySlices
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Number
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Composites
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.FarInner
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.MovedLimits

/-!
# Hidden automorphisms

Automorphisms of a bundle over an orbifold with ends may keep the limits of all connections without
being gauge transformations of the whole bundle.  If the equations are kept, and if the
automorphisms are gauge transformations far out on an end of each component, then a group of them
acts freely on the classes of solutions with given limits.  So the number of these solutions is
divisible by the order of the group, and the boundary formula holds modulo twice this order.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreHidden W Z h`: a group of such automorphisms.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreHidden.dvd_number`: **the number of solutions
  is divisible** by the order of the group.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreHidden.number_level_add_sum_eq_zero`: **the
  boundary formula**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.InstantonKnot (ActsOnOrbits isRegular_of_comp)
open FurtherProofs.PropertyP (FormSpace Invariance.IsRegular)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The number of elements with a property, on a set with a free action of a group. -/
private theorem natCard_dvd_finsum {Γ Q : Type*} [Group Γ] [MulAction Γ Q]
    (hfree : ∀ (g : Γ) (c : Q), g • c = c → g = 1) {p : Q → Prop} [DecidablePred p]
    (hp : ∀ (g : Γ) (c : Q), p c → p (g • c)) :
    (Nat.card Γ : ℤ) ∣ ∑ᶠ c, if p c then (1 : ℤ) else 0 := by
  let S : SubMulAction Γ Q := ⟨{c | p c}, fun g c => hp g c⟩
  have h1 : (∑ᶠ c, if p c then (1 : ℤ) else 0) = Nat.card S := by
    have h2 : (∑ᶠ c ∈ {c | p c}, 1 : ℕ) = Nat.card S := finsum_one
    rw [← h2, finsum_mem_def]
    refine Eq.trans (finsum_congr fun c => ?_)
      ((Nat.castAddMonoidHom ℤ).map_finsum_of_injective Nat.cast_injective _).symm
    by_cases h : p c <;> simp [h]
  have h2 (c : S) : MulAction.stabilizer Γ c = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).2 fun g hg => hfree g c (congrArg Subtype.val hg)
  rw [h1, Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd h2), Nat.card_prod, Nat.cast_mul]
  exact dvd_mul_left _ _

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Family F Λ}
  {C : Λ → (M → FormSpace) → Φ} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {Γ : Type*} [Group Γ] {U : Γ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : Γ → M → FormSpace}

/-- Free actions on the classes of solutions. -/
private theorem natCard_dvd_number [I.Boundaryless] [T2Space M] {Q : Problem F.theory Λ Φ}
    {K : Set (Λ × (M → FormSpace))} [Q.IsInvariant K]
    {θ : Γ → Q.SolutionSpace K → Q.SolutionSpace K} (hθ : ActsOnOrbits F.boundedGaugeGroup θ)
    (hr : ∀ y y' : Q.SolutionSpace K, (∃ c, ∃ g : F.boundedGaugeGroup, g • θ c y = y') →
      Q.IsRegular (y.parameter, y.field) → Q.IsRegular (y'.parameter, y'.field)) :
    (Nat.card Γ : ℤ) ∣ Q.number K 1 := by
  classical
  have h1 {y y' : Q.SolutionSpace K} :
      (⟦y⟧ : Quotient (Q.setoid K)) = ⟦y'⟧ ↔ ∃ g : F.boundedGaugeGroup, g • y = y' :=
    Quotient.eq.trans Problem.SolutionSpace.exists_smul_eq_iff.symm
  let act : MulAction Γ (Quotient (Q.setoid K)) :=
    { smul := fun c => Quotient.lift (fun y => (⟦θ c y⟧ : Quotient (Q.setoid K))) fun y y' h => by
        obtain ⟨g, hg⟩ := h1.1 (Quotient.sound h)
        obtain ⟨g', hg'⟩ := hθ.exists_smul_eq_smul c g y
        exact h1.2 ⟨g', hg'.trans (congrArg (θ c) hg)⟩
      one_smul := fun ζ => by
        induction ζ using Quotient.inductionOn with | _ y
        exact (h1.2 (hθ.exists_smul_eq_one y)).symm
      mul_smul := fun c d ζ => by
        induction ζ using Quotient.inductionOn with | _ y
        exact (h1.2 (hθ.exists_smul_eq_mul c d y)).symm }
  have h2 (c : Γ) (y : Q.SolutionSpace K) : c • (⟦y⟧ : Quotient (Q.setoid K)) = ⟦θ c y⟧ := rfl
  rw [Problem.number, Problem.count]
  refine natCard_dvd_finsum (p := fun ζ : Quotient (Q.setoid K) => Q.IsRegular ζ.out.1)
    (fun c ζ hc => ?_) fun c ζ hζ => ?_
  · rw [← ζ.out_eq] at hc
    obtain ⟨g, hg⟩ := h1.1 hc.symm
    exact hθ.eq_one ⟨g, hg⟩
  · have h3 : c • ζ = ⟦θ c ζ.out⟧ := (congrArg (c • ·) ζ.out_eq).symm.trans (h2 c ζ.out)
    exact hr ζ.out _ ⟨c, h1.1 (h3.symm.trans (c • ζ).out_eq.symm)⟩ hζ

namespace QuaternionBundle.Ends

variable [J.Boundaryless] [I.Boundaryless]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Automorphisms of a bundle over an orbifold with ends, one for each element of the group `Γ`,
which keep the limits of connections.  Far out they do not depend on the time and are in the groups
`Z`.  Only the unit of `Γ` gives a gauge transformation of the whole bundle. -/
structure AreHidden (W : F.Ends N ε) (Z : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))
    (h : ∀ g : Γ, F.IsTurn F (U g) (b g)) : Prop where
  mem_staticSymmetries (g : Γ) : U g ∈ W.staticSymmetries Z
  exists_carries (g : Γ) (k : κ) : ∃ c, ∃ h' : (N k).bundle.IsTurn (N k).bundle
    (W.sliceHom k (U g)) c, ∀ x, SliceDatum.Carries h' x x
  exists_mul (g g' : Γ) : ∃ v ∈ F.gaugeGroup, ∀ x q,
    U g x (U g' x q) = v x * U (g * g') x q * (v x)⁻¹
  eq_one {g : Γ} : (h g).IsInner → g = 1

variable [T2Space M] {h : ∀ g : Γ, F.IsTurn F (U g) (b g)}
  {Z : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {x : ∀ k, (N k).CriticalClass}

namespace AreHidden

variable {A : M → FormSpace}

section Carry

variable (hΓ : W.AreHidden Z h)
include hΓ

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Composites. -/
private theorem isGaugeEquivalent_carry (g g' : Γ) (hA : F.IsConnection A) :
    F.IsGaugeEquivalent ((h (g * g')).carry A) ((h g').carry ((h g).carry A)) := by
  obtain ⟨v, hv, hvU⟩ := hΓ.exists_mul g g'
  exact (h g).isGaugeEquivalent_carry_carry (h g') (h (g * g')) hv hvU hA

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The unit of the group. -/
private theorem isGaugeEquivalent_carry_one (hA : F.IsConnection A) :
    F.IsGaugeEquivalent A ((h 1).carry A) := by
  have h1 := hΓ.isGaugeEquivalent_carry 1 1 hA
  rw [mul_one, (h 1).isGaugeEquivalent_carry] at h1
  exact h1

/-- The automorphisms keep the limits. -/
private theorem carry_mem_withLimits (g : Γ) :
    (h g).carry A ∈ W.withLimits x ↔ A ∈ W.withLimits x := by
  choose c hc hx using hΓ.exists_carries g
  exact carry_mem_withLimits_iff (h g) hc zero_le_one
    (fun k p => apply_eq_sliceHom (hΓ.mem_staticSymmetries g)) fun k => hx k (x k)

omit [T2Space M] in
/-- The group acts freely on the connections with irreducible limits. -/
private theorem eq_one_of_isGaugeEquivalent
    (hW : W.HasInnerEnds Z)
    (hx : ∀ k (B : {B // (N k).term.IsCritical B}), (⟦B⟧ : (N k).CriticalClass) = x k →
      (N k).bundle.IsIrreducible B.1) {g : Γ} (hA : F.IsConnection A) (hAx : A ∈ W.withLimits x)
    (he : F.IsGaugeEquivalent ((h g).carry A) A) : g = 1 :=
  hΓ.eq_one (IsTurn.isInner_of_mem_staticSymmetries (hΓ.mem_staticSymmetries g) hW hx hA hAx he)

end Carry

variable {K : Set (Λ × (M → FormSpace))}
  (hI : ∀ g, (h g).IsImage (P.problem C) (P.problem C))
  (hK : ∀ g l A, (P.problem C).IsSolution (l, A) → ((l, (h g).carry A) ∈ K ↔ (l, A) ∈ K))

omit [Group Γ] in
include hI in
private theorem isSolution_symm (g : Γ) (y : (P.problem C).SolutionSpace K) :
    (P.problem C).IsSolution (y.parameter, (h g).carry.symm y.field) :=
  ((hI g).transfer.isomorphism.isSolution_iff _ _).1 (by
    show (P.problem C).IsSolution (y.parameter, (h g).carry ((h g).carry.symm y.field))
    rw [Equiv.apply_symm_apply]
    exact y.isSolution)

/-- The solutions which correspond under the automorphism `g`. -/
private def move (g : Γ) (y : (P.problem C).SolutionSpace K) : (P.problem C).SolutionSpace K :=
  ⟨(y.parameter, (h g).carry.symm y.field), isSolution_symm hI g y,
    (hK g _ _ (isSolution_symm hI g y)).1 (by
      rw [Equiv.apply_symm_apply]
      exact y.mem)⟩

omit [Group Γ] in
private theorem carry_move (g : Γ) (y : (P.problem C).SolutionSpace K) :
    (h g).carry (move hI hK g y).field = y.field := (h g).carry.apply_symm_apply _

omit [Group Γ] in
private theorem pairs_move (g : Γ) (y : (P.problem C).SolutionSpace K) :
    (hI g).transfer.isomorphism.pairs ((move hI hK g y).parameter, (move hI hK g y).field) =
      (y.parameter, y.field) := Prod.ext rfl (carry_move hI hK g y)

omit [Group Γ] in
/-- The automorphisms keep regular solutions. -/
private theorem isRegular_move (g : Γ) (y : (P.problem C).SolutionSpace K) :
    (P.problem C).IsRegular ((move hI hK g y).parameter, (move hI hK g y).field) ↔
      (P.problem C).IsRegular (y.parameter, y.field) := by
  rw [← (hI g).transfer.isomorphism.isRegular_iff (move hI hK g y).isSolution, pairs_move]

omit [Group Γ] in
/-- The automorphisms keep the solutions at which the linearised problem is onto with a kernel of
dimension one. -/
private theorem isRegular_linearization_move (g : Γ) (y : (P.problem C).SolutionSpace K)
    (hy : Invariance.IsRegular ((P.problem C).linearization (y.parameter, y.field))) :
    Invariance.IsRegular ((P.problem C).linearization
      ((move hI hK g y).parameter, (move hI hK g y).field)) := by
  set e := (hI g).transfer.isomorphism
  refine isRegular_of_comp hy
    (A := ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr e.jets.symm).toContinuousLinearMap)
    ContinuousLinearMap.isInvertible_equiv
    (B := ((e.values y.parameter).symm.prodCongr (.refl ℝ Φ)).toContinuousLinearMap)
    ContinuousLinearMap.isInvertible_equiv fun x => ?_
  have h1 := e.operators_apply y.parameter ((P.problem C).linearization
    ((move hI hK g y).parameter, (move hI hK g y).field)) x.1 (e.jets.symm x.2)
  have h2 := e.linearization_pairs (move hI hK g y).isSolution
  rw [pairs_move] at h2
  rw [e.jets.apply_symm_apply] at h1
  rw [h2]
  refine Eq.trans ?_ (congrArg (fun p => ((e.values y.parameter).symm p.1, p.2)) h1).symm
  exact Prod.ext ((e.values y.parameter).symm_apply_apply _).symm rfl

/-- **The group acts freely on the classes of solutions** with irreducible limits. -/
private theorem actsOnOrbits [(P.problem C).IsInvariant K] (hΓ : W.AreHidden Z h)
    (hW : W.HasInnerEnds Z)
    (hx : ∀ k (B : {B // (N k).term.IsCritical B}), (⟦B⟧ : (N k).CriticalClass) = x k →
      (N k).bundle.IsIrreducible B.1) (hKx : ∀ z ∈ K, z.2 ∈ W.withLimits x) :
    ActsOnOrbits F.boundedGaugeGroup (move hI hK) where
  continuous g := Isometry.continuous fun y y' => by
    rw [Problem.SolutionSpace.edist_def, Problem.SolutionSpace.edist_def, ← (h g).sectionDist_carry,
      carry_move, carry_move]
    rfl
  exists_smul_eq_smul g u y := Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, by
    rw [← (h g).isGaugeEquivalent_carry, carry_move, carry_move]
    exact (Problem.SolutionSpace.exists_smul_eq_iff.1 ⟨u, rfl⟩).2⟩
  exists_smul_eq_one y := Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, by
    rw [← (h 1).isGaugeEquivalent_carry, carry_move]
    exact (hΓ.isGaugeEquivalent_carry_one y.isSolution.isField.1).symm⟩
  exists_smul_eq_mul c d y := Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, by
    rw [← (h (c * d)).isGaugeEquivalent_carry, carry_move]
    have h1 := hΓ.isGaugeEquivalent_carry c d (move hI hK c (move hI hK d y)).isSolution.isField.1
    rwa [carry_move, carry_move] at h1⟩
  eq_one {c y} hc := by
    have h1 := (Problem.SolutionSpace.exists_smul_eq_iff.1 hc).2
    refine hΓ.eq_one_of_isGaugeEquivalent hW hx (move hI hK c y).isSolution.isField.1
      (hKx _ (move hI hK c y).mem) ?_
    rwa [carry_move]

variable (hΓ : W.AreHidden Z h) (hk : ∀ g l, (h g).Keeps (P.term l)) (hC : F.theory.IsCondition C)
  (hCk : ∀ g l A, C l ((h g).carry A) = C l A)
  (hW : W.HasInnerEnds Z)
  (hx : ∀ k (B : {B // (N k).term.IsCritical B}), (⟦B⟧ : (N k).CriticalClass) = x k →
    (N k).bundle.IsIrreducible B.1)
include hΓ hk hC hCk hW hx

/-- **The number of solutions is divisible** by the order of a group of hidden automorphisms. -/
theorem dvd_number (V : Set Λ) :
    (Nat.card Γ : ℤ) ∣ (P.problem C).number {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} 1 := by
  have hI (g : Γ) : (h g).IsImage (P.problem C) (P.problem C) :=
    ⟨fun _ _ => rfl, fun l A x hA => hk g l A hA x, fun l A => hCk g l A⟩
  have : (P.problem C).IsInvariant {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} :=
    (P.isGaugeInvariant_problem hC).isInvariant fun z ⟨⟨A₀, R, hA₀, h0, hR⟩, hz⟩ A h =>
      ⟨⟨A₀, R, hA₀, h0.of_isGaugeEquivalent h, hR⟩, hz⟩
  have hK (g : Γ) (l : Λ) (A : M → FormSpace) (_ : (P.problem C).IsSolution (l, A)) :
      (l, (h g).carry A) ∈ {z : Λ × (M → FormSpace) | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} ↔
        (l, A) ∈ {z : Λ × (M → FormSpace) | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} :=
    and_congr_left' (hΓ.carry_mem_withLimits g)
  refine natCard_dvd_number (actsOnOrbits hI hK hΓ hW hx fun z hz => hz.1) ?_
  rintro y y' ⟨c, g, hg⟩ hr
  obtain ⟨h1, h2⟩ := Problem.SolutionSpace.exists_smul_eq_iff.1 ⟨g, hg⟩
  exact Family.isRegular_of_isGaugeEquivalent hC (move hI hK c y).isSolution y'.isSolution h1 h2
    ((isRegular_move hI hK c y).2 hr)

variable [Fintype κ] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] [Finite Γ]

open Classical in
/-- **The boundary formula for numbers which are divisible** by the order of a group of hidden
automorphisms: it holds modulo twice this order. -/
theorem number_level_add_sum_eq_zero {φ : Λ → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c)
    (hP : W.BreaksAtMostOnce (P.problem C) {l | φ l ≤ c} x)
    (h1 : (P.problem C).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ φ z.1 ≤ 0} 1)
    (h0 : ∀ k s, ∀ z ∈ (P.problem C).solutions (W.ofDimension (P.problem C) (update x k s) 0),
      φ z.1 ≠ 0)
    (hr : ((P.problem C).level (fun l _ => φ l) 0).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
    {S : ∀ k, SliceTerm (N k).bundle} (hS : ∀ k, (N k).IsClock (S k) (x k))
    (hSZ : ∀ k, (S k).IsKeptBy (Z k)) {d : κ → ZMod (2 * Nat.card Γ)}
    (hd : ∀ k, W.HasLoss x (P.problem C) {l | φ l < 0} 1 k (d k)) :
    (((P.problem C).level (fun l _ => φ l) 0).number {z | z.2 ∈ W.withLimits x} 1 :
      ZMod (2 * Nat.card Γ)) + ∑ k, d k = 0 := by
  have hI (g : Γ) : (h g).IsImage (P.problem C) (P.problem C) :=
    ⟨fun _ _ => rfl, fun l A x hA => hk g l A hA x, fun l A => hCk g l A⟩
  refine HasBalancedCurves.number_level_add_sum_eq_zero (hC := hC)
    (𝒞 := {u | ∀ g l A, F.IsConnection A → u l ((h g).carry A) = u l A})
    (fun U hU b r hbθ hb hd hreg hcompact hr => ?_) hS (fun ρ δ => ?_) hφ hc hP h1 h0 hr hd
  · have := W.isInvariant_ofDimension (P := P) x hC 1 U
    have hK (g : Γ) (l : Λ) (A : M → FormSpace) (hA : (P.problem C).IsSolution (l, A)) :
        (l, (h g).carry A) ∈ {z | z ∈ W.ofDimension (P.problem C) x 1 ∧ z.1 ∈ U} ↔
          (l, A) ∈ {z | z ∈ W.ofDimension (P.problem C) x 1 ∧ z.1 ∈ U} :=
      and_congr_left' (and_congr (hΓ.carry_mem_withLimits g)
        ((hI g).transfer.isomorphism.hasDimension_iff hA))
    refine (CharP.intCast_eq_zero_iff _ (2 * Nat.card Γ) _).2 ?_
    exact_mod_cast (Family.hasSlices hC (fun V => hW.exists_time_pos) hx hU 1).dvd_sum_number_level
      (actsOnOrbits hI hK hΓ hW hx fun z hz => hz.1.1)
      (fun g y => isRegular_linearization_move hI hK g y) hb (fun i g y => by
        have h2 := hbθ i g y.parameter _ (move hI hK g y).isSolution.isField.1
        rw [carry_move] at h2
        exact h2.symm) hd (fun u hu g => ⟨_, _, _, isEquivariant_one hC hu g⟩) hreg hcompact hr
  · filter_upwards [eventually_ge_atTop (1 + ρ)] with R hR i g l A hA
    cases i with
    | none => rfl
    | some k =>
      obtain ⟨c', h', -⟩ := hΓ.exists_carries g k
      have hg := hΓ.mem_staticSymmetries g
      exact (h g).clock_carry h' zero_le_one (fun p => apply_eq_sliceHom hg) hA
        (hSZ k _ (sliceHom_mem hg k) c' h') hR

end AreHidden

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
