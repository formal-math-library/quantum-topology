/-
Perturbations by twin traces with regular instantons on several bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Induction
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Stable
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Detection
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Regular

/-!
# Good perturbations by twin traces

Let the flat connections on finitely many bundles over a closed three-orbifold be irreducible over
the region where the second loops of twin traces lie.  Then some small perturbation by twin traces
makes all critical connections non-degenerate and all instantons of small index regular, on all
these bundles at once.  One treats the bundles one after the other: later changes are so small that
the instantons on the earlier bundles stay regular.

## Main results

* `FurtherProofs.Orbifold.TwinBundle.exists_isGood_of_isRegular`: more cylinder functions.
* `FurtherProofs.Orbifold.TwinBundle.exists_isGood`: good perturbations.
-/

open scoped Manifold Quaternion NNReal Topology
open Filter MeasureTheory Set TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Non-degenerate critical connections for terms with the same gradient. -/
private theorem SliceTerm.isRegular_congr {N : Type} [TopologicalSpace N] [OrbifoldSpace (𝓡 3) N]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N] {T : MetricFrame (𝓡 3) N 3}
    {F : QuaternionBundle T} {S S' : SliceTerm F}
    (h : ∀ a, F.IsConnection a → S'.toFun a = S.toFun a) (hS : S.IsRegular) : S'.IsRegular := by
  intro a ha u hu
  refine hS a ((isCritical_congr h a).1 ha) u (Eq.trans ?_ hu)
  have h1 : S.hessian ha.1 = S'.hessian ha.1 :=
    congrArg (F.hessian ha.1.1 + ·) (LinearMap.ext fun u => DFunLike.ext _ _ fun x =>
      Subtype.ext (congrArg (fun a => WithLp.toLp 2 (0, a))
        (congrFun (deriv_congr_term h ha.1 (isConnection_snd u)) x).symm))
  exact LinearMap.congr_fun h1 u

namespace TwinBundle

open OrbifoldSpace RegularPart SliceTerm

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {R : Set X} {ι : Type*} {Y : ι → TwinBundle T e R} {N : TwinData {y : U | y.1.1 ∈ R} → ℝ}
  {π₀ π : List (ℝ × TwinData {y : U | y.1.1 ∈ R})} {S₀ S : ∀ i, SliceTerm (Y i).bundle} {ε : ℝ}
  {b : ι → ℝ} {s : Set ι}

/-- The cylinder function vanishes near the critical connections on all bundles. -/
private def IsCommon (S₀ : ∀ i, SliceTerm (Y i).bundle) (D : TwinData {y : U | y.1.1 ∈ R}) : Prop :=
  ∀ i Q, (Y i).IsTerm [(1, D)] Q → (S₀ i).IsDirection Q

/-- Cylinder functions which vanish near the critical connections are added to the perturbation
`π₀` with the terms `S₀`.  The weights of the sum `π` are still smaller than `ε`, and for the
bundles in `s` all instantons with energy at most `b` are regular. -/
private structure IsStage (N : TwinData {y : U | y.1.1 ∈ R} → ℝ)
    (π₀ : List (ℝ × TwinData {y : U | y.1.1 ∈ R})) (S₀ : ∀ i, SliceTerm (Y i).bundle) (ε : ℝ)
    (b : ι → ℝ) (s : Set ι) (π : List (ℝ × TwinData {y : U | y.1.1 ∈ R}))
    (S : ∀ i, SliceTerm (Y i).bundle) : Prop where
  isTerm (i : ι) : (Y i).IsTerm π (S i)
  exists_eq : ∃ l, π = π₀ ++ l ∧ ∀ t ∈ l, IsCommon S₀ t.2
  isRegular (i : ι) : (S i).IsRegular
  isCritical_iff (i : ι) (a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    (S i).IsCritical a ↔ (S₀ i).IsCritical a
  sum_lt : (π.map fun t => |t.1| * N t.2).sum < ε
  isRegularWith (i : ι) : i ∈ s → ∀ A, (S i).IsInstanton A →
    ∫ t, (Y i).bundle.sliceEnergy A t ≤ b i → (S i).IsRegularWith ∅ A

namespace IsStage

variable [T2Space X] [IsNearlyDouble (𝓡 3) X] [ConnectedSpace X] [Finite ι]
  (h : IsStage N π₀ S₀ ε b s π S)
include h

/-- Small multiples of further cylinder functions. -/
private theorem eventually_append {n : ℕ} {D : Fin n → TwinData {y : U | y.1.1 ∈ R}}
    (hD : ∀ j, IsCommon S₀ (D j)) {Q : ∀ i, Fin n → SliceTerm (Y i).bundle}
    (hQ : ∀ i j, (Y i).IsTerm [(1, D j)] (Q i j)) : ∀ᶠ c in 𝓝 (0 : Fin n → ℝ),
      IsStage N π₀ S₀ ε b s (π ++ List.ofFn fun j => (c j, D j))
        fun i => S i + combination (Q i) c := by
  have hd (i : ι) (j : Fin n) : (S i).IsDirection (Q i j) :=
    (hD j i _ (hQ i j)).congr (h.isCritical_iff i)
  have h1 : Tendsto (fun c : Fin n → ℝ => (π.map fun t => |t.1| * N t.2).sum +
      ∑ j, |c j| * N (D j)) (𝓝 0) (𝓝 (π.map fun t => |t.1| * N t.2).sum) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [eventually_all.2 fun i => (h.isRegular i).eventually_isRegular_add (hd i),
    eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi : i ∈ s =>
      (h.isRegular i).eventually_isRegularWith_empty finrank_euclideanSpace_fin (hd i)
        (h.isRegularWith i hi), h1.eventually_lt_const h.sum_lt] with c h2 h3 h4
  refine ⟨fun i => (h.isTerm i).add_combination (hQ i) c, ?_, fun i => (h2 i).1,
    fun i a => ((h2 i).2 a).trans (h.isCritical_iff i a), ?_, h3⟩
  · obtain ⟨l, rfl, hl⟩ := h.exists_eq
    refine ⟨_, List.append_assoc _ _ _, fun t ht => ?_⟩
    rcases List.mem_append.1 ht with ht | ht
    · exact hl t ht
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ht
      exact hD j
  · simpa [List.sum_ofFn, Function.comp_def] using h4

variable (hU : IsFull U) (hR : IsOpen R) (hR' : IsPreconnected R) (hR0 : R.Nonempty)
  (hirr : ∀ i a, (S₀ i).IsCritical a → (Y i).bundle.IsIrreducibleOver R a)
include hU hR hR' hR0 hirr

/-- The further cylinder functions detect all obstructions. -/
private theorem isRegularWith_common {i : ι} {A : ℝ × X → FormSpace} (hA : (S i).IsInstanton A) :
    (S i).IsRegularWith {Q | ∃ D, IsCommon S₀ D ∧ (Y i).IsTerm [(1, D)] Q} A := by
  obtain ⟨α, β, a, ha, u, hu, h1⟩ :=
    hA.exists_isTrajectory finrank_euclideanSpace_fin (h.isRegular i)
  rw [← isRegularWith_gaugeTransform_iff hA.isConnection hu, h1]
  intro ψ hψ hψD
  by_contra hψ0
  obtain ⟨D, hD, hne⟩ := exists_isDirection hU hR hR' hR0 h.isTerm h.isRegular
    (fun j a ha => hirr j a ((h.isCritical_iff j a).1 ha)) ha hψ hψ0
  obtain ⟨Q, hQ⟩ := (Y i).exists_isTerm [(1, D)]
  exact hne Q hQ (hψD Q
    ⟨D, fun j P hP => (hD j P hP).congr fun a => (h.isCritical_iff j a).symm, hQ⟩)

/-- One more bundle. -/
private theorem exists_insert (i : ι) : ∃ π S, IsStage N π₀ S₀ ε b (insert i s) π S := by
  obtain ⟨P, -, ⟨π', S', h', hP⟩, hA⟩ := (h.isRegular i).exists_isRefinement_of_energy
    (𝓓 := {Q | ∃ D, IsCommon S₀ D ∧ (Y i).IsTerm [(1, D)] Q})
    (p := fun P => ∃ π S, IsStage N π₀ S₀ ε b s π S ∧
      ∀ a, (Y i).bundle.IsConnection a → (S i).toFun a = P.toFun a)
    finrank_euclideanSpace_fin (h.isTerm i).isSmoothTerm
    (fun Q ⟨D, hD, hQ⟩ => (hD i Q hQ).congr (h.isCritical_iff i)) ⟨π, S, h, fun _ _ => rfl⟩
    (fun P P' hP ⟨π, S, h, h1⟩ => ⟨π, S, h, fun a ha => (h1 a ha).trans (hP a)⟩)
    (fun P _ ⟨π, S, h, h1⟩ n Q hQ => by
      choose D hD hQD using hQ
      choose Q' hQ' using fun i j => (Y i).exists_isTerm [(1, D j)]
      filter_upwards [h.eventually_append hD hQ'] with c hc
      refine ⟨_, _, hc, fun a ha => ?_⟩
      simp only [add_toFun, combination_toFun, h1 a ha, (hQ' i _).toFun_eq (hQD _) ha])
    (fun P _ ⟨π, S, h, h1⟩ A hA _ => (isRegularWith_congr h1 hA.isConnection).1
      (h.isRegularWith_common hU hR hR' hR0 hirr (hA.congr_term h1))) (b i + 1)
  refine ⟨π', S', { h' with isRegularWith := fun j hj A hA' hb => ?_ }⟩
  obtain rfl | hj := hj
  · exact (isRegularWith_congr hP hA'.isConnection).2
      (hA A (hA'.congr_term fun a ha => (hP a ha).symm) (hb.trans_lt (lt_add_one _)))
  · exact h'.isRegularWith j hj A hA' hb

end IsStage

variable [T2Space X] [IsNearlyDouble (𝓡 3) X] [ConnectedSpace X]

/-- **Good perturbations near a regular one**: if the critical connections of the perturbation `π₀`
are non-degenerate on finitely many bundles, then some further cylinder functions keep them and make
the instantons of small index regular.  The weights are small, by any measure `N` of the data. -/
theorem exists_isGood_of_isRegular (hU : IsFull U) (hR : IsOpen R) (hR' : IsPreconnected R)
    (hR0 : R.Nonempty) {ι : Type*} [Finite ι] {Y : ι → TwinBundle T e R} {ε : ℝ}
    (hε : (π₀.map fun t => |t.1| * N t.2).sum < ε) {S₀ : ∀ i, SliceTerm (Y i).bundle}
    (hS₀ : ∀ i, (Y i).IsTerm π₀ (S₀ i)) (hr : ∀ i, (S₀ i).IsRegular)
    (hirr : ∀ i a, (S₀ i).IsCritical a → (Y i).bundle.IsIrreducibleOver R a) {C : ℝ≥0}
    (hC : ∀ F : QuaternionBundle T, F.cylinder.imaginaryForms.IsEmbedded C) (k : ℤ) :
    ∃ π : List (ℝ × TwinData {y : U | y.1.1 ∈ R}), (π.map fun t => |t.1| * N t.2).sum ≤ ε ∧
      ∀ i (S : SliceTerm (Y i).bundle), (Y i).IsTerm π S → S.IsRegular ∧
        (∀ a, S.IsCritical a ↔ (S₀ i).IsCritical a) ∧
          ∀ A ∈ S.smallInstantons (hC _) k, S.IsRegularWith ∅ A := by
  choose b hb using fun i => (hr i).exists_sliceEnergy_le (hC _) k
  obtain ⟨π, S, h⟩ : ∃ π S, IsStage N π₀ S₀ ε b univ π S := by
    refine finite_univ.induction_on (motive := fun s _ => ∃ π S, IsStage N π₀ S₀ ε b s π S) _ ?_ ?_
    · exact ⟨π₀, S₀, hS₀, ⟨[], by simp, by simp⟩, hr, fun _ _ => .rfl, hε, fun i hi => hi.elim⟩
    · rintro i s - - ⟨π, S, h⟩
      exact h.exists_insert hU hR hR' hR0 hirr i
  refine ⟨π, h.sum_lt.le, fun i P hP => ?_⟩
  have h4 (a) (ha : (Y i).bundle.IsConnection a) := hP.toFun_eq (h.isTerm i) ha
  have h7 (a) := (isCritical_congr h4 a).trans (h.isCritical_iff i a)
  refine ⟨isRegular_congr h4 (h.isRegular i), h7, fun A hA => ?_⟩
  obtain ⟨l, hl, hlD⟩ := h.exists_eq
  choose Q hQ using fun j : Fin l.length => (Y i).exists_isTerm [(1, (l.get j).2)]
  have h5 := (hS₀ i).add_combination hQ fun j => (l.get j).1
  rw [show (List.ofFn fun j => ((l.get j).1, (l.get j).2)) = l from List.ofFn_get l, ← hl] at h5
  have h6 (a) (ha : (Y i).bundle.IsConnection a) := h5.toFun_eq hP ha
  obtain ⟨hA', hb', hk⟩ := mem_smallInstantons_congr (fun t =>
    QuaternionBundle.hasBasis_near.eventually_iff.2 ⟨1, one_pos, fun a ha => h6 a ha.1⟩) hA
  exact (isRegularWith_congr h4 hA'.isConnection).2 (h.isRegularWith i (mem_univ i) A
    (hA.1.congr_term fun a ha => (h4 a ha).symm)
      (hb i _ Q _ (fun j => hlD _ (l.get_mem j) i _ (hQ j))
        (fun a => (isCritical_congr h6 a).trans (h7 a)) A hA' hb' hk))

/-- **Good perturbations**: on finitely many bundles at once the critical connections are
non-degenerate and the instantons of small index are regular.  The weights are small, by any measure
`N` of the data. -/
theorem exists_isGood (hU : IsFull U) (hR : IsOpen R) (hR' : IsPreconnected R) (hR0 : R.Nonempty)
    {ι : Type*} [Finite ι] {Y : ι → TwinBundle T e R}
    (hirr : ∀ i a, (0 : SliceTerm (Y i).bundle).IsCritical a → (Y i).bundle.IsIrreducibleOver R a)
    {ε : ℝ} (hε : 0 < ε) (N : TwinData {y : U | y.1.1 ∈ R} → ℝ) {C : ℝ≥0}
    (hC : ∀ F : QuaternionBundle T, F.cylinder.imaginaryForms.IsEmbedded C) (k : ℤ) :
    ∃ π : List (ℝ × TwinData {y : U | y.1.1 ∈ R}), (π.map fun t => |t.1| * N t.2).sum ≤ ε ∧
      ∀ i (S : SliceTerm (Y i).bundle), (Y i).IsTerm π S → S.IsRegular ∧
        (∀ a, S.IsCritical a → (Y i).bundle.IsIrreducibleOver R a) ∧
          ∀ A ∈ S.smallInstantons (hC _) k, S.IsRegularWith ∅ A := by
  obtain ⟨π₀, h1, h2⟩ := exists_isRegular hU hR hR' hR0 hirr (half_pos hε) N
  choose S₀ hS₀ using fun i => (Y i).exists_isTerm π₀
  obtain ⟨π, h3, h4⟩ := exists_isGood_of_isRegular hU hR hR' hR0 (h1.trans_lt (half_lt_self hε))
    hS₀ (fun i => (h2 i _ (hS₀ i)).1) (fun i => (h2 i _ (hS₀ i)).2) hC k
  exact ⟨π, h3, fun i S hS => (h4 i S hS).imp_right
    (.imp_left fun h5 a ha => (h2 i _ (hS₀ i)).2 a ((h5 a).1 ha))⟩

end TwinBundle

end FurtherProofs.Orbifold
