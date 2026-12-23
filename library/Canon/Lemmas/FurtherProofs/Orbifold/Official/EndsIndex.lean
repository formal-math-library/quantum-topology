/-
The index of the linearised equation over bifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevCompletions
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FixedProblem
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.WeightedDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsValues
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FormSpaces
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndSplitting

/-!
# The index of the linearised equation over a bifold with ends

Over a bifold of dimension four with cylindrical ends let a connection tend exponentially to
non-degenerate critical connections of the slices.  The linearised equation with gauge fixing acts
on the one-forms which decay exponentially with all their derivatives.  Its kernel and its cokernel
are those of the linearised problem over the orbifold.

## Main definitions

* `FurtherProofs.Orbifold.Official.BifoldEnds.variations`,
  `FurtherProofs.Orbifold.Official.BifoldEnds.obstructions`: the spaces.
* `FurtherProofs.Orbifold.Official.BifoldEnds.HasIndex`: the index over the bifold.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_isLinearization`: the linearised
  equation over the bifold and over the orbifold.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.hasIndex_iff`: the indices are the same.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.forall_exists_solvesLinearized_iff`: the
  regular connections are the same.
-/

open scoped Manifold ContDiff Topology Quaternion
open Module Set InstantonWeb GaugeAnalysis
open FarTopology.Excision (selfDual)
open MeasureTheory (Lp)
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPart)
open FurtherProofs.PropertyP (FormSpace contDiff_stepCutoff stepCutoff stepCutoff_eq_one
  stepCutoff_eq_zero)

noncomputable section

universe u

namespace FurtherProofs.Orbifold.Official

section Algebra

variable {X Y X' Y' : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup X'] [Module ℝ X'] [AddCommGroup Y'] [Module ℝ Y']

/-- Representatives of a basis of a quotient. -/
private theorem finrank_quotient {V Q : Submodule ℝ Y} {l : ℕ} {z : Fin l → Y} (hz : ∀ j, z j ∈ V)
    (h : ∀ y ∈ V, ∃! c : Fin l → ℝ, y - ∑ j, c j • z j ∈ Q) :
    finrank ℝ (V ⧸ Q.comap V.subtype) = l := by
  let g : (Fin l → ℝ) →ₗ[ℝ] V ⧸ Q.comap V.subtype :=
    (Q.comap V.subtype).mkQ ∘ₗ Fintype.linearCombination ℝ fun j => (⟨z j, hz j⟩ : V)
  have hg : Function.Bijective g := (Function.bijective_iff_existsUnique g).2 fun b => by
    obtain ⟨y, rfl⟩ := (Q.comap V.subtype).mkQ_surjective b
    refine (existsUnique_congr fun c => ?_).1 (h y y.2)
    rw [eq_comm]
    refine Iff.trans ?_ (Submodule.Quotient.eq _).symm
    simp [Fintype.linearCombination_apply]
  exact (LinearEquiv.ofBijective g hg).finrank_eq.symm.trans (by simp)

variable {f : X →ₗ[ℝ] X'} {q : Y →ₗ[ℝ] Y'} {U : Submodule ℝ X} {V : Submodule ℝ Y}
  {U' : Submodule ℝ X'} {V' : Submodule ℝ Y'} {S : X → Y → Prop} {D : X' → Y'}

/-- The index of an operator on isomorphic spaces. -/
private theorem index_iff (hU : U.map f = U') (hf : ∀ u ∈ U, f u = 0 → u = 0) (hV : V.map q = V')
    (hS : ∀ u ∈ U, ∀ v ∈ V, S u v ↔ D (f u) = q v)
    (hD : ∀ w ∈ U', ∀ w' ∈ U', ∀ c : ℝ, D (w + c • w') = D w + c • D w') {k₀ l₀ : ℕ}
    {u₀ : Fin k₀ → X'} {z₀ : Fin l₀ → Y'} (hu₀ : LinearIndependent ℝ u₀)
    (hu₀0 : ∀ j, u₀ j ∈ U' ∧ D (u₀ j) = 0)
    (hs₀ : ∀ w ∈ U', D w = 0 → w ∈ Submodule.span ℝ (range u₀)) (hz₀ : ∀ j, z₀ j ∈ V')
    (h₀ : ∀ y ∈ V', ∃! c : Fin l₀ → ℝ, ∃ w ∈ U', D w = y - ∑ j, c j • z₀ j) {d : ℤ} :
    (∃ (k l : ℕ) (u : Fin k → X) (z : Fin l → Y), (k : ℤ) - l = d ∧ LinearIndependent ℝ u ∧
      (∀ j, u j ∈ U ∧ S (u j) 0) ∧ (∀ w ∈ U, S w 0 → w ∈ Submodule.span ℝ (range u)) ∧
      (∀ j, z j ∈ V) ∧ ∀ y ∈ V, ∃! c : Fin l → ℝ, ∃ w ∈ U, S w (y - ∑ j, c j • z j)) ↔
        (k₀ : ℤ) - l₀ = d := by
  subst hU hV
  simp only [Submodule.mem_map] at hu₀0 hz₀
  choose u hu hu0 using fun j => (hu₀0 j).1
  choose z hz hz0 using hz₀
  have hS0 {w : X} (hw : w ∈ U) : S w 0 ↔ D (f w) = 0 := by rw [hS w hw 0 V.zero_mem, map_zero]
  have hu1 : LinearIndependent ℝ u := .of_comp f (by rwa [show f ∘ u = u₀ from funext hu0])
  have hs : ∀ w ∈ U, S w 0 → w ∈ Submodule.span ℝ (range u) := fun w hw h => by
    have h1 := hs₀ (f w) (Submodule.mem_map_of_mem hw) ((hS0 hw).1 h)
    rw [← show f ∘ u = u₀ from funext hu0, range_comp, ← Submodule.map_span] at h1
    obtain ⟨x, hx, hxw⟩ := h1
    have h2 : x ∈ U := Submodule.span_le.2 (range_subset_iff.2 hu) hx
    rwa [← sub_eq_zero.1 (hf (x - w) (U.sub_mem h2 hw) (by rw [map_sub, hxw, sub_self]))]
  let Q : Submodule ℝ Y :=
    { carrier := {y | ∃ w ∈ U, D (f w) = q y}
      add_mem' := by
        rintro y y' ⟨w, hw, h⟩ ⟨w', hw', h'⟩
        refine ⟨w + w', U.add_mem hw hw', ?_⟩
        have h1 := hD _ (Submodule.mem_map_of_mem hw) _ (Submodule.mem_map_of_mem hw') 1
        rw [map_add, map_add, ← h, ← h']
        simpa using h1
      zero_mem' := by
        refine ⟨0, U.zero_mem, ?_⟩
        have h1 := hD _ (Submodule.mem_map_of_mem U.zero_mem) _
          (Submodule.mem_map_of_mem U.zero_mem) (-1)
        simpa using h1
      smul_mem' := by
        rintro c y ⟨w, hw, h⟩
        refine ⟨w + (c - 1) • w, U.add_mem hw (U.smul_mem _ hw), ?_⟩
        have h1 := Submodule.mem_map_of_mem (f := f) hw
        rw [map_add, map_smul, hD _ h1 _ h1, h, map_smul]
        module }
  have hQ {l : ℕ} {z : Fin l → Y} (hz : ∀ j, z j ∈ V) {y : Y} (hy : y ∈ V) (c : Fin l → ℝ) :
      (∃ w ∈ U, S w (y - ∑ j, c j • z j)) ↔ y - ∑ j, c j • z j ∈ Q :=
    exists_congr fun w => and_congr_right fun hw => hS w hw _
      (V.sub_mem hy (V.sum_mem fun j _ => V.smul_mem _ (hz j)))
  have h (y : Y) (hy : y ∈ V) : ∃! c : Fin l₀ → ℝ, y - ∑ j, c j • z j ∈ Q := by
    refine (existsUnique_congr fun c => ?_).1 (h₀ (q y) (Submodule.mem_map_of_mem hy))
    have h1 : q (y - ∑ j, c j • z j) = q y - ∑ j, c j • z₀ j := by simp [hz0]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
      exact ⟨w, hw, h.trans h1.symm⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨f w, ⟨w, hw, rfl⟩, h.trans h1⟩
  constructor
  · rintro ⟨k, l, u', z', rfl, hu', hu0', hs', hz', h'⟩
    have h1 : Submodule.span ℝ (range u) = Submodule.span ℝ (range u') :=
      le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j => hs' _ (hu j)
        ((hS0 (hu j)).2 (by rw [hu0, (hu₀0 j).2]))))
        (Submodule.span_le.2 (range_subset_iff.2 fun j => hs _ (hu0' j).1 (hu0' j).2))
    have h2 := finrank_span_eq_card hu1
    rw [h1, finrank_span_eq_card hu'] at h2
    have h3 := (finrank_quotient hz h).symm.trans (finrank_quotient (Q := Q) hz' fun y hy =>
      (existsUnique_congr fun c => hQ hz' hy c).1 (h' y hy))
    simp only [Fintype.card_fin] at h2
    rw [h2, h3]
  · rintro rfl
    exact ⟨k₀, l₀, u, z, rfl, hu1, fun j => ⟨hu j, (hS0 (hu j)).2 (by rw [hu0, (hu₀0 j).2])⟩, hs,
      hz, fun y hy => (existsUnique_congr fun c => hQ hz hy c).2 (h y hy)⟩

end Algebra

section Spaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R}

set_option maxSynthPendingDepth 3 in
private theorem zero_smul_add_zero_smul {n : ℕ} {A : BifoldAtlas n I W R} (b b' : FrameOneForm A) :
    (0 : ℝ) • b + (0 : ℝ) • b' = 0 := by
  rw [zero_smul, zero_smul, add_zero]

set_option maxSynthPendingDepth 3 in
private theorem one_smul_add_zero_smul {n : ℕ} {A : BifoldAtlas n I W R} (b b' : FrameOneForm A) :
    (1 : ℝ) • b + (0 : ℝ) • b' = b := by
  rw [one_smul, zero_smul, add_zero]

end Spaces

/-- The slice term `S` has the derivative `v` at the connections. -/
def BifoldSlice.IsDerivOf (N : BifoldSlice) (S : SliceTerm N.quaternions)
    (v : FrameOneForm N.atlas → FrameOneForm N.atlas → FrameOneForm N.atlas) : Prop :=
  ∀ C c, N.bundle.IsConnection C → N.bundle.IsOneForm c → N.bundle.IsOneForm (v C c) ∧
    S.deriv (toForm N.metric N.convex_domain (C - N.form)) (toForm N.metric N.convex_domain c) =
      toForm N.metric N.convex_domain (v C c)

namespace BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ}

/-- One-forms on the bifold which decay exponentially on the ends. -/
def variations (D : BifoldEnds g P N ε ρ) (r : ℝ) : Set (FrameOneForm A) :=
  {u | P.IsOneForm u ∧ D.IsExpSmall u r}

/-- Sections and self-dual two-forms on the bifold which decay exponentially on the ends. -/
def obstructions (D : BifoldEnds g P N ε ρ) (r : ℝ) : Set (FrameZeroForm A × FrameTwoForm A) :=
  {v | (P.IsZeroForm v.1 ∧ P.IsTwoForm v.2 ∧
      ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν) ∧
    ∀ e, InstantonWeb.IsExpSmall {t | ρ e + r ≤ ε e * t} fun t =>
      ((fun i x => v.1 (D.index e i) (timeCons t x) : FrameZeroForm (N e).atlas),
        timeContraction (D.index e) v.2 t)}

/-- The linearised equation at the connection `B`, with the derivatives `V` of the terms on the
ends, has the index `d` on the forms which decay exponentially. -/
def HasIndex (D : BifoldEnds g P N ε ρ)
    (V : ∀ e, ℝ → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas)
    (B : FrameOneForm A) (r : ℝ) (d : ℤ) : Prop :=
  ∃ (k l : ℕ) (u : Fin k → FrameOneForm A) (z : Fin l → FrameZeroForm A × FrameTwoForm A),
    (k : ℤ) - l = d ∧ LinearIndependent ℝ u ∧
      (∀ j, u j ∈ D.variations r ∧ D.SolvesLinearized V B (u j) 0) ∧
      (∀ w ∈ D.variations r, D.SolvesLinearized V B w 0 → w ∈ Submodule.span ℝ (range u)) ∧
      (∀ j, z j ∈ D.obstructions r) ∧ ∀ y ∈ D.obstructions r, ∃! c : Fin l → ℝ,
        ∃ w ∈ D.variations r, D.SolvesLinearized V B w (y - ∑ j, c j • z j)

namespace Model

variable [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S S' : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ) {B : FrameOneForm A}
  {v v' : ∀ e, FrameOneForm (N e).atlas → FrameOneForm (N e).atlas}
  {v₁ v₁' : ∀ e, FrameOneForm (N e).atlas → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas}
  {φ ψ : κ → ℝ → ℝ}

/-- The size of a sum on a slice. -/
private theorem norm_liftForm_add_le {w w' : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (p q : ℝ) {a b : ℝ}
    (h : ‖w‖ ≤ a) (h' : ‖w'‖ ≤ b) :
    ‖(liftForm (p • w + q • w') : FormSpace)‖ ≤ ‖p‖ * a + ‖q‖ * b := by
  rw [InstantonKnot.norm_liftForm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  gcongr

/-- A function with bounds which vanish at the time zero. -/
private theorem eq_zero_of_frequently {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [Finite κ] {τ : X → ℝ} (hτ : Continuous τ) {F : X → V} (hF : Continuous fun x => ‖F x‖)
    {f : κ → ℝ → ℝ} (hf : ∀ e, Continuous (f e)) (h0 : ∀ e, f e 0 = 0) {x : X} (hx : τ x ≤ 0)
    (h : ∃ᶠ y in 𝓝 x, 0 < τ y ∧ ∃ e, ‖F y‖ ≤ f e (τ y)) : F x = 0 := by
  by_contra hne
  have hx0 : τ x = 0 := le_antisymm hx (not_lt.1 fun hx => h (((hτ.tendsto x).eventually_lt_const
    hx).mono fun y hy h => hy.not_gt h.1))
  refine h ((Filter.eventually_all.2 fun e => ((hf e).comp hτ).continuousAt.eventually_lt
    hF.continuousAt ?_).mono fun y hy h => ?_)
  · rw [Function.comp_apply, hx0, h0]
    exact norm_pos_iff.2 hne
  · obtain ⟨-, e, h⟩ := h
    exact (hy e).not_ge h

/-- The slices of a one-form on the ends of the orbifold. -/
private theorem slice_read {b : FrameOneForm A} (hb : P.IsOneForm b) (e : κ) {t : ℝ}
    (ht : 0 < ε e * t) : (m.ends.toEnd e).slice (m.read b) t =
      toForm (N e).metric (N e).convex_domain (slicePart (D.index e) b (D.time δ e t)) :=
  funext fun y => PiLp.ext fun i =>
    congrArg (fun v : FormSpace => v i.succ) (m.formMap_toForm e (t, y) hb ht)

section Derivative

variable [MeasurableSpace W] [BorelSpace W] {Q : Perturbation m.bundle} (hδ : 0 ≤ δ)
  (hS : ∀ e, (N e).IsTermOf (S e) (v e)) (hS' : ∀ e, (N e).IsTermOf (S' e) (v' e))
  (hφ : ∀ e, ContDiff ℝ ∞ (φ e)) (hψ : ∀ e, ContDiff ℝ ∞ (ψ e))
  (hQS : m.IsTermOf Q.toFun fun e t C => φ e t • v e C + ψ e t • v' e C)
include hδ hS hS' hφ hψ hQS

/-- The derivative of the term on the ends of the orbifold. -/
private theorem deriv_map {a b : Bifold A → FormSpace} (ha : m.bundle.IsConnection a)
    (hb : m.bundle.IsConnection b) (e : κ) {t : ℝ} (ht : 0 < ε e * t) (y : (N e).Slice) :
    Q.deriv a b ((m.ends.endAt e).map (t, y)) =
      liftForm (φ e (D.time δ e t) • (S e).deriv ((m.ends.toEnd e).slice a t)
          ((m.ends.toEnd e).slice b t) y +
        ψ e (D.time δ e t) • (S' e).deriv ((m.ends.toEnd e).slice a t)
          ((m.ends.toEnd e).slice b t) y) := by
  refine QuaternionBundle.End.deriv_eq_add (e := m.ends.toEnd e) (S := S e) (S' := S' e)
    (φ := fun t => φ e (D.time δ e t)) (ψ := fun t => ψ e (D.time δ e t)) (P := Q)
    ((hφ e).comp (contDiff_id.add contDiff_const)) ((hψ e).comp (contDiff_id.add contDiff_const))
    (fun a ha t y ht => ?_) ha hb ht y
  obtain ⟨B, hB, rfl⟩ := m.exists_read_sub_eq ha
  have ht' : ρ e < ε e * D.time δ e t := by
    rw [D.sign_mul_time]
    linarith [show 0 < ε e * t from ht]
  have hC := ((D.isPiece e).isConnection_slicePart (D.isPullBack e) ht' hB).2
  refine ((hQS B hB).2 e (t, y) ht).trans (congrArg liftForm ?_)
  rw [m.slice_read_sub hB e ht, toForm_add, toForm_smul, toForm_smul, ← hS e _ hC, ← hS' e _ hC]
  rfl

/-- Its size. -/
private theorem norm_deriv_map_le {a b : Bifold A → FormSpace} (ha : m.bundle.IsConnection a)
    (hb : m.bundle.IsConnection b) (e : κ) {t : ℝ} (ht : 0 < ε e * t) {K : ℝ}
    (hK : ∀ y, ‖b ((m.ends.endAt e).map (t, y))‖ ≤ K) (y : (N e).Slice) :
    ‖Q.deriv a b ((m.ends.endAt e).map (t, y))‖ ≤
      ‖φ e (D.time δ e t)‖ * ((S e).bound * K) + ‖ψ e (D.time δ e t)‖ * ((S' e).bound * K) := by
  have h1 := (m.ends.toEnd e).isConnection_slice ha ht
  have h2 := (m.ends.toEnd e).isConnection_slice hb ht
  have h3 (y : (N e).Slice) : ‖(m.ends.toEnd e).slice b t y‖ ≤ K :=
    (InstantonKnot.norm_tailForm_le (b ((m.ends.endAt e).map (t, y)))).trans (hK y)
  rw [m.deriv_map hδ hS hS' hφ hψ hQS ha hb e ht y]
  exact norm_liftForm_add_le _ _ ((S e).norm_deriv_le h1 h2 h3 y) ((S' e).norm_deriv_le h1 h2 h3 y)

/-- Its size at a point of the ends. -/
private theorem exists_norm_deriv_le {a b : Bifold A → FormSpace} (ha : m.bundle.IsConnection a)
    (hb : m.bundle.IsConnection b) {K : ℝ} (hK : ∀ x, m.ends.time x ≤ 1 → ‖b x‖ ≤ K)
    {x : Bifold A} (hx : 0 < m.ends.time x) (hx' : m.ends.time x ≤ 1) : ∃ e, ‖Q.deriv a b x‖ ≤
      ‖φ e (ε e * (m.ends.time x + (ρ e + δ)))‖ * ((S e).bound * K) +
        ‖ψ e (ε e * (m.ends.time x + (ρ e + δ)))‖ * ((S' e).bound * K) := by
  obtain ⟨e, ⟨t, z⟩, hp, rfl⟩ := m.ends.isEndSystem.exists_map_eq hx
  have ht : 0 < ε e * t := ((m.ends.endAt e).mem_source_map _).1 hp
  have h4 (z : (N e).Slice) : m.ends.time ((m.ends.endAt e).map (t, z)) = ε e * t :=
    m.ends.isEndSystem.apply_map e (t, z) (((m.ends.endAt e).mem_source_map _).2 ht)
  have h5 := m.norm_deriv_map_le hδ hS hS' hφ hψ hQS ha hb e ht (K := K) (fun z =>
    hK _ ((h4 z).trans_le ((h4 _).symm.trans_le hx'))) z
  have h6 {s : ℝ} (hs : s = ε e * t) : D.time δ e t = ε e * (s + (ρ e + δ)) := by
    rw [hs, mul_add, ← mul_assoc, D.sign_mul_self, one_mul]
    rfl
  rw [h6 (h4 z)] at h5
  exact ⟨e, h5⟩

variable [Finite κ] (h0 : ∀ e t, ε e * t ≤ ρ e + δ → φ e t = 0 ∧ ψ e t = 0)
include h0

/-- The derivative of the term between the ends. -/
private theorem deriv_eq_zero {a b : Bifold A → FormSpace} (ha : m.bundle.IsConnection a)
    (hb : m.bundle.IsConnection b) {x : Bifold A} (hx : m.ends.time x ≤ 0) : Q.deriv a b x = 0 := by
  have hτ := m.ends.isEndSystem.contMDiff.continuous
  by_cases hf : ∃ᶠ y in 𝓝 x, 0 < m.ends.time y
  swap
  · obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (Filter.not_frequently.1 hf)
    exact Q.deriv_eq_zero_of_isOpen ha hb hUo (fun a ha y hy => by
      obtain ⟨B, hB, rfl⟩ := m.exists_read_sub_eq ha
      exact (hQS B hB).1 y (not_lt.1 (hU y hy))) hxU
  obtain ⟨K, hK⟩ := (m.ends.isEndSystem.isCompact_le 1).exists_bound_of_continuousOn
    hb.1.continuous_norm.continuousOn
  have h1 (e : κ) (χ : κ → ℝ → ℝ) (hχ : ContDiff ℝ ∞ (χ e)) :
      Continuous fun s => ‖χ e (ε e * (s + (ρ e + δ)))‖ :=
    (hχ.continuous.comp (continuous_const.mul (continuous_id.add continuous_const))).norm
  refine eq_zero_of_frequently (f := fun e s =>
    ‖φ e (ε e * (s + (ρ e + δ)))‖ * ((S e).bound * K) +
      ‖ψ e (ε e * (s + (ρ e + δ)))‖ * ((S' e).bound * K)) hτ
    (Q.isSmooth_deriv ha hb).continuous_norm
    (fun e => ((h1 e φ (hφ e)).mul continuous_const).add ((h1 e ψ (hψ e)).mul continuous_const))
    (fun e => ?_) hx ((hf.and_eventually ((hτ.tendsto x).eventually_lt_const
      (hx.trans_lt one_pos))).mono fun y hy => ⟨hy.1, m.exists_norm_deriv_le hδ hS hS' hφ hψ hQS
        ha hb (fun x hx => (norm_norm _).symm.trans_le (hK x hx)) hy.1 hy.2.le⟩)
  obtain ⟨h2, h3⟩ := h0 e (ε e * (0 + (ρ e + δ))) (by
    rw [← mul_assoc, D.sign_mul_self, one_mul, zero_add])
  rw [h2, h3, norm_zero, zero_mul, zero_mul, add_zero]

/-- The derivative of the term commutes with functions of the time. -/
private theorem deriv_smul {a b : Bifold A → FormSpace} (ha : m.bundle.IsConnection a)
    (hb : m.bundle.IsConnection b) {χ : Bifold A → ℝ} (hχ : IsSmoothFunction 𝓘(ℝ, Coord 4) χ)
    (h : ∀ e t, 0 < ε e * t → ∃ c, ∀ y, χ ((m.ends.endAt e).map (t, y)) = c) :
    Q.deriv a (fun x => χ x • b x) = fun x => χ x • Q.deriv a b x := by
  funext x
  rcases le_or_gt (m.ends.time x) 0 with hx | hx
  · rw [m.deriv_eq_zero hδ hS hS' hφ hψ hQS h0 ha hb hx, smul_zero]
    exact m.deriv_eq_zero hδ hS hS' hφ hψ hQS h0 ha (hb.smul hχ) hx
  obtain ⟨e, ⟨t, y⟩, hp, rfl⟩ := m.ends.isEndSystem.exists_map_eq hx
  have ht : 0 < ε e * t := ((m.ends.endAt e).mem_source_map _).1 hp
  obtain ⟨c, hc⟩ := h e t ht
  have h1 : (m.ends.toEnd e).slice (fun x => χ x • b x) t = c • (m.ends.toEnd e).slice b t :=
    funext fun y => PiLp.ext fun i => congrArg (· • b ((m.ends.endAt e).map (t, y)) i.succ) (hc y)
  have h2 := (m.ends.toEnd e).isConnection_slice ha ht
  have h3 := (m.ends.toEnd e).isConnection_slice hb ht
  have h4 (p q : ℝ) (w w' : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
      (liftForm (p • c • w + q • c • w') : FormSpace) = c • liftForm (p • w + q • w') := by
    rw [smul_comm p, smul_comm q, ← smul_add]
    exact PiLp.ext fun i => Fin.cases (smul_zero c).symm (fun _ => rfl) i
  refine (m.deriv_map hδ hS hS' hφ hψ hQS ha (hb.smul hχ) e ht y).trans (Eq.trans ?_
    (congrArg₂ (· • ·) (hc y) (m.deriv_map hδ hS hS' hφ hψ hQS ha hb e ht y)).symm)
  rw [h1]
  exact (congrArg₂ (fun w w' => liftForm (φ e (D.time δ e t) • w + ψ e (D.time δ e t) • w'))
    (congrFun ((S e).deriv_smul c h2 h3) y) (congrFun ((S' e).deriv_smul c h2 h3) y)).trans
      (h4 _ _ _ _)

variable (hS₁ : ∀ e, (N e).IsDerivOf (S e) (v₁ e)) (hS₁' : ∀ e, (N e).IsDerivOf (S' e) (v₁' e))
include hS₁ hS₁'

/-- **The derivative of the term** over the orbifold. -/
theorem isDerivOf_deriv : m.IsDerivOf Q.deriv fun e t C c =>
    φ e t • v₁ e C c + ψ e t • v₁' e C c := by
  intro B u hB hu
  have hA := m.isConnection_read (isOneForm_sub hB m.isConnection)
  have ha := m.isConnection_read hu
  refine ⟨fun x hx => m.deriv_eq_zero hδ hS hS' hφ hψ hQS h0 hA ha hx, fun e p hp => ?_⟩
  have ht : ρ e < ε e * D.time δ e p.1 := by
    rw [D.sign_mul_time]
    linarith
  have hC := ((D.isPiece e).isConnection_slicePart (D.isPullBack e) ht hB).2
  have hc := ((D.isPiece e).isOneForm_slicePart (D.isPullBack e) ht hu).2
  refine (m.deriv_map hδ hS hS' hφ hψ hQS hA ha e hp p.2).trans (congrArg liftForm ?_)
  rw [m.slice_read_sub hB e hp, m.slice_read hu e hp, (hS₁ e _ _ hC hc).2,
    (hS₁' e _ _ hC hc).2, toForm_add, toForm_smul, toForm_smul]
  rfl

end Derivative

private theorem eq_zero_of_read {b : FrameOneForm A} (hb : P.IsOneForm b) (h : m.read b = 0) :
    b = 0 := by
  have h1 (x : Bifold A) : InstantonKnot.formMap (m.matrix x)⁻¹ (m.turn x : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (m.read b x) = toForm g hA b x := by
    rw [read, InstantonKnot.formMap_formMap, Matrix.nonsing_inv_mul _
      (m.isBundleMap.det_pos m.isIsometry.isPositive (mem_univ _)).ne'.isUnit]
    simp
  exact eq_zero_of_toForm g hA hb fun x _ => (h1 x).symm.trans (by rw [h]; exact map_zero _)

variable {r : ℝ}

/-- The one-forms which decay. -/
theorem mem_variations_iff [Finite κ] (hr : 0 < r) {u : FrameOneForm A} :
    u ∈ D.variations r ↔ P.IsOneForm u ∧ m.read u ∈ m.ends.decayingForms :=
  and_congr_right fun hu => (m.isExpSmall_iff hu hr).trans
    (and_iff_right (m.isConnection_read hu)).symm

/-- The sections and two-forms which decay. -/
theorem mem_obstructions_iff [Finite κ] (hr : 0 < r)
    {v : FrameZeroForm A × FrameTwoForm A} : v ∈ D.obstructions r ↔
      (P.IsZeroForm v.1 ∧ P.IsTwoForm v.2 ∧
        ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν) ∧
          m.readValue v ∈ m.ends.decayingValues :=
  and_congr_right fun hv => (m.isExpSmall_readValue_iff hv.1 hv.2.1 hv.2.2 hr).trans
    ((and_iff_right (m.isSmooth_readValue ⟨v, hv⟩)).trans (and_iff_right (m.re_readValue v))).symm

variable [MeasurableSpace W] [BorelSpace W] [Finite κ] {Q : Family m.bundle Unit}
  {α : ∀ e, FrameOneForm (N e).atlas} {r' : ℝ} (hδ : 0 ≤ δ)
  (hS : ∀ e, (N e).IsTermOf (S e) (v e)) (hS' : ∀ e, (N e).IsTermOf (S' e) (v' e))
  (hS₁ : ∀ e, (N e).IsDerivOf (S e) (v₁ e)) (hS₁' : ∀ e, (N e).IsDerivOf (S' e) (v₁' e))
  (hφ : ∀ e, ContDiff ℝ ∞ (φ e)) (hψ : ∀ e, ContDiff ℝ ∞ (ψ e))
  (h0 : ∀ e t, ε e * t ≤ ρ e + δ → φ e t = 0 ∧ ψ e t = 0)
  (h1 : ∀ e t, ρ e + δ + r' ≤ ε e * t → φ e t = 1 ∧ ψ e t = 0) (hQ : Q.metric () = 1)
  (hQS : m.IsTermOf (Q.term ()) fun e t C => φ e t • v e C + ψ e t • v' e C)
  (hreg : ∀ e, (S e).IsRegular) (hB : P.IsConnection B)
  (hα : ∀ e, (N e).bundle.IsConnection (α e))
  (hc : ∀ e, (S e).IsCritical (toForm (N e).metric (N e).convex_domain (α e - (N e).form)))
  (hr : 0 < r) (h : D.TendsTo B α r)
include hδ hS hS' hS₁ hS₁' hφ hψ h0 h1 hQ hQS hreg hB hα hc hr h

/-- **The linearised equation** over the bifold and over the orbifold, without and with a weight. -/
theorem exists_isLinearization :
    (∃ L, (Q.problem fun _ _ => ()).IsLinearization ((), m.read (B - m.form)) L ∧ L.IsFredholm ∧
      (∀ d, D.HasIndex (fun e t C c => φ e t • v₁ e C c + ψ e t • v₁' e C c) B r d ↔
        L.toLinearMap.index = d) ∧ ((∀ y ∈ D.obstructions r, ∃ w ∈ D.variations r,
          D.SolvesLinearized (fun e t C c => φ e t • v₁ e C c + ψ e t • v₁' e C c) B w y) ↔
            Function.Surjective L)) ∧
    (∀ u ∈ oneForms P, HasCompactSupport (m.read u) → ∃ v : selfDualPairs g P,
      HasCompactSupport (m.readValue v) ∧
        D.SolvesLinearized (fun e t C c => φ e t • v₁ e C c + ψ e t • v₁' e C c) B u v) ∧
    ∃ r₀ > 0, ∀ χ, m.ends.IsExponent r₀ χ → ∀ k,
      ∃ (X Y : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
        (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
        (J : m.ends.decayingForms →ₗ[ℝ] X) (J' : m.ends.decayingValues →ₗ[ℝ] Y) (L : X →L[ℝ] Y),
          (DenseRange J ∧ ∀ w, ‖J w‖ = m.ends.formSize (k + 1) w) ∧
          (DenseRange J' ∧ ∀ v, ‖J' v‖ = m.ends.valueSize k v) ∧ L.IsFredholm ∧
          (∀ d, D.HasIndex (fun e t C c => φ e t • v₁ e C c + ψ e t • v₁' e C c) B r d ↔
            L.toLinearMap.index = d) ∧
          ((∀ y ∈ D.obstructions r, ∃ w ∈ D.variations r,
            D.SolvesLinearized (fun e t C c => φ e t • v₁ e C c + ψ e t • v₁' e C c) B w y) ↔
              Function.Surjective L) ∧
          ∀ u ∈ oneForms P, ∀ v ∈ selfDualPairs g P,
            D.SolvesLinearized (fun e t C c => φ e t • v₁ e C c + ψ e t • v₁' e C c) B u v →
              ∀ (w : m.ends.decayingForms) (y : m.ends.decayingValues),
                w.1 = (fun x => Real.exp (χ x) • m.read u x) →
                  y.1 = (fun x => Real.exp (χ x) • m.readValue v x) → L (J w) = J' y := by
  obtain ⟨T, -, hT, -⟩ := Q.exists_perturbation ()
  rw [← hT] at hQS
  have hd := m.isDerivOf_deriv hδ hS hS' hφ hψ hQS h0 hS₁ hS₁'
  have hds {a b : Bifold A → FormSpace} (ha : m.bundle.IsConnection a)
      (hb : m.bundle.IsConnection b) {χ : Bifold A → ℝ} (hχ : IsSmoothFunction 𝓘(ℝ, Coord 4) χ)
      (h : ∀ e t, 0 < ε e * t → ∃ c, ∀ y, χ ((m.ends.endAt e).map (t, y)) = c) :=
    m.deriv_smul hδ hS hS' hφ hψ hQS h0 ha hb hχ h
  obtain ⟨B₁, hB₁, hBα⟩ := exists_slicePart_eq (D := D) (ho := ho) (hA := hA) hB hα (half_pos hr)
  obtain ⟨C, hC⟩ := m.ends.exists_isEmbedded
  have hb := (m.read_mem_withLimits hB hα (X := fun e => ⟨_, hc e⟩) (fun _ => rfl) hr h).1
  have ha := m.isConnection_read (isOneForm_sub hB m.isConnection)
  have ha₁ := m.isConnection_read (isOneForm_sub hB₁ m.isConnection)
  have hd' : m.read (B - m.form) - m.read (B₁ - m.form) ∈ m.ends.decayingForms := by
    rw [← m.read_sub, sub_sub_sub_cancel_right]
    exact ((m.mem_variations_iff hr).1
      ⟨isOneForm_sub hB hB₁, (tendsTo_iff hBα (half_lt_self hr)).1 h⟩).2
  have hP (e : κ) : (m.ends.toEnd e).IsSliceTermAfter T.toFun (max (max 0 r') (r / 2 - δ)) :=
    hQS.isSliceTermAfter hδ hS ((le_max_left 0 r').trans (le_max_left _ _)) (fun e t ht => by
      obtain ⟨h2, h3⟩ := h1 e t (by
        linarith [(le_max_right 0 r').trans (le_max_left (max 0 r') (r / 2 - δ))])
      rw [h2, h3]
      exact funext fun C => one_smul_add_zero_smul _ _) e
  have hA₁ (e : κ) (t : ℝ) (y : (N e).Slice) (ht : max (max 0 r') (r / 2 - δ) < ε e * t) :
      m.read (B₁ - m.form) ((m.ends.endAt e).map (t, y)) =
        liftForm (toForm (N e).metric (N e).convex_domain (α e - (N e).form) y) :=
    m.read_map_eq hB₁ hBα ((max_le_max_right _ (le_max_left 0 r')).trans_lt ht) y
  obtain ⟨hF, k, l, u, z, hkl, hu, hu0, hs, hz, hy⟩ := QuaternionBundle.Ends.exists_kernel_cokernel
    (W := m.ends) (P := T) hreg hP hc ha₁ hA₁ ha hd' hb hC
  have hU (u : FrameOneForm A) : u ∈ D.variations r ↔
    u ∈ oneForms P ⊓ m.ends.decayingForms.comap m.readMap := m.mem_variations_iff hr
  have hV (v : FrameZeroForm A × FrameTwoForm A) : v ∈ D.obstructions r ↔
    v ∈ selfDualPairs g P ⊓ m.ends.decayingValues.comap m.readValueMap := m.mem_obstructions_iff hr
  have hS (u : FrameOneForm A) (hu : u ∈ oneForms P)
      (v : FrameZeroForm A × FrameTwoForm A) (hv : v ∈ selfDualPairs g P) :
      D.SolvesLinearized (fun e t C c => φ e t • v₁ e C c + ψ e t • v₁' e C c) B u v ↔
        (fun x => m.bundle.deformation (m.read (B - m.form)) (m.readMap u) x +
          T.deriv (m.read (B - m.form)) (m.readMap u) x) = m.readValueMap v := by
    refine (m.solvesLinearized_iff hδ hd (fun e t C c ht => ?_) (fun e t C c hC hc => ?_) hB hu
      hv.1 hv.2.1 hv.2.2).trans funext_iff.symm
    · obtain ⟨h4, h5⟩ := h0 e t ht
      rw [h4, h5]
      exact zero_smul_add_zero_smul _ _
    · exact isOneForm_add (isOneForm_smul _ (hS₁ e C c hC hc).1)
        (isOneForm_smul _ (hS₁' e C c hC hc).1)
  have hU' : (oneForms P ⊓ m.ends.decayingForms.comap m.readMap).map m.readMap =
      m.ends.decayingForms := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun u hu => hu.2) fun w hw => ?_
    obtain ⟨b, hb, rfl⟩ := m.exists_read_eq hw.1
    exact ⟨b, ⟨hb, hw⟩, rfl⟩
  have hV' : (selfDualPairs g P ⊓ m.ends.decayingValues.comap m.readValueMap).map m.readValueMap =
      m.ends.decayingValues := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v hv => hv.2) fun y hy => ?_
    obtain ⟨v, rfl⟩ := m.exists_readValue_eq hy.1 hy.2.1
    exact ⟨v, ⟨v.2, hy⟩, rfl⟩
  have hD (w : Bifold A → FormSpace) (hw : w ∈ m.ends.decayingForms) (w' : Bifold A → FormSpace)
      (hw' : w' ∈ m.ends.decayingForms) (c : ℝ) :
      (fun x => m.bundle.deformation (m.read (B - m.form)) (w + c • w') x +
        T.deriv (m.read (B - m.form)) (w + c • w') x) =
      (fun x => m.bundle.deformation (m.read (B - m.form)) w x +
        T.deriv (m.read (B - m.form)) w x) +
      c • fun x => m.bundle.deformation (m.read (B - m.form)) w' x +
        T.deriv (m.read (B - m.form)) w' x := by
    have h4 := hw'.1.const_smul c
    rw [T.deriv_add ha hw.1 h4, T.deriv_smul c ha hw'.1]
    funext x
    rw [QuaternionBundle.deformation_add _ (hw.1.1.isDiffAt x) (h4.1.isDiffAt x),
      QuaternionBundle.deformation_const_smul _ _ (hw'.1.1.isDiffAt x)]
    simp only [Pi.add_apply, Pi.smul_apply]
    module
  have hi (d : ℤ) : D.HasIndex (fun e t C c => φ e t • v₁ e C c + ψ e t • v₁' e C c) B r d ↔
      (T.sliceDeriv ha hb hC 0).toLinearMap.index = d := by
    simp only [HasIndex, hU, hV]
    rw [← hkl]
    exact index_iff hU' (fun u hu => m.eq_zero_of_read hu.1) hV' (fun u hu v hv => hS u hu.1 v hv.1)
      hD hu (fun j => ⟨(hu0 j).1, funext (hu0 j).2⟩) (fun w hw h => hs w hw (congrFun h)) hz hy
  have hs : (∀ y ∈ D.obstructions r, ∃ w ∈ D.variations r,
      D.SolvesLinearized (fun e t C c => φ e t • v₁ e C c + ψ e t • v₁' e C c) B w y) ↔
        Function.Surjective (T.sliceDeriv ha hb hC 0) := by
    have h4 := QuaternionBundle.Ends.surjective_iff (W := m.ends) (P := T) hreg hP hc ha₁ hA₁ ha hd'
      hb hC
    simp only [hU, hV]
    refine Iff.trans ⟨fun h5 y hy => ?_, fun h5 v hv => ?_⟩ h4
    · rw [← hV'] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      obtain ⟨u, hu, h6⟩ := h5 v hv
      exact ⟨m.readMap u, hu.2, (hS u hu.1 v hv.1).1 h6⟩
    · obtain ⟨w, hw, h6⟩ := h5 (m.readValueMap v) hv.2
      rw [← hU'] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      exact ⟨u, hu, (hS u hu.1 v hv.1).2 h6⟩
  refine ⟨?_, fun u hu hu0 => ?_, ?_⟩
  · obtain ⟨h2, h3⟩ := InstantonKnot.isFredholm_of_fst_comp_inr (L := (T.sliceDeriv ha hb hC 0 ∘L
      .snd ℝ Unit m.bundle.imaginaryForms.jets).prod (0 : _ →L[ℝ] Unit)) hF fun _ => rfl
    exact ⟨_, Family.isLinearization_sliceDeriv _ (fun x => by rw [hQ]; rfl) hT ha hb hC, h2,
      fun d => (hi d).trans (Eq.congr_left (h3.trans (add_sub_cancel_right _ _)).symm), hs.trans
        ⟨fun h y => (h y.1).elim fun J hJ => ⟨((), J), Prod.ext hJ rfl⟩,
          fun h y => (h (y, ())).elim fun J hJ => ⟨J.2, congrArg Prod.fst hJ⟩⟩⟩
  · have hw := m.isConnection_read hu
    have hτ := m.ends.isEndSystem.contMDiff
    obtain ⟨R₀, hR₀⟩ := (hu0.isCompact.image hτ.continuous).bddAbove
    have h2 : T.deriv (m.read (B - m.form)) (m.read u) = fun x => stepCutoff R₀ (m.ends.time x) •
        T.deriv (m.read (B - m.form)) (m.read u) x := by
      have h3 := hds ha hw (χ := fun x => stepCutoff R₀ (m.ends.time x))
        ((contDiff_stepCutoff R₀).contMDiff.comp hτ) fun e t ht => ⟨stepCutoff R₀ (ε e * t),
          fun y => congrArg (stepCutoff R₀)
            (m.ends.isEndSystem.apply_map e (t, y) (((m.ends.endAt e).mem_source_map _).2 ht))⟩
      rwa [show (fun x => stepCutoff R₀ (m.ends.time x) • m.read u x) = m.read u from
        funext fun x => ?_] at h3
      by_cases hx : x ∈ tsupport (m.read u)
      · rw [stepCutoff_eq_one (hR₀ (mem_image_of_mem _ hx)), one_smul]
      · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
    have h3 : HasCompactSupport (T.deriv (m.read (B - m.form)) (m.read u)) := by
      rw [h2]
      exact (m.ends.isEndSystem.isExhaustion.hasCompactSupport_comp fun _ =>
        stepCutoff_eq_zero).smul_right
    have h4 : HasCompactSupport (m.bundle.deformation (m.read (B - m.form)) (m.read u)) :=
      hu0.mono' fun x hx => by_contra fun h => hx
        (QuaternionBundle.deformation_eq_zero _ (notMem_tsupport_iff_eventuallyEq.1 h))
    obtain ⟨v, hv⟩ := (QuaternionBundle.Ends.isGaining (W := m.ends) (P := T) hreg hP hc ha₁ hA₁ ha
      hd' hb hC).exists_eq
        ⟨_, hw, exists_orderSize_le_exp_of_hasCompactSupport m.ends hw.1 hu0⟩
    have h5 := (QuaternionBundle.Ends.equation_iff (W := m.ends) (P := T) ha hb hC hw
      (m.ends.isJet_formJet _) v).2 hv
    obtain ⟨y, hy⟩ := m.exists_readValue_eq v.2.1 v.2.2.1
    refine ⟨y, ?_, (hS u hu y y.2).2 (h5.trans hy.symm)⟩
    rw [hy, ← h5]
    exact h4.add h3
  · obtain ⟨r₀, hr₀, h2⟩ := QuaternionBundle.Ends.exists_isFredholm_completion (W := m.ends)
      (P := T) hreg hP hc ha₁ hA₁ ha hd' hb hC
    refine ⟨r₀, hr₀, fun χ hχ k => ?_⟩
    have h3 (w : Bifold A → FormSpace) (hw : m.bundle.IsConnection w) :=
      hds ha hw (χ := fun x => Real.exp (χ x))
        (Real.contDiff_exp.comp_contMDiff hχ.isSmoothFunction) fun e t ht => by
        obtain ⟨s, -, -, -, hs⟩ := hχ.exists_eq e
        exact ⟨Real.exp (s t), fun y => congrArg Real.exp (hs t y ht)⟩
    obtain ⟨X, Y, _, _, _, _, _, _, J, J', L, hJ, hJ', hL, h4, h5, h6⟩ := h2 χ hχ h3 k
    refine ⟨X, Y, _, _, ‹_›, _, _, ‹_›, J, J', L, hJ, hJ', h4,
      fun d => (hi d).trans (Eq.congr_left h5.symm), hs.trans h6.symm,
      fun u hu v hv h w y hw hy => hL w y (Lp.ext ?_)⟩
    have h7 := m.isConnection_read hu
    have h8 := m.ends.isJet_formJet w
    rw [hw] at h8
    filter_upwards [QuaternionBundle.Ends.toForm_weightedDeriv ha hb hC hχ.toIsExponent h7 (h3 _ h7)
      h8, QuaternionBundle.Ends.toForm_valueClass y] with x hx hx'
    refine InstantonKnot.toForm.injective (hx.trans (Eq.trans ?_ hx'.symm))
    rw [hy]
    exact congrArg (Real.exp (χ x) • ·) (congrFun ((hS u hu v hv).1 h) x)

/-- **The index of the linearised equation** over the bifold and over the orbifold. -/
theorem hasIndex_iff {d : ℤ} :
    D.HasIndex (fun e t C c => φ e t • v₁ e C c + ψ e t • v₁' e C c) B r d ↔
      (Q.problem fun _ _ => ()).HasDimension ((), m.read (B - m.form)) d := by
  obtain ⟨⟨L, hL, hF, h2, -⟩, -⟩ := m.exists_isLinearization hδ hS hS' hS₁ hS₁' hφ hψ h0 h1 hQ hQS
    hreg hB hα hc hr h
  exact (h2 d).trans ⟨fun h => ⟨L, hL, hF, h⟩, fun ⟨L', hL', _, h⟩ => hL.eq hL' ▸ h⟩

/-- **Regular connections** over the bifold and over the orbifold. -/
theorem forall_exists_solvesLinearized_iff {L}
    (hL : (Q.problem fun _ _ => ()).IsLinearization ((), m.read (B - m.form)) L) :
    (∀ y ∈ D.obstructions r, ∃ w ∈ D.variations r, D.SolvesLinearized
      (fun e t C c => φ e t • v₁ e C c + ψ e t • v₁' e C c) B w y) ↔ Function.Surjective L := by
  obtain ⟨⟨L', hL', -, -, h2⟩, -⟩ := m.exists_isLinearization hδ hS hS' hS₁ hS₁' hφ hψ h0 h1 hQ hQS
    hreg hB hα hc hr h
  rwa [hL'.eq hL] at h2

end Model

end BifoldEnds

end FurtherProofs.Orbifold.Official
