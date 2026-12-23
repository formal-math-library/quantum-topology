/-
Generic perturbations of one slice make the bordisms regular which have it among their ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.DenseBordism
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.ExistsOblique
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsObstructions

/-!
# Generic perturbations of one slice of a bordism

Some ends of a connected bordism have the same slice, with a regular and oblique perturbation.  The
terms of the equation over the bordism are the perturbations of the slices.  For generic
perturbations of the common slice all solutions with limits are regular.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsTransverse`: regular bordisms.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isGeneric`: **generic perturbations**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsTransverse.congr`: the ends may be listed in
  another way.
-/

open scoped Manifold Topology
open Set Filter Manifold TopologicalSpace Function
open InstantonFloer.Closed (OrientedFrame Form)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S W : SliceTerm F} {R : ℕ → SliceTerm F}
  {c : ℕ → ℝ}

theorem SliceTerm.isDirection_zero : S.IsDirection 0 where
  isSmoothTerm := isSmoothTerm_ofField .zero
  exists_toFun_eq_zero := ⟨1, one_pos, fun _ _ _ _ _ => rfl⟩
  function_eq _ _ _ _ := rfl

private theorem isSeries_zero : SliceTerm.IsSeries (fun _ => 0) c (0 : SliceTerm F) where
  hasSum_function _ := hasSum_zero.congr_fun fun i => mul_zero (c i)
  hasSum_toFun _ _ := hasSum_zero.congr_fun fun i => smul_zero (c i)
  hasSum_deriv _ _ _ := hasSum_zero.congr_fun fun i => smul_zero (c i)

/-- **Series of directions** keep a perturbation oblique. -/
theorem SliceTerm.IsOblique.add_series [I.Boundaryless] [CompactSpace N] (hS : S.IsOblique)
    (hR : ∀ i, S.IsDirection (R i)) (hW : IsSeries R c W)
    (h : ∀ X, (S + W).IsCritical X → S.IsCritical X) : (S + W).IsOblique := fun b hb r => by
  have hb' := h b hb
  have h1 : W.toFun b = 0 := hW.toFun_eq_zero hb.1 fun i => by
    obtain ⟨ρ, hρ, h⟩ := (hR i).exists_toFun_eq_zero
    exact h b b hb' hb.1 fun x => by simpa using hρ.le
  have h2 : (S + W).toFun b = S.toFun b :=
    (congrArg (S.toFun b + ·) h1).trans (add_zero _)
  have h3 : (S + W).deriv b (S.toFun b) = S.deriv b (S.toFun b) :=
    add_eq_left.2 (funext fun x => (hW.hasSum_deriv x hb.1 (S.isConnection hb.1)).unique
      (by simp [(hR _).deriv_eq_zero hb' (S.isConnection hb.1), hasSum_zero]))
  rw [h2, h3]
  exact hS b hb' r

end Series

namespace QuaternionBundle.Ends

section Relabel

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ κ' : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {N' : κ' → SliceDatum J} {ε' : κ' → ℝ} {W : F.Ends N ε} {W' : F.Ends N' ε'} {A : M → FormSpace}
  {φ : ℝ → ℝ}

omit [J.Boundaryless] in
/-- **The same ends**, listed in another way and with other perturbations of the slices. -/
def relabel (W : F.Ends N ε) {b : κ' → κ} (hb : Bijective b) (e : ∀ k, F.EndAt (N' k) (ε' k))
    (hε : ∀ k, ε' k * ε' k = 1)
    (he : ∀ k, ((e k).toEnd (hε k)).toEnd = ((W.endAt (b k)).toEnd (W.sign_mul_self (b k))).toEnd) :
    F.Ends N' ε' where
  endAt := e
  sign_mul_self := hε
  time := W.time
  isEndSystem := by
    have h := W.isEndSystem.comp hb
    rwa [← funext he] at h

/-- **Connections with limits** which are critical connections of the slice terms `S k`. -/
theorem exists_mem_withLimits_iff {S : ∀ k, SliceTerm (N k).bundle} :
    (∃ x, A ∈ (W.withTerm S).withLimits x) ↔ ∃ A₀ R, F.IsConnection A₀ ∧ F.InClass A₀ A ∧
      ∀ k, ∃ B, (S k).IsCritical B ∧ ∀ t y, R < ε k * t →
        A₀ ((W.endAt k).map (t, y)) = liftForm (B y) := by
  constructor
  · rintro ⟨x, A₀, R, hA₀, hA, h⟩
    exact ⟨A₀, R, hA₀, hA, fun k => by
      obtain ⟨B, -, hB⟩ := h k
      exact ⟨B.1, B.2, hB⟩⟩
  · rintro ⟨A₀, R, hA₀, hA, h⟩
    choose B hB h using h
    exact ⟨fun k => ⟦⟨B k, hB k⟩⟧, A₀, R, hA₀, hA, fun k => ⟨_, rfl, h k⟩⟩

variable [I.Boundaryless]

variable (W φ) in
/-- **Regular bordisms**: with the perturbations of the slices, multiplied by the function `φ` of
the time, the linearised equation is onto at all solutions with limits. -/
def IsTransverse : Prop :=
  ∀ P, W.HasTerms φ (fun k => (N k).term) P → ∀ A, F.theory.IsField A → F.IsSolution P.toFun A →
    (∃ x, A ∈ W.withLimits x) → P.IsOntoWith ∅ A

/-- The ends may be listed in another way. -/
theorem IsTransverse.congr (h : W.IsTransverse φ) (ht : W'.time = W.time) {b : κ → κ'}
    (hb : ∀ k, W.toEnd k = W'.toEnd (b k)) : W'.IsTransverse φ := fun P hP A hA hs hx => by
  have h1 (e : F.End J) (k) (hk : e = W'.toEnd k) :
      e.IsWeightedTerm e.term (fun t => φ (e.toEnd.sign * t)) {t | 0 < e.toEnd.sign * t}
        P.toFun := by
    subst hk
    exact hP.isWeightedTerm k
  obtain ⟨x, A₀, r, hA₀, hAA₀, hr⟩ := hx
  have h2 (e : F.End J) (k) (hk : e = W'.toEnd k) : ∃ x, e.IsConstantAfter A₀ x r := by
    subst hk
    exact ⟨x k, hr k⟩
  choose y hy using fun k => h2 _ _ (hb k)
  exact h P ⟨fun k => h1 _ _ (hb k), fun hA hz => hP.toFun_eq_zero hA (ht ▸ hz)⟩ A hA hs
    ⟨y, A₀, r, hA₀, hAA₀, hy⟩

end Relabel

open OrbifoldSpace RegularPart

variable {N₀ : SliceDatum (𝓡 3)} {κ κ₁ : Type*} {N₁ : κ₁ → SliceDatum (𝓡 3)}
  {U : Opens (RegularPart (𝓡 3) N₀.Slice)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {A₀ : Form U} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} [Fintype κ] [Finite κ₁]
  [ConnectedSpace N₀.Slice] [∀ k, ConnectedSpace (N₁ k).Slice] {ε : κ → ℝ} {ε₁ : κ₁ → ℝ}
  {φ : ℝ → ℝ} {S : SliceTerm N₀.bundle} {R : ℕ → SliceTerm N₀.bundle}

/-- **Generic perturbations of one slice make a bordism regular.**  Let the ends `k : κ` of a
bordism have the same slice, with a regular and oblique perturbation.  Then for generic
perturbations of this slice all solutions over the bordism are regular. -/
theorem isGeneric [Nonempty κ]
    (W : F.Ends (Sum.elim (fun _ : κ => N₀) N₁) (Sum.elim ε ε₁)) (h : N₀.bundle.IsPart e A₀)
    (hS : S.IsRegular) (hS' : S.IsSmoothTerm) (hO : S.IsOblique)
    (hN₁ : ∀ k, (N₁ k).term.IsRegular) (hN₁' : ∀ k, (N₁ k).term.IsSmoothTerm)
    (hε : Function.Injective ε) (hφ : IsEndCutoff φ) (hR : S.IsDense e A₀ R) :
    S.IsGeneric R fun S' =>
      (W.withTerm (Sum.rec (fun _ => S') fun k => (N₁ k).term)).IsTransverse φ := by
  let Q (S : SliceTerm N₀.bundle) : ∀ k : κ ⊕ κ₁,
    SliceTerm (Sum.elim (fun _ : κ => N₀) N₁ k).bundle := Sum.rec (fun _ => S) fun k => (N₁ k).term
  let C (S : SliceTerm N₀.bundle) : ∀ k : κ ⊕ κ₁,
    SliceTerm (Sum.elim (fun _ : κ => N₀) N₁ k).bundle := Sum.rec (fun _ => S) fun _ => 0
  set W₀ := W.withTerm (Q S)
  have hc (k : κ ⊕ κ₁) : ConnectedSpace ({ Sum.elim (fun _ : κ => N₀) N₁ k with
      term := Q S k } : SliceDatum (𝓡 3)).Slice := by
    rcases k with k | k
    exacts [‹ConnectedSpace N₀.Slice›, ‹∀ k, ConnectedSpace (N₁ k).Slice› k]
  have h0 : ∀ t < (1 / 2 : ℝ), φ t = 0 := fun t ht => hφ.eq_zero t ht.le
  have hM (U : Set M) (hU : IsClopen U) (hU' : U.Nonempty) : ∃ y ∈ U, 0 < W₀.time y := by
    obtain ⟨k⟩ := ‹Nonempty κ›
    obtain ⟨y⟩ := (inferInstance : Nonempty N₀.Slice)
    have h1 : 0 < ε k * ε k := (W.sign_mul_self (.inl k)).symm ▸ one_pos
    have h2 := ((W.endAt (.inl k)).mem_source_map (ε k, y)).2 h1
    refine ⟨(W.endAt (.inl k)).map (ε k, y), hU.eq_univ hU' ▸ mem_univ _, ?_⟩
    exact h1.trans_eq (W.isEndSystem.apply_map (.inl k) (ε k, y) h2).symm
  obtain ⟨B, hB⟩ := W₀.exists_forall_isOntoWith_empty hM
    (by rintro (k | k); exacts [hS, hN₁ k]) (by rintro (k | k); exacts [hS', hN₁' k])
    (R := fun k i => C (R i) k) (by
      rintro (k | k) i
      exacts [hR.isDirection i, SliceTerm.isDirection_zero]) hφ.contDiff one_half_pos h0 (r := 1)
    fun t ht => hφ.eq_one t ht.le
  refine ⟨B, fun s hs hsB V hV hVR => ?_⟩
  obtain ⟨δ, hδ, hreg, Z, hZ, h1⟩ := hB s hs hsB (fun c k => C (V c) k) (by
      rintro c (k | k)
      exacts [hV c, (SliceTerm.isDirection_zero (S := (N₁ k).term)).isSmoothTerm]) (by
      rintro c (k | k)
      exacts [hVR c, isSeries_zero])
  refine ⟨δ, hδ, Z, hZ, fun c hcZ hcδ P hP A hA hs hx => ?_⟩
  obtain ⟨A₁, r, hA₁, hAA₁, hr⟩ := exists_mem_withLimits_iff.1 hx
  refine h1 c hcZ hcδ P ⟨?_, hP.toFun_eq_zero⟩ A hA hs (exists_mem_withLimits_iff.2
    ⟨A₁, r, hA₁, hAA₁, ?_⟩) ((HasTerms.isSymmetricAfter hP h0).isOntoWith one_half_pos
      fun ψ hψ hψ0 => ?_)
  · rintro (k | k)
    · exact hP.isWeightedTerm (.inl k)
    · exact fun B hB t ht y => (hP.isWeightedTerm (.inr k) B hB t ht y).trans
        (congrArg (fun v => φ (ε₁ k * t) • liftForm v) (add_zero _).symm)
  · rintro (k | k)
    · exact hr (.inl k)
    · exact (hr (.inr k)).imp fun B hB => ⟨((hreg c hcδ (.inr k)).2 B).2 hB.1, hB.2⟩
  -- detection
  let N₀' : SliceDatum (𝓡 3) := { N₀ with term := S + V c }
  have : ConnectedSpace N₀'.Slice := ‹ConnectedSpace N₀.Slice›
  obtain ⟨hS₁, hS₂⟩ : (S + V c).IsRegular ∧ ∀ X, (S + V c).IsCritical X ↔ S.IsCritical X := by
    obtain ⟨k⟩ := ‹Nonempty κ›
    exact hreg c hcδ (.inl k)
  let W' : F.Ends (Sum.elim (fun _ : κ => N₀') N₁) (Sum.elim ε ε₁) :=
    W.relabel bijective_id (Sum.rec (fun k => (W.withTerm (Q (S + V c))).endAt (.inl k))
      fun k => W.endAt (.inr k)) W.sign_mul_self (by rintro (k | k) <;> rfl)
  obtain ⟨x', hx'⟩ : ∃ x, A ∈ W'.withLimits x := exists_mem_withLimits_iff.2
    ⟨A₁, r, hA₁, hAA₁, by rintro (k | k); exacts [hr (.inl k), hr (.inr k)]⟩
  refine W'.eq_zero_of_isDense (N₀ := N₀') h hS₁
    (hO.add_series hR.isDirection (hVR c) fun X => (hS₂ X).1) hN₁ hε hφ
    ⟨by rintro (k | k); exacts [hP.isWeightedTerm (.inl k), hP.isWeightedTerm (.inr k)],
      hP.toFun_eq_zero⟩ hx' hs hψ (hR.congr hS₂) fun i Q hQ => hψ0 Q ⟨i, ?_, hQ.toFun_eq_zero⟩
  rintro (k | k)
  exacts [hQ.isWeightedTerm (.inl k), hQ.isWeightedTerm (.inr k)]

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
