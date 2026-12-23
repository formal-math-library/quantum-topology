/-
The index over four-orbifolds and the bundle near finitely many points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.SplitChange
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.GluedNear

/-!
# The index and the bundle near finitely many points

A bundle of quaternion algebras over a four-orbifold with cylindrical ends is changed near finitely
many points.  The number which the index of the linearised equation adds to four times the charge of
a connection stays the same.

## Main result

* `FurtherProofs.Orbifold.Family.IsCylindrical.exists_forall_hasIndices`: **the numbers of the
  changed bundle**.
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {C S : Set M}

/-- The part of the index which does not depend on the limits stays the same if the bundle is
changed near finitely many points. -/
private theorem QuaternionBundle.Ends.exists_forall_innerPart_eq_of_finite (W : F.Ends N ε)
    (hM : IsSharp I M) (hC : IsClosed C) (hW : ∀ x, 0 < W.time x → x ∈ C) (hS : S.Finite)
    (hSC : Disjoint S C) (hx : ∀ x ∈ S, ¬IsClopenOnStrata I {x})
    (hx' : ∀ x ∈ S, HasSignChart 4 I x) :
    ∃ O₀ ∈ 𝓝ˢ S, ∀ O ⊆ O₀, IsOpen O → ∀ Q ⊆ O, IsOpen Q → S ⊆ Q → ∃ B ∈ 𝓝ˢ S,
      ∀ (T' : MetricFrame I M 4) (F' : QuaternionBundle T') (h : F'.IsRelative F (C ∪ Oᶜ)),
        F'.IsReglued F Q B → ∀ᶠ δ in 𝓝[>] 0,
          (h.ends W fun y hy => .inl (hW y hy)).innerPart δ = W.innerPart δ := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    refine ⟨∅, by simp, fun O _ _ Q _ _ _ => ⟨∅, by simp, fun T' F' h hg => ?_⟩⟩
    obtain ⟨P, w, U, b, b', hP, -, hg⟩ := hg
    obtain rfl : P = univ := compl_empty_iff.1 (subset_empty_iff.1 hP)
    have h1 := hg.isBundleMap
    rw [OpenPartialHomeomorph.ofSet_univ_eq_refl] at h1
    filter_upwards [eventually_all.2 fun k => (N k).eventually_hasGap] with δ hδ
    exact h.innerPart_eq_of_isBundleMap _ h1 (R := 0) (u := fun _ => 1) (fun _ => one_mem _)
      (fun _ _ _ _ => by simp) hδ
  | @insert x S hxS hS ih =>
    obtain ⟨V, V', hV, hV', hSV, hxV, hVV'⟩ := SeparatedNhds.of_isCompact_isCompact hS.isCompact
      isCompact_singleton (disjoint_singleton_right.2 hxS)
    replace hxV : x ∈ V' := hxV rfl
    obtain ⟨N₁, hN₁, h1⟩ := ih (hSC.mono_left (subset_insert x S)) (fun y hy => hx y (.inr hy))
      fun y hy => hx' y (.inr hy)
    obtain ⟨N₂, hN₂, h2⟩ := W.exists_forall_innerPart_eq hM hC hW
      (disjoint_left.1 hSC (mem_insert x S)) (hx x (mem_insert x S)) (hx' x (mem_insert x S))
    have hnhds {A A' : Set M} (hA : A ∈ 𝓝ˢ S) (hA' : A' ∈ 𝓝 x) : A ∪ A' ∈ 𝓝ˢ (insert x S) := by
      rw [nhdsSet_insert]
      exact ⟨mem_of_superset hA' subset_union_right, mem_of_superset hA subset_union_left⟩
    refine ⟨N₁ ∩ V ∪ N₂ ∩ V', hnhds (inter_mem hN₁ (hV.mem_nhdsSet.2 hSV))
      (inter_mem hN₂ (hV'.mem_nhds hxV)), fun O hO hOo Q hQ hQo hSQ => ?_⟩
    have hV₀ {A : Set M} (hA : A ⊆ O) : A ∩ V ∪ A ∩ V' = A := by
      rw [← inter_union_distrib_left, inter_eq_left]
      exact fun y hy => (hO (hA hy)).imp (·.2) (·.2)
    have hS' : S ⊆ Q ∩ V := subset_inter ((subset_insert x S).trans hSQ) hSV
    have hxQ : x ∈ Q ∩ V' := ⟨hSQ (mem_insert x S), hxV⟩
    obtain ⟨B₁, hB₁, h3⟩ := h1 (O ∩ V) (fun y hy => (hO hy.1).elim (·.1) fun h =>
      (disjoint_left.1 hVV' hy.2 h.2).elim) (hOo.inter hV) (Q ∩ V) (inter_subset_inter_left V hQ)
      (hQo.inter hV) hS'
    obtain ⟨B₂, hB₂, h4⟩ := h2 (O ∩ V') (fun y hy => (hO hy.1).elim (fun h =>
      (disjoint_left.1 hVV' h.2 hy.2).elim) (·.1)) (hOo.inter hV') (Q ∩ V')
      (inter_subset_inter_left V' hQ) (hQo.inter hV') hxQ
    refine ⟨B₁ ∩ (Q ∩ V) ∪ B₂ ∩ (Q ∩ V'), hnhds (inter_mem hB₁ ((hQo.inter hV).mem_nhdsSet.2 hS'))
      (inter_mem hB₂ ((hQo.inter hV').mem_nhds hxQ)), fun T' F' h hg => ?_⟩
    obtain ⟨T₁, F₁, r₁, r₂, g₁, g₂⟩ := IsRelative.exists_isReglued (hOo.inter hV) (hOo.inter hV')
      (hVV'.mono inter_subset_right inter_subset_right) (by rwa [hV₀ subset_rfl]) (hQo.inter hV)
      (hQo.inter hV') (inter_subset_inter_left V hQ) (inter_subset_inter_left V' hQ)
      inter_subset_right inter_subset_right (by rwa [hV₀ hQ])
    filter_upwards [h3 T₁ F₁ r₁ (g₁.mono inter_subset_left), h4 T₁ T' F₁ F'
      (r₁.mono (union_subset_union_right C fun y hy h => disjoint_left.1 hVV' h.2 hy.2)) r₂
      (g₂.mono inter_subset_left)] with δ h5 h6
    exact h6.trans h5

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

/-- **The index does not depend on the bundle near finitely many points**: `F'` is `F` off `O`, and
it is glued from `F` off small holes `B` around the points and from `F` over `Q`. -/
theorem Family.IsCylindrical.exists_forall_hasIndices (hP : P.IsCylindrical W)
    (hN : ∀ k, (N k).term.IsRegular) (hM : IsSharp I M) {C : Set M} (hPC : P.IsWithin C)
    (hC : IsClosed C) (hW : ∀ x, 0 < W.time x → x ∈ C) {c₀ : (∀ k, (N k).CriticalClass) → ℝ}
    (h₀ : W.HasIndices P.fixedTerm c₀) {S : Set M} (hS : S.Finite) (hSC : Disjoint S C)
    (hx : ∀ x ∈ S, ¬IsClopenOnStrata I {x}) (hx' : ∀ x ∈ S, HasSignChart 4 I x) :
    ∃ O, IsOpen O ∧ S ⊆ O ∧ ∀ Q ⊆ O, IsOpen Q → S ⊆ Q → ∃ B ∈ 𝓝ˢ S,
      ∀ (T' : MetricFrame I M 4) (F' : QuaternionBundle T') (h : F'.IsRelative F (C ∪ Oᶜ)),
        F'.IsReglued F Q B → ((h.mono subset_union_left).ends W hW).HasIndices
          ((h.mono subset_union_left).carryFamily hC hPC).fixedTerm c₀ := by
  cases nonempty_fintype κ
  obtain ⟨O₀, hO₀, h1⟩ := W.exists_forall_innerPart_eq_of_finite hM hC hW hS hSC hx hx'
  obtain ⟨O, hO, hSO, hOO₀⟩ := mem_nhdsSet_iff_exists.1 hO₀
  refine ⟨O, hO, hSO, fun Q hQO hQ hSQ => ?_⟩
  obtain ⟨B, hB, h2⟩ := h1 O hOO₀ hO Q hQO hQ hSQ
  refine ⟨B, hB, fun T' F' h hg => ?_⟩
  have h3 := (hP.carry_of_isRelative (h.mono subset_union_left) hC hPC hW).isAdapted
  obtain ⟨c, -, hc, -⟩ := ((h.mono subset_union_left).ends W hW).exists_hasIndices hN h3
    (Q := fun k => (N k).perturbation) fun k =>
      ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
  obtain ⟨δ, hδ, h4⟩ := ((h2 T' F' h hg).and
    (eventually_all.2 fun k => (N k).eventually_hasGap)).exists
  obtain rfl : c = c₀ := funext fun x => by
    rw [h₀.eq_innerPart_add hN hP.isAdapted h4, hc.eq_innerPart_add hN h3 h4]
    exact congrArg (· + _) hδ
  exact hc

end FurtherProofs.Orbifold
