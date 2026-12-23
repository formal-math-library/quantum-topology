/-
The static solution on a standard cobordism is regular.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.EndsIndices
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.LocalGroups
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.OpenSlices
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.CapIndices
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.CrossingCollars
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.CobordismParts
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.IndexSum
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.StaticAssembly
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.StaticSolution
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.Strata
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.RingSlices
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticDimension

/-!
# The dimension of the static solution

On the standard cobordism from a three-orbifold to its crossing at the vertices there is a solution
which does not depend on the time.  The cobordism back has such a solution too.  Their dimensions
are not positive.  The sum of these dimensions and of two other numbers, which are not positive
either, is zero.  So the dimensions are zero, and the solution is regular.

## Main result

* `FurtherProofs.Orbifold.Join.IsStandardCobordism.exists_isRegular`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Metric
open FurtherProofs.InstantonKnot (formMap)
open FurtherProofs.WebHomology (Turnover)

noncomputable section

namespace FurtherProofs.Orbifold.Join.IsStandardCobordism

open OrbifoldSpace
open Bordism (endSign)

variable {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice] {ι : Type} [Finite ι] [Nonempty ι]
  {φ : Bool × ι → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
    (EuclideanSpace ℝ (Fin 3)) (Cover (𝓡 3) N.Slice) ∞} {R : Bool × ι → ℝ}
  {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Turnover) N.Slice} {r : ℝ → ℝ}
  [OrbifoldSpace (𝓡 2) (Σ _ : ι, Turnover)] {S : MetricFrame (𝓡 2) (Σ _ : ι, Turnover) 2}
  {S₀ : MetricFrame (𝓡 2) Turnover 2} {G : QuaternionBundle S} {Y' : Type} [TopologicalSpace Y']
  [CompactSpace Y'] [T2Space Y'] [OrbifoldSpace (𝓡 3) Y'] {T' : MetricFrame (𝓡 3) Y' 3}
  {F' : QuaternionBundle T'} {v : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Turnover) Y'}
  {Ψ : N.Slice ≃ Y'} {q : Bool → ℝ × (Σ _ : ι, Turnover) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {M : Type}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {TM T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F₄ : QuaternionBundle TM} {F₁ : QuaternionBundle T₁}
  {j j₁ : OpenPartialHomeomorph (ℝ × N.Slice) M}
  {k : OpenPartialHomeomorph (ℝ × ℝ × Σ _ : ι, Turnover) M}
  {a : OpenPartialHomeomorph (ℝ × N.Slice) M} {d : OpenPartialHomeomorph (ℝ × Y') M}
  {κ : Type} [Finite κ] {N' : κ → SliceDatum (𝓡 3)} [∀ l, ConnectedSpace (N' l).Slice]
  {p : ∀ l, OpenPartialHomeomorph (N' l).Slice Y'} {k₀ : κ}
  {i : OpenPartialHomeomorph N.Slice (N' k₀).Slice}
  {W : F₁.Ends (Sum.elim (fun _ : Unit => N) N') (endSign Unit κ)} {P : Perturbation F₁}
  {O K : Set N.Slice} {Z : ι → Set M} {γ : ℝ → ℝ} {ρ : ℝ}

/-- **The static solution** on a standard cobordism is regular. -/
theorem exists_isRegular (h : IsStandardCobordism G N.bundle F' F₄ u v Ψ q j k a d)
    (hu : N.bundle.AreVertexCollars φ R u r)
    (hS : ∀ i, S₀.IsPositive S (summand (fun _ => Turnover) i))
    (hG : ∀ i j x, G.curvature 0 i j x = 0)
    (hG' : ∀ p, (lift p : Cover (𝓡 2) (Σ _ : ι, Turnover)) ∉ regular → G.IsTwistedAt p)
    (ht : ∀ y ∈ singularSet (𝓡 3) N.Slice, N.bundle.IsTwistedAt y)
    -- the components of the crossing
    (hp : ∀ l, (p l).source = univ) (hpd : Pairwise (onFun Disjoint fun l => (p l).target))
    (hpu : ⋃ l, (p l).target = univ)
    (hpF : ∀ l, (N' l).bundle.AgreesAlong F'.toMetricBundle (p l)) {x₀ : N.Slice}
    (hx₀ : ∀ i, x₀ ∉ QuaternionBundle.ballPair (fun k => φ k) R i) (hpx₀ : Ψ x₀ ∈ (p k₀).target)
    (hi : N.bundle.IsIdentification (N' k₀).bundle.toMetricBundle i)
    (hiΨ : ∀ y ∈ i.source, p k₀ (i y) = Ψ y) (hiu : ∀ b s, u b (0, s) ∉ i.source)
    (hNi : N.term.IsCarried (N' k₀).term i K)
    (h0 : ∀ l ≠ k₀, (N' l).term = 0)
    (hN : N.term.IsRegular) (hN' : ∀ l, (N' l).term.IsRegular)
    -- the static part
    (h₁ : F₄.AgreesAlong F₁.toMetricBundle (.refl M))
    (hW : W.HasStaticPart P.toFun N j₁ O K (staticEnd k₀) (fun b => staticMap i b))
    (hZ : W.HasRigidParts j₁ K (staticEnd k₀ true) Z)
    (hP : ∀ l, (W.toEnd l).IsSliceTermAfter P.toFun 0)
    (hK : K = (⋃ k, (fun z => (proj (φ k z) : N.Slice)) '' ball 0 (R k / 2) ∪
      (collarPart u k).target)ᶜ)
    (hO : O = (⋃ k, (fun z => (proj (φ k z) : N.Slice)) '' ball 0 (R k / 2) ∪
      collarPart u k '' {p | -1 ≤ cond k.1 1 (-1) * p.1})ᶜ)
    (hOi : closure O ⊆ i.source) (hγ : range γ = univ) (hj : ∀ t y, j₁ (t, y) = j (γ t, y))
    (hρ : 0 ≤ ρ) (ha : ∀ t y, t < 0 → (W.endAt (.inl ())).map (t, y) = a (t - ρ, y))
    (hd : ∀ l t y, 0 < t → (W.endAt (.inr l)).map (t, y) = d (t + ρ, p l y))
    -- the critical connection
    {α : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hα : N.term.IsCritical α)
    (hm : ∀ b, ∃ D d, G.cylinder.IsBundleMap N.bundle (u b) (q b) D d ∧
      ∀ p, formMap (D p) (q b p).symm (α (u b p)) + d p = 0) :
    ∃ A x, F₁.theory.IsField A ∧ F₁.IsSolution P.toFun A ∧
      (∀ x, ∀ l : Fin 3, F₁.curvature A 0 l.succ x = 0) ∧ A ∈ W.withLimits x ∧
        x (.inl ()) = ⟦⟨α, hα⟩⟧ ∧ P.problem.IsRegular ((), A) := by
  classical
  have : Nonempty (Σ _ : ι, Turnover) := ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩
  have hpc : IsClosed (p k₀).target := by
    rw [← (p k₀).image_source_eq_target, hp]
    exact (isCompact_univ.image_of_continuousOn (hp k₀ ▸ (p k₀).continuousOn)).isClosed
  have h0' (l) (hl : l ≠ k₀) (A) (_ : (N' l).bundle.IsConnection A) :
      (N' l).term.function A = 0 ∧ (N' l).term.toFun A = 0 := by
    rw [h0 l hl]
    exact ⟨rfl, rfl⟩
  -- the cobordism back
  obtain ⟨M', _, _, _, TM', F₅, q', j', k', a', d', h', hq'⟩ := h.exists_reverse
  borelize M'
  obtain ⟨T₂, F₂, W', P', j₂, γ', ρ', h₂, hW', -, hP', -, -, hγ', hj', hρ', ha', hd'⟩ :=
    h'.exists_hasStaticPart_reverse hp hpd hpu hpF hi hiΨ hiu hW.isOpen hW.subset hOi hNi h0'
  obtain ⟨Z', hZ'⟩ := h'.exists_hasRigidParts_reverse h₂ hu hS hG' ht hW' hK hO
    (range_eq_univ.1 hγ') hj' (f := false) (hp k₀) (hpF k₀) hpc
    fun y hy => hiΨ y (hOi (subset_closure hy))
  obtain ⟨A, A', x, ⟨hA, hA1, hA2, hAx, hx⟩, hA', hA1', hA2', hAx'⟩ :=
    h.exists_staticSolutions h' hq' h₁ h₂ hW (fun l => ⟨0, hP l⟩) hW' (fun l => ⟨0, hP' l⟩) hγ hγ'
      hj (fun t y _ => hj' t y) hρ hρ' hp ha hd ha' hd' hα ⟨G.isConnection_zero, hG⟩ fun b => by
        obtain ⟨D, d, h1, h2⟩ := hm b
        exact ⟨D, d, h1, fun p => (h2 p).trans (map_zero _).symm⟩
  refine ⟨A, x, hA, hA1, hA2, hAx, hx, ?_⟩
  -- both cobordisms as bordisms
  let f := Equiv.sumCompl (· ≠ k₀)
  have hy := IsDivision.of_agreesAlong (N := fun _ : Unit => N) (F := N.bundle)
    (p := fun _ => .refl N.Slice) (fun _ => rfl) (fun _ _ h => (h rfl).elim) (iUnion_const univ)
    fun _ => .refl N.bundle.toMetricBundle
  have hy' : IsDivision (fun i => N' (f i)) F' (fun i x => p (f i) x) fun _ _ => .refl ℝ ℍ[ℝ] :=
    .of_agreesAlong (fun i => hp (f i)) (hpd.comp_of_injective f.injective)
      ((f.surjective.iUnion_comp fun l => (p l).target).trans hpu) fun i => hpF (f i)
  have hM := h.hasIndexStep N.hasIndexStep
  have hY' : HasIndexStep 2 (𝓡 3) Y' :=
    ⟨by norm_num, hy'.hasOrder fun _ => (SliceDatum.hasIndexStep _).hasOrder⟩
  have hM' := h'.hasIndexStep hY'
  have hU := h.exists_time_pos (W := W) (l := .inl ()) (t := -1) (by norm_num [endSign])
    fun y hy => ⟨y, _, (ha (-1) y (by norm_num)).trans (h.incoming_apply (by linarith) hy)⟩
  have hU' := h'.exists_time_pos (W := W') (l := .inr ()) (t := 1) (by norm_num [endSign])
    fun y hy => ⟨_, _, (hd' 1 (Ψ.symm y) one_pos).trans (h'.outgoing_apply (by linarith) hy)⟩
  -- the crossing lies in the main component on one side only
  have hv {b z} : v b z ∈ (p k₀).target ↔ b = true :=
    hu.apply_mem_target_iff h.toIsFrameCrossing (hp k₀) hpc hx₀ hpx₀
  have hv1 (z) : ∃ i x, p (f (.inl i)) x = v false z := by
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hpu.ge (mem_univ (v false z)))
    exact ⟨⟨l, fun h1 => Bool.false_ne_true (hv.1 (h1 ▸ hl))⟩, _, (p l).right_inv hl⟩
  have hv2 (z) : ∃ i x, p (f (.inr i)) x = v true z :=
    ⟨⟨k₀, by simp⟩, _, (p k₀).right_inv (hv.2 rfl)⟩
  -- the numbers of both cobordisms
  let W₁ : F₁.Ends (Bordism.slice (fun _ : Unit => N) N') (endSign Unit κ) := W
  let W₂ : F₂.Ends (Bordism.slice N' fun _ : Unit => N) (endSign κ Unit) := W'
  obtain ⟨c, hc⟩ := Bordism.exists_hasIndices (fun _ => hN) (fun i => hN' (f i))
    ((W₁.toBordism hM hU).reindex (.refl Unit) f)
  obtain ⟨c', hc'⟩ := Bordism.exists_hasIndices (fun i => hN' (f i)) (fun _ => hN)
    ((W₂.toBordism hM' hU').reindex f (.refl Unit))
  have h3 := QuaternionBundle.Ends.hasIndices_of_toBordism hc.of_reindex ⟨0, hP⟩
  have h4 := QuaternionBundle.Ends.hasIndices_of_toBordism hc'.of_reindex ⟨0, hP'⟩
  -- their sum
  obtain ⟨L, l, n, hL, hL1, hL2, hL3⟩ := Turnover.exists_isRing_sigma hS hG'
  have hX := (W₁.isPart_toBordism (hM := hM) (hU := hU) h₁ (fun _ p hp => ha p.1 p.2 hp)
    fun l p hp => hd l p.1 p.2 hp).reindex (.refl Unit) f
  have hX' := (W₂.isPart_toBordism (hM := hM') (hU := hU') h₂ (fun l p hp => ha' l p.1 p.2 hp)
    fun _ p hp => hd' p.1 p.2 hp).reindex f (.refl Unit)
  obtain ⟨C, C', b₁, V₁, b₂, V₂, hC, hC', hs⟩ := h.exists_caps_add_eq_zero h' hq' hY' hy hy' hv1
    hv2 hL (fun _ => hN) (fun i => hN' (f i)) hL2 hρ hX hρ' hX' hc hc'
  have ht' (m : ι) : (summand (fun _ : ι => Turnover) m).target = range (Sigma.mk m) := by
    simp [summand]
  obtain ⟨ξ, hξ, hξ'⟩ := hL.exists_nonpos hG hG' (q := fun m => summand (fun _ => Turnover) m)
    (fun _ => rfl) (fun m m' hm => by
      rw [onFun, ht', ht', disjoint_left]
      rintro _ ⟨s, rfl⟩ ⟨s', h1⟩
      exact hm (congrArg Sigma.fst h1).symm)
    (iUnion_eq_univ_iff.2 fun s => ⟨s.1, (ht' s.1).ge ⟨s.2, rfl⟩⟩) hS hL2
    fun m A y => congr($(hL3 m).toFun A y)
  obtain ⟨d₁, hd₁⟩ := Bordism.exists_hasIndices (Sum.rec (fun i => i.elim) hL2)
    (Sum.rec (fun i => i.elim) fun i => i.elim) C
  obtain ⟨d₂, hd₂⟩ := Bordism.exists_hasIndices (Sum.rec (fun i => i.elim) fun i => i.elim)
    (Sum.rec (fun i => i.elim) hL2) C'
  have h5 := hξ hC (fun _ _ _ => ⟨rfl, rfl⟩) hd₁ (Sum.rec isEmptyElim ξ) isEmptyElim fun _ => rfl
  have h6 := hξ' hC' (fun _ _ _ => ⟨rfl, rfl⟩) hd₂ isEmptyElim (Sum.rec isEmptyElim ξ) fun _ => rfl
  have : ∀ e, ConnectedSpace (Bordism.slice N' (fun _ : Unit => N) e).Slice :=
    Sum.rec (fun l => (inferInstance : ConnectedSpace (N' l).Slice)) fun _ => ‹_›
  have : ∀ e, ConnectedSpace (Bordism.slice (fun _ : Unit => N) N' e).Slice :=
    Sum.rec (fun _ => ‹_›) fun l => (inferInstance : ConnectedSpace (N' l).Slice)
  have h7 := hW'.nonpos_of_hasIndices h4 (Sum.rec hN' fun _ => hN) (fun l => ⟨0, hP' l⟩) hA2'
    ⟨hA', (Perturbation.equation_problem_eq_zero_iff hA'.1).2 hA1', rfl⟩ hAx' hZ'
  have key {r₁ r₂ r₃ r₄ : ℝ} (h : r₁ + r₂ + r₃ + r₄ = 0) (h₂ : r₂ ≤ 0) (h₃ : r₃ ≤ 0)
      (h₄ : r₄ ≤ 0) : 0 ≤ r₁ := by linarith
  exact hW.isRegular_of_nonneg h3 (Sum.rec (fun _ => hN) hN') (fun l => ⟨0, hP l⟩) hA2
    ⟨hA, (Perturbation.equation_problem_eq_zero_iff hA.1).2 hA1, rfl⟩ hAx hZ
    (key (hs d₁ d₂ hd₁ hd₂ _ _ ξ) h7 h5 h6)

end FurtherProofs.Orbifold.Join.IsStandardCobordism
