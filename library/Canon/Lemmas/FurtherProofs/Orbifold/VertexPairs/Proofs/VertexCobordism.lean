/-
The square of the differential of a three-orbifold with vertices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.CrossingGroups
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Diagonal
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.CollaredBalls
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Components
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.EndSquares
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.OuterRegular
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.OutgoingSlices
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.PairedCollars
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticCycle
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Surgery
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.CobordismParts
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.DimensionZero
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.StaticAssembly
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.Strata

/-!
# The square of the differential at vertices

A closed three-orbifold is cut along the boundaries of balls round its vertices, and glued again
crosswise.  The standard cobordism to the result gives numbers which form a cycle.  On this
cobordism each critical connection belongs to a regular solution which does not depend on the time,
so the cycle is not zero there.  The slices at the other end have no vertices or only one critical
connection, so the squares of their differentials are zero.  Then the same holds for the given
three-orbifold.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.IsRegularModTwo.differential_mul_self`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Function Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.WebHomology (Turnover)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open Bordism (endSign)
open MetricBundle (exists_agreesAlong_of_agreesAt)

variable {N : SliceDatum (𝓡 3)}

/-- **A cycle of numbers** which is not zero at a given critical connection. -/
private theorem SliceDatum.IsRegularModTwo.exists_endFunction (hN : N.IsRegularModTwo)
    {B : Set N.Slice} (hB : IsClosed B) (hNB : DependsOn N.term.majorant.toFun B)
    (hBd : ∀ y ∈ B, IsDoubleAt (𝓡 3) (lift y : Cover (𝓡 3) N.Slice))
    (ht : ∀ y ∈ singularSet (𝓡 3) N.Slice, N.bundle.toMetricBundle.IsTwistedAt y)
    (hv : ¬ IsLocallyDouble (𝓡 3) N.Slice) (s : hN.slice.Generator) :
    ∃ (κ : Type) (_ : Fintype κ) (L : κ → ModTwoSlice)
      (f : ModTwoSlice.EndFunction (Sum.elim (fun _ : Unit => hN.slice) L)),
      ModTwoSlice.EndFunction.boundary (endSign Unit κ) f = 0 ∧
        (∀ k, (L k).differential * (L k).differential = 0) ∧ ∃ x, x (.inl ()) = s ∧ f x ≠ 0 := by
  have := hN.connectedSpace
  obtain ⟨m, v', φ, R, hφ, hφd, hφB⟩ := QuaternionBundle.exists_pairs_isVertexChart ht hB hBd
  have : Nonempty (Fin m) := by
    by_contra hm
    rw [not_nonempty_iff] at hm
    exact hv (hasOrder_two_iff.1 fun y => (hasOrderAt_two_iff.2 (of_not_not fun hy =>
      isEmptyElim (v'.symm ⟨proj y, hy⟩).2)).of_proj_eq (proj_lift _))
  have : Nonempty (Σ _ : Fin m, Turnover) := ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩
  obtain ⟨_, S, S₀, G, u, r, hS₀, hG, hGt, hu, hup, hur, huφ, huA⟩ :=
    QuaternionBundle.exists_isPair_isVertexChart (fun k => (hφ k).1) hφd ht
  -- the bundle over the collars
  induction s using Quotient.inductionOn with | _ s
  have hA : N.bundle.IsFlatOver (⋃ k, (fun z => (proj (φ k z) : N.Slice)) '' ball 0 (R k)) s.1 :=
    s.2.isFlatOver hB hNB (disjoint_iUnion_right.2 fun k => (hφB k).symm)
  choose q Bq c hq hqA using huA _ hA
  -- the parts of the given slice
  have hc : N.bundle.AreVertexCollars φ R u r :=
    ⟨fun k => (hφ k).1, hφd, hur.1, hur.2.2.1, hur.2.2.2, huφ⟩
  have hD := hc.areCollared hu
  set D : Bool × Fin m → Set N.Slice := fun k => (fun z => proj (φ k z)) '' ball 0 (R k / 2)
  set w := collarPart (X := N.Slice) u
  set σ : Bool × Fin m → ℝ := fun k => cond k.1 1 (-1)
  set K : Set N.Slice := (⋃ k, D k ∪ (w k).target)ᶜ
  set O : Set N.Slice := (⋃ k, D k ∪ w k '' {p | -1 ≤ σ k * p.1})ᶜ
  set O' : Set N.Slice := (⋃ k, D k ∪ w k '' {p | -(1 / 2) ≤ σ k * p.1})ᶜ
  have hK : IsClosed K :=
    (isOpen_iUnion fun k => (hD.isOpen k).union (w k).open_target).isClosed_compl
  have hBK : B ⊆ K := fun y hy hy' => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy'
    exact (hφB k).notMem_of_mem_left (hc.union_target_subset k hk) hy
  have hKO : K ⊆ O := compl_subset_compl.2 (iUnion_mono fun k =>
    union_subset_union_right _ (hD.image_subset_target k _))
  have hO : IsOpen O := (hD.isClosed_iUnion (by norm_num)).isOpen_compl
  have hO' : IsOpen O' := (hD.isClosed_iUnion (by norm_num)).isOpen_compl
  have hOO' : closure O ⊆ O' := hD.closure_compl_subset.trans (compl_subset_compl.2
    (iUnion_mono fun k => union_subset_union_right _ (image_mono
      fun p (hp : -(1 / 2) ≤ σ k * p.1) => show -1 < σ k * p.1 by linarith)))
  have hO'c : IsConnected O' := hD.isConnected_compl (by norm_num)
  have hCu (b) (s) : u b (0, s) ∉ closure O' := fun h1 =>
    hD.closure_compl_subset h1 (mem_iUnion.2 ⟨(b, s.1), .inr ⟨(0, s.2), by
      show -(1 / 2) < σ (b, s.1) * 0
      norm_num, rfl⟩⟩)
  -- the cobordism
  obtain ⟨Y', _, _, T', F', v, Ψ, M, _, _, TM, F₄, j, k, a, d, _, _, _, h⟩ :=
    hu.exists_isStandardCobordism hup (fun b => (hq b).map_mul) (fun b => (hq b).isCovered)
  have : IsNearlyDouble (𝓡 3) Y' := h.isNearlyDouble
  obtain ⟨i₀, hi₀, hi₀Ψ, hi₀F⟩ := exists_agreesAlong_of_agreesAt h.isPair.isOpen_compl_middles
    Ψ.injective.injOn h.agreesAt
  obtain ⟨κ, _, N', p, k₀, i, hN', hp, hpd, hpu, hpF, hi, hiN, hip, hNi, hNs, hN0⟩ :=
    SliceDatum.exists_components hi₀F isClosed_closure
      (fun y hy => hi₀.ge fun b s h1 => hCu b s (h1 ▸ hy)) hO' subset_closure hO'c hK
      (hKO.trans (subset_closure.trans hOO')) (hNB.mono hBK)
  have hiΨ (y) (hy : y ∈ i.source) : p k₀ (i y) = Ψ y := (hip y (hi.le hy)).trans (hi₀Ψ y)
  have hiu (b) (s) : u b (0, s) ∉ i.source := fun h1 => hCu b s (subset_closure (hi.le h1))
  have hOi : closure O ⊆ i.source := hi.symm ▸ hOO'
  borelize M
  obtain ⟨T₁, F₁, W, P, j₁, γ, ρ, hF₁, hW, hP, hPW, hγ, hγ', hγr, hj₁, hρ, ha, hd⟩ :=
    h.exists_hasStaticPart hp hpd hpu hpF hiN hiΨ hiu hO hKO hOi hNi fun l hl A _ => by
      rw [hN0 l hl]
      exact ⟨rfl, rfl⟩
  have hpc : IsClosed (p k₀).target := by
    rw [← (p k₀).image_source_eq_target, hp]
    exact (isCompact_univ.image_of_continuousOn (hp k₀ ▸ (p k₀).continuousOn)).isClosed
  obtain ⟨Z, hZ⟩ := h.exists_hasRigidParts hF₁ hc hS₀ hGt ht hW rfl rfl (range_eq_univ.1 hγr) hj₁
    (f := true) (hp k₀) (hpF k₀) hpc fun y hy => hiΨ y (hOi (subset_closure hy))
  cases nonempty_fintype κ
  -- the outgoing slices
  obtain ⟨x₀, hx₀⟩ := hO'c.nonempty
  have hx₀' (b) : x₀ ∉ QuaternionBundle.ballPair (fun k => φ k) R b := by
    rw [← hc.union_eq_ballPair]
    rintro (h1 | ⟨_, ⟨z, rfl⟩, rfl⟩)
    · obtain ⟨c, h1⟩ := mem_iUnion.1 h1
      exact hx₀ (mem_iUnion.2 ⟨(c, b), .inl h1⟩)
    · exact hx₀ (mem_iUnion.2 ⟨(false, b), .inr ⟨(0, z), by
        show -(1 / 2) ≤ σ (false, b) * 0
        norm_num, rfl⟩⟩)
  have hpx : Ψ x₀ ∈ (p k₀).target := by
    rw [← hi₀Ψ, ← hip x₀ hx₀]
    exact (p k₀).map_source (hp k₀ ▸ mem_univ _)
  have hr := hc.isRegular hur.2.1 h.toIsFrameCrossing IsNearlyDouble.isSharp hS₀ hGt
    ((h.exists_isCovered true).imp fun _ h => h.2.1) (hp k₀) (hpF k₀) hpc hiN (a := -(1 / 2))
    (by norm_num) (by norm_num) hi hiΨ hNi ht s.2 hN.isRegular
  obtain ⟨_, _, hcc, -⟩ := h.exists_isCoveredCrossing
  have hN'' := hc.isRegular_slice hcc (fun x hx => ⟨v'.symm ⟨x, hx⟩, by
    rw [(hφ _).2, v'.apply_symm_apply]⟩) ht hS₀ hp hpd hpu hpF hx₀' hpx (hNs hN.isSmoothTerm) hr hN0
  obtain ⟨A, x, hA, hAs, hA0, hAx, hx, hAr⟩ := h.exists_isRegular hc hS₀ hG hGt ht hp hpd hpu hpF
    hx₀' hpx hiN hiΨ hiu hNi hN0 hN.isRegular (fun l => (hN'' l).2.1) hF₁ hW hZ hPW rfl rfl hOi hγr
    hj₁ hρ ha hd s.2 fun b => ⟨Bq b, c b, hq b, hqA b⟩
  have := sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) M
  obtain ⟨L, f, hf, hL, y, hy, hfy⟩ := ModTwoSlice.exists_endFunction_of_hasStaticPart
    (A := hN.slice) hW hZ ⟨fun _ _ => .one, ⟨0, hPW⟩, hP.imp fun _ h => ⟨h, Empty.rec⟩⟩
    (fun l => (hN'' l).1) (fun l => (hN'' l).2.1) (fun l => (hN'' l).2.2)
    (h.hasIndexStep N.hasIndexStep) (h.exists_time_pos (l := .inl ()) (t := -1)
      (by norm_num [endSign]) fun y hy => ⟨y, _, (ha (-1) y (by norm_num)).trans
        (h.incoming_apply (by linarith) hy)⟩) hA hAs hA0 hAr hAx
  have h1 : y (.inl ()) = ⟦s⟧ := hy.trans hx
  exact ⟨κ, _, L, f, hf, hL, y, h1, hfy⟩

/-- **The square of the differential** modulo two of a three-orbifold is zero, if the perturbation
does not see the connections near the vertices. -/
theorem SliceDatum.IsRegularModTwo.differential_mul_self (hN : N.IsRegularModTwo)
    (h2 : N.cylinder.IsRegularUpTo N.perturbation 2) {B : Set N.Slice} (hB : IsClosed B)
    (hNB : DependsOn N.term.majorant.toFun B)
    (hBd : ∀ y ∈ B, IsDoubleAt (𝓡 3) (lift y : Cover (𝓡 3) N.Slice))
    (ht : ∀ y ∈ singularSet (𝓡 3) N.Slice, N.bundle.toMetricBundle.IsTwistedAt y) :
    hN.slice.differential * hN.slice.differential = 0 := by
  by_cases hv : IsLocallyDouble (𝓡 3) N.Slice
  · exact hN.slice.differential_mul_self_of_isLocallyDouble hv h2
  · exact ModTwoSlice.differential_mul_self_of_forall_exists h2
      (hN.exists_endFunction hB hNB hBd ht hv)

end FurtherProofs.Orbifold
