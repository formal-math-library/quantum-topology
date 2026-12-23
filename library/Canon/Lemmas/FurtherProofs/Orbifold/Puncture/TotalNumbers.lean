/-
The numbers of solutions on all bundles over a four-orbifold with conical points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.FiniteSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.OuterBoundary
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Relative
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.SumOfNumbers

/-!
# The numbers of solutions on all bundles

Near some of its points a four-orbifold may be a cone.  The bundles over it which are the same far
out fall into classes: those of a class are isomorphic without the points.  The solutions on the
bundles of a class are those without the points, which satisfy the boundary formula.  So the number
of solutions on all bundles satisfies it, too.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.IsConical.totalNumber_eq_sum`: the number of solutions as a
  sum over the classes.
* `FurtherProofs.Orbifold.ModTwoSlice.IsConical.orbitBoundary_totalNumber`: **the boundary
  formula**.
-/

open scoped Manifold Quaternion Topology
open Set Filter TopologicalSpace
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle.Ends

namespace ModTwoSlice

section Boundary

variable {κ : Type*} [Fintype κ] {N : κ → ModTwoSlice}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ε : κ → ℝ}

/-- **Boundaries of sums.** -/
theorem orbitBoundary_sum {β : Type*} (S : Finset β)
    (f : β → (∀ k, (N k).datum.Orbit (G k)) → ZMod 2) (s : ∀ k, (N k).datum.Orbit (G k)) :
    orbitBoundary G ε (fun s => ∑ i ∈ S, f i s) s = ∑ i ∈ S, orbitBoundary G ε (f i) s := by
  have := fun k => (N k).isMorse.finite
  have (k : κ) : Finite ((N k).datum.Orbit (G k)) := Quot.finite _
  have := fun k => Fintype.ofFinite ((N k).datum.Orbit (G k))
  simp only [orbitBoundary, finsum_eq_sum_of_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

end Boundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ ι β : Type} [Fintype κ] [Fintype ι] [Fintype β] {N : κ → ModTwoSlice}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ε : κ → ℝ}
  {W : F.Ends (fun k => (N k).datum) ε} {N₀ : ModTwoSlice} {q : ι → M}
  {c : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) M} {r : ι → ℝ} {O : Opens M} {C K : Set M}
  {ν : ℕ} {P : Family F Unit} {j : OpenPartialHomeomorph O M} {T₁ : β → MetricFrame I M 4}
  {F₁ : ∀ i, QuaternionBundle (T₁ i)} {hF : ∀ i, (F₁ i).IsRelative F C} {T' : MetricFrame I O 4}
  {F' : QuaternionBundle T'} {W' : F'.Ends (Sum.elim (fun k => (N k).datum) fun _ => N₀.datum)
    (Sum.elim ε fun _ => 1)} {p : Puncture W' W j q K} {T₁' : β → MetricFrame I O 4}
  {F₁' : ∀ i, QuaternionBundle (T₁' i)} {hF₁ : ∀ i, (F₁' i).IsRelative F' (p.outer C)}

/-- **The number of solutions on all bundles** is a sum of numbers of solutions without the points,
one for each class of bundles there. -/
theorem IsConical.totalNumber_eq_sum (h : IsConical F W G N₀ q c r O C ν) (hν : 0 < ν)
    (hFc : ∀ i l, (F₁ i).IsConeAt N₀.datum (q l) (c l) (r l)) (hP : P.IsCylindrical W)
    (hPs : W.IsSlicewise G (P.term ())) (hPC : P.IsWithin C) (hPr : P.IsRegularBelow W C univ 0)
    (hF' : AreAllBundles W G P h.isClosed h.mem hPC hF) (hj : ∀ y, j y = y) (hCK : Disjoint C K)
    {p₁ : ∀ i, Puncture ((hF₁ i).ends W' (p.mem_outer h.mem)) ((hF i).ends W h.mem) j q K}
    {P' : ∀ i, Family (F₁' i) Unit}
    (hP' : ∀ i, (p₁ i).IsPulled (P' i) ((hF i).carryFamily h.isClosed hPC))
    (hPc : ∀ i, (P' i).IsCylindrical ((hF₁ i).ends W' (p.mem_outer h.mem)))
    (hPC' : ∀ i S, j ⁻¹' C ⊆ S → (P' i).IsWithin S)
    {R : Setoid β} [Fintype (Quotient R)]
    (hR : ∀ {i l}, R i l ↔ ((hF₁ i).ends W' (p.mem_outer h.mem)).AreIsomorphic
      ((hF₁ l).ends W' (p.mem_outer h.mem)) (outerGroups _ G)) (s t) :
    totalNumber W G P h.isClosed h.mem hPC hF s =
      ∑ x : Quotient R, ((hF₁ x.out).ends W' (p.mem_outer h.mem)).outerNumber G (P' x.out) s t := by
  classical
  rw [totalNumber, ← Finset.sum_fiberwise Finset.univ (Quotient.mk R)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h.outerNumber_eq_sum hP hPs hPC hF' hCK hP' hPc (hP' x.out) (hPc x.out) ?_ s t,
    Finset.filter_congr fun i _ => (Quotient.mk_eq_iff_out (y := x)).trans hR]
  exact (h.of_isRelative (hF x.out) h.mem (hFc x.out)).finite_quotient_outer hν hj hCK
    (hP.carry_of_isRelative (hF x.out) h.isClosed hPC h.mem) (hPr.carryFamily (hF x.out))
      (hP' x.out) (hPc x.out) (hPC' x.out)

/-- **The boundary formula** for the solutions on all bundles. -/
theorem IsConical.orbitBoundary_totalNumber (h : IsConical F W G N₀ q c r O C ν) (hν : 1 < ν)
    (hN : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    (hN₀ : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N₀.datum.Slice))ᶜ)
    (hFc : ∀ i l, (F₁ i).IsConeAt N₀.datum (q l) (c l) (r l)) (hP : P.IsCylindrical W)
    (hPs : W.IsSlicewise G (P.term ())) (hPq : ∀ i, ∀ᶠ x in 𝓝 (q i), (P.metric ()).toFun x = 1)
    (hPC : P.IsWithin C) (hPr : P.IsRegularBelow W C univ 1)
    (hF' : AreAllBundles W G P h.isClosed h.mem hPC hF) (s) :
    orbitBoundary G ε (fun s => (totalNumber W G P h.isClosed h.mem hPC hF s : ZMod 2)) s = 0 := by
  obtain ⟨K, T', F', W', j, p, hK, hCK, hj, h1⟩ := W.exists_puncture_of_isRelative h.injective
    (fun i => h.isConeAt i) h.mem_iff (K := interior {x | (P.metric ()).toFun x = 1})
      (fun i => interior_mem_nhds.2 (hPq i)) h.isClosed h.mem h.notMem
  choose T₁' F₁' hF₁ p₁ using fun i => h1 (hF i) (hFc i)
  replace p₁ := fun i => (p₁ i).some
  choose P' hP' hPC' hPc using fun i => (p₁ i).exists_isPulled_of_isOpen
    (fun _ => h.isLink.term_eq_zero) (P := (hF i).carryFamily h.isClosed hPC) h.isClosed hCK
      ((hF i).isWithin_carryFamily h.isClosed hPC) isOpen_interior hK fun _ => interior_subset
  have hc (i) := hP.carry_of_isRelative (hF i) h.isClosed hPC h.mem
  replace hPc := fun i => hPc i (hc i)
  let R : Setoid β := ⟨fun i l => ((hF₁ i).ends W' (p.mem_outer h.mem)).AreIsomorphic
    ((hF₁ l).ends W' (p.mem_outer h.mem)) (outerGroups _ G), fun _ => areIsomorphic_refl,
      .symm, .trans⟩
  have := Fintype.ofFinite (Quotient R)
  obtain ⟨t, -⟩ := p.exists_pull_mem_withLimits fun _ => h.isLink.term_eq_zero
  simp_rw [fun s => h.totalNumber_eq_sum (zero_lt_one.trans hν) hFc hP hPs hPC
    ⟨hPr.isClosed, hPr.mem, hPr.isWithin, fun h' x z hz L hL hf hi =>
      hPr.isRegularTo h' x z hz L hL hf (hi.trans zero_le_one)⟩ hF' hj hCK hP' hPc hPC' (R := R)
        .rfl s fun i => N₀.datum.orbit _ (t i), Int.cast_sum]
  rw [orbitBoundary_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  generalize x.out = i
  exact (h.of_isRelative (hF i) h.mem (hFc i)).orbitBoundary_outerNumber hj hCK hν hN hN₀ (hc i)
    (hPr.carryFamily (hF i)) (hP' i) (hPc i) (hPC' i) ((hP' i).mem_commutingData h.isClosed h.mem
      hCK (hPC' i _ subset_rfl) h.isSymmetryGroup (fun _ => h.isLink.isUniformGroup)
        (hPs.carryFamily (hF i) h.isClosed hPC h.mem)) s _

end ModTwoSlice

end FurtherProofs.Orbifold
