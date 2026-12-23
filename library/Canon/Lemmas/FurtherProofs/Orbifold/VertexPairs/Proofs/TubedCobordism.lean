/-
The standard cobordism of the collars of several vertices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Half
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.CollaredBalls
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.TubeParts

/-!
# Standard cobordisms and tubes

The vertices of a closed three-orbifold come in pairs, with collars of the two-sphere with three
cone points.  All these collars form two collars of a disjoint union of two-spheres.  Their standard
cobordism consists of the product of the line and the complement of the middles of the collars, and
of one tube for each pair.

## Main definition

* `FurtherProofs.Orbifold.tubePart`: the tubes.

## Main results

* `FurtherProofs.Orbifold.Join.IsCobordism.isTubed`
* `FurtherProofs.Orbifold.Join.IsCobordism.isTubed_reverse`: the cobordism back.
-/

open Set Function
open FurtherProofs.WebHomology (Turnover)

noncomputable section

namespace FurtherProofs.Orbifold

variable {Y N μ : Type*} [TopologicalSpace Y] [TopologicalSpace N]

/-- The part over the component `m` of the product `k` of the plane and a disjoint union. -/
def tubePart (k : OpenPartialHomeomorph (ℝ × ℝ × Σ _ : μ, Turnover) N) (m : μ) :
    OpenPartialHomeomorph (ℝ × ℝ × Turnover) N :=
  ((OpenPartialHomeomorph.refl ℝ).prod
    ((OpenPartialHomeomorph.refl ℝ).prod (summand (fun _ => Turnover) m))).trans k

namespace Join

/-- A point of the plane with a height which is not zero has square roots on both sides. -/
private theorem exists_square_eq {z : ℂ} (hz : z.re ≠ 0) (b : Bool) :
    ∃ w : ℂ, square w = z ∧ decide (0 < w.re) = b := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (Complex.I * z) two_pos
  have h1 : square w = z := by
    rw [square, hw, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have h2 : w.re ≠ 0 := fun h => hz <| by rw [← h1, re_square, h, zero_mul, mul_zero]
  by_cases h3 : decide (0 < w.re) = b
  · exact ⟨w, h1, h3⟩
  · refine ⟨-w, (congrArg (-Complex.I * ·) (neg_sq w)).trans h1, ?_⟩
    rcases h2.lt_or_gt with h | h <;> cases b <;> simp_all [h.le]

variable {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : μ, Turnover) Y}
  {j : OpenPartialHomeomorph (ℝ × Y) N} {k : OpenPartialHomeomorph (ℝ × ℝ × Σ _ : μ, Turnover) N}
  {D : Bool × μ → Set Y}

private theorem IsCobordism.isTubed_of_disjoint (h : IsCobordism u j k) (hu : IsPair u)
    (hD : ∀ b s, collarPart u b (0, s) ∉ D b)
    (hD' : Pairwise (Disjoint on fun b => D b ∪ (collarPart u b).target)) :
    IsTubed j D (collarPart u) (tubePart k) := by
  have hs (m : μ) : (tubePart k m).source = univ := by simp [tubePart, summand, h.source_right]
  refine ⟨fun b => by simp [collarPart, summand, hu.source_eq], hD, hD', ?_, hs,
    fun b m t x s hx => ?_, fun m p hp => ?_, ?_, fun m m' hm => disjoint_left.2 fun y hy hy' => ?_⟩
  · rw [h.source_left]
    exact Set.ext fun p => ⟨fun hp b s => hp b.1 ⟨b.2, s⟩, fun hp b s => hp (b, s.1) s.2⟩
  · obtain ⟨w, hw, rfl⟩ := exists_square_eq (z := ⟨x, t⟩) hx b
    have h1 := h.apply_right (w.im, w.re, ⟨m, s⟩) (show (square w).re ≠ 0 from hw ▸ hx)
    rw [planeMap, show toPlane (w.im, w.re, (⟨m, s⟩ : Σ _ : μ, Turnover)) = w from rfl, hw] at h1
    exact mem_of_eq_of_mem h1.symm ((tubePart k m).map_source (x := (w.im, w.re, s))
      (hs m ▸ mem_univ _))
  · have h1 : (square (toPlane p)).re ≠ 0 := fun h1 =>
      h.compl_target.ge ⟨(p.1, p.2.1, ⟨m, p.2.2⟩), h1, rfl⟩ hp
    exact ⟨_, _, _, h1, h.apply_right (p.1, p.2.1, ⟨m, p.2.2⟩) h1⟩
  · rw [h.compl_target]
    rintro _ ⟨p, -, rfl⟩
    exact mem_iUnion.2 ⟨p.2.2.1, (tubePart k _).map_source (x := (p.1, p.2.1, p.2.2.2))
      (hs p.2.2.1 ▸ mem_univ _)⟩
  · obtain ⟨p, hp, rfl⟩ := (tubePart k m).image_source_eq_target.ge hy
    obtain ⟨p', hp', h1⟩ := (tubePart k m').image_source_eq_target.ge hy'
    exact hm (congrArg (fun p => p.2.2.1) (k.injOn hp'.2 hp.2 h1)).symm

variable {c : Bool × μ → ℝ} (hD : AreCollared D (collarPart u) c)
include hD

omit [TopologicalSpace N] in
private theorem notMem_ball (b : Bool × μ) (s : Turnover) : collarPart u b (0, s) ∉ D b := by
  intro h
  have h1 := (hD.mem_iff b (0, s)).1 h
  rw [mul_zero] at h1
  exact h1.false

/-- **The standard cobordism** of two collars of a disjoint union of two-spheres with three cone
points consists of tubes and of a product with the line. -/
theorem IsCobordism.isTubed (h : IsCobordism u j k) (hu : IsPair u) :
    IsTubed j D (collarPart u) (tubePart k) :=
  h.isTubed_of_disjoint hu (notMem_ball hD) hD.disjoint

/-- **The cobordism back** from the crossing to the given orbifold consists of the same parts. -/
theorem IsCobordism.isTubed_reverse {Y' : Type*} [TopologicalSpace Y']
    {v : Bool → OpenPartialHomeomorph (ℝ × Σ _ : μ, Turnover) Y'} {Ψ : Y ≃ Y'}
    {j : OpenPartialHomeomorph (ℝ × Y') N} (h : IsCobordism v j k) (hu : IsPair u) (hv : IsPair v)
    (h0 : ∀ b x s, x ≤ 0 → Ψ (u b (x, s)) = v b (x, s))
    (h1 : ∀ b x s, 0 < x → Ψ (u b (x, s)) = v (!b) (x, s)) {ψ : OpenPartialHomeomorph Y Y'}
    (hψ : ψ.source = {y | ∀ b s, u b (0, s) ≠ y}) (hψΨ : ∀ y ∈ ψ.source, ψ y = Ψ y) :
    IsTubed (((OpenPartialHomeomorph.refl ℝ).prod ψ).trans j) D (collarPart u) (tubePart k) := by
  have h2 := h.isTubed_of_disjoint (D := fun _ => ∅) hv (fun _ _ h => h) fun b b' hb => by
    rw [onFun, empty_union, empty_union]
    refine disjoint_left.2 fun y hy hy' => hb ?_
    obtain ⟨p, hp, rfl⟩ := (collarPart v b).image_source_eq_target.ge hy
    obtain ⟨p', hp', h2⟩ := (collarPart v b').image_source_eq_target.ge hy'
    obtain ⟨h3, h4⟩ := hv.apply_eq_iff.1 h2
    exact Prod.ext h3.symm (congrArg (fun p => p.2.1) h4).symm
  have hψu (b : Bool) {x : ℝ} (hx : x ≠ 0) (s : Σ _ : μ, Turnover) : u b (x, s) ∈ ψ.source :=
    hψ.ge fun b' s' h3 => hx (congrArg Prod.fst (hu.apply_eq_iff.1 h3).2).symm
  -- the collars of the crossing
  have hψv (b : Bool) {x : ℝ} (hx : x ≠ 0) (s : Σ _ : μ, Turnover) :
      ψ (u b (x, s)) = v (if x < 0 then b else !b) (x, s) := by
    refine (hψΨ _ (hψu b hx s)).trans ?_
    split_ifs with h3
    exacts [h0 b x s h3.le, h1 b x s (hx.lt_or_gt.resolve_left h3)]
  have hψt {y : Y'} (hy : ∀ b s, v b (0, s) ≠ y) : y ∈ ψ.target := by
    have h3 : Ψ.symm y ∈ ψ.source := hψ.ge fun b s h3 => hy b s (by
      rw [← h0 b 0 s le_rfl, h3, Ψ.apply_symm_apply])
    exact mem_of_eq_of_mem ((hψΨ _ h3).trans (Ψ.apply_symm_apply y)).symm (ψ.map_source h3)
  refine ⟨hD.source_eq, notMem_ball hD, hD.disjoint, ext fun p => ⟨fun hp b s =>
    hψ.le hp.1.2 b.1 ⟨b.2, s⟩, fun hp => ?_⟩, h2.source_right, fun b m t x s hx => ?_,
    fun m p hp => ?_, fun x hx => h2.compl_target fun h3 => hx ⟨h3, mem_univ _, hψt
      (h.source_left.le (j.map_target h3))⟩, h2.disjoint_tube⟩
  · have h3 : p.2 ∈ ψ.source := hψ.ge fun b s => hp (b, s.1) s.2
    refine ⟨⟨mem_univ _, h3⟩, h.source_left.ge fun b s hs => hψ.le h3 b s (Ψ.injective ?_)⟩
    exact (h0 b 0 s le_rfl).trans (hs.trans (hψΨ _ h3))
  · exact mem_of_eq_of_mem (congrArg (fun y => j (t, y)) (hψv b hx ⟨m, s⟩))
      (h2.mem_target (if x < 0 then b else !b) m t s hx)
  · obtain ⟨b, t, x, hx, h3⟩ := h2.exists_eq m p hp.1
    refine ⟨if x < 0 then b else !b, t, x, hx, h3.trans (congrArg (fun y => j (t, y)) ?_)⟩
    refine ((hψv _ hx ⟨m, p.2.2⟩).trans ?_).symm
    split_ifs
    · rfl
    · exact congrArg (fun b => v b (x, ⟨m, p.2.2⟩)) (Bool.not_not b)

end Join

end FurtherProofs.Orbifold
