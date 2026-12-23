import Canon.Lemmas.Knot.TubeSlab
import Canon.Lemmas.FundamentalGroup.OpenCover
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The complement of a point of the core of a tube

Let `T : Knot.Tube L` be a tubular neighbourhood of a link in a Hausdorff 3-manifold `M`, and
let `x = T i (0, 0)` be a point of the core of its `i`-th solid torus.  The manifold is the union
of the complement of `x` and the slab `T i ((-π, π) × ℂ)`, which is contractible, and the two
meet in the slab with one point removed, which is path-connected.  So `M` is simply connected as
soon as the complement of `x` is.

## Main results

* `Knot.Tube.isPathConnected_slab_diff_singleton`: a slab `(a, b) × ℂ` with a point of its axis
  removed is path-connected.
* `Knot.Tube.simplyConnectedSpace_of_compl_core_point`: if the complement of a point of the core
  is simply connected, so is the manifold.
-/

open scoped Manifold
open Set Topology

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A slab `(a, b) × ℂ` with the point `(c, 0)` removed is path-connected. -/
theorem isPathConnected_slab_diff_singleton {a b c : ℝ} (hac : a < c) (hcb : c < b) :
    IsPathConnected ((Ioo a b ×ˢ (univ : Set ℂ)) \ {(c, 0)}) := by
  have h0 : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0
  have h1 : IsPathConnected (Ioo a b ×ˢ ({0}ᶜ : Set ℂ)) :=
    ((convex_Ioo a b).isPathConnected (nonempty_Ioo.2 (hac.trans hcb))).prod h0
  have h2 : IsPathConnected (Ioo a c ×ˢ (univ : Set ℂ)) :=
    ((convex_Ioo a c).prod convex_univ).isPathConnected
      ⟨((a + c) / 2, 1), ⟨by linarith, by linarith⟩, trivial⟩
  have h3 : IsPathConnected (Ioo c b ×ˢ (univ : Set ℂ)) :=
    ((convex_Ioo c b).prod convex_univ).isPathConnected
      ⟨((c + b) / 2, 1), ⟨by linarith, by linarith⟩, trivial⟩
  have h12 := h1.union h2 ⟨((a + c) / 2, 1), ⟨⟨by linarith, by linarith⟩, one_ne_zero⟩,
    ⟨by linarith, by linarith⟩, trivial⟩
  have h123 := h12.union h3 ⟨((c + b) / 2, 1),
    Or.inl ⟨⟨by linarith, by linarith⟩, one_ne_zero⟩, ⟨by linarith, by linarith⟩, trivial⟩
  convert h123 using 1
  ext ⟨t, w⟩
  simp only [mem_sdiff, mem_prod, mem_Ioo, mem_univ, and_true, mem_singleton_iff, Prod.mk.injEq,
    not_and, mem_union, mem_compl_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    by_cases hw : w = 0
    · rcases lt_trichotomy t c with h | h | h
      · exact Or.inl (Or.inr ⟨h₁, h⟩)
      · exact absurd hw (h₃ h)
      · exact Or.inr ⟨h, h₂⟩
    · exact Or.inl (Or.inl ⟨⟨h₁, h₂⟩, hw⟩)
  · rintro ((⟨⟨h₁, h₂⟩, hw⟩ | ⟨h₁, h₂⟩) | ⟨h₁, h₂⟩)
    · exact ⟨⟨h₁, h₂⟩, fun _ => hw⟩
    · exact ⟨⟨h₁, h₂.trans hcb⟩, fun h => absurd h h₂.ne⟩
    · exact ⟨⟨hac.trans h₁, h₂⟩, fun h => absurd h h₁.ne'⟩

/-- If the complement of a point of the core of a solid torus of a tube is simply connected, so
is the manifold: it is the union of that complement and a slab of the solid torus, which is
contractible, and the two meet in the slab with a point removed. -/
theorem simplyConnectedSpace_of_compl_core_point [T2Space M] (T : Tube L) (i : Fin n)
    (h : SimplyConnectedSpace ↥({T i (0, 0)}ᶜ : Set M)) : SimplyConnectedSpace M := by
  have hpi := Real.pi_pos
  set D : Set (ℝ × ℂ) := Ioo (-Real.pi) Real.pi ×ˢ (univ : Set ℂ) with hD
  have hDo : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have h0D : ((0 : ℝ), (0 : ℂ)) ∈ D := ⟨⟨by linarith, by linarith⟩, trivial⟩
  have hab : Real.pi - -Real.pi ≤ 2 * Real.pi := by linarith
  have hB : IsSimplyConnected (T i '' D) := by
    have : ContractibleSpace ↥D :=
      ((convex_Ioo (-Real.pi) Real.pi).prod convex_univ).contractibleSpace ⟨_, h0D⟩
    exact (T.imageHomeomorph i hab hDo subset_rfl).symm.toHomotopyEquiv.simplyConnectedSpace
  refine SimplyConnectedSpace.of_isOpen_union isOpen_compl_singleton (T.isOpenMap i D hDo) ?_ h hB
    ?_
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x = T i (0, 0)
    · exact Or.inr ⟨_, h0D, hx.symm⟩
    · exact Or.inl hx
  · have himg : ({T i (0, 0)}ᶜ : Set M) ∩ T i '' D = T i '' (D \ {(0, 0)}) := by
      ext x
      constructor
      · rintro ⟨hx, p, hp, rfl⟩
        exact ⟨p, ⟨hp, fun hp0 => hx (by rw [mem_singleton_iff.1 hp0]; rfl)⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
        exact ⟨fun hx => hp0 (T.injOn_Ioo_prod i hab hp h0D hx), p, hp, rfl⟩
    rw [himg]
    exact (isPathConnected_slab_diff_singleton (by linarith) (by linarith)).image (T.continuous i)

end Knot.Tube
