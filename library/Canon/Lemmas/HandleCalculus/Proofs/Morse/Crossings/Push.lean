/-
Coordinates near the circles of a system of tubes, and pushes along them.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Tubes

/-!
# Pushes in the coordinates of fixed tubes

A map near a point of a tube has coordinates in the tube.  A displacement `δ` of the coordinates,
weighted by a periodic cut-off of bounded support in the normal plane, gives a smooth family of
maps of the manifold into itself, the pushes.

## Main definitions and results

* `HandleCalculus.Cerf.IsTubes.exists_coord`: smooth maps read in the coordinates of a tube.
* `HandleCalculus.Cerf.IsTubeCutoff`, `push`, `contMDiff_push`.
-/

noncomputable section

open Set Filter Metric Function Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {k : ℕ} {τ : Fin k → ℝ × ℂ → N}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]

/-- A smooth map into the manifold has smooth coordinates near a point which goes into a tube. -/
theorem IsTubes.exists_coord (hτ : IsTubes τ) {G : P → N} {y : P} (hG : ContMDiff J (𝓡 3) ∞ G)
    {a : Fin k} {q : ℝ × ℂ} (h : G y = τ a q) :
    ∃ γ : P → ℝ × ℂ, (∀ᶠ y' in 𝓝 y, ContMDiffAt J (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ γ y') ∧ γ y = q ∧
      ∀ᶠ y' in 𝓝 y, τ a (γ y') = G y' := by
  obtain ⟨Φ, hq, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (J := 𝓡 3) (n := ∞) (f := τ a) (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall (hτ.contMDiff a))
    (hτ.mfderiv_bijective a q)
  have he : τ a q = Φ q := hΦ hq
  have ht : G y ∈ Φ.target := by
    rw [h, he]
    exact Φ.toPartialEquiv.map_source hq
  have hev := hG.continuous.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds ht)
  refine ⟨fun y' => Φ.symm (G y'), ?_, ?_, ?_⟩
  · filter_upwards [hev] with y' hy'
    exact (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy')).comp y' (hG y')
  · show Φ.symm (G y) = q
    rw [h, he]
    exact Φ.toPartialEquiv.left_inv hq
  · filter_upwards [hev] with y' hy'
    exact (hΦ (Φ.toPartialEquiv.map_target hy')).trans (Φ.toPartialEquiv.right_inv hy')

/-- Cut-offs in the coordinates of tubes: smooth, periodic, of bounded support in the normal
planes. -/
structure IsTubeCutoff (χ : Fin k → ℝ × ℂ → ℝ) : Prop where
  /-- The cut-offs are smooth. -/
  contDiff : ∀ a, ContDiff ℝ ∞ (χ a)
  /-- The period is `2π`. -/
  periodic : ∀ a t w, χ a (t + 2 * π, w) = χ a (t, w)
  /-- The support is bounded in the normal plane. -/
  exists_radius : ∃ R, ∀ a q, χ a q ≠ 0 → ‖q.2‖ ≤ R

open Classical in
/-- The point with its coordinates in the tubes displaced by the weighted vector, points outside
the tubes left in place. -/
def push {X : Type*} (τ : Fin k → ℝ × ℂ → X) (χ : Fin k → ℝ × ℂ → ℝ) (δ : ℝ × ℂ) (x : X) : X :=
  if h : ∃ a, ∃ q, τ a q = x then
    τ h.choose (h.choose_spec.choose + χ h.choose h.choose_spec.choose • δ)
  else x

variable {χ : Fin k → ℝ × ℂ → ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- Coordinates of one point in tubes agree up to the period. -/
theorem IsTubes.eq_of_apply_eq (hτ : IsTubes τ) {a b : Fin k} {p q : ℝ × ℂ}
    (h : τ a p = τ b q) : a = b ∧ ∃ n : ℤ, p = (q.1 + n * (2 * π), q.2) := by
  obtain ⟨hab, hw, n, hn⟩ := hτ.injective a b p.1 q.1 p.2 q.2 h
  exact ⟨hab, n, Prod.ext (by linarith) hw⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- On a tube a push displaces the coordinates. -/
theorem push_apply (hτ : IsTubes τ) (hχ : IsTubeCutoff χ) (δ : ℝ × ℂ) (a : Fin k) (q : ℝ × ℂ) :
    push τ χ δ (τ a q) = τ a (q + χ a q • δ) := by
  have h : ∃ b, ∃ p, τ b p = τ a q := ⟨a, q, rfl⟩
  obtain ⟨hb, n, hp⟩ := hτ.eq_of_apply_eq h.choose_spec.choose_spec
  rw [push, dif_pos h]
  obtain ⟨t, w⟩ := q
  rw [hp, hb, apply_add_int (hχ.periodic a) n, Prod.smul_def, Prod.mk_add_mk, Prod.mk_add_mk,
    add_right_comm, apply_add_int (hτ.periodic a) n]

omit [IsManifold (𝓡 3) ∞ N] in
/-- A push by zero is the identity. -/
theorem push_zero (hτ : IsTubes τ) (hχ : IsTubeCutoff χ) (x : N) : push τ χ 0 x = x := by
  by_cases h : ∃ a, ∃ q, τ a q = x
  · obtain ⟨a, q, rfl⟩ := h
    rw [push_apply hτ hχ, smul_zero, add_zero]
  · rw [push, dif_neg h]

variable [T2Space N]

/-- Pushes are smooth in the displacement and the point together. -/
theorem contMDiff_push (hτ : IsTubes τ) (hχ : IsTubeCutoff χ) :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)).prod (𝓡 3)) (𝓡 3) ∞
      fun p : (ℝ × ℂ) × N => push τ χ p.1 p.2 := by
  rintro ⟨δ, x⟩
  by_cases h : ∃ a, ∃ q, τ a q = x
  · obtain ⟨a, q, rfl⟩ := h
    obtain ⟨γ, hγ, -, hev⟩ := hτ.exists_coord (J := (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)).prod (𝓡 3))
      (G := fun p : (ℝ × ℂ) × N => p.2) (y := (δ, τ a q)) contMDiff_snd rfl
    replace hγ := hγ.self_of_nhds
    have hχm : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : (ℝ × ℂ) × N => χ a (γ p)) (δ, τ a q) := by
      refine ContMDiffAt.comp (g := χ a) (δ, τ a q) ?_ hγ
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact ((hχ.contDiff a).contMDiff _)
    refine (((hτ.contMDiff a) _).comp (δ, τ a q)
      ((hγ.fst.add (hχm.smul contMDiffAt_fst.fst)).prodMk
        (hγ.snd.add (hχm.smul contMDiffAt_fst.snd)))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with p hp
    show push τ χ p.1 p.2 = _
    rw [← hp, push_apply hτ hχ]
    rfl
  · obtain ⟨R, hR⟩ := hχ.exists_radius
    set C := ⋃ a, τ a '' (Icc (0 : ℝ) (2 * π) ×ˢ closedBall (0 : ℂ) R)
    have hC : IsClosed C := isClosed_iUnion_of_finite fun a =>
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).image (hτ.contMDiff a).continuous).isClosed
    have hx : x ∉ C := fun hx => by
      obtain ⟨a, q, -, hq⟩ := mem_iUnion.1 hx
      exact h ⟨a, q, hq⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(hC.isOpen_compl.preimage continuous_snd).mem_nhds
      (show (δ, x) ∈ Prod.snd ⁻¹' Cᶜ from hx)] with p hp
    by_cases h' : ∃ a, ∃ q, τ a q = p.2
    · obtain ⟨a, q, hq⟩ := h'
      rw [← hq, push_apply hτ hχ]
      by_cases h0 : χ a q = 0
      · rw [h0, zero_smul, add_zero]
      · obtain ⟨n, hn⟩ := exists_add_int_mem_Icc q.1
        refine absurd (mem_iUnion.2 ⟨a, mem_image_of_mem (τ a)
          (mk_mem_prod hn (mem_closedBall_zero_iff.2 (hR a q h0)))⟩ : τ a (_, q.2) ∈ C) ?_
        rw [apply_add_int (hτ.periodic a), Prod.mk.eta, hq]
        exact hp
    · rw [push, dif_neg h']

/-- A family pushed by a varying displacement is smooth. -/
theorem contMDiff_push_comp (hτ : IsTubes τ) (hχ : IsTubeCutoff χ) {δ : P → ℝ × ℂ} {G : P → N}
    (hδ : ContMDiff J (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ δ) (hG : ContMDiff J (𝓡 3) ∞ G) :
    ContMDiff J (𝓡 3) ∞ fun p => push τ χ (δ p) (G p) :=
  (contMDiff_push hτ hχ).comp (hδ.prodMk hG)

end HandleCalculus.Cerf

end
