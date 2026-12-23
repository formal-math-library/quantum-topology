/-
A surgery along solid tori is one along their images under a diffeomorphism of the manifold.
-/
import Canon.Lemmas.Clasper.AtlasCompare
import Canon.Lemmas.Clasper.FramedSurgeryResult
import Canon.Lemmas.Clasper.SurgeryPush

/-!
# Moving the solid tori of a surgery

Let a map `f : M → N` present `N` as the result of the surgery on `M` along framed solid tori
`κ`.  An orientation-preserving diffeomorphism `Φ` of `M` carries the solid tori to others, up to
their numbering and direction, and `f ∘ Φ⁻¹` presents `N` as the result of the surgery along
those.

## Main results

* `FurtherTheory.NullMove.isFramedSurgery_transfer`: the statement.
-/

open scoped Manifold ContDiff Topology
open Set Clasper

namespace FurtherTheory.NullMove

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {ι ι' : Type*} {o : Manifold.Orientation (𝓡 3) M}
  {oN : Manifold.Orientation (𝓡 3) N} {κ : ι → ℝ × ℂ → M} {f : M → N} {ν : ι → ℝ × ℂ → N}

/-- The half turn keeps the core of the solid torus. -/
theorem exists_turn_core (b : Bool) (t : ℝ) : ∃ t' : ℝ, turn b (t, (0 : ℂ)) = (t', 0) := by
  cases b
  · exact ⟨t, rfl⟩
  · exact ⟨-t, by simp [turn, turnOver]⟩

/-- **Moving the solid tori of a surgery** by a diffeomorphism which preserves the orientation. -/
theorem isFramedSurgery_transfer [T2Space M] (h : IsFramedSurgery o κ oN f ν)
    (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (hor : o.Preserves o Φ) (e : ι' ≃ ι) (s : ι' → Bool)
    {κ' : ι' → ℝ × ℂ → M} (hκ' : IsFramedTubes o κ')
    (hκ : ∀ x t (w : ℂ), ‖w‖ < 1 → κ' x (t, w) = Φ (κ (e x) (turn (s x) (t, w)))) :
    IsFramedSurgery o κ' oN (f ∘ Φ.symm) fun x p => ν (e x) (turn (s x) p) := by
  have hC : IsClosed (GraphClasper.tubeCores κ) := h.1.isCompact_tubeCores.isClosed
  obtain ⟨-, hsm, hinj, hfor, hνs, hνo, hνinj, hcore, hcov, hglue⟩ := h
  have hcores : GraphClasper.tubeCores κ' = Φ '' GraphClasper.tubeCores κ := by
    ext y
    simp only [GraphClasper.tubeCores, mem_iUnion, mem_range, mem_image]
    constructor
    · rintro ⟨x, t, rfl⟩
      obtain ⟨t', ht'⟩ := exists_turn_core (s x) t
      exact ⟨_, ⟨e x, t', rfl⟩, by rw [hκ x t 0 (by simp), ht']⟩
    · rintro ⟨_, ⟨x, t, rfl⟩, rfl⟩
      obtain ⟨t', ht'⟩ := exists_turn_core (s (e.symm x)) t
      refine ⟨e.symm x, t', ?_⟩
      rw [hκ _ t' 0 (by simp), ← ht', turn_turn, e.apply_symm_apply]
  have hmem : ∀ y, y ∈ (GraphClasper.tubeCores κ')ᶜ →
      Φ.symm y ∈ (GraphClasper.tubeCores κ)ᶜ := fun y hy hm => by
    rw [hcores] at hy
    exact hy ⟨_, hm, Φ.apply_symm_apply y⟩
  have hmem' : ∀ p, p ∈ (GraphClasper.tubeCores κ)ᶜ → Φ p ∈ (GraphClasper.tubeCores κ')ᶜ := by
    rw [hcores]
    rintro p hp ⟨q, hq, hqp⟩
    exact hp (Φ.injective hqp ▸ hq)
  have himage : (f ∘ Φ.symm) '' (GraphClasper.tubeCores κ')ᶜ =
      f '' (GraphClasper.tubeCores κ)ᶜ := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hmem p hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Φ p, hmem' p hp, congrArg f (Φ.symm_apply_apply p)⟩
  have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  refine ⟨hκ', hsm.comp Φ.symm.contMDiff.contMDiffOn hmem,
    fun y hy z hz hyz => Φ.symm.injective (hinj (hmem y hy) (hmem z hz) hyz), fun y hy => ?_,
    fun x => (hνs (e x)).comp (contDiff_turn (s x)).contMDiff.contMDiffOn
      fun q hq => turn_mem_univ_prod_ball (s x) hq, fun x q hq => ?_, fun x x' q hq q' hq' => ?_,
    fun x t => ?_, ?_, fun x t φ r hr => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hfor _ (hmem y hy))
      (preserves_diffeomorph_symm Φ hor y)
      ((hsm.contMDiffAt (hC.isOpen_compl.mem_nhds (hmem y hy))).mdifferentiableAt (by simp))
      (Φ.symm.contMDiff.mdifferentiableAt (by simp))
  · have hq' := turn_mem_univ_prod_ball (s x) hq
    exact Manifold.Orientation.PreservesAt.comp (hνo _ _ hq') (preservesAt_turn (s x) q)
      (((hνs (e x)).contMDiffAt (hball.mem_nhds hq')).mdifferentiableAt (by simp))
      ((contDiff_turn (s x)).contMDiff.mdifferentiableAt (by simp))
  · refine (hνinj (e x) (e x') _ (turn_mem_univ_prod_ball (s x) hq) _
      (turn_mem_univ_prod_ball (s x') hq')).trans ?_
    rw [e.injective.eq_iff]
    refine and_congr_right fun hx => ?_
    subst hx
    have e5 : ∀ a : ℝ, Complex.exp (((-a : ℝ) : ℂ) * Complex.I) =
        (Complex.exp ((a : ℂ) * Complex.I))⁻¹ := fun a => by
      rw [← Complex.exp_neg]
      congr 1
      push_cast
      ring
    cases hs : s x
    · exact Iff.rfl
    · refine and_congr (starRingEnd ℂ).injective.eq_iff ?_
      show Complex.exp (((-q.1 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((-q'.1 : ℝ) : ℂ) * Complex.I) ↔ _
      rw [e5, e5, inv_inj]
  · obtain ⟨t', ht'⟩ := exists_turn_core (s x) t
    rw [himage]
    show ν (e x) (turn (s x) (t, 0)) ∉ _
    rw [ht']
    exact hcore (e x) t'
  · rw [himage, ← hcov]
    congr 1
    refine (iUnion_congr fun x => ?_).trans
      (e.surjective.iUnion_comp fun i => ν i '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1))
    show (ν (e x) ∘ turn (s x)) '' _ = _
    rw [image_comp, turn_image (fun q hq => turn_mem_univ_prod_ball true hq) (s x)]
  · have hn : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ < 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2
    show f (Φ.symm (κ' x _)) = ν (e x) (turn (s x) _)
    rw [hκ x t _ hn, Φ.symm_apply_apply]
    cases hs : s x
    · exact hglue (e x) t φ r hr
    · have e1 : turn true (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
          (-t, (r : ℂ) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I)) := turnOver_polar t φ r
      have e2 : turn true (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
          (-(-φ), (r : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)) := turnOver_polar (-φ) t r
      rw [e1, e2]
      exact hglue (e x) (-t) (-φ) r hr

end FurtherTheory.NullMove
