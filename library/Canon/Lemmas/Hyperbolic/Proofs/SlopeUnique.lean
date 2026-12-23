/-
Every closed curve on a torus of the boundary of a compact hyperbolic 3-manifold has one slope.
-/
import Canon.Hyperbolic.CurveClass
import Canon.Lemmas.Hyperbolic.CurveLift
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.CuspSlope
import Canon.Lemmas.MarkedSurface.TorusLoop.Classify
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.CollarInterior

/-!
# The slope of a closed curve exists and is unique

A compact 3-manifold with boundary is pushed into its interior along a collar of the boundary. So
closed curves of the interior that are freely homotopic in the manifold are so in the interior, and
the covering transformations which a closed curve represents are conjugate. Conjugate elements of
the group of a cusp are equal, since an element that conjugates them keeps the horoball.

* `Hyperbolic.CompleteStructure.IsCuspGenerators.eq_of_mul_eq_mul`: conjugate elements of the group
  of a cusp are equal.
* `Hyperbolic.CompleteStructure.HasSlope.iff_represents_of_compactSpace`: a closed curve on the
  boundary torus has slope `(p, q)` exactly when it represents the covering transformation
  `m ^ p * l ^ q`.
* `Hyperbolic.CompleteStructure.HasSlope.existsUnique`: it has exactly one slope.
-/

open Set
open scoped Manifold unitInterval

noncomputable section

namespace Hyperbolic.CompleteStructure

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] {S : CompleteStructure X}
  {m l : S.Γ}

/-- Conjugate elements of the group of a cusp are equal: an element of `Γ` that conjugates a
translation of the cusp to another one maps high points of the horoball into the horoball, so it
is a translation itself. -/
theorem IsCuspGenerators.eq_of_mul_eq_mul (h : S.IsCuspGenerators m l) {p q p' q' : ℤ}
    {δ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hδ : δ ∈ S.Γ)
    (heq : ((m ^ p * l ^ q : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) * δ =
      δ * ((m ^ p' * l ^ q' : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace)) : (p, q) = (p', q') := by
  obtain ⟨g, a, b, hab, hm, hl, hsep⟩ := h
  have h1 := zpow_mul_zpow_apply_smul hm hl p q
  have h2 := zpow_mul_zpow_apply_smul hm hl p' q'
  have hinj (e : (p : ℂ) * a + q * b = p' * a + q' * b) : (p, q) = (p', q') := by
    have := LinearIndependent.pair_iff.1 hab (p - p') (q - q') (by
      simp only [Complex.real_smul]
      push_cast
      linear_combination e)
    exact Prod.ext (by exact_mod_cast sub_eq_zero.1 this.1) (by exact_mod_cast sub_eq_zero.1 this.2)
  have hψ := norm_mul_t_eq_of_conj_translation (ψ := fun x => g⁻¹ • δ (g • x))
    (fun x y => by simp only [dist_smul, δ.dist_eq]) (w := p * a + q * b) (w' := p' * a + q' * b)
    fun x => by
      have e := h1 (g⁻¹ • δ (g • x))
      rw [smul_inv_smul] at e
      have e' : δ (g • UpperHalfSpace.shift (p' * a + q' * b) x) =
          g • UpperHalfSpace.shift (p * a + q * b) (g⁻¹ • δ (g • x)) := by
        rw [← h2, ← e]
        exact (congrFun (congrArg DFunLike.coe heq) (g • x)).symm
      exact (congrArg (g⁻¹ • ·) e').trans (inv_smul_smul g _)
  obtain hw | hw := eq_or_ne ((p : ℂ) * a + q * b) 0
  · have h0 := hψ (UpperHalfSpace.mk 0 1 one_pos)
    rw [hw, norm_zero, zero_mul, eq_comm, mul_eq_zero, norm_eq_zero] at h0
    exact hinj (hw.trans (h0.resolve_right (UpperHalfSpace.t_pos _).ne').symm)
  have hw0 := norm_pos_iff.2 hw
  set T : ℝ := 1 + ‖(p' : ℂ) * a + q' * b‖ / ‖(p : ℂ) * a + q * b‖ + 1 with hT
  have hT1 : 1 < T := by
    have := div_nonneg (norm_nonneg ((p' : ℂ) * a + q' * b)) hw0.le
    linarith
  have hT0 := one_pos.trans hT1
  set x : UpperHalfSpace := UpperHalfSpace.mk 0 T hT0
  have hx := hψ x
  have hψx : 1 < (g⁻¹ • δ (g • x)).t := by
    by_contra hle
    have e : ‖(p : ℂ) * a + q * b‖ * T =
        2 * ‖(p : ℂ) * a + q * b‖ + ‖(p' : ℂ) * a + q' * b‖ := by
      rw [hT]
      field_simp
      ring
    have := mul_le_of_le_one_right (norm_nonneg ((p' : ℂ) * a + q' * b)) (not_lt.1 hle)
    have hx' : ‖(p : ℂ) * a + q * b‖ * T = _ := hx
    linarith
  obtain ⟨u, hu⟩ := exists_shift_of_mem_closure hm hl (hsep δ hδ
    ⟨δ (g • x), ⟨g • x, ⟨x, hT1, rfl⟩, rfl⟩, _, hψx, smul_inv_smul g _⟩)
  have hγ := mul_right_cancel (heq.trans (commute_of_shift hu h2))
  have e := (h1 x).symm.trans ((congrFun (congrArg DFunLike.coe hγ) (g • x)).trans (h2 x))
  have hz := congrArg UpperHalfSpace.z (smul_left_cancel g e)
  exact hinj (by simpa [UpperHalfSpace.shift] using hz)

variable {ι : X → N} {c c₀ : Circle → N} {p₀ q₀ : ℤ}

/-- Let the space `N` deform into `X`, by a map `r` to `X` whose restriction to `X` is homotopic to
the identity. If a closed curve `c` of `N` represents `γ`, then `r ∘ c` is freely homotopic in `X`
to a closed curve that `γ` moves. -/
theorem Represents.exists_homotopy {γ : S.Γ} (h : S.Represents ι c γ) (hι : Topology.IsEmbedding ι)
    (r : C(N, X)) (K : C(X × I, X)) (hK0 : ∀ x, K (x, 0) = r (ι x)) (hK1 : ∀ x, K (x, 1) = x) :
    ∃ (ρ : ℝ → UpperHalfSpace) (H : C(Circle × I, X)), Continuous ρ ∧
      (∀ s, ρ (s + 1) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ρ s)) ∧
      (∀ u, H (u, 0) = r (c u)) ∧
      ∀ s : ℝ, H (Circle.exp (2 * Real.pi * s), 1) = S.proj (ρ s) := by
  obtain ⟨ρ, G, hρ, hργ, hG0, hG1⟩ := S.represents_iff_exists_equivariant.1 h
  have hf : ∀ u, ∃ x, ι x = G (u, 1) := fun u => by
    obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq u
    exact ⟨_, (hG1 s).symm⟩
  choose f hf using hf
  have hfc : Continuous f := hι.isInducing.continuous_iff.2 (by
    rw [show ι ∘ f = fun u => G (u, 1) from funext hf]
    fun_prop)
  let F₁ : ContinuousMap.Homotopy (⟨fun u => r (G (u, 0)), by fun_prop⟩ : C(Circle, X))
      ⟨fun u => r (ι (f u)), r.continuous.comp (hι.continuous.comp hfc)⟩ :=
    ⟨⟨fun w => r (G (w.2, w.1)), by fun_prop⟩, fun _ => rfl, fun u => congrArg r (hf u).symm⟩
  let F₂ : ContinuousMap.Homotopy (⟨fun u => r (ι (f u)), r.continuous.comp
      (hι.continuous.comp hfc)⟩ : C(Circle, X)) ⟨f, hfc⟩ :=
    ⟨⟨fun w => K (f w.2, w.1), by fun_prop⟩, fun u => hK0 _, fun u => hK1 _⟩
  refine ⟨ρ, ⟨fun w => (F₁.trans F₂) (w.2, w.1), by fun_prop⟩, hρ, hργ, fun u => ?_, fun s => ?_⟩
  · exact ((F₁.trans F₂).apply_zero u).trans (congrArg r (hG0 u))
  · exact ((F₁.trans F₂).apply_one _).trans (hι.injective ((hf _).trans (hG1 s)))

variable [ChartedSpace (EuclideanHalfSpace 3) N]

/-- A compact 3-manifold `N` with interior `X` deforms into `X`: some map `r` to `X` restricts on
`X` to a map homotopic to the identity. -/
theorem exists_homotopy_leftInverse [CompactSpace N] (hN : TopManifold.IsTopologicalManifold 3 N)
    (hι : Topology.IsEmbedding ι) (hr : range ι = (𝓡∂ 3).interior N) :
    ∃ (r : C(N, X)) (K : C(X × I, X)), (∀ x, K (x, 0) = r (ι x)) ∧ ∀ x, K (x, 1) = x := by
  obtain ⟨G, hG0, hG1, hG⟩ := TopManifold.exists_push_off_boundary hN
  have hmem {y : N} : y ∉ TopManifold.boundary 3 N ↔ y ∈ range ι := by
    rw [hr, TopManifold.boundary_eq_modelBoundary, ← ModelWithCorners.compl_boundary, mem_compl_iff]
  refine ⟨⟨fun y => hι.toHomeomorph.symm ⟨G (y, 1), hmem.1 (hG1 y)⟩,
      hι.toHomeomorph.symm.continuous.comp (by fun_prop)⟩,
    ⟨fun z => hι.toHomeomorph.symm ⟨G (ι z.1, σ z.2), hmem.1 (hG _ (hmem.2 ⟨z.1, rfl⟩) _)⟩,
      hι.toHomeomorph.symm.continuous.comp
        (Continuous.subtype_mk (by have := hι.continuous; fun_prop) _)⟩, fun x => ?_, fun x => ?_⟩
  · simp
  · refine hι.toHomeomorph.symm_apply_eq.2 (Subtype.ext ?_)
    simp [hG0]

namespace HasSlope

/-- If a closed curve of a compact 3-manifold represents two elements of the group of a cusp of its
interior, these are equal. -/
theorem eq_of_represents [CompactSpace N] (h₀ : S.HasSlope ι c₀ m l p₀ q₀) {s t : ℤ × ℤ}
    (hs : S.Represents ι c (m ^ s.1 * l ^ s.2)) (ht : S.Represents ι c (m ^ t.1 * l ^ t.2)) :
    s = t := by
  obtain ⟨hN, hι, hr, hg, -⟩ := h₀
  obtain ⟨r, K, hK0, hK1⟩ := exists_homotopy_leftInverse hN hι hr
  obtain ⟨ρ, H, hρ, hργ, hH0, hH1⟩ := hs.exists_homotopy hι r K hK0 hK1
  obtain ⟨ρ', H', hρ', hργ', hH0', hH1'⟩ := ht.exists_homotopy hι r K hK0 hK1
  obtain ⟨δ, hδ, heq⟩ := S.exists_mem_mul_eq_mul_of_homotopy hρ hρ' (Subtype.prop _)
    (Subtype.prop _) hργ hργ' H H' (fun u => (hH0 u).trans (hH0' u).symm) hH1 hH1'
  exact hg.eq_of_mul_eq_mul hδ heq

/-- **Every closed curve on the torus has exactly one slope.** Let the compact 3-manifold `N` have
interior `X`, and let some closed curve on a boundary torus have a slope with respect to `m` and
`l`. Then every closed curve on this torus has a slope `(p, q)`, and only one. -/
theorem existsUnique [CompactSpace N] (h₀ : S.HasSlope ι c₀ m l p₀ q₀) (hc : Continuous c)
    (hcT : range c ⊆ connectedComponentIn ((𝓡∂ 3).boundary N) (c₀ 1)) :
    ∃! s : ℤ × ℤ, S.HasSlope ι c m l s.1 s.2 := by
  obtain ⟨h1, h2, h3, h4, f, hf, hT, hr, -⟩ := id h₀
  rw [← hT] at hcT
  have hmem : c 1 ∈ connectedComponentIn ((𝓡∂ 3).boundary N) (c₀ 1) :=
    hT ▸ hcT (mem_range_self 1)
  let k : C(Circle, Circle × Circle) :=
    ⟨fun w => hf.toHomeomorph.symm ⟨c w, hcT (mem_range_self w)⟩,
      hf.toHomeomorph.symm.continuous.comp (hc.subtype_mk _)⟩
  have hs : S.HasSlope ι c m l (Torus.loopClass k 0) (Torus.loopClass k 1) :=
    ⟨h1, h2, h3, h4, f, hf, hT.trans (connectedComponentIn_eq hmem), hr, k,
      fun w => congrArg Subtype.val
        (hf.toHomeomorph.apply_symm_apply ⟨c w, hcT (mem_range_self w)⟩),
      Torus.homotopic_powerLoop_iff.2 (by ext i; fin_cases i <;> rfl)⟩
  exact ⟨(_, _), hs, fun t ht => h₀.eq_of_represents ht.represents hs.represents⟩

/-- **Slopes are classes in the fundamental group.** Let the compact 3-manifold `N` have interior
`X`. On a boundary torus that has a slope with respect to `m` and `l`, a closed curve has slope
`(p, q)` exactly when it represents the covering transformation `m ^ p * l ^ q`. -/
theorem iff_represents_of_compactSpace [CompactSpace N] (h₀ : S.HasSlope ι c₀ m l p₀ q₀)
    (hc : Continuous c) (hcT : range c ⊆ connectedComponentIn ((𝓡∂ 3).boundary N) (c₀ 1))
    {p q : ℤ} :
    S.HasSlope ι c m l p q ↔ S.Represents ι c (m ^ p * l ^ q) := by
  refine ⟨HasSlope.represents, fun h => ?_⟩
  obtain ⟨s, hs, -⟩ := h₀.existsUnique hc hcT
  cases h₀.eq_of_represents (s := s) (t := (p, q)) hs.represents h
  exact hs

end HasSlope

end Hyperbolic.CompleteStructure
