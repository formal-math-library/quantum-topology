/-
Maps to the circle which are constant along the cuts of a crosswise gluing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.ConstantAlong
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.CrossGluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Reglued
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Degree

/-!
# Maps which are constant along the cuts

Two manifolds are cut along one surface and glued crosswise.  Maps to the circle which agree off the
cuts are made constant along the collars of the surface, and still agree.

## Main result

* `FurtherProofs.InstantonKnot.IsCrossGluing.exists_constant_along`
-/

open scoped Manifold ContDiff
open Set Topology
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A function on a space which takes the same values on both sides of the cut is continuous on the
space that is glued again. -/
theorem IsReglued.continuous_comp_symm {S Y Z V : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace V] {u : S × ℝ → Y} {v : S × ℝ → Z} {φ : S ≃ₜ S}
    {Ψ : Y ≃ Z} (h : IsReglued u v φ Ψ) {f : Y → V} (hf : Continuous f)
    (hφ : ∀ p, f (u (φ p, 0)) = f (u (p, 0))) : Continuous (f ∘ Ψ.symm) := by
  classical
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ range fun p => v (p, 0)
  · obtain ⟨p, rfl⟩ := hz
    have h1 : (f ∘ Ψ.symm) ∘ v = fun a => if a.2 ≤ 0 then f (u a) else f (u (φ.symm a.1, a.2)) := by
      funext ⟨p, t⟩
      simp only [Function.comp_apply]
      split_ifs with ht
      · rw [← h.apply_of_nonpos p t ht, Ψ.symm_apply_apply]
      · have h2 := h.apply_of_pos (φ.symm p) t (not_le.1 ht)
        rw [φ.apply_symm_apply] at h2
        rw [← h2, Ψ.symm_apply_apply]
    have hu := h.isOpenEmbedding_source.continuous
    rw [← h.isOpenEmbedding_target.continuousAt_iff, h1]
    refine (Continuous.if_le (hf.comp hu) (hf.comp (hu.comp (by fun_prop))) continuous_snd
      continuous_const ?_).continuousAt
    rintro ⟨p, t⟩ (rfl : t = 0)
    simpa using hφ (φ.symm p)
  · exact hf.continuousAt.comp (h.continuousAt_symm z hz)

/-- Maps to the circle may be made constant along a connected collar, by a function that vanishes at
the middle. -/
private theorem exists_logarithm {Y S : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y] [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [CompactSpace S] [PreconnectedSpace S]
    {j : S × ℝ → Y} (hj : IsOpenEmbedding j)
    (hj' : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j) {θ : Y → ℂ} (hθ : IsCircleMap θ)
    {c : ℝ} (hc : 0 ≤ c) : ∃ (g : Y → ℂ) (l : Y → ℝ), IsCircleMap g ∧ Continuous l ∧
      (∀ y, g y = θ y * Complex.exp (l y * Complex.I)) ∧ (∀ p, l (j (p, 0)) = 0) ∧
        ∀ p x, |x| ≤ c → g (j (p, x)) = θ (j (p, 0)) := by
  obtain ⟨g, hg, ⟨l, hl, hgl⟩, hgj, -⟩ := Join.exists_constant_along hj hj' hθ c
  have hl := continuousOn_univ.1 hl
  have h1 (p : S) : Complex.exp (l (j (p, 0)) * Complex.I) = 1 :=
    (mul_eq_left₀ (norm_ne_zero_iff.1 ((hθ.norm_eq_one _).trans_ne one_ne_zero))).1
      ((hgl _ trivial).symm.trans (hgj p 0 (by simpa)))
  obtain ⟨k, hk⟩ := PropertyP.exists_int_eq_add (α := fun p => l (j (p, 0)) / (2 * Real.pi))
    (β := fun _ => 0) ((hl.comp (hj.continuous.comp (by fun_prop))).div_const _) continuous_const
      fun p => by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          mul_div_cancel₀ _ Real.two_pi_pos.ne', h1]
        simp
  refine ⟨g, fun y => l y - k * (2 * Real.pi), hg, hl.sub continuous_const, fun y => ?_,
    fun p => ?_, hgj⟩
  · rw [hgl y trivial, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    push_cast
    rw [mul_assoc (k : ℂ), Complex.exp_int_mul_two_pi_mul_I, div_one]
  · have h2 := hk p
    rw [zero_add, div_eq_iff Real.two_pi_pos.ne'] at h2
    exact sub_eq_zero.2 h2

variable {S Y₁ Y₂ Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [ConnectedSpace S]
  [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁]
  [T2Space Y₁]
  [TopologicalSpace Y₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂] [IsManifold (𝓡 3) ∞ Y₂]
  [T2Space Y₂]
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {o₁ : Manifold.Orientation (𝓡 3) Y₁} {o₂ : Manifold.Orientation (𝓡 3) Y₂}
  {o : Manifold.Orientation (𝓡 3) Z} {u₁ : S × ℝ → Y₁} {u₂ : S × ℝ → Y₂} {v₁ v₂ : S × ℝ → Z}
  {Ψ : Y₁ ⊕ Y₂ ≃ Z}

/-- **Maps which agree off the cuts** are homotopic to maps which agree and are constant along the
collars. -/
theorem IsCrossGluing.exists_constant_along (h : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ)
    {θ₁ : Y₁ → ℂ} {θ₂ : Y₂ → ℂ} {θ : Z → ℂ} (h₁ : IsCircleMap θ₁) (h₂ : IsCircleMap θ₂)
    (h₀ : IsCircleMap θ) (hθ₁ : ∀ y ∉ range fun p => u₁ (p, 0), θ (Ψ (.inl y)) = θ₁ y)
    (hθ₂ : ∀ y ∉ range fun p => u₂ (p, 0), θ (Ψ (.inr y)) = θ₂ y) (c : ℝ) :
    ∃ (κ : Y₁ ⊕ Y₂ → ℂ) (p : S → ℂ), IsCircleMap κ ∧ IsCircleMap (κ ∘ Ψ.symm) ∧
      (∀ s x, |x| ≤ c → κ (.inl (u₁ (s, x))) = p s ∧ κ (.inr (u₂ (s, x))) = p s) ∧
      SameClassOn univ θ₁ (fun y => κ (.inl y)) ∧ SameClassOn univ θ₂ (fun y => κ (.inr y)) ∧
      SameClassOn univ θ (κ ∘ Ψ.symm) := by
  obtain ⟨oS, hX⟩ := h.exists_isCrossing
  -- at the middles the maps agree as well
  let u : (S ⊕ S) × ℝ → Y₁ ⊕ Y₂ := fun q =>
    Sum.map (fun p => u₁ (p, q.2)) (fun p => u₂ (p, q.2)) q.1
  let v : (S ⊕ S) × ℝ → Z := fun q => Sum.elim (fun p => v₁ (p, q.2)) (fun p => v₂ (p, q.2)) q.1
  have hu (q : S ⊕ S) : Continuous fun t : ℝ => Sum.elim θ₁ θ₂ (u (q, t)) :=
    (h₁.contMDiff.continuous.sumElim h₂.contMDiff.continuous).comp
      (hX.isReglued.isOpenEmbedding_source.continuous.comp (by fun_prop))
  have hv (q : S ⊕ S) : Continuous fun t : ℝ => θ (v (q, t)) :=
    h₀.contMDiff.continuous.comp
      (hX.isReglued.isOpenEmbedding_target.continuous.comp (by fun_prop))
  have h3 (x) (hx : x ∉ range fun q => u (q, 0)) : θ (Ψ x) = Sum.elim θ₁ θ₂ x := by
    rcases x with y | y
    · exact hθ₁ y fun ⟨p, hp⟩ => hx ⟨.inl p, congrArg Sum.inl hp⟩
    · exact hθ₂ y fun ⟨p, hp⟩ => hx ⟨.inr p, congrArg Sum.inr hp⟩
  have h4 (q : S ⊕ S) : θ (v (q, 0)) = Sum.elim θ₁ θ₂ (u (q, 0)) := by
    refine EqOn.closure (s := Iio 0) (fun t ht => ?_) (hv q) (hu q)
      (closure_Iio (0 : ℝ) ▸ self_mem_Iic)
    rw [← h3 _ (hX.notMem_range ht.ne)]
    exact congrArg θ (hX.isReglued.apply_of_nonpos q t ht.le).symm
  have h5 (q : S ⊕ S) : θ (v (q.swap, 0)) = Sum.elim θ₁ θ₂ (u (q, 0)) := by
    refine EqOn.closure (s := Ioi 0) (fun t ht => ?_) (hv q.swap) (hu q)
      (closure_Ioi (0 : ℝ) ▸ self_mem_Ici)
    rw [← h3 _ (hX.notMem_range ht.ne')]
    exact congrArg θ (hX.isReglued.apply_of_pos q t ht).symm
  have h6 (s : S) : θ₂ (u₂ (s, 0)) = θ₁ (u₁ (s, 0)) := (h5 (.inr s)).symm.trans (h4 (.inl s))
  have h7 (x) : θ (Ψ x) = Sum.elim θ₁ θ₂ x := by
    by_cases hx : x ∈ range fun q => u (q, 0)
    · obtain ⟨q, rfl⟩ := hx
      exact (congrArg θ (hX.isReglued.apply_of_nonpos q 0 le_rfl)).trans (h4 q)
    · exact h3 x hx
  -- the maps which are constant along the collars
  have hc : 0 < max c 1 := lt_max_of_lt_right one_pos
  obtain ⟨g₁, l₁, hg₁, hl₁, hgl₁, h01, hc₁⟩ :=
    exists_logarithm h.isOpenEmbedding_left h.isLocalDiffeomorph_left h₁ hc.le
  obtain ⟨g₂, l₂, hg₂, hl₂, hgl₂, h02, hc₂⟩ :=
    exists_logarithm h.isOpenEmbedding_right h.isLocalDiffeomorph_right h₂ hc.le
  have hgc (s x) (hx : |x| ≤ max c 1) :
      g₁ (u₁ (s, x)) = θ₁ (u₁ (s, 0)) ∧ g₂ (u₂ (s, x)) = θ₁ (u₁ (s, 0)) :=
    ⟨hc₁ s x hx, (hc₂ s x hx).trans (h6 s)⟩
  have hg := hg₁.contMDiff.sumElim hg₂.contMDiff
  have hn (x) : ‖Sum.elim g₁ g₂ x‖ = 1 := x.rec hg₁.norm_eq_one hg₂.norm_eq_one
  have hl := hX.isReglued.continuous_comp_symm (hl₁.sumElim hl₂) fun q => by
    rcases q with s | s
    exacts [(h02 s).trans (h01 s).symm, (h01 s).trans (h02 s).symm]
  refine ⟨Sum.elim g₁ g₂, fun s => θ₁ (u₁ (s, 0)), ⟨hg, hn⟩,
    ⟨(hX.contMDiff_comp_symm hg hc hgc).1, fun z => hn _⟩,
    fun s x hx => hgc s x (hx.trans (le_max_left _ _)), ⟨l₁, hl₁.continuousOn, fun y _ => hgl₁ y⟩,
    ⟨l₂, hl₂.continuousOn, fun y _ => hgl₂ y⟩, ⟨_, hl.continuousOn, fun z _ => ?_⟩⟩
  obtain ⟨y | y, rfl⟩ := Ψ.surjective z
  · simpa [h7] using hgl₁ y
  · simpa [h7] using hgl₂ y

end FurtherProofs.InstantonKnot
