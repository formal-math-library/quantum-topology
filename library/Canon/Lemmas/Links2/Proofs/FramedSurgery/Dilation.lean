/-
Surgery on links of the product of circle and sphere: the proofs and the official relation.
-/
import Canon.Lemmas.Links2.Proofs.FramedSurgery.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DipoleExchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence

/-!
# Surgery on links of the product of circle and sphere

For surgery on a link of `S¹ × S²` the proofs use `Canon.CircleSurgery.IsDilationGluing`: the
product is the quotient of `ℝ³` without the origin by a dilation, and the link with its open tubes
lies in the shell between two radii, one period of the dilation.  It is compared with the official
relation `Clasper.IsFramedSurgery` for all data, as in the case of a link of the 3-sphere.

## Main result

* `Published2.Links.FramedSurgery.isDilationGluing_iff`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real
open Canon.CircleSurgery (shellProj periodShell flatOrientation IsDilationGluing)
open Canon.Link (discFlip angleFlip)

namespace Published2.Links.FramedSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Canon.Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Canon.CircleSurgery.CircleTimesSphere → M} {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- Open tubes in one period of the dilation are open tubes in the product of circle and sphere. -/
theorem isTubeSystem_shellProj (h : L.IsOpenTubeFamily τ) (hm : ∀ i p, τ i p ∈ periodShell) :
    Canon.IsTubeSystem fun i p => shellProj (τ i p) where
  isLocalDiffeomorph i p :=
    (Canon.isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      (h.smooth i).contMDiff.contMDiffOn (mem_univ p)
      (by rw [mfderiv_eq_fderiv]; exact h.deriv_bijective i p)).comp _ _
        (Canon.CircleSurgery.isLocalDiffeomorphAt_shellProj
          (Canon.CircleSurgery.periodShell_ne_zero (hm i p)))
  periodic i t z := congrArg shellProj (h.periodic i t z)
  eq_imp i j p q e := h.eq_imp i j p q (Canon.CircleSurgery.shellProj_injOn (hm i p) (hm j q) e)

/-- The cores of open tubes in one period of the dilation are the link. -/
theorem tubeCores_shellProj (h : L.IsOpenTubeFamily τ) :
    Canon.tubeCores (fun i p => shellProj (τ i p)) = shellProj '' L.image := by
  simp only [Canon.tubeCores, Canon.Link.image, image_iUnion, ← range_comp]
  exact iUnion_congr fun i => congrArg range (funext fun t => congrArg shellProj (h.core i t))

/-- Points of the new tubes of a surgery agree only if they are the same point of the same tube. -/
theorem exchange_eq_imp {X Y : Type*} {n : ℕ} {κ : Fin n → ℝ × ℂ → X} {ν : Fin n → ℝ × ℂ → Y}
    {f : X → Y}
    (hκ : ∀ i j p q, κ i p = κ j q → i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hf : InjOn f (Canon.tubeCores κ)ᶜ)
    (h : ∀ i t u, ∀ r : ℝ, 0 < r →
      ν i (t, r * Canon.unitPoint u) = f (κ i (u, r * Canon.unitPoint t)))
    (h₀ : ∀ i j s t, ν i (s, 0) = ν j (t, 0) → i = j ∧ ∃ k : ℤ, t = s + k)
    (h₁ : ∀ i t, ν i (t, 0) ∉ f '' (Canon.tubeCores κ)ᶜ) (i j : Fin n) (p q : ℝ × ℂ)
    (e : ν i p = ν j q) : i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := by
  have hmem : ∀ i u t, ∀ r : ℝ, 0 < r → κ i (u, r * Canon.unitPoint t) ∈ (Canon.tubeCores κ)ᶜ :=
    fun i u t r hr hm => by
      obtain ⟨k, s, hs⟩ := mem_iUnion.1 hm
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
        (hκ _ _ _ _ hs).2.1.symm
  obtain ⟨t, z⟩ := p
  obtain ⟨t', z'⟩ := q
  by_cases hz : z = 0 <;> by_cases hz' : z' = 0
  · subst hz hz'
    obtain ⟨hij, hk⟩ := h₀ _ _ _ _ e
    exact ⟨hij, rfl, hk⟩
  · subst hz
    obtain ⟨r, u, hr, rfl⟩ := Canon.exists_eq_mul_unitPoint hz'
    exact absurd (e ▸ h j t' u r hr ▸ mem_image_of_mem f (hmem j u t' r hr)) (h₁ i t)
  · subst hz'
    obtain ⟨r, u, hr, rfl⟩ := Canon.exists_eq_mul_unitPoint hz
    exact absurd (e ▸ h i t u r hr ▸ mem_image_of_mem f (hmem i u t r hr)) (h₁ j t')
  · obtain ⟨r, u, hr, rfl⟩ := Canon.exists_eq_mul_unitPoint hz
    obtain ⟨r', u', hr', rfl⟩ := Canon.exists_eq_mul_unitPoint hz'
    rw [h i t u r hr, h j t' u' r' hr'] at e
    obtain ⟨hij, h2, k, hk⟩ := hκ _ _ _ _ (hf (hmem i u t r hr) (hmem j u' t' r' hr') e)
    simp only at h2 hk
    have hn := congrArg norm h2
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Canon.norm_unitPoint,
      Canon.norm_unitPoint, mul_one, mul_one, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hr'.le] at hn
    subst hn
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h2))
    refine ⟨hij, ?_, -m, ?_⟩
    · rw [hk, Canon.Dipole.unitPoint_add_int]
    · have h3 : t = t' + m := mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hm]; ring)
      rw [h3]
      simp

/-- The gluings of the proofs are the exchanges along the tubes in the product. -/
theorem isDilationGluing_iff_isSurgeryExchange {o : Canon.ManifoldOrientation (𝓡 3) M} :
    IsDilationGluing o L τ E σ ↔ L.IsOpenTubeFamily τ ∧ (∀ i p, τ i p ∈ periodShell) ∧
      Canon.IsSurgeryExchange flatOrientation o (fun i p => shellProj (τ i p)) σ E := by
  constructor
  · intro g
    have hc := tubeCores_shellProj g.tubes
    have hcσ : Canon.tubeCores σ = (E '' (shellProj '' L.image)ᶜ)ᶜ := by
      ext y
      simp only [Canon.tubeCores, mem_iUnion, mem_range, mem_compl_iff]
      exact ⟨fun ⟨i, t, ht⟩ => ht ▸ g.core_notMem i t, fun h => (g.cover y).resolve_left h⟩
    have ht := isTubeSystem_shellProj g.tubes g.tube_mem
    exact ⟨g.tubes, g.tube_mem,
      { source_tubes := ht
        target_tubes := ⟨g.solid_localDiffeomorph, g.solid_periodic, exchange_eq_imp ht.eq_imp
          (hc ▸ g.exterior_injOn) g.gluing g.core_eq_imp (hc ▸ g.core_notMem)⟩
        isLocalDiffeomorphAt := hc ▸ g.exterior_localDiffeomorph
        injOn := hc ▸ g.exterior_injOn
        image_compl := by rw [hc, hcσ, compl_compl]
        preservesOrientation := hc ▸ g.exterior_oriented
        exchange := g.gluing }⟩
  · rintro ⟨h, hm, g⟩
    have hc := tubeCores_shellProj h
    exact
      { tubes := h
        tube_mem := hm
        exterior_localDiffeomorph := hc ▸ g.isLocalDiffeomorphAt
        exterior_injOn := hc ▸ g.injOn
        exterior_oriented := hc ▸ g.preservesOrientation
        solid_localDiffeomorph := fun i => g.target_tubes.isLocalDiffeomorph i
        solid_periodic := g.target_tubes.periodic
        gluing := g.exchange
        core_eq_imp := fun i j s t e =>
          ⟨(g.target_tubes.eq_imp i j _ _ e).1, (g.target_tubes.eq_imp i j _ _ e).2.2⟩
        core_notMem := fun i t => by
          rw [← hc, g.image_compl]
          exact not_not_intro (mem_iUnion.2 ⟨i, t, rfl⟩)
        cover := fun x => by
          rw [← hc, g.image_compl]
          by_cases hm : x ∈ Canon.tubeCores σ
          · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
            exact .inr ⟨i, t, ht⟩
          · exact .inl hm }

/-- **Surgery on a link of the product of circle and sphere: the two relations agree.**  The gluings
`Canon.CircleSurgery.IsDilationGluing` of the proofs and the official `Clasper.IsFramedSurgery` are
compared for every link in `ℝ³` and all maps `τ`, `E`, `σ`.  The maps are a gluing exactly when

* the `τ i` are open tubes about the components, in one period of the dilation, and the `σ i` have
  period `1`;
* the gluing formula, which the official relation states for radii `0 < r < 1`, holds for `1 ≤ r`
  too;
* when the tubes that reverse orientation are turned over, `E` and the `σ i`, run backwards, present
  `M` as the result of the official surgery on `S¹ × S²` along the `τ i`, both with an angle as
  first coordinate. -/
theorem isDilationGluing_iff (o : Manifold.Orientation (𝓡 3) M) :
    IsDilationGluing o.toOther L τ E σ ↔
      L.IsOpenTubeFamily τ ∧ (∀ i p, τ i p ∈ periodShell) ∧ (∀ i t z, σ i (t + 1, z) = σ i (t, z)) ∧
      (∀ i t u, ∀ r : ℝ, 1 ≤ r → σ i (t, r * Canon.unitPoint u) =
        E (shellProj (τ i (u, r * Canon.unitPoint t)))) ∧
      ∃ b : Fin L.numComponents → Bool,
        Clasper.IsFramedSurgery (Manifold.Orientation.ofOther flatOrientation)
          (fun i q => shellProj (τ i (q.1 / (2 * π), discFlip (b i) q.2))) o E
          fun i q => σ i (angleFlip (b i) (-q.1 / (2 * π)), q.2) := by
  have h := isSurgeryExchange_iff (τ := fun i p => shellProj (τ i p)) (σ := σ) (ψ := E)
    (Manifold.Orientation.ofOther flatOrientation) o
  rw [Manifold.Orientation.toOther_ofOther] at h
  rw [isDilationGluing_iff_isSurgeryExchange, h]
  exact ⟨fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, isTubeSystem_shellProj h1 h2, h3⟩⟩

end Published2.Links.FramedSurgery
