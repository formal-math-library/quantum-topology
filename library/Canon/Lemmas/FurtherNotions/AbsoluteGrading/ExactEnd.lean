/-
Classes of triangles that end in a diagram where `μ - 2 n_z` vanishes on loops.
-/
import Canon.Lemmas.FurtherNotions.ChernSquare.EndLoop

/-!
# Triangles with an exact last end

Let `a`, `b`, `c` be the triple of a framed link such that no periodic domain has a part of `b` in
its boundary.  Then every periodic domain is that of a loop of disks of `a` and `c`.  When all the
loops at a generator of this end have index twice their multiplicity at the basepoint, the first
Chern class of a class of triangles that ends there is zero on every periodic domain, and the
number `(c₁² - 2 χ - 3 σ) / 4` of the class is `-n / 2` for `n` components.

## Main results

* `FurtherNotions.AbsoluteGrading.hasTriangleChernPairing_zero_of_exact`: the first Chern class.
* `FurtherNotions.AbsoluteGrading.hasTriangleShift_of_exact`: the number of the class.
-/

open scoped Manifold
open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

noncomputable section

namespace FurtherNotions.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- The last two families of a pointed triple may be exchanged. -/
theorem isPointedTriple_exchange (h : IsPointedTriple a b c z) : IsPointedTriple a c b z := by
  obtain ⟨hS, ha, hb, hc, hab, hac, hbc, htri⟩ := h
  refine ⟨hS, ha, hc, hb, hac, hab, fun i j s t e he => hbc j i t s e.symm ?_, ?_⟩
  · rw [← neg_neg (crossingSign _ _ _ _), ← Reflection.crossingSign_swap, he, neg_zero]
  · rwa [inter_right_comm]

variable [Nonempty S] {x y v : SymmetricProductSpace S d}

/-- **The first Chern class is zero on the periodic domains of an exact end.** -/
theorem hasTriangleChernPairing_zero_of_exact (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ c) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    {P : S → ℤ} {ja jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja 0 jc) :
    HasTriangleChernPairing z ψ P 0 := by
  have := hT.1.compactSpace
  have hz : z ∈ offTriple a b c := fun h =>
    h.elim (fun h => h.elim hT.2.1.2.2.2 hT.2.2.1.2.2.2) hT.2.2.2.1.2.2.2
  have hoff : offTriple a c b = offTriple a b c := congrArg compl (union_right_comm _ _ _)
  obtain ⟨hcon, hPz, hja, hjb, hjc⟩ := hP
  have hP' : HasPeriodicBoundary a c b z P ja jc 0 :=
    ⟨by rwa [hoff], hPz, by rwa [union_comm (circleSet c)], hjc, hjb⟩
  obtain ⟨γ, f, k, hf, hfP⟩ := FloerTheory.AbsoluteGrading.exists_isDomain_of_no_third_jump
    (isPointedTriple_exchange hT) hd hv hP'
  rw [hoff] at hfP
  have hfz : f z = k := by rw [hfP z hz, hPz, zero_add]
  have hinj : ∀ e : Fin d → Circle → S, IsAttachingFamily e z →
      ∀ k, Function.Injective (e k) := by
    intro e he k
    exact (he.1 k).isEmbedding.injective
  have hsmooth : ∀ e : Fin d → Circle → S, IsAttachingFamily e z →
      ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => e k (Circle.exp θ) := by
    intro e he k
    have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 (e k) := by
      first
        | exact (he.1 k).contMDiff.of_le (by exact_mod_cast le_top)
        | exact (he.1 k).isImmersion.contMDiff.of_le (by exact_mod_cast le_top)
    exact h1.comp contMDiff_circleExp
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 (fun w : Circle => (w : ℂ)) := by
    haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    first
      | exact contMDiff_coe_sphere
      | exact contMDiff_coe_sphere (E := ℂ) (n := 1)
      | (set_option backward.isDefEq.respectTransparency false in
          exact contMDiff_coe_sphere (E := ℂ) (n := 1))
  -- In the charts of an immersion the circle is a smooth function of its image.
  have hvel : ∀ e : Fin d → Circle → S, IsAttachingFamily e z →
      ∀ k s, velocity (e k) s ≠ 0 := by
    intro e he k s hzero
    have him := (he.1 k).isImmersion.isImmersionAt s
    have hs : s * Circle.exp 0 = s := by simp
    have hq : ∀ w ∈ him.domChart.source,
        (him.equiv.symm (him.codChart (e k w))).1 = him.domChart w := by
      intro w hw
      have hw' : w ∈ (him.domChart.extend (𝓡 1)).source := by
        rwa [OpenPartialHomeomorph.extend_source]
      have h1 : him.codChart.extend 𝓘(ℝ, ℂ) (e k ((him.domChart.extend (𝓡 1)).symm
          (him.domChart.extend (𝓡 1) w))) = him.equiv (him.domChart.extend (𝓡 1) w, 0) :=
        him.writtenInCharts ((him.domChart.extend (𝓡 1)).map_source hw')
      rw [(him.domChart.extend (𝓡 1)).left_inv hw'] at h1
      have h2 := congrArg (fun q => (him.equiv.symm q).1) h1
      first
        | exact h2.trans (congrArg Prod.fst (him.equiv.symm_apply_apply _))
        | simpa using h2
    have hB : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 him.codChart (e k s) :=
      (contMDiffAt_of_mem_maximalAtlas him.codChart_mem_maximalAtlas
        him.mem_codChart_source).of_le (by exact_mod_cast le_top)
    have hA : ContMDiffAt (𝓡 1) (𝓡 1) 1 him.domChart.symm (him.domChart s) :=
      (contMDiffAt_symm_of_mem_maximalAtlas him.domChart_mem_maximalAtlas
        (him.domChart.map_source him.mem_domChart_source)).of_le (by exact_mod_cast le_top)
    have hmem : chartAt ℂ (e k s) ∈
        IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S :=
      IsManifold.chart_mem_maximalAtlas _
    have hc1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (chartAt ℂ (e k s)) (e k s) :=
      (contMDiffAt_of_mem_maximalAtlas hmem (mem_chart_source ℂ (e k s))).of_le
        (by exact_mod_cast le_top)
    have hc2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (chartAt ℂ (e k s)).symm
        (chartAt ℂ (e k s) (e k s)) :=
      (contMDiffAt_symm_of_mem_maximalAtlas hmem (mem_chart_target ℂ (e k s))).of_le
        (by exact_mod_cast le_top)
    have hcur : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => e k (s * Circle.exp θ) := by
      have h1 : ContDiff ℝ 1 fun θ : ℝ => Complex.arg (s : ℂ) + θ :=
        contDiff_const.add contDiff_id
      have h2 := (hsmooth e he k).comp h1.contMDiff
      simpa only [Function.comp_def, Circle.exp_add, Circle.exp_arg] using h2
    have hgd : HasDerivAt (fun θ : ℝ => chartAt ℂ (e k s) (e k (s * Circle.exp θ)))
        (velocity (e k) s) 0 :=
      ((hc1.comp_of_eq (hcur (0 : ℝ)) (congrArg (e k) hs)).contDiffAt.differentiableAt
        (by simp)).hasDerivAt
    rw [hzero] at hgd
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ,
        g = fun θ : ℝ => chartAt ℂ (e k s) (e k (s * Circle.exp θ)) := ⟨_, rfl⟩
    rw [← hg] at hgd
    have hg0 : g 0 = chartAt ℂ (e k s) (e k s) := by
      rw [hg]
      exact congrArg (fun w => chartAt ℂ (e k s) (e k w)) hs
    have hin : DifferentiableAt ℝ
        (fun u : ℂ => him.codChart ((chartAt ℂ (e k s)).symm u))
        (chartAt ℂ (e k s) (e k s)) :=
      (hB.comp_of_eq hc2 ((chartAt ℂ (e k s)).left_inv
        (mem_chart_source ℂ (e k s)))).contDiffAt.differentiableAt (by simp)
    obtain ⟨j, hj⟩ : ∃ j : ℂ → EuclideanSpace ℝ (Fin 1), j = fun u =>
        (him.equiv.symm (him.codChart ((chartAt ℂ (e k s)).symm u))).1 := ⟨_, rfl⟩
    have hjd : DifferentiableAt ℝ j (g 0) := by
      rw [hj, hg0]
      exact (him.equiv.symm.differentiableAt.comp _ hin).fst
    have hjg : ∀ θ : ℝ, s * Circle.exp θ ∈ him.domChart.source →
        e k (s * Circle.exp θ) ∈ (chartAt ℂ (e k s)).source →
        j (g θ) = him.domChart (s * Circle.exp θ) := by
      intro θ h1 h2
      rw [hj, hg]
      exact (congrArg (fun y => (him.equiv.symm (him.codChart y)).1)
        ((chartAt ℂ (e k s)).left_inv h2)).trans (hq _ h1)
    have hs0 : s * Circle.exp 0 ∈ him.domChart.source := by
      rw [hs]
      exact him.mem_domChart_source
    have hp0 : e k (s * Circle.exp 0) ∈ (chartAt ℂ (e k s)).source := by
      rw [hs]
      exact mem_chart_source ℂ (e k s)
    have hH : DifferentiableAt ℝ
        (fun u : EuclideanSpace ℝ (Fin 1) => ((him.domChart.symm u : Circle) : ℂ))
        (j (g 0)) := by
      rw [hjg 0 hs0 hp0, hs]
      exact (ContMDiffAt.comp_of_eq (hcoe (him.domChart.symm (him.domChart s))) hA
        rfl).contDiffAt.differentiableAt (by simp)
    have hder := (hH.comp (g 0) hjd).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hgd
    rw [map_zero] at hder
    have hr : Continuous fun θ : ℝ => s * Circle.exp θ :=
      continuous_const.mul Circle.exp.continuous
    have hev1 : ∀ᶠ θ : ℝ in nhds 0, s * Circle.exp θ ∈ him.domChart.source :=
      hr.continuousAt.preimage_mem_nhds (him.domChart.open_source.mem_nhds hs0)
    have hev2 : ∀ᶠ θ : ℝ in nhds 0, e k (s * Circle.exp θ) ∈ (chartAt ℂ (e k s)).source :=
      ((he.1 k).isEmbedding.continuous.comp hr).continuousAt.preimage_mem_nhds
        ((chartAt ℂ (e k s)).open_source.mem_nhds hp0)
    have hder' : HasDerivAt (fun θ : ℝ => ((s * Circle.exp θ : Circle) : ℂ)) 0 0 := by
      refine hder.congr_of_eventuallyEq ?_
      filter_upwards [hev1, hev2] with θ h1 h2
      change ((s * Circle.exp θ : Circle) : ℂ) = ((him.domChart.symm (j (g θ)) : Circle) : ℂ)
      rw [hjg θ h1 h2, him.domChart.left_inv h1]
    simp only [Circle.coe_mul, Circle.coe_exp] at hder'
    have hE : HasDerivAt (fun θ : ℝ => (s : ℂ) * Complex.exp (θ * Complex.I))
        ((s : ℂ) * (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (((1 : ℝ) : ℂ) * Complex.I))) 0 :=
      (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul _
    exact mul_ne_zero (Circle.coe_ne_zero s) (by simp) (hder'.unique hE).symm
  have hac := hT.2.2.2.2.2.1
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    (by
      have h₁ := hinj a hT.2.1
      have h₂ := hsmooth a hT.2.1
      have h₃ := hvel a hT.2.1
      have h₄ := hT.2.1.2.1
      constructor <;> assumption)
    (by
      have h₁ := hinj c hT.2.2.2.1
      have h₂ := hsmooth c hT.2.2.2.1
      have h₃ := hvel c hT.2.2.2.1
      have h₄ := hT.2.2.2.1.2.1
      constructor <;> assumption)
    (by
      intro i j s t e h
      refine hac i j s t e ?_
      unfold crossingSign
      rw [h] <;> simp) γ
  obtain ⟨ψ₁, ψ₂, F₁, F₂, ⟨k₁, h₁⟩, ⟨k₂, h₂⟩, h⟩ :=
    ChernSquare.hasTriangleChernPairing_of_loop hT (ψ := ψ) hd hf hμ
  rw [h0 γ μ (f z) hμ ((hf z (fun h => h.elim hT.2.1.2.2.2 hT.2.2.2.1.2.2.2) _).2 rfl),
    sub_self] at h
  have hval : ∀ p ∈ offTriple a b c, f p - f z = P p := fun p hp => by
    rw [hfP p hp, hfz, add_sub_cancel_right]
  exact ⟨ψ₁, ψ₂, F₁, F₂, ⟨k₁, fun p hp => hval p hp ▸ h₁ p hp⟩,
    ⟨k₂, fun p hp => by simpa only [Pi.neg_apply, hval p hp] using h₂ p hp⟩, h⟩

/-- **The number of a class of triangles with an exact last end** is `-n / 2`, in the triple of a
link with `n` components in which no periodic domain has a part of the second family in its
boundary. -/
theorem hasTriangleShift_of_exact {n : ℕ} (hT : IsTwoHandleTriple a b c z n) (hd : 0 < d)
    (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ c) z γ n → μ = 2 * n)
    (hb : ∀ P ja jb jc, HasPeriodicBoundary a b c z P ja jb jc → jb = 0)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    HasTriangleShift z n ψ (-(n : ℚ) / 2) := by
  refine FloerTheory.AbsoluteGrading.hasTriangleShift_of_pairing_zero hT
    (fun P P' ja jb jc ja' jb' jc' h _ => by simp [hb _ _ _ _ h]) fun P ⟨ja, jb, jc, hP⟩ => ?_
  obtain rfl := hb _ _ _ _ hP
  exact hasTriangleChernPairing_zero_of_exact hT.1 hd hv h0 ψ hP

end FurtherNotions.AbsoluteGrading

end
