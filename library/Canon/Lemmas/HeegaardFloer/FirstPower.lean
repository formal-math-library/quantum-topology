/-
The first power of a Riemann surface as a complex manifold modelled on `ℂ^1`, and its
biholomorphism with the first symmetric product.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.SymmetricProduct.Holomorphic

/-!
# The first power of a Riemann surface

The maps from a one-element set to a Riemann surface `S` form a complex manifold of dimension one
with the charts of `S`, and the quotient map onto the first symmetric product of `S` is a
biholomorphism.  So the notions of Heegaard Floer homology in `Sym¹(S)` can be computed in this
model, where the quotient map is the identity.

The structure of a manifold is not registered as an instance: a file that uses the model makes
`HeegaardFloer.FirstPower.chartedSpace` and `HeegaardFloer.FirstPower.isManifold` local instances.

## Main results

* `HeegaardFloer.FirstPower.symmDiffeomorph`: the biholomorphism from the first power onto the
  first symmetric product.
* `HeegaardFloer.FirstPower.mfderiv_pi_id`: the derivative of the identity of the first power,
  from the product structure to the structure modelled on `ℂ^1`, is the identity.
* `HeegaardFloer.FirstPower.mem_torus_model_iff`: the torus of one curve is the curve.
-/

open scoped Manifold ContDiff Topology

open Set

namespace HeegaardFloer

namespace FirstPower

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The charts of the first power of a surface, modelled on `ℂ^1`: the chart at a point is the
chart of the surface at its entry. -/
@[reducible] noncomputable def chartedSpace (S : Type*) [TopologicalSpace S]
    [ChartedSpace ℂ S] : ChartedSpace (Fin 1 → ℂ) (Fin 1 → S) :=
  piChartedSpace (fun _ : Fin 1 => ℂ) fun _ => S

attribute [local instance 50] chartedSpace

/-- The first power of a Riemann surface is a complex manifold. -/
theorem isManifold [IsManifold 𝓘(ℂ) ω S] : IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω (Fin 1 → S) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  have h0 := (contDiffGroupoid ω 𝓘(ℂ)).compatible (he 0 (mem_univ 0)) (he' 0 (mem_univ 0))
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h0
  have h1 := h0.1
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, preimage_id, range_id, inter_univ] at h1
  rw [contDiffOn_pi]
  intro i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  refine (h1.comp (contDiff_apply ℂ ℂ (0 : Fin 1)).contDiffOn ?_).congr fun x hx => rfl
  intro x hx
  exact ⟨hx.1 0 (mem_univ 0), hx.2 0 (mem_univ 0)⟩

attribute [local instance] isManifold

/-- The first power of a Riemann surface is a smooth real manifold. -/
theorem isManifold_real [IsManifold 𝓘(ℂ) ω S] :
    IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ (Fin 1 → S) :=
  IsManifold.real_of_complex _

/-- The derivative of the identity map from the first power of a surface, as a product of
manifolds, to the same power as a manifold modelled on `ℂ^1` is the identity. -/
theorem mfderiv_pi_id (P : Fin 1 → S) :
    mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ)
      (fun p : Fin 1 → S => p) P = ContinuousLinearMap.id ℂ (Fin 1 → ℂ) := by
  have h : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ)
      (fun p : Fin 1 → S => p) P (ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) := by
    refine ⟨continuousAt_id, ?_⟩
    have hev : writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ) P
        (fun p : Fin 1 → S => p) =ᶠ[𝓝 (chartAt (Fin 1 → ℂ) P P)] id := by
      filter_upwards [(chartAt (Fin 1 → ℂ) P).open_target.mem_nhds
        ((chartAt (Fin 1 → ℂ) P).map_source (mem_chart_source _ P))] with e he
      exact (chartAt (Fin 1 → ℂ) P).right_inv he
    exact ((hasFDerivAt_id _).congr_of_eventuallyEq hev).hasFDerivWithinAt
  exact h.mfderiv

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A point of the first power lies on the torus of a family of one curve exactly when its entry
lies on the curve. -/
theorem mem_torus_model_iff {γ : Fin 1 → Set S} {x : Fin 1 → S} :
    x ∈ torus.model (fun p : Fin 1 → S => p) γ ↔ x 0 ∈ γ 0 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp 0
  · intro h
    refine ⟨x, fun k => ?_, rfl⟩
    rw [Subsingleton.elim k 0]
    exact h

omit [ChartedSpace ℂ S] in
/-- The quotient map onto the first symmetric product is injective. -/
theorem mk_injective :
    Function.Injective (SymmetricProductSpace.mk : (Fin 1 → S) → SymmetricProductSpace S 1) := by
  intro p p' h
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p p').1 h
  funext i
  rw [Function.comp_apply, Subsingleton.elim (σ i) i]

omit [ChartedSpace ℂ S] in
/-- The coordinate of a point of the first symmetric product, for a chart `φ` of the surface:
minus the coordinate of the point. -/
theorem coefficients_mk (φ : S → ℂ) (p : Fin 1 → S) (i : Fin 1) :
    SymmetricProductSpace.coefficients φ (SymmetricProductSpace.mk p) i = -φ (p 0) := by
  rw [SymmetricProductSpace.coefficients_mk, Fin.prod_univ_one, Subsingleton.elim i 0]
  simp

variable [RiemannSurface S] [Nonempty S]

/-- The quotient map from the first power of a Riemann surface onto its first symmetric product
is holomorphic. -/
theorem contMDiff_mk :
    ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω
      (SymmetricProductSpace.mk : (Fin 1 → S) → SymmetricProductSpace S 1) := by
  intro p
  rw [contMDiffAt_iff_target]
  refine ⟨SymmetricProductSpace.mk.continuous.continuousAt, ?_⟩
  obtain ⟨hφ, hsrc⟩ := Classical.choose_spec
    (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source (SymmetricProductSpace.mk p))
  set φ := Classical.choose
    (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source (SymmetricProductSpace.mk p))
  have hfun : (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (SymmetricProductSpace.mk p) ∘
      SymmetricProductSpace.mk) = fun p' : Fin 1 → S => fun _ : Fin 1 => -φ (p' 0) :=
    funext fun p' => funext fun i => coefficients_mk φ p' i
  rw [hfun, contMDiffAt_pi_space]
  intro _
  have h0 : p 0 ∈ φ.source := hsrc (p 0) (SymmetricProductSpace.mem_points_mk.2 ⟨0, rfl⟩)
  have hφ' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ (p 0) :=
    (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds h0)
  have heval : ContMDiffAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ω (fun p' : Fin 1 → S => p' 0) p := by
    rw [contMDiffAt_iff]
    refine ⟨(continuous_apply 0).continuousAt, ?_⟩
    have hev : (extChartAt 𝓘(ℂ) (p 0) ∘ (fun p' : Fin 1 → S => p' 0) ∘
        (extChartAt 𝓘(ℂ, Fin 1 → ℂ) p).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, Fin 1 → ℂ) p p)]
        fun e : Fin 1 → ℂ => e 0 := by
      filter_upwards [(chartAt (Fin 1 → ℂ) p).open_target.mem_nhds
        ((chartAt (Fin 1 → ℂ) p).map_source (mem_chart_source _ p))] with e he
      exact (chartAt ℂ (p 0)).right_inv (he 0 (mem_univ 0))
    exact ((contDiff_apply ℂ ℂ (0 : Fin 1)).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  exact (contDiff_neg (𝕜 := ℂ) (F := ℂ)).contMDiff.contMDiffAt.comp p (hφ'.comp p heval)

omit [RiemannSurface S] [Nonempty S] in
/-- A holomorphic map to a surface is a holomorphic map to its first power. -/
theorem contMDiffAt_const_pi {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [TopologicalSpace N] [ChartedSpace H N]
    {f : N → S} {x : N} (hf : ContMDiffAt I 𝓘(ℂ) ω f x) :
    ContMDiffAt I 𝓘(ℂ, Fin 1 → ℂ) ω (fun y (_ : Fin 1) => f y) x := by
  rw [contMDiffAt_iff_target] at hf ⊢
  exact ⟨continuousAt_pi.2 fun _ => hf.1, contMDiffAt_pi_space.2 fun _ => hf.2⟩

/-- The first power of a Riemann surface is its first symmetric product: the quotient map is a
biholomorphism. -/
noncomputable def symmDiffeomorph (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] :
    (Fin 1 → S) ≃ₘ^ω⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯ SymmetricProductSpace S 1 where
  toEquiv := Equiv.ofBijective SymmetricProductSpace.mk
    ⟨mk_injective, SymmetricProductSpace.mk_surjective⟩
  contMDiff_toFun := contMDiff_mk
  contMDiff_invFun := by
    intro s
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective s
    obtain ⟨hφ, hsrc⟩ := Classical.choose_spec
      (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source
        (SymmetricProductSpace.mk p))
    set φ := Classical.choose
      (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source
        (SymmetricProductSpace.mk p))
    have h0 : p 0 ∈ φ.source := hsrc (p 0) (SymmetricProductSpace.mem_points_mk.2 ⟨0, rfl⟩)
    have hev : (Equiv.ofBijective (SymmetricProductSpace.mk :
        (Fin 1 → S) → SymmetricProductSpace S 1)
        ⟨mk_injective, SymmetricProductSpace.mk_surjective⟩).symm
        =ᶠ[𝓝 (SymmetricProductSpace.mk p)] fun s' _ =>
          φ.symm (-(extChartAt 𝓘(ℂ, Fin 1 → ℂ) (SymmetricProductSpace.mk p) s') 0) := by
      filter_upwards [(chartAt (Fin 1 → ℂ) (SymmetricProductSpace.mk p)).open_source.mem_nhds
        (mem_chart_source _ _)] with s' hs'
      obtain ⟨p', rfl⟩ := SymmetricProductSpace.mk_surjective s'
      have h0' : p' 0 ∈ φ.source := hs' (p' 0) (SymmetricProductSpace.mem_points_mk.2 ⟨0, rfl⟩)
      have e1 : (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (SymmetricProductSpace.mk p)
          (SymmetricProductSpace.mk p')) 0 = -φ (p' 0) := coefficients_mk φ p' 0
      have e2 : (fun _ : Fin 1 => φ.symm (-(extChartAt 𝓘(ℂ, Fin 1 → ℂ)
          (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk p')) 0)) = p' := by
        funext i
        rw [e1, neg_neg, φ.left_inv h0', Subsingleton.elim i 0]
      rw [e2]
      exact (Equiv.symm_apply_eq _).2 rfl
    refine ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_const_pi ?_) hev
    have h1' : ContMDiffAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω
        (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (SymmetricProductSpace.mk p))
        (SymmetricProductSpace.mk p) := contMDiffAt_extChartAt
    have h1 : ContMDiffAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ω
        (fun s' => -(extChartAt 𝓘(ℂ, Fin 1 → ℂ) (SymmetricProductSpace.mk p) s') 0)
        (SymmetricProductSpace.mk p) :=
      (contDiff_neg (𝕜 := ℂ) (F := ℂ)).contMDiff.contMDiffAt.comp _
        (contMDiffAt_pi_space.1 h1' 0)
    have h3 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ.symm (φ (p 0)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source h0))
    refine h3.comp_of_eq h1 ?_
    have e1 : (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (SymmetricProductSpace.mk p)
        (SymmetricProductSpace.mk p)) 0 = -φ (p 0) := coefficients_mk φ p 0
    rw [e1, neg_neg]

/-- The biholomorphism from the first power onto the first symmetric product is the quotient
map. -/
theorem symmDiffeomorph_apply (p : Fin 1 → S) :
    symmDiffeomorph S p = SymmetricProductSpace.mk p :=
  rfl

end FirstPower

end HeegaardFloer
