/-
The weights of the torus on the sections along the covers of a fixed map.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.EndValues
import Canon.Lemmas.GromovWitten.ToricSpace.LineWeights

/-!
# Weights on the spheres of a fixed map

A section of the pulled back tangent bundle of a fixed map is given by its values at the vertices of
the graph and its restrictions to the spheres of the edges.  Here we find the weights of the torus
on these, and on the differentials on the spheres with values in the dual bundle.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.exists_coverBasis`: the sections on the sphere of an
  edge.
* `GromovWitten.ToricTriangulation.MapGraph.exists_coverFormBasis`: the differentials there.
* `GromovWitten.ToricTriangulation.MapGraph.exists_partBasis`: vectors at the vertices and sections
  on the spheres.
* `GromovWitten.ToricTriangulation.MapGraph.exists_endBasis`: vectors at the ends of the edges.
-/

open Canon.Models.RiemannSphereOnePoint Finset Module RiemannSurface

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

/-- A product of operators with bases of eigenvectors has such a basis. -/
theorem LinearMap.pi_comp_proj_basis {ι K : Type*} [Fintype ι] [CommRing K] {V κ : ι → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)] {f : ∀ k, End K (V k)}
    {b : ∀ k, Basis (κ k) K (V k)} {w : ∀ k, κ k → K} (h : ∀ k i, f k (b k i) = w k i • b k i)
    (p : Σ k, κ k) :
    LinearMap.pi (fun k => f k ∘ₗ .proj k) (Pi.basis b p) = w p.1 p.2 • Pi.basis b p := by
  classical
  funext k
  rw [Pi.basis_apply, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.smul_apply]
  obtain rfl | hk := eq_or_ne k p.1
  · rw [Pi.single_eq_same, h]
  · rw [Pi.single_eq_of_ne hk, map_zero, smul_zero]

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

/-- The tangent space at a fixed point has a basis of eigenvectors of the torus. -/
theorem exists_torusBasis (u : Fin 3 → ℂ) (σ : Fin X.numTriangles) :
    ∃ b : Basis (Fin 3) ℂ (Fin 3 → ℂ), ∀ i, X.torusField u σ (b i) = X.torusWeight u σ i • b i := by
  refine ⟨(Pi.basisFun ℂ (Fin 3)).reindex (Equiv.addRight 1), fun i => funext fun j => ?_⟩
  obtain ⟨i, rfl⟩ := (Equiv.addRight 1).surjective i
  rw [torusField_apply, Basis.reindex_apply, Equiv.symm_apply_apply, Pi.basisFun_apply,
    Pi.smul_apply]
  obtain rfl | hj := eq_or_ne j i
  · rfl
  · rw [Pi.single_eq_of_ne hj, mul_zero, smul_zero]

namespace MapGraph

variable {V E : Type} {n : ℕ} (Γ : X.MapGraph V E n) (u : Fin 3 → ℂ)

theorem lineDegree_axis_add (k : E) (s : Fin 3) :
    Γ.lineDegree k (Γ.axis k false + s) = (Γ.side k).tangentDegree s * Γ.degree k := by
  rw [lineDegree, add_sub_cancel_left]
  rfl

/-- The numbers of the monomials on the sphere of an edge. -/
private def axisEquiv (k : E) (I : ℤ → Finset ℤ) :
    (Σ s, I ((Γ.side k).tangentDegree s * Γ.degree k)) ≃ Σ i, I (Γ.lineDegree k i) :=
  (Equiv.addLeft (Γ.axis k false)).sigmaCongr fun s =>
    Equiv.subtypeEquivRight fun j => by rw [Equiv.coe_addLeft, lineDegree_axis_add]

/-- **The sections on the sphere of an edge** have a basis of monomials, with these weights of the
torus. -/
theorem exists_coverBasis (k : E) :
    ∃ b : Basis (Σ i, Icc 0 (Γ.lineDegree k i)) ℂ (Γ.coverSections k), ∀ p,
      Γ.coverAction u k (b p) =
        (Γ.weight u (Γ.ends k false) p.1 - (p.2 : ℤ) * Γ.speed u k) • b p := by
  obtain ⟨b, hb⟩ : ∃ b : Basis (Σ s, Icc 0 ((Γ.side k).tangentDegree s * Γ.degree k)) ℂ
      (Γ.coverSections k), ∀ p, Γ.coverAction u k (b p) =
        (Γ.weight u (Γ.ends k false) (Γ.axis k false + p.1) - (p.2 : ℤ) * Γ.speed u k) • b p :=
    (Γ.side k).exists_sectionBasis (Γ.degree_pos k).ne' (mdifferentiable_coverMap k)
      (isTorusField_coverMap u k)
  refine ⟨b.reindex (Γ.axisEquiv k (Icc 0)), fun p => ?_⟩
  obtain ⟨p, rfl⟩ := (Γ.axisEquiv k (Icc 0)).surjective p
  rw [Basis.reindex_apply, Equiv.symm_apply_apply]
  exact hb p

/-- **The regular differentials on the sphere of an edge** with values in the pulled back cotangent
bundle have a basis of monomials, with these weights of the torus. -/
theorem exists_coverFormBasis (k : E) :
    ∃ b : Basis (Σ i, Ioo (Γ.lineDegree k i) 0) ℂ
        (tangentForms (Empty.elim : Empty → OnePoint ℂ × OnePoint ℂ) (Γ.coverMap k)),
      ∀ p, tangentFormAction (mdifferentiable_coverMap k) isEmptyElim (isTorusField_coverMap u k)
          (b p) = -(Γ.weight u (Γ.ends k false) p.1 - (p.2 : ℤ) * Γ.speed u k) • b p := by
  obtain ⟨b, hb⟩ : ∃ b : Basis (Σ s, Ioo ((Γ.side k).tangentDegree s * Γ.degree k) 0) ℂ
        (tangentForms (Empty.elim : Empty → OnePoint ℂ × OnePoint ℂ) (Γ.coverMap k)),
      ∀ p, tangentFormAction (mdifferentiable_coverMap k) isEmptyElim (isTorusField_coverMap u k)
          (b p) = -(Γ.weight u (Γ.ends k false) (Γ.axis k false + p.1) -
            (p.2 : ℤ) * Γ.speed u k) • b p :=
    (Γ.side k).exists_formBasis (Γ.degree_pos k).ne' (mdifferentiable_coverMap k)
      (isTorusField_coverMap u k)
  refine ⟨b.reindex (Γ.axisEquiv k (Ioo · 0)), fun p => ?_⟩
  obtain ⟨p, rfl⟩ := (Γ.axisEquiv k (Ioo · 0)).surjective p
  rw [Basis.reindex_apply, Equiv.symm_apply_apply]
  exact hb p

instance (k : E) : FiniteDimensional ℂ (Γ.coverSections k) :=
  have ⟨b, _⟩ := Γ.exists_coverBasis 0 k
  b.finiteDimensional_of_finite

/-- **The weights** of the torus on the vectors at the vertices and the sections on the spheres. -/
theorem exists_partBasis [Finite V] [Finite E] :
    ∃ b : Basis ((Σ _ : V, Fin 3) ⊕ Σ k, Σ i, Icc 0 (Γ.lineDegree k i)) ℂ
      ((V → Fin 3 → ℂ) × ∀ k, Γ.coverSections k), ∀ p, Γ.partAction u (b p) =
        p.elim (fun p => Γ.weight u p.1 p.2) (fun p =>
          Γ.weight u (Γ.ends p.1 false) p.2.1 - (p.2.2 : ℤ) * Γ.speed u p.1) • b p := by
  cases nonempty_fintype V
  cases nonempty_fintype E
  choose b hb using fun v => exists_torusBasis u (Γ.place v)
  choose c hc using Γ.exists_coverBasis u
  refine ⟨(Pi.basis b).prod (Pi.basis c), ?_⟩
  rintro (p | p)
  · rw [Basis.prod_apply, Sum.elim_inl, Function.comp_apply, Sum.elim_inl, ← map_smul]
    exact Prod.ext (LinearMap.pi_comp_proj_basis hb p)
      (funext fun k => map_zero (Γ.coverAction u k))
  · rw [Basis.prod_apply, Sum.elim_inr, Function.comp_apply, Sum.elim_inr, ← map_smul]
    exact Prod.ext (funext fun v => map_zero (X.torusField u (Γ.place v)))
      (LinearMap.pi_comp_proj_basis hc p)

/-- The weights of the torus on the vectors at the ends of the edges. -/
theorem exists_endBasis [Finite E] :
    ∃ b : Basis (Σ _ : E × Bool, Fin 3) ℂ (E × Bool → Fin 3 → ℂ),
      ∀ p, Γ.endAction u (b p) = Γ.weight u (Γ.ends p.1.1 p.1.2) p.2 • b p := by
  cases nonempty_fintype E
  choose b hb using fun s : E × Bool => exists_torusBasis u (Γ.place (Γ.ends s.1 s.2))
  exact ⟨Pi.basis b, LinearMap.pi_comp_proj_basis hb⟩

end MapGraph

end GromovWitten.ToricTriangulation
