/-
DAHA-Jones polynomials under homomorphisms of the field of parameters.
-/
import Canon.Lemmas.DAHA.TypeA.MacdonaldYInverse
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.WordValue

/-!
# Change of the parameters

A homomorphism of fields carries Macdonald polynomials to Macdonald polynomials and DAHA-Jones
polynomials of torus knots to DAHA-Jones polynomials, at the images of the parameters.

## Main definitions

* `FurtherTheory.ParameterMap.graph`: the graph of a homomorphism, as a ring of pairs.
* `FurtherTheory.ParameterMap.mapCoeff`: the map of the coefficients.

## Main results

* `FurtherTheory.ParameterMap.isMacdonaldPolynomial_map`: Macdonald polynomials.
* `FurtherTheory.ParameterMap.isJonesPolynomial_map`: DAHA-Jones polynomials of torus knots.
-/

noncomputable section

open DAHA.TypeA

namespace FurtherTheory.ParameterMap

variable {K₀ K : Type*} [Field K₀] [Field K] {n : ℕ} (θ : K₀ →+* K)

/-- The graph of a homomorphism of fields. -/
def graph : Subring (K₀ × K) := ((RingHom.id K₀).prod θ).range

variable {θ}

/-- The pairs of the graph. -/
theorem mem_graph {x : K₀} {y : K} : (x, y) ∈ graph θ ↔ θ x = y := by
  simp [graph, Prod.ext_iff]

/-- The image of a unit. -/
theorem unitLifts_graph {u₀ : K₀ˣ} {u : Kˣ} (h : θ (u₀ : K₀) = u) : UnitLifts (graph θ) u₀ u :=
  ⟨mem_graph.2 h, mem_graph.2 (by simp [h])⟩

variable (θ) in
/-- The map of the coefficients. -/
def mapCoeff : Laurent K₀ n →+* Laurent K n := AddMonoidAlgebra.mapRingHom (Exponent n) θ

/-- The coefficients of the image. -/
theorem coeff_mapCoeff (f : Laurent K₀ n) (a : Exponent n) :
    (mapCoeff θ f).coeff a = θ (f.coeff a) := by
  simp [mapCoeff]

/-- The image of the coefficients is a lift. -/
theorem laurentLifts_mapCoeff (f : Laurent K₀ n) : LaurentLifts (graph θ) f (mapCoeff θ f) :=
  fun a => mem_graph.2 (coeff_mapCoeff f a).symm

/-- An operator that respects the graph commutes with the map of the coefficients. -/
theorem mapCoeff_apply {L : Module.End K₀ (Laurent K₀ n)} {L' : Module.End K (Laurent K n)}
    (h : OperatorLifts (graph θ) L L') (f : Laurent K₀ n) :
    mapCoeff θ (L f) = L' (mapCoeff θ f) :=
  AddMonoidAlgebra.ext (Finsupp.ext fun a =>
    (coeff_mapCoeff _ a).trans (mem_graph.1 (h _ _ (laurentLifts_mapCoeff f) a)))

variable {q₀ v₀ r₀ : K₀ˣ} {q v r : Kˣ}

/-- The Macdonald operator respects the graph. -/
theorem operatorLifts_macdonaldOperator (hq : θ (q₀ : K₀) = q) (hv : θ (v₀ : K₀) = v) :
    OperatorLifts (graph θ) (macdonaldOperator n q₀ v₀) (macdonaldOperator n q v) := by
  have hone : UnitLifts (graph θ) (1 : K₀ˣ) (1 : Kˣ) := unitLifts_one
  intro f g h
  rw [macdonaldOperator_eq, macdonaldOperator_eq, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.sum_apply]
  refine (LaurentLifts.sum fun i _ => ?_).smul (mem_graph.2 (by simp [hv]))
  exact (unitAlgebraLifts_y (unitLifts_graph hq) hone (unitLifts_graph hv) i).2 f g h

/-- The eigenvalues. -/
theorem map_macdonaldEigenvalue (hq : θ (q₀ : K₀) = q) (hv : θ (v₀ : K₀) = v) (μ : YoungDiagram) :
    θ (macdonaldEigenvalue n q₀ v₀ μ) = macdonaldEigenvalue n q v μ := by
  simp [macdonaldEigenvalue, hq, hv]

/-- **Macdonald polynomials map to Macdonald polynomials.** -/
theorem isMacdonaldPolynomial_map (hq : θ (q₀ : K₀) = q) (hv : θ (v₀ : K₀) = v)
    {μ : YoungDiagram} {P : Laurent K₀ n} (h : IsMacdonaldPolynomial q₀ v₀ μ P) :
    IsMacdonaldPolynomial q v μ (mapCoeff θ P) where
  length_le := h.length_le
  generic ν hν hd he := h.generic ν hν hd (θ.injective (by
    rw [map_macdonaldEigenvalue hq hv, map_macdonaldEigenvalue hq hv, he]))
  symmetric i := AddMonoidAlgebra.ext (Finsupp.ext fun a => by
    have hs := congrArg (fun f => θ (f.coeff a)) (h.symmetric i)
    simp only [simpleSwap, AddMonoidAlgebra.coeff_domCongr, coeff_mapCoeff] at hs ⊢
    exact hs)
  monic := by rw [coeff_mapCoeff, h.monic, map_one]
  triangular a ha := h.triangular a fun h0 => ha (by rw [coeff_mapCoeff, h0, map_zero])
  eigen := by
    rw [← mapCoeff_apply (operatorLifts_macdonaldOperator hq hv), h.eigen]
    exact AddMonoidAlgebra.ext (Finsupp.ext fun a => by
      simp [coeff_mapCoeff, map_macdonaldEigenvalue hq hv])

/-- **DAHA-Jones polynomials of torus knots map to DAHA-Jones polynomials.** -/
theorem isJonesPolynomial_map (hr : θ (r₀ : K₀) = r) (hv : θ (v₀ : K₀) = v) {a b : ℤ}
    {μ : YoungDiagram} {F : K₀} (h : IsJonesPolynomial n r₀ v₀ a b μ F) :
    IsJonesPolynomial n r v a b μ (θ F) := by
  obtain ⟨P, g, hP, hne, hg, rfl⟩ := h
  have hρ : θ (evalRho v₀ P) = evalRho v (mapCoeff θ P) :=
    mem_graph.1 ((laurentLifts_mapCoeff P).evalRho_mem (unitLifts_graph hv))
  refine ⟨mapCoeff θ P, g, isMacdonaldPolynomial_map (by simp [hr]) hv hP, ?_, hg, ?_⟩
  · rw [← hρ]
    exact (map_ne_zero θ).2 hne
  · rw [map_div₀, hρ]
    exact congrArg (· / _) (mem_graph.1 (evaluation_tauWord_mem (unitLifts_graph hr)
      (unitLifts_graph hv) (laurentLifts_mapCoeff P) g)).symm

end FurtherTheory.ParameterMap
