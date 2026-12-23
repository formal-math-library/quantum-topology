/-
The homology of the covering of the linking number, presented by a Seifert matrix.
-/
import Canon.Knot.SphereSeifertMatrix
import Canon.Lemmas.Knot.Blanchfield.Covering
import Canon.Lemmas.Knot.Blanchfield.Monodromy
import Canon.Lemmas.Knot.PositiveSpaceChart
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.Matrix.SeifertStandardForm
import Canon.Lemmas.RingTheory.ModuleOrderBaseChange
import Canon.LinearAlgebra.Matrix.SeifertForm

/-!
# The homology of the covering of the linking number and a Seifert matrix

In a chart `Φ ∘ stereoInv` of the 3-sphere that carries a knot `k` of `ℝ³` to `K`, the monodromy
of the covering of the linking number is the linking number with `k`.  So the first homology of
the covering is the Alexander module of the inverse linking number of `k`, and a Seifert matrix
`V` of `K` presents it by `T V - Vᵀ`.

## Main results

* `IsInfiniteCyclicCovering.nonempty_linearEquiv_deckHomology_of_mulEquiv`: the comparison along
  an isomorphism of groups.
* `Knot.IsLinkingNumberCovering.nonempty_linearEquiv_deckHomology_chart`: the comparison in a
  chart.
* `Knot.IsLinkingNumberCovering.isPresentationMatrix_of_isSphereSeifertMatrix`: the presentation.
-/

open CategoryTheory AlgebraicTopology LaurentPolynomial Metric FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

/-- The homology of an infinite cyclic covering as the Alexander module of any group `G`
identified with the group of the base, for the homomorphism `φ` with `t ^ (-φ g)` the monodromy
of `g`. -/
theorem IsInfiniteCyclicCovering.nonempty_linearEquiv_deckHomology_of_mulEquiv {E X : Type}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {t : E ≃ₜ E}
    (h : IsInfiniteCyclicCovering p t) {x : X} (e : p ⁻¹' {x}) {G : Type*} [Group G]
    (f : G ≃* FundamentalGroup X x) (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (hφf : ∀ g, (h.1.monodromy (f g) e : E) = (t ^ (-Multiplicative.toAdd (φ g))) e) :
    Nonempty (Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]] t.homologyModule) := by
  obtain ⟨e, rfl⟩ := e
  let _ := t.zpowAddAction
  obtain ⟨hq, hψ, ⟨Φ⟩⟩ := h.exists_linearEquiv_deckHomology e
  have hcomp : (Hurewicz.monodromyInt hq e)⁻¹.comp f.toMonoidHom = φ := by
    refine MonoidHom.ext fun g => ?_
    have h1 : Hurewicz.monodromyInt hq e (f g) =
        Multiplicative.ofAdd (-Multiplicative.toAdd (φ g)) :=
      (Hurewicz.monodromyInt_eq_iff hq e (f g) _).2
        (hq.toMultiplicative.fundamentalGroupToMulOpposite_apply_eq_Iff.2 (hφf g).symm)
    rw [MonoidHom.comp_apply, MonoidHom.inv_apply]
    show (Hurewicz.monodromyInt hq e (f g))⁻¹ = φ g
    rw [h1, ← ofAdd_neg, neg_neg, ofAdd_toAdd]
  exact ⟨(Alexander.Module.congr φ hφ _ hψ f hcomp).trans Φ⟩

namespace Knot

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The chart `Φ ∘ stereoInv`, from the complement of a knot of `ℝ³` to the complement of its
image. -/
def chartCompl (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    C(k.complement, (k.toSphere.mapDiffeo Φ).complement) :=
  ⟨fun x => ⟨Φ (stereoInv x), (Link.mem_complement _ _).2 fun i s hs =>
      (Link.mem_complement k x).1 x.2 i s (stereoInv_injective (Φ.injective hs))⟩,
    (Φ.continuous.comp (continuous_stereoInv.comp continuous_subtype_val)).subtype_mk _⟩

/-- The chart is an isomorphism of fundamental groups. -/
theorem map_chartCompl_bijective (u : k.complement) :
    Function.Bijective (FundamentalGroup.map (chartCompl k Φ) u) := by
  let a : k.complement ≃ₜ ↥(Set.range (k 0))ᶜ := Homeomorph.setCongr (Tube.coe_complement_knot k)
  let b : ↥(Set.range (k.toSphere.mapDiffeo Φ 0))ᶜ ≃ₜ (k.toSphere.mapDiffeo Φ).complement :=
    (Homeomorph.setCongr (Tube.coe_complement_knot (k.toSphere.mapDiffeo Φ))).symm
  let d := Tube.complHomeomorph k.toSphere Φ 0
  have hfun : chartCompl k Φ =
      (b : C(↥(Set.range (k.toSphere.mapDiffeo Φ 0))ᶜ, (k.toSphere.mapDiffeo Φ).complement)).comp
        ((d : C(↥(Set.range (k.toSphere 0))ᶜ, ↥(Set.range (k.toSphere.mapDiffeo Φ 0))ᶜ)).comp
          ((k.stereoCompl 0).comp (a : C(k.complement, ↥(Set.range (k 0))ᶜ)))) := rfl
  rw [hfun]
  have h1 := (map_homeomorph_bijective b _).comp ((map_homeomorph_bijective d _).comp
    ((k.map_stereoCompl_bijective 0 _).comp (map_homeomorph_bijective a u)))
  convert h1 using 1
  funext g
  simp only [Function.comp_apply, FundamentalGroup.map_comp_apply]
  rfl

variable {E : Type} [TopologicalSpace E] {p : E → (k.toSphere.mapDiffeo Φ).complement}
  {t : E ≃ₜ E}

/-- **The homology of the covering in a chart.**  Over a chart that preserves orientation the
first homology of the covering of the linking number is the Alexander module of the inverse of
the linking number with `k`. -/
theorem IsLinkingNumberCovering.nonempty_linearEquiv_deckHomology_chart
    (h : IsLinkingNumberCovering (k.toSphere.mapDiffeo Φ) p t)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    {u : k.complement} (e : p ⁻¹' {chartCompl k Φ u})
    (φ : FundamentalGroup k.complement u →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (hlk : ∀ g, φ g = (k.componentLinkingHom 0 u g)⁻¹) :
    Nonempty (Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]] t.homologyModule) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine h.1.nonempty_linearEquiv_deckHomology_of_mulEquiv e
    (MulEquiv.ofBijective _ (map_chartCompl_bijective u)) φ hφ fun g => ?_
  obtain ⟨γ, rfl⟩ : ∃ γ : Path u u, fromPath (Path.Homotopic.Quotient.mk γ) = g :=
    Quotient.inductionOn g fun γ => ⟨γ, rfl⟩
  rw [hlk, toAdd_inv, neg_neg]
  exact h.monodromy_eq_componentLinkingHom (fun x => Φ (stereoInv x))
    ((contMDiff_iff_contDiff.1
      (contMDiff_coe_sphere.comp (Φ.contMDiff.comp contMDiff_stereoInv))))
    (injective_fderiv_coe_diffeomorph_stereoInv Φ) (Φ.injective.comp stereoInv_injective)
    (fun _ => rfl)
    (fun L k' hL => by
      have hL' : L = k'.toSphere.mapDiffeo Φ := Link.ext fun i s => hL i s
      rw [hL', Link.sphereLinkingNumber_mapDiffeo _ _ hΦ, Link.sphereLinkingNumber_toSphere])
    (chartCompl k Φ) (fun _ => rfl) e γ

/-- **A Seifert matrix presents the homology of the covering of the linking number**, by
`T V - Vᵀ`. -/
theorem IsLinkingNumberCovering.isPresentationMatrix_of_isSphereSeifertMatrix
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {E : Type} [TopologicalSpace E]
    {p : E → K.complement} {t : E ≃ₜ E} (h : IsLinkingNumberCovering K p t) {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℤ} (hV : IsSphereSeifertMatrix K V) :
    _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] t.homologyModule
      ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C) := by
  obtain ⟨k, F, ν, hk, ⟨hF, hν, hν1, ho⟩, a, S₀, P, hsm, hb, hS₀, hP, rfl⟩ := hV
  have hS : IsSeifertMatrix k S₀ := isSeifertMatrix_of_curves hF hν hν1 ho hsm hb hS₀
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hk.symm.exists_diffeomorph_family_sphere
  have hor := Manifold.Orientation.preserves_of_diffeomorph_family
    (Manifold.sphereOrientation 3) ψ hψ hψ0 1
  obtain rfl : K = k.toSphere.mapDiffeo (ψ 1) := Link.ext fun i s => (hψ1 i s).symm
  have : PathConnectedSpace k.complement := pathConnectedSpace_compl_carrier_knot k
  obtain ⟨u⟩ := (inferInstance : Nonempty k.complement)
  obtain ⟨e₀, he₀⟩ := h.1.2.1 (chartCompl k (ψ 1) u)
  let φ : FundamentalGroup k.complement u →* Multiplicative ℤ := (k.componentLinkingHom 0 u)⁻¹
  have hφ : Function.Surjective φ := by
    obtain ⟨k', c, hc, -, -, hcC, -, hlw⟩ := exists_circle_linkingNumber_eq_one k
    obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop u
      (⟨fun z => ⟨c z, hcC z⟩, c.continuous.subtype_mk _⟩ : C(Circle, k.complement))
    have h1 : k.componentLinkingHom 0 u g = Multiplicative.ofAdd 1 := by
      rw [← hlw]
      exact linkingHom_eq_linkingWith _ _ (k.complementInclusion 0) hg c hc fun z => rfl
    refine Alexander.surjective_inv fun m => ⟨g ^ m.toAdd, ?_⟩
    rw [map_zpow, h1, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  obtain ⟨Ψ⟩ := h.nonempty_linearEquiv_deckHomology_chart hor ⟨e₀, he₀⟩ φ hφ fun _ => rfl
  have hC : (fun m : ℤ => (C m : ℤ[T;T⁻¹])) = Int.cast :=
    funext fun m => (map_intCast (C : ℤ →+* ℤ[T;T⁻¹]) m).trans (by simp)
  refine Module.IsPresentationMatrix.map_linearEquiv Ψ ?_
  have h0 := hS.isPresentationMatrix_of_eq_inv_componentLinkingHom u φ hφ fun _ => rfl
  rw [show (⇑C : ℤ → ℤ[T;T⁻¹]) = Int.cast from hC] at h0 ⊢
  exact h0.seifert_congr (T 1) hP

end Knot
