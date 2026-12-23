import Canon.Bridge.Proofs.Surface.JohnsonRealisation
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Kernel
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Realisation
import Canon.Surface.JohnsonHomomorphism.Proofs.TauGlue

/-!
# The Johnson homomorphism of the proofs

The proofs read the Torelli group of a surface of genus `g` with one boundary circle as a group of
automorphisms of a free group, the word Torelli group, and use on it the homomorphism
`StableMappingClass.Johnson.tau g` to the exterior cube of the exponent vectors.  In every marking
that sends the boundary circle to the surface word this is the official Johnson homomorphism
`Surface.IsJohnsonHomomorphism`.

## Main results

* `Published2.Links.JohnsonTau.exists_isJohnsonHomomorphism_iff_of_marking`: the two agree in a
  given marking.
* `Published2.Links.JohnsonTau.exists_isJohnsonHomomorphism_iff`: the same for every surface of
  positive genus with one boundary circle.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.JohnsonTau

open StableMappingClass StableMappingClass.Johnson FundamentalGroup
open Surface (IsOfType IsJohnsonHomomorphism IsJohnsonValue torelliGroup surfaceRelator Mod)
open Surface.Johnson (Homology wordStabilizer form expo)

/-- On an exterior cube the negative of a linear map induces the negative of the induced map. -/
theorem exteriorPower_map_three_neg {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (L : M →ₗ[R] N) :
    exteriorPower.map 3 (-L) = -exteriorPower.map 3 L := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
  have h := (exteriorPower.ιMulti R 3 (M := N)).map_smul_univ (fun _ => (-1 : R)) fun i => L (v i)
  simpa [Function.comp_def, Odd.neg_one_pow (show Odd 3 by decide)] using h

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} {x₀ : S}

/-- In a marking `μ` that sends the boundary circle to the surface word, a homomorphism from the
Torelli group to the exterior cube of the first homology is the official Johnson homomorphism if
and only if it is, up to one sign, the homomorphism `tau` of the proofs on the marked classes,
followed by the map of exterior cubes which `μ` induces. -/
theorem exists_isJohnsonHomomorphism_iff_of_marking [PathConnectedSpace S]
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (hS : IsOfType S g 1 0)
    {μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)} (c : C(Circle, S)) (hc : c 1 = x₀)
    (hci : Injective c) (hrange : range c = (𝓡∂ 2).boundary S)
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm))) =
      surfaceRelator g)
    (hz : ∀ φ : Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer g) :
    ∃ k : ℤ, k * k = 1 ∧
      ∀ τ : torelliGroup o →* Multiplicative (⋀[ℤ]^3 (firstHomologyGroup S)),
        IsJohnsonHomomorphism o x₀ hx₀ τ ↔ ∀ φ, τ φ = Multiplicative.ofAdd
          (k • exteriorPower.map 3 (markedHomology μ) (tau g (markedTorelli hx₀ hz φ)).toAdd) := by
  classical
  obtain ⟨k, hk, hform⟩ := exists_sign_form (o := o) hS c hc hci hrange hμ
  have hbij : Bijective (-markedHomology μ) :=
    (Equiv.neg (firstHomologyGroup S)).bijective.comp (markedHomology_bijective μ)
  let Le := LinearEquiv.ofBijective (-markedHomology μ) hbij
  have hneg : ∀ t, (-k) • exteriorPower.map 3 (markedHomology μ) t =
      k • exteriorPower.map 3 (-markedHomology μ) t := fun t => by
    rw [exteriorPower_map_three_neg, LinearMap.neg_apply, zsmul_neg, neg_zsmul]
  -- the value of a class in the marking
  have hval : ∀ Q, Manifold.IsHomologyIntersectionForm o (k := 1) Q →
      ∀ (φ : torelliGroup o) (f : Surface.diffeoGroup o (∅ : Set S)),
        (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ →
        IsJohnsonValue (fun a => (-markedHomology μ) (expo a)) Q
          (markedAction (o := o) hx₀ μ (QuotientGroup.mk f))
          (k • exteriorPower.map 3 (-markedHomology μ)
            (tau g (markedTorelli hx₀ hz φ)).toAdd) := fun Q hQ φ f hf => by
    rw [hf]
    exact isJohnsonValue_map (Q' := Q) (-markedHomology μ) hk (hform Q hQ)
      (isJohnsonValue_tau (markedTorelli hx₀ hz φ))
  refine ⟨-k, by rwa [neg_mul_neg], fun τ => ⟨fun ⟨Q, hQ, hτ⟩ φ => ?_, fun h => ?_⟩⟩
  · obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Mod o (∅ : Set S))
    have heq := Surface.IsJohnsonValue.eq
      (hF := (AddMonoidHom.toMultiplicative (-markedHomology μ).toAddMonoidHom).comp
        (FreeGroup.exponentVector (Fin g ⊕ Fin g)))
      ((Finsupp.basisSingleOne (R := ℤ) (ι := Fin g ⊕ Fin g)).map Le)
      (fun x => by simp [Le, FreeGroup.exponentVector]) (k := -k) (by rwa [neg_mul_neg])
      (fun x y => by
        rw [Module.Basis.map_apply, Module.Basis.map_apply, LinearEquiv.ofBijective_apply,
          LinearEquiv.ofBijective_apply, hform Q hQ, form_basis]
        ring) ((isJohnsonValue_marked_iff (μ := μ) hx₀ f Q _).2 (hτ φ f hf)) (hval Q hQ φ f hf)
    exact Multiplicative.toAdd.injective (heq.trans (hneg _).symm)
  · obtain ⟨Q, hQ, -⟩ :=
      hS.exists_isHomologyIntersectionForm_of_boundaryWord o c hci hrange hc μ hμ
    refine ⟨Q, hQ, fun φ f hf => (isJohnsonValue_marked_iff (μ := μ) hx₀ f Q _).1 ?_⟩
    rw [h φ, toAdd_ofAdd, hneg]
    exact hval Q hQ φ f hf

/-- **The Johnson homomorphism of the proofs is the official one.**  For a surface of genus `g ≥ 1`
with one boundary circle and a point on it there are a homomorphism `m` from the Torelli group onto
the word Torelli group, an isomorphism from `g ≥ 2` on, and an isomorphism `L` from exponent vectors
to the first homology, such that the official Johnson homomorphism is `tau g` after `m`, followed by
the isomorphism of exterior cubes induced by `L`. -/
theorem exists_isJohnsonHomomorphism_iff (o : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S g 1 0)
    (hg : 1 ≤ g) (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃ (m : torelliGroup o →* wordTorelli g) (L : Homology g ≃ₗ[ℤ] firstHomologyGroup S),
      Surjective m ∧ (2 ≤ g → Injective m) ∧
      ∀ τ : torelliGroup o →* Multiplicative (⋀[ℤ]^3 (firstHomologyGroup S)),
        IsJohnsonHomomorphism o x₀ hx₀ τ ↔
          ∀ φ, τ φ = Multiplicative.ofAdd
            (exteriorPower.map 3 L.toLinearMap (tau g (m φ)).toAdd) := by
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  obtain ⟨μ, c, hc, hci, hrange, hμ, -⟩ := Surface.exists_boundaryWordBasis o hg hS hx₀
  have honto : (markedAction (o := o) hx₀ μ).range = wordStabilizer g :=
    range_markedAction hS hg hx₀ μ c hc hci hrange (ε := 1) (hμ.trans (zpow_one _).symm)
  have hz : ∀ φ : Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer g :=
    fun φ => honto.le ⟨φ, rfl⟩
  obtain ⟨k, hk, h⟩ :=
    exists_isJohnsonHomomorphism_iff_of_marking hx₀ hS c hc hci hrange hμ hz
  have hL : ∃ L : Homology g ≃ₗ[ℤ] firstHomologyGroup S, ∀ t,
      exteriorPower.map 3 L.toLinearMap t = k • exteriorPower.map 3 (markedHomology μ) t := by
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one k hk) with rfl | rfl
    · exact ⟨LinearEquiv.ofBijective _ (markedHomology_bijective μ), fun t => (one_zsmul _).symm⟩
    · refine ⟨LinearEquiv.ofBijective (-markedHomology μ)
        ((Equiv.neg (firstHomologyGroup S)).bijective.comp (markedHomology_bijective μ)),
        fun t => ?_⟩
      rw [neg_one_zsmul, ← LinearMap.neg_apply, ← exteriorPower_map_three_neg]
      rfl
  obtain ⟨L, hL⟩ := hL
  refine ⟨markedTorelli hx₀ hz, L, fun α => ?_, fun hg2 φ ψ hφψ => Subtype.ext
    (injective_markedAction hS hg2 hx₀ μ (congrArg Subtype.val hφψ)), fun τ => ?_⟩
  · obtain ⟨φ, hφ⟩ := honto.ge α.2.1
    exact ⟨⟨φ, (mem_torelliGroup_iff hx₀ hz φ).2 (hφ ▸ α.2)⟩, Subtype.ext hφ⟩
  · simp only [hL]
    exact h τ

end Published2.Links.JohnsonTau
