/-
A link of the 3-sphere has only one coefficient zeta.
-/
import Canon.Lemmas.Lescop.StateSumInvariance
import Canon.Lemmas.Lescop.ZetaValues

/-!
# Uniqueness of Lescop's coefficient `ζ`

All diagrams of a link with two components or more have the same factor of their state sums, and
the potential polynomial of a diagram is this factor.  So `ζ` does not depend on the diagram, and
neither does the value of the formula.

## Main results

* `Lescop.IsZeta.unique`, `Lescop.existsUnique_isZeta_of_pos`.
* `Lescop.IsFormulaValue.unique`, `Lescop.exists_isFormulaValue`.
-/

noncomputable section

namespace Lescop

open Diagram LinkPoly
open scoped Manifold

/-- Renaming the variables keeps the mixed derivative. -/
theorem mixedDerivative_mapDomain_comp {ι κ : Type*} [Fintype ι] [Fintype κ] (ε : κ ≃ ι)
    (P : AddMonoidAlgebra ℤ (ι → ℤ)) :
    mixedDerivative (AddMonoidAlgebra.mapDomainRingHom ℤ
      (AddMonoidHom.mk' (fun v : ι → ℤ => v ∘ ε) fun _ _ => rfl) P) = mixedDerivative P := by
  simp only [mixedDerivative, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain,
    AddMonoidAlgebra.coeff_ofCoeff, AddMonoidHom.mk'_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by push_cast; ring]
  exact Finsupp.sum_congr fun v _ => congrArg _ (Fintype.prod_equiv ε _ _ fun _ => rfl)

/-- A potential polynomial is the factor of the state sums, at every value of the variables in a
field where they differ from their inverses. -/
theorem IsPotentialPolynomial.apply_eq_of_hasFactor {D : PD} {o : D.Orientation}
    {P : AddMonoidAlgebra ℤ (D.Component → ℤ)} (hP : IsPotentialPolynomial D o P)
    (hne : Nonempty (D.Dart ⊕ Fin D.loops)) {K : Type*} [Field K]
    (f : AddMonoidAlgebra ℤ (D.Component → ℤ) →+* K) {x : D.Component → Kˣ}
    (hf : ∀ a, Units.map f.toMonoidHom (componentVariable D a) = x a)
    (hx : ∀ a, (x a : K) - (x a : K)⁻¹ ≠ 0) {r : K} (hr : HasFactor D o x r) : f P = r := by
  obtain ⟨b⟩ := hne
  set a := Sum.elim D.componentOf D.loopComponent b
  have hfd : f ((componentVariable D a : AddMonoidAlgebra ℤ (D.Component → ℤ)) -
      ((componentVariable D a)⁻¹ : (AddMonoidAlgebra ℤ (D.Component → ℤ))ˣ)) =
        (x a : K) - ((x a)⁻¹ : Kˣ) := by
    rw [map_sub, ← hf, ← map_inv]
    rfl
  refine mul_right_cancel₀ (b := (x a : K) - ((x a)⁻¹ : Kˣ))
    (by rw [Units.val_inv_eq_inv_val]; exact hx a) ?_
  rw [← hfd, ← map_mul, ← hP b, map_potentialSum_hom, hfd]
  simp only [hf]
  exact hr b

variable {n : ℕ}

/-- **A link of the 3-sphere has at most one `ζ`.** -/
theorem IsZeta.unique {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {z z' : ℚ} (hz : IsZeta L z) (hz' : IsZeta L z') : z = z' := by
  obtain ⟨D, o, hD, hval⟩ := hz
  rcases hval with ⟨rfl, hval⟩ | ⟨hn, P, hP, rfl⟩
  · rw [hval, (isZeta_knot_iff hD z').1 hz']
  obtain ⟨D', o', hD', hval'⟩ := hz'
  rcases hval' with ⟨rfl, -⟩ | ⟨-, P', hP', rfl⟩
  · omega
  obtain ⟨L₀, hL, hD₀⟩ := hD
  obtain ⟨L₁, hL', hD₁⟩ := hD'
  congr 1
  have harc : ∀ {E : PD} {p : E.Orientation}
      {M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n},
      E.IsDiagramOf p M → Nonempty (E.Dart ⊕ Fin E.loops) := fun {E p M} hE => by
    have : Nonempty E.Component := Fintype.card_pos_iff.1 (by
      rw [hE.toSphere.card_component]; omega)
    obtain ⟨⟨⟨d⟩⟩ | i⟩ := this
    exacts [⟨.inl d⟩, ⟨.inr i⟩]
  obtain ⟨ε, hε⟩ := exists_componentEquiv_hasFactor hn hD₀ hD₁
    (Knot.Link.isotopic_of_isotopic_toSphere (hL.symm.trans hL'))
  let A := AddMonoidAlgebra ℤ (D.Component → ℤ)
  let F : A →+* FractionRing A := algebraMap A (FractionRing A)
  let Φ : AddMonoidAlgebra ℤ (D'.Component → ℤ) →+* AddMonoidAlgebra ℤ (D.Component → ℤ) :=
    AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mk' (fun v => v ∘ ε) fun _ _ => rfl)
  let x : D.Component → (FractionRing A)ˣ := fun a =>
    Units.map F.toMonoidHom (componentVariable D a)
  have hinj : Function.Injective F := IsFractionRing.injective _ _
  have hx : ∀ a, (x a : FractionRing A) - (x a : FractionRing A)⁻¹ ≠ 0 := fun a h0 =>
    componentVariable_sub_inv_ne_zero D a (hinj (by
      rw [map_zero, ← h0, map_sub, ← Units.val_inv_eq_inv_val, ← map_inv]
      rfl))
  obtain ⟨r, hr, hr'⟩ := hε _ x hx
  have h1 := hP.apply_eq_of_hasFactor (harc hD₀) F (fun _ => rfl) hx hr
  have hvar : ∀ a, Units.map Φ.toMonoidHom (componentVariable D' a) =
      componentVariable D (ε.symm a) := fun a => Units.ext <| by
    have hv : (Pi.single a 1 : D'.Component → ℤ) ∘ ε = Pi.single (ε.symm a) 1 :=
      funext fun j => by simp [Pi.single_apply, ε.eq_symm_apply]
    simp [Φ, componentVariable, hv]
  have h2 := hP'.apply_eq_of_hasFactor (harc hD₁) (F.comp Φ) (x := x ∘ ε.symm)
    (fun a => by rw [Function.comp_apply]; exact congrArg (Units.map F.toMonoidHom) (hvar a))
    (fun a => hx _) hr'
  rw [hinj (h1.trans h2.symm)]
  exact mixedDerivative_mapDomain_comp ε P'

/-- **Every link of the 3-sphere with a component has exactly one `ζ`.** -/
theorem existsUnique_isZeta_of_pos (hn : 0 < n)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃! z, IsZeta L z :=
  (exists_isZeta hn L).elim fun z hz => ⟨z, hz, fun _ hy => hy.unique hz⟩

/-- Every framed link has a value of the formula. -/
theorem exists_isFormulaValue
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ x, IsFormulaValue L x := by
  classical
  choose z hz using fun J : {J : Finset (Fin n) // J.Nonempty} =>
    exists_isZeta (Finset.card_pos.2 J.2) (L.toLink.sublink (J.1.orderEmbOfFin rfl).toEmbedding)
  exact ⟨_, fun J => if h : J.Nonempty then z ⟨J, h⟩ else 0,
    fun J hJ => by simpa [dif_pos hJ] using hz ⟨J, hJ⟩, rfl⟩

/-- **A framed link has at most one value of the formula.** -/
theorem IsFormulaValue.unique
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {x y : ℚ} (hx : IsFormulaValue L x) (hy : IsFormulaValue L y) : x = y := by
  obtain ⟨ζ, hζ, rfl⟩ := hx
  obtain ⟨ξ, hξ, rfl⟩ := hy
  congr 1
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [(hζ J (Finset.mem_filter.1 hJ).2).unique (hξ J (Finset.mem_filter.1 hJ).2)]

end Lescop

end
