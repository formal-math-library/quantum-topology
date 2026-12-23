import Canon.Bridge.Proofs.Lescop.ExponentialValue
import Canon.Bridge.Proofs.Lescop.Family
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Links3.Proofs.Knot.ConwayFunction
import Canon.Published3.Knot.ConwayNumerator

/-!
# The numerator of the Alexander–Conway function of a sublink

For a link of period one, the numerator of a sublink is given by a set of components, and its
exponents are those of the squares of the variables, so half of the exponents of the official
numerator.  The two notions agree for every sublink.

## Main results

* `Published3.Links.ConwayNumerator.isSublinkNumerator_iff`: the sublinks given by a set.
* `Published3.Links.ConwayNumerator.isConwayNumerator_iff`: the sublinks given by an embedding.
-/

noncomputable section

open AddMonoidAlgebra Canon Complex Function Lescop
open scoped Manifold Topology

namespace Published3.Links.ConwayNumerator

variable {m n : ℕ}

/-- Halving the exponents does not change the values. -/
theorem squaresHom_half (P : AddMonoidAlgebra ℤ (Fin n → ℤ)) (w : Fin n → ℂ) :
    squaresHom w (halveExponents (.refl _) P) = valueAtExp P w :=
  squaresHom_halveExponents _ P w

/-- Halving the exponents commutes with adding the variables of the other components. -/
theorem halveExponents_extend (σ : Fin m ↪ Fin n) (D : AddMonoidAlgebra ℤ (Fin m → ℤ)) :
    halveExponents (.refl _) (mapDomain (fun v => extend σ v 0) D) =
      mapDomain (fun v => extend σ v 0) (mapDomain (fun v i => (v i : ℚ) / 2) D) := by
  ext : 1
  simp only [halveExponents, coeff_mapDomain, ← Finsupp.mapDomain_comp]
  congr 1
  funext v i
  by_cases hi : ∃ j, σ j = i
  · obtain ⟨j, rfl⟩ := hi
    simp [σ.injective.extend_apply]
  · simp [extend_apply' _ _ _ hi]

/-- Two polynomials with the same values off the poles are equal. -/
theorem eq_of_squaresHom_eq {p q : AddMonoidAlgebra ℤ (Fin n → ℚ)}
    (h : ∀ u : Fin n → ℂ, (∀ i, exp (u i) ≠ exp (-u i)) → squaresHom u p = squaresHom u q) :
    p = q := by
  refine sub_eq_zero.1 (squaresHom_eq_zero_of_eventually (u₀ := fun _ => 1) ?_)
  have h1 : ∀ᶠ u : Fin n → ℂ in 𝓝 fun _ => 1, ∀ i, exp (u i) ≠ exp (-u i) := by
    refine Filter.eventually_all.2 fun i => ?_
    have hc : Continuous fun u : Fin n → ℂ => exp (u i) - exp (-u i) := by fun_prop
    refine (hc.continuousAt.eventually_ne (y := 0) ?_).mono fun u hu he => hu (sub_eq_zero.2 he)
    rw [sub_ne_zero, ← ofReal_one, ← ofReal_neg, ← ofReal_exp, ← ofReal_exp]
    exact fun he => by
      have := Real.exp_injective (ofReal_injective he)
      norm_num at this
  filter_upwards [h1] with u hu
  rw [map_sub, h u hu, sub_self]

/-- The value of a polynomial in the variables of a sublink, in terms of the Alexander–Conway
function with this polynomial as numerator. -/
theorem squaresHom_extend (σ : Fin m ↪ Fin n) (p : AddMonoidAlgebra ℤ (Fin m → ℚ)) {u : Fin n → ℂ}
    (hu : ∀ i, exp (u i) ≠ exp (-u i)) :
    squaresHom u (mapDomain (fun v => extend σ v 0) p) =
      alexanderConwayValue p (u ∘ σ) *
        if m = 1 then ∏ j, (exp (u (σ j)) - exp (-u (σ j))) else 1 := by
  rw [squaresHom_mapDomain_extend, alexanderConwayValue_eq_squaresHom]
  refine (div_mul_cancel₀ _ ?_).symm
  split_ifs
  · exact Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hu (σ j))
  · exact one_ne_zero

/-- **Numerators of a sublink given by a set of components.**  A polynomial is the numerator of the
sublink of a link of period one exactly when it is the official numerator with halved exponents. -/
theorem isSublinkNumerator_iff {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {C : Finset (Fin n)} {q : AddMonoidAlgebra ℤ (Fin n → ℚ)} :
    L.toPeriodOne.IsSublinkNumerator C q ↔
      ∃ P, IsConwayNumerator L.toSphere (C.orderEmbOfFin rfl).toEmbedding P ∧
        halveExponents (.refl _) P = q := by
  set σ := (C.orderEmbOfFin rfl).toEmbedding
  constructor
  · rintro ⟨p, hf, hp, h1, rfl⟩
    obtain ⟨D, rfl⟩ := ConwayFunction.exists_half
      ((SymmetrisedAlexander.isSymmetrisedAlexanderPolynomial_iff (L.sublink σ) p).1 hp)
    have hq := halveExponents_extend σ D
    refine ⟨_, ⟨_, (ConwayFunction.isAlexanderConwayFunction_iff (L := L.sublink σ)).1 hf,
      fun u hu => ?_⟩, hq⟩
    rw [← squaresHom_half, hq]
    exact squaresHom_extend σ _ hu
  · rintro ⟨P, ⟨F, hF, hP⟩, rfl⟩
    have hf : (L.sublink σ).toPeriodOne.IsAlexanderConwayFunction F :=
      ConwayFunction.isAlexanderConwayFunction_iff.2 hF
    obtain ⟨-, p, hp, h1, rfl⟩ := hf.1
    refine ⟨p, hf, hp, h1, eq_of_squaresHom_eq fun u hu => ?_⟩
    rw [squaresHom_half, hP u hu]
    exact (squaresHom_extend σ p hu).symm

/-- The diagrams of a link of the 3-sphere with its components numbered differently. -/
theorem isNumberedDiagramOfSphere_reindex {D : Diagram.PD} {o : D.Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {e : D.Component ≃ Fin n} (h : D.IsNumberedDiagramOfSphere o K e) (σ : Equiv.Perm (Fin n)) :
    D.IsNumberedDiagramOfSphere o (K.reindex σ) (e.trans σ.symm) := by
  obtain ⟨L, E, comp, par, hL, hE, hm, he⟩ := h
  exact ⟨L.reindex σ, E.reindex σ, _, par, hL.reindex σ, hE.reindex σ, hm.reindex σ,
    fun d => congrArg σ.symm (he d)⟩

/-- The numerator depends only on the set of the components of the sublink. -/
theorem isConwayNumerator_of_range_eq
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {m' : ℕ}
    {f : Fin m ↪ Fin n} {g : Fin m' ↪ Fin n} (h : Set.range f = Set.range g)
    {P : AddMonoidAlgebra ℤ (Fin n → ℤ)} (hP : IsConwayNumerator K f P) :
    IsConwayNumerator K g P := by
  obtain rfl : m = m' := by
    have := (Nat.card_range_of_injective f.injective).symm.trans
      ((congrArg (fun s : Set (Fin n) => Nat.card s) h).trans
        (Nat.card_range_of_injective g.injective))
    simpa using this
  obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (Fin m), σ.toEmbedding.trans f = g :=
    ⟨(Equiv.ofInjective g g.injective).trans
      ((Equiv.setCongr h.symm).trans (Equiv.ofInjective f f.injective).symm),
      DFunLike.ext _ _ fun j => Equiv.apply_ofInjective_symm f.injective _⟩
  obtain ⟨F, ⟨hm, D, o, e, hD, hF⟩, hP⟩ := hP
  refine ⟨fun u => F (u ∘ σ.symm), ⟨hm, D, o, _, isNumberedDiagramOfSphere_reindex hD σ,
    fun u => hF _⟩, fun u hu => (hP u hu).trans (congrArg₂ _ (congrArg F ?_) ?_)⟩
  · funext j
    simp
  · exact if_congr Iff.rfl (Equiv.prod_comp σ fun j => exp (u (f j)) - exp (-u (f j))).symm rfl

/-- **Numerators of a sublink given by an embedding.**  A Laurent polynomial is officially the
numerator of a sublink exactly when, with halved exponents, it is the numerator of the sublink of
the link of period one with the same components. -/
theorem isConwayNumerator_iff {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {f : Fin m ↪ Fin n} {P : AddMonoidAlgebra ℤ (Fin n → ℤ)} :
    IsConwayNumerator L.toSphere f P ↔
      L.toPeriodOne.IsSublinkNumerator (Finset.univ.map f) (halveExponents (.refl _) P) := by
  have h : Set.range f = Set.range ((Finset.univ.map f).orderEmbOfFin rfl).toEmbedding := by
    simp
  refine Iff.trans ⟨isConwayNumerator_of_range_eq h, isConwayNumerator_of_range_eq h.symm⟩
    (Iff.trans ?_ isSublinkNumerator_iff.symm)
  refine ⟨fun h => ⟨P, h, rfl⟩, ?_⟩
  rintro ⟨Q, hQ, h⟩
  rwa [← mapDomain_injective (fun v w hvw => funext fun i => ?_) h]
  simpa using congrFun hvw i

end Published3.Links.ConwayNumerator
