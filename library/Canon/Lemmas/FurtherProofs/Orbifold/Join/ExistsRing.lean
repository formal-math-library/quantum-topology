/-
Products of closed two-orbifolds and the circle exist.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Ring
import Canon.Lemmas.FurtherProofs.Orbifold.Remodel
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Circle

/-!
# Existence of products of two-orbifolds and the circle

The product of a closed two-orbifold `S` and the circle is a closed three-orbifold, and a bundle
over `S` gives a bundle over it.  If it consists of slices, these are the slices round the punctured
plane.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_agreesAlong_refl`: other models.
* `FurtherProofs.Orbifold.Join.exists_ring`: the product.
* `FurtherProofs.Orbifold.Join.IsRing.of_isDivision`,
  `FurtherProofs.Orbifold.Join.IsRing.isDivision`: the slices.
-/

open scoped Manifold ContDiff Quaternion Topology Real
open Set Filter Function Module

noncomputable section

namespace FurtherProofs.Orbifold

open SliceType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The linear map gives a change of models without boundary. -/
def ModelChange.ofLinear {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless] (L : E ≃L[ℝ] E') : ModelChange I I' where
  linear := L
  space := I.toHomeomorph.trans (L.toHomeomorph.trans I'.toHomeomorph.symm)
  apply_space x := I'.toHomeomorph.apply_symm_apply (L (I x))

/-- **Other models** of the same dimension: the space is an orbifold with the same bundle over
them. -/
theorem QuaternionBundle.exists_agreesAlong_refl [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] (h : finrank ℝ E = finrank ℝ E')
    (F : QuaternionBundle T) :
    ∃ (_ : OrbifoldSpace I' X) (T' : MetricFrame I' X n) (F' : QuaternionBundle T'),
      F.AgreesAlong F'.toMetricBundle (.refl X) := by
  let c : ModelChange I I' := .ofLinear I I' (ContinuousLinearEquiv.ofFinrankEq h)
  have h1 := F.isIdentification_remodel c
  have h2 : F.AgreesAlong (F.remodel c).toMetricBundle
      (OpenPartialHomeomorph.refl X : OpenPartialHomeomorph X (Remodel c X)) :=
    ⟨h1.toIsIdentification.isPositive, h1.isCovered⟩
  exact ⟨inferInstanceAs (OrbifoldSpace I' (Remodel c X)), T.remodel c, F.remodel c, h2⟩

namespace Join

variable {S : Type} [TopologicalSpace S] [OrbifoldSpace I S] {T : MetricFrame I S 2}
  {G : QuaternionBundle T}

/-- **The product** of a closed two-orbifold and the circle, with the bundle which comes from the
first factor. -/
theorem exists_ring [I.Boundaryless] [T2Space S] [CompactSpace S] [Nonempty S]
    (hE : finrank ℝ E = 2) (G : QuaternionBundle T) :
    ∃ (_ : OrbifoldSpace (𝓡 3) (S × Circle)) (T₀ : MetricFrame (𝓡 3) (S × Circle) 3)
      (F : QuaternionBundle T₀), ∀ p,
        G.cylinder.AgreesAt F.toMetricBundle (fun p => (p.2, Circle.exp (-(2 * π * p.1)))) p := by
  obtain ⟨_, T₁, F₁, h1⟩ := G.exists_agreesAt_exp
  obtain ⟨O, T₀, F, h2⟩ := F₁.exists_agreesAlong_refl (I' := 𝓡 3) (by simp [hE])
  exact ⟨O, T₀, F, fun p => (h2.agreesAt (mem_univ _)).comp (h1 p)⟩

variable [OrbifoldSpace (𝓡 3) (S × Circle)] {T₀ : MetricFrame (𝓡 3) (S × Circle) 3}
  {F : QuaternionBundle T₀}

/-- **Maps to the product** and the circle have angles near each point. -/
theorem exists_angle (hF : ∀ p, G.cylinder.AgreesAt F.toMetricBundle
      (fun p => (p.2, Circle.exp (-(2 * π * p.1)))) p)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I' X] {T' : MetricFrame I' X 3} {F' : MetricBundle T' ℍ[ℝ]} {y : X → S × Circle}
    {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : X} (h : F'.IsCoveredAt F.toMetricBundle y U x) :
    ∃ θ : X → ℝ, (∀ᶠ z in 𝓝 x, (y z).2 = Circle.exp (-(2 * π * θ z))) ∧
      F'.IsCoveredAt G.cylinder.toMetricBundle (fun z => (θ z, (y z).1)) U x := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective (y x).2
  obtain ⟨e, he, he', hGF⟩ := hF (-t / (2 * π), (y x).1)
  have h1 : e (-t / (2 * π), (y x).1) = y x := he'.eq_of_nhds.trans (Prod.ext rfl (by
    rw [← ht, mul_div_cancel₀ _ Real.two_pi_pos.ne', neg_neg]))
  have h2 : y x ∈ e.target := h1 ▸ e.map_source he
  have h3 : e.symm (y x) = (-t / (2 * π), (y x).1) :=
    (congrArg e.symm h1.symm).trans (e.left_inv he)
  have h4 : ∀ᶠ z in 𝓝 x, ((e.symm (y z)).2, Circle.exp (-(2 * π * (e.symm (y z)).1))) = y z := by
    have h5 := (e.symm.continuousAt h2).tendsto.comp h.continuousAt
    rw [h3] at h5
    filter_upwards [h5.eventually he', h.continuousAt.eventually_mem (e.open_target.mem_nhds h2)]
      with z hz hz' using hz.symm.trans (e.right_inv hz')
  refine ⟨fun z => (e.symm (y z)).1, h4.mono fun z hz => (congrArg Prod.snd hz).symm,
    ((hGF.symm.agreesAt h2).comp_isCoveredAt h).congr (h4.mono fun z hz => ?_)⟩
  exact Prod.ext rfl (congrArg Prod.fst hz).symm

variable {𝒮 : Type*} [SliceType 𝒮] {η : Type} {K : η → 𝒮}
  {y : ∀ j, (datum (K j)).Slice → S × Circle} {m : ∀ j, (datum (K j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The product consists of the slices round the punctured plane. -/
theorem IsRing.isDivision (h : IsRing K G y m) (hF : ∀ p, G.cylinder.AgreesAt F.toMetricBundle
      (fun p => (p.2, Circle.exp (-(2 * π * p.1)))) p) : IsDivision K F y m where
  isCoveredAt j x := by
    obtain ⟨θ, h1, h2⟩ := h.isCoveredAt j x
    exact ((hF _).comp_isCoveredAt h2).congr (h1.mono fun z hz => Prod.ext rfl hz)
  map_mul := h.map_mul
  bijective := h.bijective

/-- **The slices** of which the product consists. -/
theorem IsRing.of_isDivision (h : IsDivision K F y m)
    (hF : ∀ p, G.cylinder.AgreesAt F.toMetricBundle
      (fun p => (p.2, Circle.exp (-(2 * π * p.1)))) p) : IsRing K G y m where
  isCoveredAt j x := exists_angle hF (h.isCoveredAt j x)
  map_mul := h.map_mul
  bijective := h.bijective

end Join

end FurtherProofs.Orbifold
