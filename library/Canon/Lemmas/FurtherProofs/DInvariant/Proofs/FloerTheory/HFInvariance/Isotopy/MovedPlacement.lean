import Canon.Lemmas.FloerTheory.HFInvariance.PointedMatching
import Canon.Lemmas.Manifold3.SurfaceIsotopyExtension
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinAdmissible.WindingBound

/-!
# Placed sets moved by isotopies of the surface

An isotopy of the surface of a Heegaard splitting extends to a homeomorphism of the manifold that
keeps both bodies and changes every map to the circle by a square, since the quotient lifts on
the surface and so on the manifold.  A homomorphism to `±1` does not see squares, so the moved
surface gives two systems of orientations the same difference.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.exists_homeomorph_mul_square`: the homeomorphism.
* `FurtherProofs.DInvariant.FloerTheory.isDual_image_homeomorph`: maps dual to a domain under a
  homeomorphism.
* `FurtherProofs.DInvariant.FloerTheory.hasTamedDifference_comp`: the differences on the moved
  surface. -/

open Set Function Topology HeegaardFloer

open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

variable {M : Type} [TopologicalSpace M] {g : ℕ} {H₁ H₂ : Set M} {S : Type}
  [TopologicalSpace S]

/-- **The extension of an isotopy of the surface**: a homeomorphism of the manifold that keeps
both bodies, agrees with the end of the isotopy and changes every map to the circle by a
square. -/
theorem exists_homeomorph_mul_square [T2Space M] {ι : S → M} {Φ : ℝ × S → S}
    (h : Manifold3.IsHeegaardSplitting g H₁ H₂) (hι : IsEmbedding ι)
    (hS : range ι = H₁ ∩ H₂) (hΦ : Continuous Φ) (hbij : ∀ t, Bijective fun x => Φ (t, x))
    (h0 : ∀ x, Φ (0, x) = x) :
    ∃ e : M ≃ₜ M, e '' H₁ = H₁ ∧ e '' H₂ = H₂ ∧ (∀ x, e (ι x) = ι (Φ (1, x))) ∧
      ∀ θ : C(M, Circle), ∃ u : C(M, Circle), ∀ y, θ (e y) = θ y * (u y * u y) := by
  let κ : S ≃ₜ ↥(H₁ ∩ H₂) := hι.toHomeomorph.trans (Homeomorph.setCongr hS)
  have hκ : ∀ x, (κ x : M) = ι x := fun x => rfl
  have hκ' : ∀ y, ι (κ.symm y) = y := fun y => by rw [← hκ, κ.apply_symm_apply]
  obtain ⟨e, he₁, he₂, he⟩ := h.exists_homeomorph_of_isotopy
    (Ψ := fun p : I × ↥(H₁ ∩ H₂) => κ (Φ (1 - (p.1 : ℝ), κ.symm p.2))) (by fun_prop)
    (fun t => κ.bijective.comp ((hbij (1 - (t : ℝ))).comp κ.symm.bijective))
    fun y => by simp [h0]
  have heι : ∀ x, e (ι x) = ι (Φ (1, x)) := fun x => by
    have := he (κ x)
    simpa [hκ] using this
  refine ⟨e, he₁, he₂, heι, fun θ => ?_⟩
  -- the quotient lifts along the isotopy
  let K : C(I × S, Circle) := ⟨fun p => θ (ι (Φ (p.1, p.2))) / θ (ι p.2), by fun_prop⟩
  have hK : ∀ x, K (0, x) = Circle.exp 0 := fun x => by simp [K, h0]
  let L := Circle.isCoveringMap_exp.liftHomotopy K (ContinuousMap.const S 0) hK
  have hL : ∀ p, Circle.exp (L p) = K p :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K _ hK)
  -- so it lifts on the manifold
  obtain ⟨f, hf, hfe⟩ :=
    FloerAnalysis.SpinAdmissible.liftsFromSurface_of_isHeegaardSplitting h hι hS
    (fun y => ((θ (e y) / θ y : Circle) : ℂ))
    (continuous_subtype_val.comp (by fun_prop : Continuous fun y => θ (e y) / θ y))
    (fun y => Circle.norm_coe _)
    ⟨⟨fun x => L (1, x) / (2 * π), by fun_prop⟩, fun x => by
      show ((θ (e (ι x)) / θ (ι x) : Circle) : ℂ) = Circle.exp (2 * π * (L (1, x) / (2 * π)))
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hL, heι]
      rfl⟩
  refine ⟨⟨fun y => Circle.exp (π * f y), by fun_prop⟩, fun y => ?_⟩
  rw [← div_eq_iff_eq_mul']
  show θ (e y) / θ y = Circle.exp (π * f y) * Circle.exp (π * f y)
  rw [← Circle.exp_add]
  apply Subtype.ext
  rw [hfe y, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- A homomorphism to `±1` does not see a square. -/
theorem map_eq_of_mul_square {θ θ' u : C(M, Circle)} (δ : C(M, Circle) →* ℤˣ)
    (h : ∀ y, θ' y = θ y * (u y * u y)) : δ θ' = δ θ := by
  rw [show θ' = θ * (u * u) from ContinuousMap.ext h, map_mul, map_mul, Int.units_mul_self,
    mul_one]

/-- A homeomorphism carries disjoint discs with given boundary circles to such discs. -/
theorem isDiscSystem_image_homeomorph {M' : Type} [TopologicalSpace M'] {d : ℕ} {H H' : Set M}
    {c : Fin d → Circle → M} {F : Fin d → Metric.closedBall (0 : ℂ) 1 → M} (e : M ≃ₜ M')
    (h : HasChernPairing.IsDiscSystem H H' c F) :
    HasChernPairing.IsDiscSystem (e '' H) (e '' H') (fun i => e ∘ c i) fun i => e ∘ F i := by
  refine ⟨fun i => ⟨e.isEmbedding.comp (h.1 i).1, ?_, fun z => ?_, fun z u hz => ?_⟩,
    fun i j hij => ?_⟩
  · rw [range_comp]
    exact image_mono (h.1 i).2.1
  · show e (F i z) ∈ e '' H' ↔ _
    rw [e.injective.mem_set_image]
    exact (h.1 i).2.2.1 z
  · exact congrArg e ((h.1 i).2.2.2 z u hz)
  · simp only [range_comp]
    exact (disjoint_image_iff e.injective).2 (h.2 hij)

/-- A homeomorphism carries a map dual to a domain to a map dual to the image domain. -/
theorem isDual_image_homeomorph {M' : Type} [TopologicalSpace M'] {d : ℕ} (e : M ≃ₜ M')
    {α β : Fin d → Circle → M} {φ : M → ℤ} {θ : M → ℂ}
    (h : HasChernPairing.IsDual H₁ H₂ α β φ θ) :
    HasChernPairing.IsDual (e '' H₁) (e '' H₂) (fun i => e ∘ α i) (fun i => e ∘ β i)
      (φ ∘ e.symm) (θ ∘ e.symm) := by
  obtain ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, hθ₁, hθ₂, hd⟩ := h
  have hset : ∀ {H : Set M} {F : Fin d → Metric.closedBall (0 : ℂ) 1 → M} {y : M'},
      y ∈ e '' H \ ⋃ i, range (e ∘ F i) → e.symm y ∈ H \ ⋃ i, range (F i) := by
    rintro H F y ⟨⟨x, hx, rfl⟩, hn⟩
    rw [e.symm_apply_apply]
    refine ⟨hx, fun hm => hn ?_⟩
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨i, z, congrArg e hz⟩
  refine ⟨fun i => e ∘ F₁ i, fun i => e ∘ F₂ i, f₁ ∘ e.symm, f₂ ∘ e.symm,
    isDiscSystem_image_homeomorph e hF₁, isDiscSystem_image_homeomorph e hF₂,
    hc₁.comp e.symm.continuous.continuousOn fun y hy => hset hy,
    hc₂.comp e.symm.continuous.continuousOn fun y hy => hset hy,
    fun y hy => hθ₁ _ (hset hy), fun y hy => hθ₂ _ (hset hy), ?_⟩
  rintro y ⟨hy, hn⟩
  rw [← image_inter e.injective] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  simp only [comp_apply, e.symm_apply_apply]
  refine hd x ⟨hx, fun hm => hn ?_⟩
  rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_union]
  exact mem_image_of_mem _ hm

variable [T2Space M]

/-- **The differences on a moved surface**: two systems with a difference on a placed set have it
also when the map of the surface is composed with the end of an isotopy of the surface. -/
theorem hasTamedDifference_comp (P : PlacedSet M) {õ õ' : TamedOrientations P.diagram}
    {δ : C(M, Circle) →* ℤˣ} (h : Manifold3.IsHeegaardSplitting g P.lowerBody P.upperBody)
    (hι : IsEmbedding P.map) (hS : range P.map = P.lowerBody ∩ P.upperBody)
    {Φ : ℝ × P.diagram.Surface → P.diagram.Surface} (hΦ : Continuous Φ)
    (hbij : ∀ t, Bijective fun x => Φ (t, x)) (h0 : ∀ x, Φ (0, x) = x)
    (hd : HasTamedDifference P õ õ' δ) :
    HasTamedDifference { P with map := fun x => P.map (Φ (1, x)) } õ õ' δ := by
  intro x hx φ T θ hw hT hθ
  obtain ⟨e, he₁, he₂, heι, hsq⟩ := exists_homeomorph_mul_square h hι hS hΦ hbij h0
  obtain ⟨u, hu⟩ := hsq θ
  have hback : ∀ (c : Fin P.diagram.d → Circle → P.diagram.Surface),
      (fun i => e.symm ∘ ((fun y => P.map (Φ (1, y))) ∘ c i)) = fun i => P.map ∘ c i := fun c => by
    funext i v
    exact e.symm_apply_eq.2 (heι _).symm
  have hθ' := isDual_image_homeomorph e.symm hθ
  rw [hback, hback, e.image_symm] at hθ'
  have h₁ : e ⁻¹' P.lowerBody = P.lowerBody := by
    nth_rw 1 [← he₁]
    exact e.injective.preimage_image _
  have h₂ : e ⁻¹' P.upperBody = P.upperBody := by
    nth_rw 1 [← he₂]
    exact e.injective.preimage_image _
  rw [h₁, h₂] at hθ'
  have := hd x hx φ (T ∘ e) (θ.comp ⟨e, e.continuous⟩) hw
    (fun p hp => by simpa [heι] using hT p hp) (by simpa [comp_def] using hθ')
  rwa [map_eq_of_mul_square δ (θ := θ) (θ' := θ.comp ⟨e, e.continuous⟩) hu] at this

end FurtherProofs.DInvariant.FloerTheory

end
