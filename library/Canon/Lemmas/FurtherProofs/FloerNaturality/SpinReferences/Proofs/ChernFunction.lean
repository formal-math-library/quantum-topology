/-
The pairing with the first Chern class as a function of maps from the surface to the circle.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.WindingBound

/-!
# The pairing as a function on the surface

Let a surface lie in a three-manifold so that a map to the circle that lifts on the surface lifts on
the whole manifold.  Then the pairing of a class of nowhere vanishing fields with a periodic domain
is one additive function of the map to the circle on the surface that is dual to the domain.

## Main definitions

* `FurtherProofs.FloerNaturality.HasSurfaceClass`: the class on the surface of a map.
* `FurtherProofs.FloerNaturality.IsChernFunction`: additive functions that give the pairing.

## Main results

* `FurtherProofs.FloerNaturality.exists_isChernFunction`: they exist.
-/

open scoped Manifold ContDiff Real Topology
open Set Manifold MeasureTheory
open FloerAnalysis FloerAnalysis.SpinAdmissible HeegaardFloer SeibergWitten

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] {ι : X → M} {θ θ' : M → ℂ}
  {u u' : C(X, AddCircle (1 : ℝ))}

/-- The classes modulo integers of real functions. -/
def realClass : C(X, ℝ) →+ C(X, AddCircle (1 : ℝ)) :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).compLeftContinuous X
    (AddCircle.continuous_mk' 1)

/-- The class at a point. -/
@[simp] theorem realClass_apply (g : C(X, ℝ)) (x : X) :
    realClass g x = (g x : AddCircle (1 : ℝ)) := rfl

/-- On the surface placed by `ι` the map `θ` to the circle is `u`, up to a real exponential. -/
def HasSurfaceClass (ι : X → M) (θ : M → ℂ) (u : C(X, AddCircle (1 : ℝ))) : Prop :=
  ∃ g : C(X, ℝ), ∀ x, θ (ι x) = AddCircle.toCircle ((realClass g + u) x)

omit [TopologicalSpace M] in
/-- The class of a product is the sum. -/
theorem HasSurfaceClass.mul (h : HasSurfaceClass ι θ u) (h' : HasSurfaceClass ι θ' u') :
    HasSurfaceClass ι (fun x => θ x * θ' x) (u + u') := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  refine ⟨g + g', fun x => ?_⟩
  show θ (ι x) * θ' (ι x) = _
  rw [hg, hg', ← Circle.coe_mul, ← AddCircle.toCircle_add, ← ContinuousMap.add_apply, map_add,
    add_add_add_comm]

omit [TopologicalSpace M] in
/-- The class of the conjugate is the negative. -/
theorem HasSurfaceClass.conj (h : HasSurfaceClass ι θ u) :
    HasSurfaceClass ι (fun x => starRingEnd ℂ (θ x)) (-u) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨-g, fun x => ?_⟩
  show starRingEnd ℂ (θ (ι x)) = _
  rw [hg, ← Circle.coe_inv_eq_conj, ← AddCircle.toCircle_neg, ← ContinuousMap.neg_apply, map_neg,
    neg_add]

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The additive function `χ` of maps from the surface to the circle gives the pairing of the class
`s` with every periodic domain, as its value at the map dual to the domain, and vanishes at maps
that lift to real functions. -/
structure IsChernFunction (ι : X → M) (o : Manifold.Orientation (𝓡 3) M)
    (s : Manifold.VectorFieldClass (𝓡 3) M) (χ : C(X, AddCircle (1 : ℝ)) →+ ℝ) : Prop where
  /-- Maps with a lift have value zero. -/
  eq_zero : ∀ g : C(X, ℝ), χ (realClass g) = 0
  /-- The value is the pairing. -/
  eq : ∀ {d : ℕ} {H₁ H₂ : Set M} {α β : Fin d → Circle → M} {φ : M → ℤ} {k : ℤ}
    {u : C(X, AddCircle (1 : ℝ))}, HasChernPairing o H₁ H₂ α β φ s k →
      (∀ θ, Continuous θ → (∀ x, ‖θ x‖ = 1) → HasChernPairing.IsDual H₁ H₂ α β φ θ →
        HasSurfaceClass ι θ u) → (k : ℝ) = χ u

/-- **The pairing is a function of the map on the surface.** -/
theorem exists_isChernFunction (hι : LiftsFromSurface ι) (o : Manifold.Orientation (𝓡 3) M)
    (s : Manifold.VectorFieldClass (𝓡 3) M) :
    ∃ χ : C(X, AddCircle (1 : ℝ)) →+ ℝ, IsChernFunction ι o s χ := by
  classical
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  borelize M
  by_cases hex : ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : M) → TangentSpace (𝓡 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
      Manifold.VectorFieldClass.mk u hu = s ∧
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
  swap
  · refine ⟨0, fun _ => rfl, fun hk _ => (hex ?_).elim⟩
    obtain ⟨e, he, u, hu, θ, ho, hs, hus, -⟩ := hk
    exact ⟨e, he, u, hu, ho, hs, hus⟩
  obtain ⟨e, he, v, hv, ho, rfl, hvs⟩ := hex
  let D : (M → ℂ) → ℝ := fun θ => 2 * IsTuraevClass.degree o he θ v
  let Λ : AddSubgroup C(X, AddCircle (1 : ℝ)) :=
    { carrier := {u | ∃ θ : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ ∧ (∀ x, ‖θ x‖ = 1) ∧
        HasSurfaceClass ι θ u}
      zero_mem' := ⟨fun _ => 1, contMDiff_const, fun _ => norm_one, 0, fun x => by simp⟩
      add_mem' := by
        rintro u u' ⟨θ, hθ, hθ1, hu⟩ ⟨θ', hθ', hθ'1, hu'⟩
        exact ⟨_, (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hθ.prodMk_space hθ'),
          fun x => by simp [hθ1, hθ'1], hu.mul hu'⟩
      neg_mem' := by
        rintro u ⟨θ, hθ, hθ1, hu⟩
        exact ⟨_, Complex.conjCLE.contDiff.comp_contMDiff hθ, fun x => by simp [hθ1], hu.conj⟩ }
  -- the value depends on the class only
  have key : ∀ {θ θ' : M → ℂ} {u : C(X, AddCircle (1 : ℝ))}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ' → (∀ x, ‖θ x‖ = 1) → (∀ x, ‖θ' x‖ = 1) →
      HasSurfaceClass ι θ u → HasSurfaceClass ι θ' u → D θ = D θ' := by
    intro θ θ' u hθ hθ' hθ1 hθ'1 hu hu'
    obtain ⟨g, hg⟩ := hu
    obtain ⟨g', hg'⟩ := hu'
    have hne : ∀ x, θ' x ≠ 0 := fun x h => by simpa [h] using hθ'1 x
    obtain ⟨f, hf, hfθ⟩ := hι (fun x => θ x / θ' x) (hθ.continuous.div₀ hθ'.continuous hne)
      (fun x => by simp [hθ1, hθ'1]) ⟨g - g', fun x => by
        have e : (realClass g + u) x + -(realClass g' + u) x = realClass (g - g') x := by
          rw [← ContinuousMap.neg_apply, ← ContinuousMap.add_apply, map_sub, neg_add_rev,
            add_assoc, add_neg_cancel_left, sub_eq_add_neg]
        rw [hg, hg', ← Circle.coe_div, div_eq_mul_inv, ← AddCircle.toCircle_neg,
          ← AddCircle.toCircle_add, e, realClass_apply, AddCircle.toCircle_apply_mk, div_one]⟩
    show 2 * IsTuraevClass.degree o he θ v = 2 * IsTuraevClass.degree o he θ' v
    rw [degree_eq_of_lift o he ho hθ hθ' hθ'1 hf
      (fun x => by rw [← hfθ x, mul_div_cancel₀ _ (hne x)]) hvs hv.2.1]
  let T : Λ →+ ℝ := AddMonoidHom.mk' (fun u => D u.2.choose) fun u u' => by
    obtain ⟨hθ, hθ1, hu⟩ := u.2.choose_spec
    obtain ⟨hθ', hθ'1, hu'⟩ := u'.2.choose_spec
    obtain ⟨hη, hη1, hw⟩ := (u + u').2.choose_spec
    have hm : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => u.2.choose x * u'.2.choose x :=
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hθ.prodMk_space hθ')
    rw [key hη hm hη1 (fun x => by simp [hθ1, hθ'1]) hw (hu.mul hu')]
    simp only [D]
    rw [degree_mul he ho hθ hθ' hθ1 hθ'1 hvs hv.2.1, mul_add]
  have hT : ∀ {θ : M → ℂ} {u : Λ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ → (∀ x, ‖θ x‖ = 1) →
      HasSurfaceClass ι θ u.1 → T u = D θ := fun {θ u} hθ hθ1 hu =>
    have h := u.2.choose_spec
    key h.1 hθ h.2.1 hθ1 h.2.2 hu
  obtain ⟨χ, hχ⟩ := Module.Baer.extension_property_addMonoidHom (Module.Baer.of_divisible ℝ)
    Λ.subtype Subtype.val_injective T
  have hχ' : ∀ u : Λ, χ u.1 = T u := DFunLike.congr_fun hχ
  refine ⟨χ, fun g => ?_, fun {d H₁ H₂ α β φ k u} hk hc => ?_⟩
  · have h1 : HasSurfaceClass ι (fun _ => 1) (realClass g) := ⟨-g, fun x => by simp⟩
    have h0 : HasSurfaceClass ι (fun _ => 1) 0 := ⟨0, fun x => by simp⟩
    have e := hχ' ⟨realClass g, _, contMDiff_const, fun _ => norm_one, h1⟩
    rw [hT contMDiff_const (fun _ => norm_one) h1, ← hT (u := 0) contMDiff_const
      (fun _ => norm_one) h0, map_zero] at e
    exact e
  · obtain ⟨e', he', v', hv', θ, ho', hs', hvs', hθ, hθ1, hd, hk⟩ := hk
    have hu := hc θ hθ.continuous hθ1 hd
    have e1 : IsTuraevClass.degree o he θ v = IsTuraevClass.degree o he' θ v' :=
      (integral_wedgeOne_halfChernForm_eq_of_homologous o he ho hθ hθ1 hvs hv.2.1 hvs' hv'.2.1
        (Quotient.exact hs'.symm)).trans
        (integral_wedgeOne_halfChernForm_eq_of_frames o he ho he' ho' hθ hθ1 hvs' hv'.2.1)
    rw [hk, ← e1]
    exact ((hχ' ⟨u, θ, hθ, hθ1, hu⟩).trans (hT hθ hθ1 hu)).symm

end FurtherProofs.FloerNaturality
