/-
Velocities of maps of the half plane that symmetries move.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Oriented
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SymmetryVelocities
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.ArcOfCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Regular
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.LevelFields

/-!
# Velocities of moved maps

A map near a building is normalised near each of its discs after a symmetry.  This is expressed in
the coordinate of the map itself: the velocity of the map and those of the symmetries, read by the
equations of the disc, give zero.  The coordinate of the upper disc may be taken for that of the
map.

## Main results

* `KnotContact.Gluing.isNeckDirection_of_affine`: directions of necks in the coordinate of the upper
  disc.
* `KnotContact.Gluing.movedVelocity_eq`: the velocity of a path that symmetries move.
* `KnotContact.Gluing.MarkedDisc.IsTangent.exists_levelForm_eq_zero`: the equations of a disc.

Role: lemma.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact

open Compactness Gluing

/-- Affine maps of the half plane act one after the other. -/
theorem HalfMap.moved_affine (u : HalfMap) (a b a' b' c : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (u.affine (a, b, 0)).moved a' b' c z = u.moved (a + a') (Real.exp a * b' + b) c z := by
  have h1 : 0 < (Real.exp a' * z + b' : ℂ).im := by
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    exact mul_pos (Real.exp_pos a') hz
  have h2 : (u.affine (a, b, 0)).toComplex (Real.exp a' * z + b') =
      u.toComplex (Real.exp (a + a') * z + (Real.exp a * b' + b : ℝ)) := by
    refine ((u.affine (a, b, 0)).toComplex_coe ⟨_, h1⟩).trans ((u.affine_apply _ _).trans ?_)
    have h3 : (Real.exp a * (Real.exp a' * z + b') + b : ℂ) =
        Real.exp (a + a') * z + (Real.exp a * b' + b : ℝ) := by
      rw [Real.exp_add]
      push_cast
      ring
    simp only [h3, Real.exp_zero, one_smul]
  simp only [HalfMap.moved, h2]

namespace Gluing

variable {ι : Type*} {N : Phase → Phase} {ρ ε : ℝ} {k n : ℕ} {k' n' : ι → ℕ}
  {D : MarkedDisc k n} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {S₀ S₁ : Subgroup ℝˣ}

/-- An affine map makes the coordinate near the upper disc that of the map. -/
theorem HasNeckAt.affine {u : HalfMap} {R a b c : ℝ} {a' b' : ι → ℝ}
    (h : HasNeckAt N ρ D E p S₀ S₁ ε u R a b c a' b') (hD : D.IsSpread) (hE : ∀ i, (E i).IsSpread)
    (hε : 0 < ε) : HasNeckAt N ρ D E p S₀ S₁ ε (u.affine (a, b, 0)) R 0 0 c a' b' where
  __ := h
  isNormal := h.isNormal.congr hD hε fun z hz => by simp [u.moved_affine _ _ _ _ _ hz]
  isNormal_lower i := (h.isNormal_lower i).congr (hE i) hε fun z hz => by
    simp [u.moved_affine _ _ _ _ _ hz]

/-- Only the values on the open half plane matter. -/
theorem MarkedDisc.IsTangent.congr {w w' ξ ξ' : ℂ → Phase} (h : D.IsTangent N ρ w ξ)
    (hD : D.IsSpread) (hw : EqOn w w' {z | 0 < z.im}) (hξ : EqOn ξ ξ' {z | 0 < z.im}) :
    D.IsTangent N ρ w' ξ' := by
  obtain ⟨v, hv, hv'⟩ := h
  refine ⟨v, fun j z hz => hw (hD.form_mem j z hz).1 ▸ hv j z hz, hv' ▸ funext fun j => ?_⟩
  exact Finset.sum_congr rfl fun z hz => by simp only [hξ (hD.form_mem j z hz).1]

/-- The velocity of a path that is moved by affine maps. -/
theorem movedVelocity_affine (γ : ℝ → HalfMap) (t a b a' b' c α β χ : ℝ) {z : ℂ} (hz : 0 < z.im) :
    movedVelocity (fun s => (γ s).affine (a, b, 0)) t a' b' c α β χ z =
      movedVelocity γ t (a + a') (Real.exp a * b' + b) c α β χ z := by
  have h (s) : (((γ s).affine (a, b, 0)).moved a' b' c) =ᶠ[𝓝 z]
      (γ s).moved (a + a') (Real.exp a * b' + b) c := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with y hy
    exact (γ s).moved_affine _ _ _ _ _ hy
  simp only [movedVelocity, symmetryVelocity, (h t).fderiv_eq, fun s => (h s).eq_of_nhds]

theorem IsNeckVelocity.affine {γ : ℝ → HalfMap} {t R a b c r : ℝ} {a' b' : ι → ℝ}
    (h : IsNeckVelocity N ρ D E S₀ S₁ γ t R a b c a' b' r) (hD : D.IsSpread)
    (hE : ∀ i, (E i).IsSpread) :
    IsNeckVelocity N ρ D E S₀ S₁ (fun s => (γ s).affine (a, b, 0)) t R 0 0 c a' b' r := by
  obtain ⟨α, β, χ, α', β', h₀, h₁, h, h'⟩ := h
  refine ⟨α, β, χ, α', β', h₀, h₁, h.congr hD (fun z hz => ?_) fun z hz => ?_,
    fun i => (h' i).congr (hE i) (fun z hz => ?_) fun z hz => ?_⟩
  · simp [HalfMap.moved_affine _ _ _ _ _ _ hz]
  · simp [movedVelocity_affine _ _ _ _ _ _ _ _ _ _ hz]
  · simp [HalfMap.moved_affine _ _ _ _ _ _ hz]
  · simp [movedVelocity_affine _ _ _ _ _ _ _ _ _ _ hz]

/-- It suffices to consider maps in the coordinate of the upper disc. -/
theorem isNeckDirection_of_affine {A : Set HalfMap} {κ : HalfMap → (ℍ → Phase) → ℤ} {σ : ℤ}
    (hD : D.IsSpread) (hE : ∀ i, (E i).IsSpread) (hA : HasSlices (S₀ ⊓ S₁) A)
    (hκ : IsDirection (S₀ ⊓ S₁) A κ) (h : ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ (γ : ℝ → HalfMap) (t R c : ℝ) (a' b' : ι → ℝ) (r : ℝ), IsSmoothArcAt γ t →
        (∀ᶠ s in 𝓝 t, γ s ∈ A) → IsCrossing (S₀ ⊓ S₁) (γ t) (arcVelocity γ t) →
          HasNeckAt N ρ D E p S₀ S₁ ε (γ t) R 0 0 c a' b' →
            IsNeckVelocity N ρ D E S₀ S₁ γ t R 0 0 c a' b' r →
              0 < (σ * κ (γ t) (arcVelocity γ t) : ℝ) * r) :
    IsNeckDirection N D E p S₀ S₁ A κ σ := by
  filter_upwards [h] with ρ h
  filter_upwards [h, self_mem_nhdsWithin] with ε h hε γ t R a b c a' b' r hγ hγA hcr hn hv
  let g := toSL2R ⟨⟨b, Real.exp a⟩, Real.exp_pos _⟩
  have hg : g 1 0 = 0 := by simp [g]
  have h1 (u : HalfMap) : u.affine (a, b, 0) = HalfMap.move g ((1 : ℝˣ) : ℝ) u := by
    simp [HalfMap.affine, g]
  have h2 (u) (hu : u ∈ A) : HalfMap.move g ((1 : ℝˣ) : ℝ) u ∈ A :=
    hA.move_mem g 1 (one_mem _) hg u hu
  have h3 := hn.affine hD hE hε
  have h4 := hv.affine hD hE
  simp only [h1] at h3 h4
  have h5 := h _ t R c a' b' r (hγ.move hg _) (hγA.mono fun s => h2 _) ?_ h3 h4
  · rwa [arcVelocity_move hγ, hκ.move _ hγA.self_of_nhds _ _ _ (one_mem _)
      (h2 _ hγA.self_of_nhds)] at h5
  · rw [arcVelocity_move hγ]
    exact hcr.move hg (Units.ne_zero _) hγ.differentiableAt

/-- A map that symmetries move. -/
theorem _root_.KnotContact.HalfMap.moved_eq {w : HalfMap} {u : ℂ → Phase} (hu : ∀ z : ℍ, w z = u z)
    (a b c : ℝ) {z : ℂ} (hz : 0 < z.im) :
    w.moved a b c z = scaleFibre (Real.exp c) (u (b + Real.exp a * z)) := by
  have hy : 0 < (b + Real.exp a * z : ℂ).im := by
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, zero_add]
    exact mul_pos (Real.exp_pos a) hz
  rw [HalfMap.moved, add_comm, show w.toComplex (b + Real.exp a * z) = u (b + Real.exp a * z) from
    (w.toComplex_coe ⟨_, hy⟩).trans (hu _)]
  rfl

/-- The velocity of a path that symmetries move, in terms of that of the path. -/
theorem movedVelocity_eq {γ : ℝ → HalfMap} {t : ℝ} (hγ : IsSmoothArcAt γ t) {u V : ℂ → Phase}
    (hu : ∀ z : ℍ, γ t z = u z ∧ arcVelocity γ t z = V z) (a b c α β χ : ℝ) {z : ℂ}
    (hz : 0 < z.im) : let y := b + Real.exp a * z
    movedVelocity γ t a b c α β χ z = scaleFibre (Real.exp c) (V y +
      fderivWithin ℝ u upperHalf y (α * y + (Real.exp a * β - α * b : ℝ)) + χ • (0, (u y).2)) := by
  intro y
  have hy {z : ℂ} (hz : 0 < z.im) : 0 < (b + Real.exp a * z : ℂ).im := by
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, zero_add]
    exact mul_pos (Real.exp_pos a) hz
  have h1 (s : ℝ) {z : ℂ} (hz : 0 < z.im) : (γ s).moved a b c z =
      scaleFibre (Real.exp c) (γ s ⟨_, hy hz⟩) := by
    rw [HalfMap.moved, add_comm, ← (γ s).toComplex_coe]
    rfl
  have h2 : deriv (fun s => (γ s).moved a b c z) t = scaleFibre (Real.exp c) (V y) := by
    simp only [fun s => h1 s hz]
    rw [← (hu ⟨_, hy hz⟩).2]
    exact ((fibreScaling (Real.exp c)).hasFDerivAt.comp_hasDerivAt t
      (hγ.hasStrictDerivAt ⟨_, hy hz⟩).hasDerivAt).deriv
  have h3 : (γ t).moved a b c =ᶠ[𝓝 z]
      fun z => scaleFibre (Real.exp c) (u (b + Real.exp a * z)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with z hz
    rw [h1 t hz, (hu _).1]
  have h4 : DifferentiableAt ℝ u y := by
    refine (hγ.differentiableAt ⟨y, hy hz⟩).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hy hz)] with z hz
    rw [← (hu ⟨z, hz⟩).1]
    exact ((γ t).toComplex_coe ⟨z, hz⟩).symm
  have h5 := (hasFDerivWithinAt_scaleFibre_affine (Real.exp_pos a) h4.differentiableWithinAt
    (Real.exp c)).hasFDerivAt (mem_of_superset
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
        fun z (hz : 0 < z.im) => hz.le)
  have h6 : (α * y + (Real.exp a * β - α * b : ℝ) : ℂ) = Real.exp a • (α * z + β : ℂ) := by
    simp only [y, Complex.real_smul]
    push_cast
    ring
  have h7 (x : Phase) : scaleFibre (Real.exp c) x = fibreScaling (Real.exp c) x := rfl
  rw [movedVelocity, symmetryVelocity, h2, h3.fderiv_eq, h5.fderiv, h3.eq_of_nhds, h6, map_smul]
  simp only [h7]
  rw [(fibreScaling _).map_add, (fibreScaling _).map_add, (fibreScaling _).map_smul, add_assoc]
  refine congrArg₂ _ rfl (congrArg₂ _ ?_ (Prod.ext ?_ ?_))
  · exact (fibreScaling _).map_smul _ _
  · simp [fibreScaling]
  · exact smul_comm χ (Real.exp c) (u y).2

/-- Equations that have the value zero along a path that symmetries move, in terms of the velocity
of the path and of the symmetries. -/
theorem MarkedDisc.IsTangent.exists_levelForm_eq_zero {γ : ℝ → HalfMap} {t a b c α β χ : ℝ}
    (h : D.IsTangent N ρ ((γ t).moved a b c) (movedVelocity γ t a b c α β χ)) (hD : D.IsSpread)
    (hγ : IsSmoothArcAt γ t) {u V : ℂ → Phase}
    (hu : ∀ z : ℍ, γ t z = u z ∧ arcVelocity γ t z = V z) {K : ℕ} (F G : FramedTarget)
    (x : Fin K → ℝ) : ∃ v : ℂ → Vec, (∀ z ∈ D.readPoints, ‖v z‖ ≤ ρ ∧
      nearby N D.target.acs (D.map z) (v z) = scaleFibre (Real.exp c) (u (b + Real.exp a * z))) ∧
        ((∀ z ∈ D.readPoints, ∀ X : ℂ → Phase, let y := b + Real.exp a * z
          G.frame (scaleFibre (Real.exp c) (u y)) (F.field x u X y) =
            scaleFibre (Real.exp c) (X y)) →
          ∀ i, D.levelForm N G v u (Real.exp a) b (Real.exp c) i (F.field x u V +
            α • F.scalingField x u + (Real.exp a * β - α * b) • F.translationField x u +
              χ • F.radialField x u) = 0) := by
  obtain ⟨v, hv, hv'⟩ := h
  have him {z} (hz : z ∈ D.readPoints) : 0 < z.im := by
    obtain ⟨j, hj⟩ := mem_readPoints.1 hz
    exact (hD.form_mem j z hj).1
  refine ⟨v, fun z hz => ?_, fun hF i => ?_⟩
  · obtain ⟨j, hj⟩ := mem_readPoints.1 hz
    exact ⟨(hv j z hj).1, (hv j z hj).2.trans (HalfMap.moved_eq (fun z => (hu z).1) a b c (him hz))⟩
  · refine Eq.trans ?_ (congrFun hv' i)
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := mem_readPoints.2 ⟨i, hz⟩
    simp only
    congr 2
    have h1 := hF z hz'
    have h2 (A : ℂ →L[ℝ] Phase) (r s : ℝ) (y : ℂ) : A (r * y + s) = r • A y + s • A 1 := by
      rw [map_add, ← map_smul, ← map_smul, Complex.real_smul, Complex.real_smul, mul_one]
    have h3 (y : Phase) : scaleFibre (Real.exp c) y = fibreScaling (Real.exp c) y := rfl
    simp only at h1
    rw [movedVelocity_eq hγ hu _ _ _ _ _ _ (him hz')]
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, FramedTarget.scalingField,
      FramedTarget.translationField, FramedTarget.radialField, h1, h2]
    simp only [h3, map_add, map_smul, add_assoc]

end Gluing

end KnotContact

end
