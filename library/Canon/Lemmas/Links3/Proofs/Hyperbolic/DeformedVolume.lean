/-
The volume of the complete structure on a knot complement, as the undeformed member of a family.
-/
import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Hyperbolic.ConeVolume
import Canon.Lemmas.Links3.Proofs.Hyperbolic.CompleteDeveloping
import Canon.Lemmas.Links3.Proofs.Hyperbolic.OneCuspGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.KnotPeripheralPair
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeCuspData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeExteriorCusped

/-!
# The volume `Vol_a` of a knot in the two parts of the library

Let `K` be the core of a tube in the 3-sphere and `a` a real number.  Two definitions of the volume
`Vol_a` of the hyperbolic structure on the complement of `K` whose meridian turns by `2πa` are
compared:

* `Canon.HasDeformedKnotVolume K a v`: structures with this turn are reached by a deformation of the
  complete structure on the complement, and all of them have the volume `v`;
* `Hyperbolic.deformedVolume K a`: for `a = 0` the hyperbolic volume of the complement, otherwise
  the infimum of the volumes of the cone manifolds on the 3-sphere with singular locus `K` and cone
  angle `2π|a|`.

For `a = 0` the two agree (`hasDeformedKnotVolume_zero_iff`): a structure with a cusp at the end of
a deformation is complete, and the complete structure has a cusp at `K`.  For `a ≠ 0` the metric
completions of the deformed structures are cone manifolds; the second definition takes all cone
manifolds with the same cone angle, so the two agree there as far as these are isometric.

## Main results

* `hasHyperbolicVolume_of_isVolumeOfDeformedStructure`: the volumes of structures with a cusp are
  hyperbolic volumes of the complement.
* `isVolumeOfDeformedStructure_zero`: the converse.
* `hasDeformedKnotVolume_zero_iff`: the two definitions agree for `a = 0`.
-/

open MeasureTheory Set Topology
open Canon Canon.UpperHalfSpace3
open scoped ENNReal MatrixGroups unitInterval

noncomputable section

namespace Published3.Links.DeformedVolume

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The complete hyperbolic structure on a quotient of hyperbolic space, with the identity as its
developing map. -/
def completePair (hΓ : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3)) :
    HyperbolicDevelopingPair Γ where
  developingMap := id
  holonomy := Γ.subtype
  isUniformizingGroup := hΓ
  isLocalHomeomorph := (Homeomorph.refl _).isLocalHomeomorph
  map_smul _ _ := rfl

/-- Two vectors with two independent integral combinations are independent. -/
theorem linearIndependent_of_combinations {a b x y : ℂ} (hxy : (y / x).im ≠ 0) {i j i' j' : ℤ}
    (hx : x = i * a + j * b) (hy : y = i' * a + j' * b) : LinearIndependent ℝ ![a, b] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  by_contra hne
  refine hxy ?_
  have key : ∀ (c : ℂ) (u v : ℝ), ((v : ℂ) * c / ((u : ℂ) * c)).im = 0 := fun c u v => by
    by_cases hc : c = 0
    · simp [hc]
    · rw [mul_div_mul_right _ _ hc, ← Complex.ofReal_div, Complex.ofReal_im]
  by_cases hs : s = 0
  · have hb : b = 0 := by
      have ht : t ≠ 0 := fun ht => hne ⟨hs, ht⟩
      simpa [hs, ht] using hst
    simpa [hx, hy, hb] using key a i i'
  · have ha : a = ((-t / s : ℝ) : ℂ) * b := by
      have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
      rw [Complex.real_smul, Complex.real_smul] at hst
      push_cast
      field_simp
      linear_combination hst
    have h1 := key b (i * (-t / s) + j) (i' * (-t / s) + j')
    rw [hx, hy, ha, ← h1]
    push_cast
    ring_nf

/-- Products of powers of two translations are translations. -/
theorem zpow_mul_zpow_smul {m l : Γ} {a b : ℂ}
    (hm : ∀ q : UpperHalfSpace3, m • q = translationMatrix a • q)
    (hl : ∀ q : UpperHalfSpace3, l • q = translationMatrix b • q) (i j : ℤ) (q : UpperHalfSpace3) :
    (m ^ i * l ^ j) • q = translationMatrix (i * a + j * b) • q := by
  have h1 := zpow_smul_of_translation (γ := m) (g := 1) (w := a) (by simpa using hm) i
  have h2 := zpow_smul_of_translation (γ := l) (g := 1) (w := b) (by simpa using hl) j
  simp only [one_smul] at h1 h2
  rw [mul_smul, h2, h1]
  refine UpperHalfSpace3.ext ?_ (by simp)
  simp only [translationMatrix_smul_base]
  ring

/-- **The end of a group with one cusp is a cusp of the complete structure.** -/
theorem hasCuspEnd_completePair {M : Type*} [TopologicalSpace M] [T2Space M] {e : Unit → Torus → M}
    {U : Set M} {φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3} (hΓ : IsOneCuspGroup Γ)
    (hU : U = (range (e ()))ᶜ) {m l : Γ} {a b : ℂ}
    (hm : ∀ q : UpperHalfSpace3, m • q = translationMatrix a • q)
    (hl : ∀ q : UpperHalfSpace3, l • q = translationMatrix b • q)
    (hab : LinearIndependent ℝ ![a, b])
    (hgen : ∀ γ : Γ, IsTranslation γ → ∃ i j : ℤ, γ = m ^ i * l ^ j) :
    HasCuspEnd e φ (completePair hΓ.isUniformizingGroup) () m l := by
  refine ⟨1, 1, a, b, id, one_pos, hab, continuousOn_id, fun p _ => ⟨(one_smul _ p).symm,
    (hm p).symm, (hl p).symm⟩, fun p q hp hq hpq => ?_, fun t _ => ?_⟩
  · obtain ⟨γ, rfl⟩ := hpq
    obtain ⟨i, j, rfl⟩ := hgen γ (hΓ.isTranslation γ q hq hp)
    exact ⟨i, j, zpow_mul_zpow_smul hm hl i j q⟩
  · simpa using hΓ.cuspRegion_mem_nhdsSet (φ := φ) hU t

/-- **The complete structure is the undeformed one**: a hyperbolic volume of the complement of the
core of a tube is the volume of a structure with a cusp, at the end of a constant deformation. -/
theorem isVolumeOfDeformedStructure_zero {τ : SolidTorus → SphereThree} (hτ : IsTube τ) {v : ℝ}
    (hv : HasHyperbolicVolume ↥(tubeCore τ)ᶜ v) : IsVolumeOfDeformedStructure (tubeCore τ) 0 v := by
  obtain ⟨h0, Γ₀, hΓ₀, s₀, hs₀, hs₀v⟩ := id hv
  obtain ⟨Φ, g, h, s, hdata⟩ := hτ.exists_isCuspData hΓ₀ hs₀ (hs₀v ▸ ENNReal.ofReal_ne_top)
  obtain ⟨Γ₁, Φ₁, hΓ₁, hval, hdata₁⟩ := hdata.exists_frame_one hΓ₀
  have hh := hdata₁.height_pos ()
  set Q := scaling h⁻¹ (inv_pos.2 hh) with hQ
  have hone := isOneCuspGroup_map_scaling hdata₁ (hτ.exists_toIsometryEquiv_eq hΓ₁)
  have hΓ := hΓ₁.map_conj_congr Q
  set Γ := Γ₁.map (MulAut.conj Q).toMonoidHom with hΓdef
  obtain ⟨ι⟩ := hτ.nonempty_homeomorph_manifoldInterior manifoldInterior_sphereThree
  obtain ⟨φ⟩ := (hΓ.congr ι).nonempty_homeomorph
  obtain ⟨c, -, hc, hc0, -⟩ := hτ.exists_collar
  have := hτ.compactSpace_knotExterior
  have hU := hτ.manifoldInterior_knotExterior
  obtain ⟨m, l, hp, ⟨a, ha⟩, ⟨b, hb⟩, hgen⟩ := hone.exists_isPeripheralPair (φ := φ)
    (e := fun _ : Unit => ⇑hτ.exteriorTorusMap) hc hc0 hU
  -- the lattice has rank two
  have hcomb : ∀ (γ : Γ₁) (w : ℂ), (∀ p : UpperHalfSpace3, γ • p = translationMatrix w • p) →
      ∃ i j : ℤ, (h⁻¹ : ℝ) * w = i * a + j * b := fun γ w hγ => by
    have hconj : ∀ p : UpperHalfSpace3,
        conjElement Q γ • p = translationMatrix ((h⁻¹ : ℝ) * w) • p := fun p => by
      obtain ⟨q, rfl⟩ := Q.surjective p
      rw [conjElement_smul, hγ, hQ, scaling_translationMatrix_smul]
    obtain ⟨i, j, hij⟩ := hgen (conjElement Q γ) ⟨_, hconj⟩
    refine ⟨i, j, ?_⟩
    have h1 := (hconj default).symm.trans (hij ▸ zpow_mul_zpow_smul ha hb i j default)
    simpa using congrArg UpperHalfSpace3.base h1
  obtain ⟨i, j, hij⟩ := hcomb _ 1 (by simpa using hdata₁.meridian_smul ())
  obtain ⟨i', j', hij'⟩ := hcomb _ s (by simpa using hdata₁.longitude_smul ())
  have hab : LinearIndependent ℝ ![a, b] := by
    refine linearIndependent_of_combinations ?_ hij hij'
    rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (inv_pos.2 hh).ne'), div_one]
    exact hdata₁.tau_im_ne_zero ()
  -- the volume of the complete structure
  obtain ⟨t, ht, ht'⟩ := hΓ.exists_measurableSet_existsUnique
  have htv : hyperbolicMeasure t = ENNReal.ofReal v := by
    rw [← hs₀v]
    refine (hΓ₀.measure_eq_of_conj ((Φ.symm.trans Φ₁).trans ((MulAut.conj Q).subgroupMap Γ₁))
      (Q * toIsometryEquiv g⁻¹)⁻¹ (fun γ => ?_) hs₀ (.mk' ht.nullMeasurableSet ht')).symm
    show γ.1 = _ * (Q * (Φ₁ (Φ.symm γ)).1 * Q⁻¹) * _
    rw [hval, Φ.apply_symm_apply, map_inv]
    group
  refine ⟨τ, hτ, rfl, hτ.isCuspedHyperbolicManifold_knotExterior ⟨v, hv.congr ι⟩, Γ, hΓ.congr ι, φ,
    fun _ => completePair hone.isUniformizingGroup, m, l, ⟨⟨continuous_snd, rfl⟩, hp, 0, rfl,
      fun _ => .inr ⟨rfl, rfl, 1, a, b, fun p => ?_⟩, ?_⟩, h0, t, ht, ht', ?_⟩
  · rw [one_smul, one_smul, one_smul]
    exact ⟨ha p, hb p⟩
  · rw [coneCoefficient, if_pos rfl]
    exact ⟨rfl, rfl, hasCuspEnd_completePair hone hU ha hb hab hgen⟩
  · rw [← htv, ← lintegral_indicator_one ht]
    refine lintegral_congr fun y => ?_
    have h1 := congrFun (fiberCount_of_injective Function.injective_id t) y
    rwa [image_id] at h1

/-- **The volume of a structure with a cusp is a hyperbolic volume** of the knot complement, as the
structure is complete. -/
theorem hasHyperbolicVolume_of_isVolumeOfDeformedStructure {K : Set SphereThree} {v : ℝ}
    (h : IsVolumeOfDeformedStructure K 0 v) : HasHyperbolicVolume ↥Kᶜ v := by
  obtain ⟨τ, hτ, rfl, -, Γ, hΓ, φ, F, m, l, ⟨-, -, L, -, -, hL⟩, hv⟩ := h
  rw [coneCoefficient, if_pos rfl] at hL
  obtain ⟨ι⟩ := hτ.nonempty_homeomorph_manifoldInterior manifoldInterior_sphereThree
  have := hτ.compactSpace_knotExterior
  exact (hasHyperbolicVolume_of_hasDevelopedVolume hΓ
    (bijective_developingMap hτ.manifoldInterior_knotExterior hL.2.2) hv).congr ι.symm

/-- **The two definitions of the volume `Vol_a` agree for `a = 0`**: the core of a tube in the
3-sphere has volume `v` for structures reached by a deformation exactly when `v` is the volume of
the official definition. -/
theorem hasDeformedKnotVolume_zero_iff {τ : SolidTorus → SphereThree} (hτ : IsTube τ) {v : ℝ} :
    HasDeformedKnotVolume (tubeCore τ) 0 v ↔
      0 ≤ v ∧ Hyperbolic.deformedVolume (tubeCore τ) 0 = ENNReal.ofReal v := by
  have hX := hτ.isOrientableManifold_compl_tubeCore
  have hdef : Hyperbolic.deformedVolume (tubeCore τ) 0 = Hyperbolic.volume ↥(tubeCore τ)ᶜ :=
    if_pos rfl
  have key : ∀ w, HasHyperbolicVolume ↥(tubeCore τ)ᶜ w ↔
      0 ≤ w ∧ Hyperbolic.volume ↥(tubeCore τ)ᶜ = ENNReal.ofReal w := fun w => by
    refine ⟨fun h => ⟨h.1, Hyperbolic.volume_eq_ofReal_of_hasHyperbolicVolume hX h⟩, fun h => ?_⟩
    obtain ⟨S, hS⟩ := iInf_lt_iff.1 (h.2.trans_lt ENNReal.ofReal_lt_top)
    have h1 := S.hasHyperbolicVolume hS
    have h2 := Hyperbolic.toReal_volume_of_hasHyperbolicVolume hX h1
    rw [h.2, ENNReal.toReal_ofReal h.1] at h2
    exact h2 ▸ h1
  rw [hdef, ← key]
  refine ⟨fun h => hasHyperbolicVolume_of_isVolumeOfDeformedStructure h.1, fun h =>
    ⟨isVolumeOfDeformedStructure_zero hτ h, fun w hw => ?_⟩⟩
  have h1 := (key w).1 (hasHyperbolicVolume_of_isVolumeOfDeformedStructure hw)
  have h2 := (key v).1 h
  exact (ENNReal.ofReal_eq_ofReal_iff h1.1 h2.1).1 (h1.2.symm.trans h2.2)

end Published3.Links.DeformedVolume
