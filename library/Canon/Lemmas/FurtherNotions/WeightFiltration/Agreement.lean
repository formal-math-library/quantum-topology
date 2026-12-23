/-
Deligne's weight filtration of a projective variety is the vanishing filtration.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Degeneration
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.Hypercovering
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Refinement
import Canon.Lemmas.FurtherNotions.WeightFiltration.Vanishing

/-!
# Agreement with Deligne's weight filtration

Deligne's filtration of `H^i(Z; ℚ)`, that of its mixed Hodge structure, comes from the weight
spectral sequence of a hypercovering `X` of `Z` by smooth projective varieties: `W_k` is the kernel
of the pull-back to the levels `p < i - k`.  The filtration `FurtherNotions.vanishingFiltration`
is the common kernel of the pull-backs to all semi-simplicial smooth projective varieties over `Z`
with at most `i - k` levels.  The two agree, because any such variety maps to a hypercovering, any
two hypercoverings are under a third, and the maps of hypercoverings are strict.

## Main results

* `FurtherNotions.WeightFiltration.exists_isHypercovering`: hypercoverings exist.
* `FurtherNotions.WeightFiltration.vanishingFiltration_eq_ker`: each of them gives the vanishing
  filtration.
* `FurtherNotions.WeightFiltration.nonempty_gr_linearEquiv`: the weight spectral sequence degenerates,
  so the piece of weight `q` of `H^(p+q)(Z; ℚ)` is the cohomology of degree `p` of
  `H^q(X_0; ℚ) → H^q(X_1; ℚ) → …`.
-/

open AlgebraicTopology Module Module.Grassmannian

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {m : ℕ}

/-- The pull-back to the realisations of a map over `g`. -/
theorem TruncationHomOver.map_realisation_map {k : Type} [CommRing k] {V' : Type} [AddCommGroup V']
    [Module ℂ V'] {a' b' : ℕ} {Z' : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')}
    {g : C(Z', Z)} {r r' : ℕ} {h : r ≤ r'} {D : SmoothTruncation Z' r} {E : SmoothTruncation Z r'}
    (f : TruncationHomOver g h D E) {i : ℕ} (x : singularCohomologyB k Z k i) :
    singularCohomologyB.map k k i f.realisation (singularCohomologyB.map k k i E.realisationMap x) =
      singularCohomologyB.map k k i D.realisationMap (singularCohomologyB.map k k i g x) := by
  refine (LinearMap.congr_fun (singularCohomologyB.map_comp k k _ _ _) x).symm.trans ?_
  rw [f.realisationMap_comp_realisation, singularCohomologyB.map_comp]
  rfl

/-- The pull-back to the realisations of a map over `Z`. -/
theorem TruncationHom.map_realisation_map {k : Type} [CommRing k] {r r' : ℕ} {h : r ≤ r'}
    {D : SmoothTruncation Z r} {E : SmoothTruncation Z r'} (f : TruncationHom h D E) {i : ℕ}
    (x : singularCohomologyB k Z k i) :
    singularCohomologyB.map k k i f.realisation (singularCohomologyB.map k k i E.realisationMap x) =
      singularCohomologyB.map k k i D.realisationMap x := by
  refine (TruncationHomOver.map_realisation_map (g := .id Z) f x).trans ?_
  rw [singularCohomologyB.map_id, LinearMap.id_apply]

variable [FiniteDimensional ℂ V] (hZ : IsZariskiClosedPair Z)

include hZ in
/-- Every projective variety has hypercoverings by smooth projective varieties, with any number of
levels. -/
theorem exists_isHypercovering (m : ℕ) : ∃ X : SmoothTruncation Z m, IsHypercovering X := by
  obtain ⟨X, hX, -⟩ := exists_isHypercovering_of_hom hZ (m := m) (r := Empty.rec) (fun d => d.elim)
    fun d => d.elim
  exact ⟨X, hX⟩

variable {X : SmoothTruncation Z m}

/-- **The vanishing filtration is Deligne's.**  For every hypercovering `X` of `Z` by smooth
projective varieties with more than `i + 1` levels, the step `k` of `H^i(Z; ℚ)` is the kernel of the
pull-back to the levels `p < i - k` of `X`. -/
theorem vanishingFiltration_eq_ker {i : ℕ} (hi : i + 1 < m) (hX : IsHypercovering X) (k : ℕ)
    (h : i - k ≤ m) :
    vanishingFiltration Z hZ i k =
      LinearMap.ker (singularCohomologyB.map ℚ ℚ i (firstLevels X h).realisationMap) := by
  refine le_antisymm (iInf_le_of_le (i - k) (iInf_le_of_le le_rfl (iInf_le _ _))) fun c hc => ?_
  have hc' : singularCohomologyB.map ℝ ℝ i (firstLevels X h).realisationMap (realClass Z i c) =
      0 := by
    rw [← coefficientMap_map, show singularCohomologyB.map ℚ ℚ i _ c = 0 from hc, map_zero]
  simp only [vanishingFiltration, Submodule.mem_iInf]
  intro r hr D
  obtain ⟨X', hX', ⟨g⟩⟩ := exists_isHypercovering_hom hZ (hr.trans h) D
  obtain ⟨Y, hY, ⟨f⟩, ⟨f'⟩⟩ := exists_isHypercovering_common hX hX'
  obtain ⟨b, h1, hb⟩ := f'.exists_map_firstLevels_eq_zero h
    (singularCohomologyB.map ℝ ℝ i X'.realisationMap (realClass Z i c)) (by
      rw [f'.map_realisation_map, (firstLevelsHom Y h).map_realisation_map,
        ← (f.firstLevels h).map_realisation_map, hc', map_zero])
  rw [(hY.map_realisation_bijective hZ hX' f' hi).1 hb,
    (firstLevelsHom X' h).map_realisation_map] at h1
  refine LinearMap.mem_ker.2 (realClass_injective _ _ ?_)
  rw [coefficientMap_map, ← (g.toFirstLevels h hr).map_realisation_map, h1, map_zero, map_zero]

/-- **The weight spectral sequence degenerates at the second page**: the piece of weight `q` of
`H^(p+q)(Z; ℚ)` is the cohomology at the level `p` of `H^q(X_0; ℚ) → H^q(X_1; ℚ) → …`, for every
hypercovering `X` of `Z` by smooth projective varieties with more than `p + q + 1` levels. -/
theorem nonempty_gr_linearEquiv {p q : ℕ} (h : p + q + 1 < m) (hX : IsHypercovering X) :
    Nonempty ((vanishingFiltration Z hZ (p + q)).gr q ≃ₗ[ℚ] secondPage X q p (by omega)) := by
  let ε := LinearEquiv.ofBijective
    (levelCohomology ℚ X (p + q) ∘ₗ singularCohomologyB.map ℚ ℚ (p + q) X.realisationMap)
    ((levelCohomology_bijective ℚ X (p + q)).comp (hX.map_realisationMap_bijective hZ h))
  have key (l : ℕ) (x : ((singularCochains ℚ).levels X).doubleComplex.cocycles (p + q)) :
      ε.symm (Submodule.Quotient.mk x) ∈ vanishingFiltration Z hZ (p + q) l ↔
        DoubleComplex.VanishesBelow _ (p + q - l) x.1 := by
    obtain ⟨c, hc⟩ := ε.surjective (Submodule.Quotient.mk x)
    have hl : p + q - l ≤ m := by omega
    rw [← hc, ε.symm_apply_apply, vanishingFiltration_eq_ker hZ h hX l hl, LinearMap.mem_ker,
      ← (firstLevelsHom X hl).map_realisation_map, ← levelCohomology_mem_vanishing_iff hl,
      ← DoubleComplex.mk_mem_vanishing, ← hc]
    rfl
  refine nonempty_linearEquiv_secondPage rfl _ ε.symm (fun x => ?_) fun x => ?_
  · rw [key, Nat.add_sub_cancel]
  · rcases q with _ | q
    · rw [DoubleComplex.vanishesBelow_succ_iff_mem_coboundaries x.2, ← DoubleComplex.mk_eq_zero]
      exact ε.symm.map_eq_zero_iff
    · refine (key q x).trans ?_
      rw [show p + (q + 1) - q = p + 1 by omega]

end FurtherNotions.WeightFiltration
