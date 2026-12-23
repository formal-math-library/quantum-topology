/-
Four-manifolds which are cylinders wound round a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wound.LocalIsometry

/-!
# Wound cylinders

The cylinder over a closed manifold `Y` is wound round a circle of length `ℓ`.  After one turn the
fibres of a bundle over `Y` meet again up to an automorphism `α` of the bundle.  The result is
determined by `Y`, its bundle, the automorphism and the length.

## Main definitions

* `FurtherProofs.InstantonKnot.IsWinding φ ℓ`: the underlying map.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsWound F G α ℓ φ U`: the cylinder over the bundle
  `G` is wound to the bundle `F`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isWound_of_forall_Ico`: one turn is enough.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsWound.exists_isEquivalence`: uniqueness.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {J : ModelWithCorners ℝ E'' H''} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H'' Y]
  [IsManifold J ∞ Y] {n : ℕ} {T : MetricFrame I M (n + 1)} {T' : MetricFrame I' M' (n + 1)}
  {S : MetricFrame J Y n}

/-- Translations of a cylinder with an automorphism of the bundle. -/
theorem QuaternionBundle.isIsometricAt_translate {G : QuaternionBundle S}
    {α : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hα : G.IsCovered G.toMetricBundle (.refl Y) α) (c : ℝ)
    (p : ℝ × Y) : G.cylinder.IsIsometricAt G.cylinder.toMetricBundle (fun p => (p.1 + c, p.2))
      (fun p => α p.2) p :=
  ⟨translate Y c, mem_univ p, fun _ _ => rfl, (S.isIdentification_translate c).isIsometry,
    fun k l x _ hk hl => hα.prod (Homeomorph.addRight c).toOpenPartialHomeomorph k l x
      ⟨mem_univ _, mem_univ _⟩ hk hl⟩

omit [IsManifold I ∞ M] [IsManifold J ∞ Y] in
/-- Another length of the line. -/
theorem isLocalDiffeomorph_scale {φ : ℝ × Y → M}
    (h : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I ∞ φ) {c : ℝ} (hc : c ≠ 0) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I ∞ fun p : ℝ × Y => φ (c * p.1, p.2) := fun p => by
  have h1 (a : ℝ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t => a * t :=
    (contDiff_const.mul contDiff_id).contMDiff
  have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
      (fun p : ℝ × Y => (c * p.1, p.2)) p :=
    isLocalDiffeomorphAt_of_symm_contMDiffOn
      ((Homeomorph.mulLeft₀ c hc).toOpenPartialHomeomorph.prod (.refl Y))
      ((h1 c).contMDiffOn.prodMap contMDiffOn_id) ((h1 c⁻¹).contMDiffOn.prodMap contMDiffOn_id)
      ⟨mem_univ _, mem_univ _⟩
  exact h2.comp _ _ (h _)

/-- The map `φ` winds the product of the line with `Y` round a circle of length `ℓ`. -/
structure IsWinding {Y M : Type*} (φ : ℝ × Y → M) (ℓ : ℝ) : Prop where
  surjective : Surjective φ
  exists_eq {p q : ℝ × Y} : φ p = φ q → ∃ k : ℤ, p = (q.1 + k * ℓ, q.2)
  apply_add (t : ℝ) (y : Y) : φ (t + ℓ, y) = φ (t, y)

namespace IsWinding

variable {Y M : Type*} {φ : ℝ × Y → M} {ℓ : ℝ} (h : IsWinding φ ℓ)
include h

theorem add_int_mul (k : ℤ) (t : ℝ) (y : Y) : φ (t + k * ℓ, y) = φ (t, y) :=
  (show Periodic (fun t => φ (t, y)) ℓ from fun t => h.apply_add t y).int_mul k t

/-- The map is injective on pieces which are not longer than the circle. -/
theorem injOn {a b : ℝ} (hab : b ≤ a + ℓ) : InjOn φ (Ioo a b ×ˢ univ) := fun p hp q hq hpq => by
  obtain ⟨k, rfl⟩ := h.exists_eq hpq
  have h1 := hp.1.1
  have h2 := hp.1.2
  have h3 := hq.1.1
  have h4 := hq.1.2
  have hℓ : 0 < ℓ := by linarith
  have h5 : (k : ℝ) < 1 := by
    by_contra! h6
    nlinarith
  have h6 : (-1 : ℝ) < k := by
    by_contra! h6
    nlinarith
  obtain rfl : k = 0 := by
    have h7 : k < 1 := by exact_mod_cast h5
    have h8 : -1 < k := by exact_mod_cast h6
    omega
  simp

/-- The circle may be given another length. -/
theorem scale {c : ℝ} (hc : c ≠ 0) : IsWinding (fun p : ℝ × Y => φ (c * p.1, p.2)) (ℓ / c) where
  surjective x := by
    obtain ⟨p, rfl⟩ := h.surjective x
    exact ⟨(p.1 / c, p.2), congrArg (fun t => φ (t, p.2)) (mul_div_cancel₀ p.1 hc)⟩
  exists_eq {p q} hpq := by
    obtain ⟨k, hk⟩ := h.exists_eq hpq
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hk
    refine ⟨k, Prod.ext ?_ h2⟩
    field_simp
    linear_combination h1
  apply_add t y := by
    rw [mul_add, mul_div_cancel₀ ℓ hc, h.apply_add]

end IsWinding

/-- The cylinder over the bundle `G` is wound to the bundle `F`.  The point `φ (t, y)` does not
change when `t` grows by `ℓ`, while the isomorphism `U (t, y)` of the fibres changes by `α y`. -/
structure QuaternionBundle.IsWound (F : QuaternionBundle T) (G : QuaternionBundle S)
    (α : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (ℓ : ℝ) (φ : ℝ × Y → M) (U : ℝ × Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
    Prop extends IsWinding φ ℓ where
  turn_add (t : ℝ) (y : Y) : U (t + ℓ, y) = (α y).symm.trans (U (t, y))
  turn_mul (p : ℝ × Y) (a b : ℍ[ℝ]) : U p (a * b) = U p a * U p b
  isIsometricAt (p : ℝ × Y) : G.cylinder.IsIsometricAt F.toMetricBundle φ U p

/-- **One turn determines a wound cylinder.** -/
theorem QuaternionBundle.isWound_of_forall_Ico {F : QuaternionBundle T} {G : QuaternionBundle S}
    {α : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {ℓ : ℝ} {φ : ℝ × Y → M} {U : ℝ × Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hα : G.IsCovered G.toMetricBundle (.refl Y) α) (hα' : ∀ y p q, α y (p * q) = α y p * α y q)
    (hℓ : 0 < ℓ) (hφ : IsWinding φ ℓ) (hU : ∀ t y, U (t + ℓ, y) = (α y).symm.trans (U (t, y)))
    {a : ℝ} (h : ∀ t ∈ Ico a (a + ℓ), ∀ y, (∀ p q, U (t, y) (p * q) = U (t, y) p * U (t, y) q) ∧
      G.cylinder.IsIsometricAt F.toMetricBundle φ U (t, y)) : F.IsWound G α ℓ φ U := by
  have hα₁ (y : Y) (p q : ℍ[ℝ]) : (α y).symm (p * q) = (α y).symm p * (α y).symm q :=
    (α y).injective (by simp [hα'])
  have hα₂ : G.IsCovered G.toMetricBundle (.refl Y) fun y => (α y).symm :=
    hα.symm contMDiff_id.contMDiffOn
  have h1 (y : Y) : Periodic (fun t => (∀ p q, U (t, y) (p * q) = U (t, y) p * U (t, y) q) ∧
      G.cylinder.IsIsometricAt F.toMetricBundle φ U (t, y)) ℓ := fun t => by
    refine propext ⟨fun h1 => ⟨fun p q => ?_, ?_⟩, fun h1 => ⟨fun p q => ?_, ?_⟩⟩
    · simpa [hU, ← hα'] using h1.1 (α y p) (α y q)
    · refine (MetricBundle.IsIsometricAt.comp (g := fun p : ℝ × Y => (p.1 + ℓ, p.2)) h1.2
        (isIsometricAt_translate hα ℓ (t, y))).congr (.of_forall fun p => ?_)
          (.of_forall fun p => ?_)
      · exact (hφ.apply_add p.1 p.2).symm
      · beta_reduce
        rw [hU]
        exact LinearIsometryEquiv.ext fun v => by simp
    · simp [hU, hα₁, h1.1]
    · have h2 : G.cylinder.IsIsometricAt F.toMetricBundle φ U (t + ℓ + -ℓ, y) := by
        rw [add_neg_cancel_right]
        exact h1.2
      refine (MetricBundle.IsIsometricAt.comp (g := fun p : ℝ × Y => (p.1 + -ℓ, p.2)) h2
        (isIsometricAt_translate hα₂ (-ℓ) (t + ℓ, y))).congr (.of_forall fun p => ?_)
          (.of_forall fun p => ?_)
      · have h4 := hφ.apply_add (p.1 + -ℓ) p.2
        rwa [neg_add_cancel_right] at h4
      · have h4 := hU (p.1 + -ℓ) p.2
        rwa [neg_add_cancel_right] at h4
  have h2 (p : ℝ × Y) : (∀ a b, U p (a * b) = U p a * U p b) ∧
      G.cylinder.IsIsometricAt F.toMetricBundle φ U p := by
    obtain ⟨t, ht, h2⟩ := (h1 p.2).exists_mem_Ico hℓ p.1 a
    exact h2.mpr (h t ht p.2)
  exact ⟨hφ, hU, fun p => (h2 p).1, fun p => (h2 p).2⟩

namespace QuaternionBundle.IsWound

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'} {G : QuaternionBundle S}
  {α : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {ℓ : ℝ} {φ : ℝ × Y → M} {φ' : ℝ × Y → M'}
  {U U' : ℝ × Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Wound cylinders are unique.** -/
theorem exists_isEquivalence [CompactSpace M] [Nonempty M] (h : F.IsWound G α ℓ φ U)
    (h' : F'.IsWound G α ℓ φ' U') : ∃ (j : OpenPartialHomeomorph M M')
      (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), (∀ p, j (φ p) = φ' p) ∧
        (∀ p, V (φ p) = (U p).symm.trans (U' p)) ∧ T.IsIsometry T' j ∧
          F.IsEquivalence F' j V univ := by
  let g := surjInv h.surjective
  have hg (x : M) : φ (g x) = x := surjInv_eq h.surjective x
  have h1 (p : ℝ × Y) : φ' (g (φ p)) = φ' p ∧
      (U (g (φ p))).symm.trans (U' (g (φ p))) = (U p).symm.trans (U' p) := by
    obtain ⟨k, hk⟩ := h.exists_eq (hg (φ p))
    rw [hk]
    have h2 : Periodic (fun t => (φ' (t, p.2), (U (t, p.2)).symm.trans (U' (t, p.2)))) ℓ :=
      fun t => Prod.ext (h'.apply_add t p.2) <| by
        refine LinearIsometryEquiv.ext fun v => ?_
        simp [h.turn_add, h'.turn_add]
    exact Prod.ext_iff.1 (h2.int_mul k p.1)
  have hb : Bijective fun x => φ' (g x) := by
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · obtain ⟨k, hk⟩ := h'.exists_eq hxy
      exact (hg x).symm.trans ((congrArg φ hk).trans ((h.add_int_mul k _ _).trans (hg y)))
    · obtain ⟨p, rfl⟩ := h'.surjective x
      exact ⟨φ p, (h1 p).1⟩
  have hi (x : M) : F.IsIsometricAt F'.toMetricBundle (fun x => φ' (g x))
      (fun x => (U (g x)).symm.trans (U' (g x))) x := by
    have h2 := (h.isIsometricAt (g x)).of_comp (f := fun x => φ' (g x))
      (U := fun x => (U (g x)).symm.trans (U' (g x))) ((h'.isIsometricAt (g x)).congr
        (.of_forall fun p => (h1 p).1) .rfl) (.of_forall fun p => by
          rw [(h1 p).2]
          exact LinearIsometryEquiv.ext fun v => by simp)
    rwa [hg] at h2
  obtain ⟨j, hj, hT, hF⟩ := QuaternionBundle.exists_isEquivalence hb hi fun x p q =>
    (congrArg (U' (g x)) ((U (g x)).injective (by simp [h.turn_mul]) :
      (U (g x)).symm (p * q) = (U (g x)).symm p * (U (g x)).symm q)).trans (h'.turn_mul _ _ _)
  exact ⟨j, _, fun p => (congrFun hj _).trans (h1 p).1, fun p => (h1 p).2, hT, hF⟩

end QuaternionBundle.IsWound

end FurtherProofs.InstantonKnot
