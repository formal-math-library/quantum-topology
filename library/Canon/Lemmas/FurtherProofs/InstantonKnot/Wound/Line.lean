/-
Bundles of complex lines over wound cylinders.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineTensor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineTransport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.NormalLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wound.Basic

/-!
# Lines over wound cylinders

A cylinder over a manifold `Y` is wound round a manifold `M`, and `P` is a field of complex
lines over `M`.  Parallel transport along the cylinder makes the bundle of `P` one over the cylinder
that is constant in the direction of the line.  After one turn it comes back turned by a phase,
which is a smooth map from `Y` to the circle.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsLineBy.exists_turn_add`: the bundle over the
  cylinder and its phase.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsLineBy.exists_isWound`: the same phase for all
  metrics of `M` for which the cylinder is wound by isometries.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {m n : ℕ} {T : MetricFrame I M (n + 1)} {S : MetricFrame J Y n} {F : QuaternionBundle T}
  {G : QuaternionBundle S} {P : M → Matrix (Fin m) (Fin m) ℂ} {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {U₀ : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {φ : ℝ × Y → M} {ℓ : ℝ}

/-- **The bundle of a line over a wound cylinder** is that of a cylinder.  After one turn the line
is turned by a smooth phase. -/
theorem QuaternionBundle.IsLineBy.exists_turn_add (hF : F.IsLineBy P V)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod J) I ∞ φ) (hℓ : ∀ t y, φ (t + ℓ, y) = φ (t, y))
    (hG : G.IsLineBy (fun y => P (φ (0, y))) U₀) :
    ∃ (c : Y → Circle) (U : ℝ × Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun y => (c y : ℂ)) ∧
        (∀ t y, U (t + ℓ, y) =
          ((U₀ y).symm.trans ((lineTurn (c y)).trans (U₀ y))).symm.trans (U (t, y))) ∧
        (∀ p a b, U p (a * b) = U p a * U p b) ∧
          ∀ j : OpenPartialHomeomorph (ℝ × Y) M, EqOn φ j j.source →
            G.cylinder.IsCovered F.toMetricBundle j U := by
  have hs (x : M) := (hF.exists_projectsOnto x).choose_spec.projectsOnto_unitVector
  obtain ⟨W, hW, hWP, hWℓ⟩ := (hF.isOfLine.isLineField.comp hφ).exists_transport
  choose κ hκ using fun p : ℝ × Y => (hWP p.1 p.2).exists_mul_eq (hs _) (hs _)
  have hℓ₀ (y : Y) : φ (ℓ, y) = φ (0, y) := by simpa using hℓ 0 y
  have hκ₁ (t : ℝ) (y : Y) : κ (t + ℓ, y) = κ (t, y) * κ (ℓ, y) := by
    obtain ⟨a, ha⟩ := (hs (φ (t, y))).exists_ne_zero
    obtain ⟨b, hb⟩ := (hs (φ (0, y))).exists_ne_zero
    have h1 : (κ (t + ℓ, y) : ℂ) * W (t + ℓ, y) a b = _ := hκ (t + ℓ, y) a b
    have h2 : (κ (t, y) * κ (ℓ, y) : ℂ) * W (t + ℓ, y) a b =
        unitVector (P (φ (t, y))) a * conj (unitVector (P (φ (0, y))) b) := by
      have h3 (c : Fin m) : (κ (t, y) * κ (ℓ, y) : ℂ) * (W (t, y) a c * W (ℓ, y) c b) =
          unitVector (P (φ (t, y))) a * conj (unitVector (P (φ (0, y))) b) *
            (unitVector (P (φ (0, y))) c * conj (unitVector (P (φ (0, y))) c)) := by
        have h4 : (κ (t, y) : ℂ) * W (t, y) a c = _ := hκ (t, y) a c
        have h5 : (κ (ℓ, y) : ℂ) * W (ℓ, y) c b = _ := hκ (ℓ, y) c b
        simp only [hℓ₀] at h4 h5
        rw [mul_mul_mul_comm, h4, h5]
        ring
      rw [hWℓ ℓ (fun t y => congrArg P (hℓ t y)), Matrix.mul_apply, Finset.mul_sum,
        Finset.sum_congr rfl fun c _ => h3 c, ← Finset.mul_sum, (hs _).sum_eq, mul_one]
    simp only [hℓ] at h1
    have h3 : W (t + ℓ, y) a b ≠ 0 := right_ne_zero_of_mul (h1.trans_ne (mul_ne_zero
      ((hs _).ne_zero ha) ((map_ne_zero _).2 ((hs _).ne_zero hb))))
    exact Circle.ext (mul_right_cancel₀ h3 (h1.trans h2.symm))
  refine ⟨fun y => κ (ℓ, y), fun p => (U₀ p.2).symm.trans ((lineTurn (κ p)⁻¹).trans (V (φ p))),
    ?_, fun t y => ?_, fun p a b => ?_, fun j hj => ?_⟩
  · have h1 (y : Y) : (κ (ℓ, y) : ℂ) = conj (∑ a, W (ℓ, y) a a) := by
      have h2 : (κ (ℓ, y) : ℂ) * ∑ a, W (ℓ, y) a a = 1 := by
        rw [Finset.mul_sum, ← (hs (φ (0, y))).sum_eq]
        exact Finset.sum_congr rfl fun a _ => (hκ (ℓ, y) a a).trans (by simp only [hℓ₀])
      have h3 := conj_mul_circle (κ (ℓ, y))
      have h4 := congrArg conj h2
      rw [RingHom.map_mul, _root_.map_one] at h4
      linear_combination conj (∑ a, W (ℓ, y) a a) * h3 - (κ (ℓ, y) : ℂ) * h4
    simp only [h1]
    have h2 : ContMDiff J (𝓘(ℝ, ℝ).prod J) ∞ fun y : Y => (ℓ, y) :=
      contMDiff_const.prodMk contMDiff_id
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp
      (contMDiff_finsetSum fun a _ => (hW a a).comp h2)
  · simp only [hκ₁, hℓ]
    refine LinearIsometryEquiv.ext fun p => ?_
    have h1 (q : ℍ[ℝ]) : (lineTurn (κ (ℓ, y))).symm q = lineTurn (κ (ℓ, y))⁻¹ q := by
      rw [LinearIsometryEquiv.symm_apply_eq, lineTurn_lineTurn, mul_inv_cancel]
      ext <;> simp [lineTurn_apply]
    show V _ (lineTurn _ _) = V _ (lineTurn _ ((U₀ y).symm (U₀ y ((lineTurn _).symm _))))
    rw [LinearIsometryEquiv.symm_apply_apply, h1, lineTurn_lineTurn, mul_inv]
    rfl
  · obtain ⟨a, rfl⟩ := (U₀ p.2).surjective a
    obtain ⟨b, rfl⟩ := (U₀ p.2).surjective b
    simp only [← hG.map_mul, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
      lineTurn_mul, hF.map_mul]
  · have h1 := QuaternionBundle.isCovered_lineTurn (j := j) hG.cylinder.map_mul
      (fun p => hs (φ (0, p.2))) hG.cylinder.isSmooth_I hG.cylinder.isSmooth_vector hF.map_mul hs
      hF.isSmooth_I hF.isSmooth_vector (hφ.contMDiffOn.congr fun x hx => (hj hx).symm)
      (R := fun p => (W p).conjTranspose) (c := fun p => (κ p)⁻¹) (fun a b => ?_) fun p hp a b => ?_
    · exact h1.congr fun p hp => by rw [hj hp]
    · exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp (hW b a)).contMDiffOn
    · have h2 := congrArg conj (hκ p b a)
      rw [RingHom.map_mul, RingHom.map_mul, Complex.conj_conj] at h2
      rw [Circle.coe_inv_eq_conj, ← hj hp, mul_comm (unitVector _ a)]
      exact h2

/-- **The bundle of a line is wound** for each metric for which the cylinder is so. -/
theorem QuaternionBundle.IsLineBy.exists_isWound (hF : F.IsLineBy P V) (hφ : IsWinding φ 1)
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod J) I ∞ φ) (hG : G.IsLineBy (fun y => P (φ (0, y))) U₀) :
    ∃ c : Y → Circle, ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun y => (c y : ℂ)) ∧
      ∀ ⦃ℓ : ℝ⦄, 0 < ℓ → ∀ ⦃T' : MetricFrame I M (n + 1)⦄ ⦃F' : QuaternionBundle T'⦄,
        F.IsCovered F'.toMetricBundle (.refl M) (fun _ => .refl ℝ ℍ[ℝ]) →
          (∀ p, ∃ i : OpenPartialHomeomorph (ℝ × Y) M, p ∈ i.source ∧
            EqOn (fun p => φ (ℓ⁻¹ * p.1, p.2)) i i.source ∧ S.cylinder.IsIsometry T' i) →
              ∃ U, F'.IsWound G (fun y => (U₀ y).symm.trans ((lineTurn (c y)).trans (U₀ y))) ℓ
                (fun p => φ (ℓ⁻¹ * p.1, p.2)) U := by
  obtain ⟨c, U, hc, hU, hU', hj⟩ := hF.exists_turn_add hφ' hφ.apply_add hG
  refine ⟨c, hc, fun ℓ hℓ T' F' hF' hi => ⟨fun p => U (ℓ⁻¹ * p.1, p.2), ?_, fun t y => ?_,
    fun p => hU' _, fun p => ?_⟩⟩
  · have h1 := hφ.scale (inv_ne_zero hℓ.ne')
    rwa [one_div, inv_inv] at h1
  · rw [mul_add, inv_mul_cancel₀ hℓ.ne', hU]
  · obtain ⟨i, hp, hi, h1⟩ := hi p
    let τ : OpenPartialHomeomorph (ℝ × Y) (ℝ × Y) :=
      (Homeomorph.mulLeft₀ ℓ⁻¹ (inv_ne_zero hℓ.ne')).toOpenPartialHomeomorph.prod (.refl Y)
    have h2 : G.cylinder.IsCovered F.toMetricBundle (τ.symm.trans i) U := hj _ fun q hq =>
      (congrArg φ (τ.right_inv hq.1)).symm.trans (hi hq.2)
    have h3 : G.cylinder.IsCovered G.cylinder.toMetricBundle τ fun _ => .refl ℝ ℍ[ℝ] :=
      G.toMetricBundle.isIdentification_refl.isCovered.prod
        (Homeomorph.mulLeft₀ ℓ⁻¹ (inv_ne_zero hℓ.ne')).toOpenPartialHomeomorph
    have hτ : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞ τ :=
      (contDiff_const.mul contDiff_id).contMDiff.prodMap contMDiff_id
    have hτs (x : ℝ × Y) : x ∈ τ.source := ⟨mem_univ _, mem_univ _⟩
    have h5 (x : ℝ × Y) : τ.symm (τ x) = x := τ.left_inv (hτs x)
    have h4 := (h3.trans h2 hτ.contMDiffOn).trans hF' ((hφ'.comp hτ).contMDiffOn.congr fun x hx =>
      (hi hx.2.2).symm.trans (congrArg (fun x => φ (τ x)) (h5 x)))
    refine ⟨i, hp, hi, h1, .of_forall fun x hx => ⟨_, .rfl, _, ?_, .of_forall fun y => ?_, h4⟩⟩
    · exact ⟨⟨hτs x, τ.map_source (hτs x), (congrArg (· ∈ i.source) (h5 x)).mpr hx⟩, mem_univ _⟩
    · exact congrArg i (h5 y)

end FurtherProofs.InstantonKnot
