/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ModelMaps
import Canon.Lemmas.Checks.AlgebraicCurves.Uniformisation
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.QuantumModuli
import Canon.Lemmas.FurtherNotions.ModuliPicard.Proofs.Projective
import Canon.Lemmas.QuantumRep.AnalyticSections.CoprimePowers
import Canon.Lemmas.QuantumRep.AnalyticSections.LineDifference
import Canon.Lemmas.QuantumRep.AnalyticSections.Roots
import Canon.Lemmas.QuantumRep.SUnRankOne.Moduli
import Canon.Lemmas.QuantumRep.SemistableSections.Proofs.DeterminantLine
import Canon.Lemmas.FurtherProofs.TwistedModuli.Conjugate
import Canon.Lemmas.FurtherProofs.TwistedModuli.ModuliNormalisation
import Canon.Lemmas.FurtherProofs.TwistedModuli.PointClasses
import Canon.Lemmas.FurtherProofs.TwistedModuli.Proofs.GenericRepresentation
import Canon.Lemmas.FurtherProofs.TwistedModuli.Proofs.LineClasses
import Canon.Lemmas.FurtherProofs.TwistedModuli.Proofs.TensorMorphism
import Canon.Lemmas.FurtherProofs.TwistedModuli.TwistedLine
import Canon.Lemmas.FurtherProofs.TwistedModuli.TwistedVariety

/-!
# The moduli space of flat connections as a projective variety

Every point of Teichmüller space makes the moduli space of flat `SU(n)`-connections on a closed
surface minus a point, with central holonomy around it, a normal projective variety.  Its prequantum
line bundle is an ample line bundle on this variety, and the fibres of the Verlinde bundle are the
spaces of sections of its powers.

The tensor products with two representations map the moduli space to two moduli spaces of bundles
with trivial determinant, where this is known.

## Main results

* `QuantumRep.SUn.QuantumModuli.exists_moduliVariety`: the variety with its line bundle and the
  sections.
* `QuantumRep.SUn.PrequantumModuli.exists_moduliVariety`: the prequantum line bundle is the ample
  generator of the Picard group.
* `QuantumRep.SUn.isAmple_quantumModuli`: the prequantum line bundle is ample.
-/

open CategoryTheory AlgebraicGeometry StatementNotions StatementNotions.SchemePoints FlatConnection
open ComplementaryLemmas FurtherTheory FurtherTheory.Faithful TwistedModuli UnitaryBundles
open AlgebraicGeometry.Scheme.Modules (tensorPower)
open scoped Manifold MatrixGroups

noncomputable section

namespace QuantumRep.SUn

namespace QuantumModuli

variable {g n : ℕ} {d : ZMod n}

/-- The moduli space as a normal projective variety with two ample line bundles, whose analytic line
bundles are the powers of exponents `a` and `ka + 1` of the prequantum line bundle. -/
theorem exists_moduliVariety_powers (Q : QuantumModuli g n d)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) : letI := Q.charted
    ∃ (X : Over (Spec (CommRingCat.of ℂ))) (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
      (U : X.left.Opens) (a : ℕ+) (k : ℕ) (N M : X.left.Modules)
      (u : ∀ {W : X.left.Opens}, Γ(N, W) → Q.Total → ℂ)
      (v : ∀ {W : X.left.Opens}, Γ(M, W) → Q.Total → ℂ),
      IsProjectiveOverComplex X.hom ∧ IsIntegral X.left ∧
        (∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x)) ∧
        IsComplexStructure (𝓡 (moduliDim g n)) (fun m : irreducibleModuli g n d => Φ.symm m.1)
          (Q.J h hh) ∧
        (∀ p, p ∈ pointsIn U ↔ Φ p ∈ irreducibleModuli g n d) ∧
        StatementNotions.IsAmple N ∧ StatementNotions.IsAmple M ∧
        Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) N a u ∧
        Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) M (k * a).succPNat v ∧
        IsCyclic X.left.LineClass := by
  have hg := Q.two_le_genus
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  obtain ⟨a, k, s, r, hs, hr, d₀, d₁, σ₀, σ, hns, hrs, hσ₀, hσ, h₀, h₁⟩ := exists_twists hg d
  have hs2 : 2 ≤ s := by
    by_contra! h2
    interval_cases s <;> simp at hns
  have hr2 : 2 ≤ r := by
    by_contra! h2
    interval_cases r <;> simp at hrs
  have : NeZero s := ⟨by omega⟩
  have : NeZero r := ⟨by omega⟩
  have hrn : n ^ 2 + 1 < r ^ 2 := by
    refine lt_of_le_of_lt (Nat.succ_le_succ (Nat.pow_le_pow_left ?_ 2)) hrs
    have hs0 := NeZero.pos s
    exact (Nat.le_mul_of_pos_right n hs0).trans (Nat.le_mul_of_pos_right _ hs0)
  have hc (t : ℝ) : star (Complex.exp (t * Complex.I)) * star (star (Complex.exp (t * Complex.I))) =
      1 := by rw [star_star, mul_comm, exp_mul_star]
  have hz {a b c : ℕ} (e : Fin a × Fin b ≃ Fin c) :
      kroneckerHom e (specialUnitaryCentre a 0, specialUnitaryCentre b 0) =
        specialUnitaryCentre c 0 := kroneckerHom_centre_eq (by simp [specialUnitaryCentre]) e
  -- the tensor products
  let e : Fin n × Fin r ≃ Fin (n * r) := finProdFinEquiv
  let e₀ : Fin n × Fin s ≃ Fin (n * s) := finProdFinEquiv
  let f₁ : Fin (n * r) × Fin (s * r) ≃ Fin (n * r * (s * r)) := finProdFinEquiv
  let f₂ : Fin (n * s) × Fin (r * r) ≃ Fin (n * r * (s * r)) :=
    finProdFinEquiv.trans (finCongr (by ring))
  obtain ⟨κ₁, hκ₁⟩ := exists_tensor_conj h₀ h₁ (hc _) σ₀ σ finProdFinEquiv
  obtain ⟨κ₂, hκ₂⟩ := exists_tensor_conj h₁ h₁ (hc _) σ σ finProdFinEquiv
  have he := kroneckerHom_centre_eq h₁ e
  have he₀ := kroneckerHom_centre_eq h₀ e₀
  -- the moduli spaces of semistable bundles
  obtain ⟨C₀, hC₀, P, hP⟩ := Checks.AlgebraicCurves.exists_isUniformisation hg hh
  obtain ⟨C, U, b, hU, hUP, hcov⟩ := exists_cover_isAnalyticLine hg hh hP
  have hy := hUP.mem_iff_ne hg hh hP hU
  have hn : 0 < n := Q.rank_pos
  obtain ⟨Q₁⟩ := nonempty_quantumModuli hg (NeZero.pos (n * r)) 0
  obtain ⟨Q₂⟩ := nonempty_quantumModuli hg (NeZero.pos (n * s)) 0
  obtain ⟨Q₃⟩ := nonempty_quantumModuli hg (NeZero.pos (n * r * (s * r))) 0
  obtain ⟨S₁⟩ := SemistableModuli.nonempty_semistableModuli C₀ (NeZero.ne (n * r))
  obtain ⟨S₂⟩ := SemistableModuli.nonempty_semistableModuli C₀ (NeZero.ne (n * s))
  obtain ⟨S₃⟩ := SemistableModuli.nonempty_semistableModuli C₀ (NeZero.ne (n * r * (s * r)))
  have h2 : 2 ≤ n * r := hr2.trans (Nat.le_mul_of_pos_left r hn)
  obtain ⟨Φ₁, hΦ₁, hJ₁, v₁, hv₁⟩ := hcov Q₁ h2 S₁
  obtain ⟨Φ₂, hΦ₂, hJ₂, v₂, hv₂⟩ := hcov Q₂ (hs2.trans (Nat.le_mul_of_pos_left s hn)) S₂
  obtain ⟨Φ₃, hΦ₃, hJ₃, -⟩ := hcov Q₃ (h2.trans (Nat.le_mul_of_pos_right _ (NeZero.pos _))) S₃
  have : CompactSpace (analyticPoints S₁.space.pt) := Φ₁.symm.compactSpace
  have : CompactSpace (analyticPoints S₂.space.pt) := Φ₂.symm.compactSpace
  have := SemistableModuli.isProper S₁ (NeZero.ne _)
  have := SemistableModuli.isProper S₂ (NeZero.ne _)
  have := (SemistableModuli.isNormalVariety S₃ (NeZero.ne _)).1
  obtain ⟨m₁, hm₁⟩ := exists_hom_combineModuli hg hh hU hy hΦ₁ hΦ₃ (continuous_kroneckerHom f₁)
    (hz f₁) κ₁
  obtain ⟨m₂, hm₂⟩ := exists_hom_combineModuli hg hh hU hy hΦ₂ hΦ₃ (continuous_kroneckerHom f₂)
    (hz f₂) κ₂
  let _ := Q.charted
  let _ := Q₁.charted
  let _ := Q₂.charted
  have := Q.isManifold
  have := Q₁.isManifold
  have := Q₂.isManifold
  obtain ⟨Z, μ, μ₀, Ψ, _, _, hμ, hμ₀, hΨ⟩ := exists_twistedVariety hg hh Q.smooth_iff Q₁.smooth_iff
    Q₂.smooth_iff (J := Q.J h hh) (fun m => (Q.complexStructureData h hh m).2)
    (J₁ := Q₁.J h hh) (fun m => (Q₁.complexStructureData h hh m).2)
    (J₂ := Q₂.J h hh) (fun m => (Q₂.complexStructureData h hh m).2) hσ hσ₀ hrn hns hrs he he₀ hκ₁
    hκ₂ (hz f₁) (hz f₂) Φ₁ hJ₁ Φ₂ hJ₂ Φ₃.injective m₁ m₂ hm₁ hm₂
  obtain ⟨X, ν, Φ, _, hν, _, hX, hνΦ, hΦ⟩ := exists_normalisation_moduli Q Ψ hΨ
  have : IsProper X.hom := by
    rw [← Over.w ν]
    infer_instance
  have hσ' (ρ : IrreducibleRep g n d) := (hσ.isIrreducible_combine hrn he).2 ρ.2
  have hσ₀' (ρ : IrreducibleRep g n d) := (hσ₀.isIrreducible_combine hns he₀).2 ρ.2
  have h3 (x) : Φ₁ (AnalyticPoints.map (ν ≫ μ) x) = combineModuli he σ (Φ x) := by
    rw [map_comp, ← hνΦ, hμ]
  have h4 (x) : Φ₂ (AnalyticPoints.map (ν ≫ μ₀) x) = combineModuli he₀ σ₀ (Φ x) := by
    rw [map_comp, ← hνΦ, hμ₀]
  -- both tensor products are finite morphisms
  have : IsFinite (ν ≫ μ).left := isFinite_of_injective_map _ fun x y hxy =>
    Φ.injective (hσ.injective_combineModuli hrn he (by rw [← h3, hxy, h3]))
  have : IsFinite (ν ≫ μ₀).left := isFinite_of_injective_map _ fun x y hxy =>
    Φ.injective (hσ₀.injective_combineModuli hns he₀ (by rw [← h4, hxy, h4]))
  -- the line bundles
  lift a to ℕ+ using Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hamp {b : ℕ} [NeZero b] : ampleMultiple b 0 = 1 := by
    obtain _ | b := b
    · exact absurd rfl (NeZero.ne 0)
    · simp [ampleMultiple]
  obtain ⟨w₁, hw₁⟩ := exists_isAnalyticLine_tensor he σ hσ' (b := (k * a).succPNat)
    (by rw [hamp, hr, mul_one, Nat.succPNat_coe, mul_comm]; rfl) (ν ≫ μ) Φ hΦ Φ₁ h3 S₁.L.2 hv₁
  obtain ⟨w₂, hw₂⟩ := exists_isAnalyticLine_tensor he₀ σ₀ hσ₀' (b := a)
    (by rw [hamp, hs, mul_one, mul_comm]; rfl) (ν ≫ μ₀) Φ hΦ Φ₂ h4 S₂.L.2 hv₂
  rw [mul_one] at hw₁ hw₂
  have hamp' {N : ℕ} (hN : 2 ≤ N) (S : Scheme.SemistableModuli C₀ N) :
      StatementNotions.IsAmple S.L.1 := by
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hN
    obtain ⟨L, hL, -⟩ := SemistableModuli.exists_isDeterminantRoot N C₀
    exact SemistableModuli.isAmple S hL (by omega)
  -- the irreducible classes
  obtain ⟨W, hW⟩ := exists_opens_irreducibleModuli hg hh hU hy S₁ hΦ₁
  have hW' (p) : p ∈ pointsIn ((ν ≫ μ).left ⁻¹ᵁ W) ↔ Φ p ∈ irreducibleModuli g n d := by
    rw [← AnalyticPoints.map_mem_pointsIn, hW, h3, hσ.combineModuli_mem_irreducibleModuli hrn he]
  exact ⟨X, Φ, (ν ≫ μ).left ⁻¹ᵁ W, a, k, _, _, w₂, w₁, isProjectiveOverComplex_of_isFinite (ν ≫ μ)
    (SemistableModuli.isProjectiveOverComplex S₁ (NeZero.ne _)), ‹_›, hX, hΦ, hW',
    (hamp' (hs2.trans (Nat.le_mul_of_pos_left s hn)) S₂).pullback _, (hamp' h2 S₁).pullback _, hw₂,
    hw₁, isCyclic_lineClass_moduli hg hh hP hU hUP hσ hrn he S₁ hΦ₁ hX (ν ≫ μ) h3 hW'⟩

/-- **The moduli space of flat connections as a projective variety.** For every point `h` of
Teichmüller space the moduli space is the space of complex points of a normal projective variety
`X`, with the complex structure `-*` over the irreducible classes, a Zariski open set.  The
prequantum line bundle is the analytic line bundle of an ample line bundle `L` on `X` that generates
the Picard group, and restriction to the irreducible classes is an isomorphism from the sections of
its powers onto the fibres of the Verlinde bundle at `h`. -/
theorem exists_moduliVariety (Q : QuantumModuli g n d) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) :
    ∃ (X : Over (Spec (CommRingCat.of ℂ))) (L : X.left.Modules)
      (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d) (U : X.left.Opens),
      IsProjectiveOverComplex X.hom ∧ IsIntegral X.left ∧
        (∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x)) ∧
        @IsComplexStructure _ _ _ _ _ (𝓡 (moduliDim g n)) _ _ Q.charted _
          (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh) ∧
        (∀ p, p ∈ pointsIn U ↔ Φ p ∈ irreducibleModuli g n d) ∧
        (∃ hL : StatementNotions.IsAmple L, Subgroup.zpowers (Scheme.LineClass.mk L hL.1) = ⊤) ∧
        (∃ v : ∀ {W : X.left.Opens}, Γ(L, W) → Q.Total → ℂ,
          Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) L 1 v) ∧
        ∀ k : ℕ+, ∃ (v : ∀ {W : X.left.Opens}, Γ(tensorPower L k, W) → Q.Total → ℂ)
          (e : Γ(tensorPower L k, ⊤) ≃+ Q.verlindeFibre k h hh),
          Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) (tensorPower L k) k v ∧
            (∀ (c : ℂ) s, e ((constHom ⊤ c : Γ(X.left, ⊤)) • s) = c • e s) ∧
              ∀ s (p : Q.CircleBundle), (e s).1 p = v s p.1 := by
  obtain ⟨X, Φ, U, a, k, N, M, u, v, hX, _, hX', hΦ, hU, hN, hM, hu, hv, _⟩ :=
    Q.exists_moduliVariety_powers hh
  have := CautisKamnitzer.isProper_of_isProjectiveOverComplex hX
  have := connectedSpace_moduli (d := d) Q.two_le_genus Q.rank_pos
  obtain ⟨ρ, hρ⟩ := (LaszloCone.hasConeCharts (d := d) Q.two_le_genus Q.rank_pos).dense.nonempty
  have hU₀ : (U : Set X.left).Nonempty := ⟨basePoint (Φ.symm ρ), mem_pointsIn_iff.1
    ((hU _).2 (by rwa [Φ.apply_symm_apply]))⟩
  obtain ⟨L, w, hL, hw⟩ := exists_isAnalyticLine_of_eq_mul_add (l := 1) Φ hΦ hN.1 hu k hM.1
    (by simp) hv
  have hL' := (hw.isAmple_iff_eventuallyEmbeds hX' hL Φ hΦ hU₀ (fun p hp => (hU p).1 hp)).2
    (eventuallyEmbeds_of_isAmple Φ hΦ (k := k) (by simp) hu hN.1 hN hv hM.1 hM)
  refine ⟨X, L, Φ, U, hX, ‹_›, hX', hΦ, hU, ⟨hL', ?_⟩, ⟨w, hw⟩, fun k => ?_⟩
  · obtain rfl | hn : n = 1 ∨ 2 ≤ n := (Nat.succ_le_iff.2 Q.rank_pos).eq_or_lt'
    · have := Φ.toEquiv.subsingleton
      have := subsingleton_lineClass (X := X)
      exact Subsingleton.elim _ _
    · exact hw.zpowers_eq_top hn Φ hΦ hL'
  obtain ⟨w', hw'⟩ := hw.exists_tensorPower hL Φ hΦ k
  obtain ⟨e, he⟩ := exists_addEquiv_verlindeFibre hX' (isInvertible_tensorPower hL k) Φ hΦ hU₀
    (fun p => (hU p).1) hw'
  exact ⟨w', e, hw', he⟩

end QuantumModuli

/-- **The prequantum line bundle is the ample generator of the Picard group**: every point of
Teichmüller space makes the moduli space a normal projective variety, on which the line bundle is
ample, and every line bundle on the variety is a power of it. -/
theorem PrequantumModuli.exists_moduliVariety {g n : ℕ} {d : ZMod n} (P : PrequantumModuli g n d)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    ∃ Q : QuantumModuli g n d, Q.toPrequantumModuli = P ∧
      ∃ (X : Over (Spec (CommRingCat.of ℂ))) (L : X.left.Modules)
        (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
        (v : ∀ {W : X.left.Opens}, Γ(L, W) → Q.Total → ℂ),
        IsProjectiveOverComplex X.hom ∧ IsIntegral X.left ∧
          (∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x)) ∧
          @IsComplexStructure _ _ _ _ _ (𝓡 (moduliDim g n)) _ _ Q.charted _
            (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh) ∧
          Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) L 1 v ∧
          ∃ hL : StatementNotions.IsAmple L, Subgroup.zpowers (Scheme.LineClass.mk L hL.1) = ⊤ := by
  obtain ⟨Q, hQ⟩ := exists_quantumModuli P
  obtain ⟨X, L, Φ, -, h₁, h₂, h₃, h₄, -, hL, ⟨v, hv⟩, -⟩ := Q.exists_moduliVariety hh
  exact ⟨Q, hQ, X, L, Φ, v, h₁, h₂, h₃, h₄, hv, hL⟩

/-- **The prequantum line bundle is ample** for every point of Teichmüller space. -/
theorem isAmple_quantumModuli {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) : Q.IsAmple := by
  intro h hh
  obtain ⟨X, Φ, -, a, k, N, M, u, v, hX, -, -, hΦ, -, hN, hM, hu, hv, -⟩ :=
    Q.exists_moduliVariety_powers hh
  have := CautisKamnitzer.isProper_of_isProjectiveOverComplex hX
  exact QuantumModuli.eventuallyEmbeds_of_isAmple Φ hΦ (k := k) (by simp) hu hN.1 hN hv hM.1 hM

end QuantumRep.SUn
