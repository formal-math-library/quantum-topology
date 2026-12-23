/-
Existence of the discriminant.
-/
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Discriminant.Reducible
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.Openness
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.Point
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.PolarFunctions
import Canon.Lemmas.FurtherProofs.LaszloVacuum.HolomorphicLift
import Canon.Lemmas.FurtherProofs.LaszloVacuum.LevelRatios
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Nonvanishing
import Canon.Lemmas.FurtherProofs.LaszloVacuum.PointWords
import Canon.Lemmas.FurtherProofs.LaszloVacuum.TangentSeparation

/-!
# Existence of the discriminant

If the vacua of all large levels separate the classes of representations, then for some level there
is a vacuum, not zero at some word that glues an irreducible bundle, such that the values of the
vacua are coordinates of the moduli space wherever it does not vanish.

## Main result

* `LaszloVacuum.exists_isDiscriminant`
-/

noncomputable section

open CFT FurtherTheory.Faithful FlatConnection LaszloRoute LieAlgebra Module QuantumRep.SUn
  UpperHalfPlane Filter Topology Set
open scoped ContDiff Manifold MatrixGroups

namespace LaszloVacuum

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h}
  {κ : Q.Total → List (RootFactor N) → ℂ} {W : ValueSystem Q hN h hh}

/-- **A discriminant exists** if the vacua of all large levels separate the classes. -/
theorem exists_isDiscriminant (hκ : IsComparison Q hN h hh κ)
    (hW : ∀ (ρ : Rep g N) (w : List (RootFactor N)) (p : Q.Total),
      Glues h ρ w → Q.proj p = ρ.toModuli → W.IsOver w p (κ p w)⁻¹)
    (hglue : ∀ ρ : Rep g N, ∃ w, Glues h ρ w)
    (hfin : ∀ K, FiniteDimensional ℂ (vacuaFibre hN K (mirrorMarking h)))
    (hlev : ∀ᶠ m : ℕ in atTop, SeparatesClasses hN h m) :
    ∃ (M : ℕ+) (n : ℕ) (φ : Fin n → Dual ℂ (vacuumModule hN M))
      (Δ : Dual ℂ (vacuumModule hN M)), W.IsDiscriminant φ Δ ∧
        ∃ (ρ : IrreducibleRep g N 0) (w : List (RootFactor N)), Glues h ρ.1 w ∧
          Δ (loopOrbitVector hN M w) ≠ 0 := by
  have hg := Q.two_le_genus
  have : NeZero N := ⟨by omega⟩
  obtain ⟨ρ₀, q, hq, hqq, hρ₀⟩ := exists_heisenberg hg hN hh
  choose f c hf hfc hc using fun l => exists_isPolarFunction hg hh (hq l)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hlev
  let b := Module.finBasis ℂ (SpecialLinear.sl (Fin N) ℂ)
  let n := Fintype.card (Fin (g - 1) × Fin (finrank ℂ (SpecialLinear.sl (Fin N) ℂ)))
  let m : ℕ+ := ⟨m₀ + 1, m₀.succ_pos⟩
  let M : ℕ+ := m * ⟨n + 1, n.succ_pos⟩
  have hmM : m₀ + 1 ≤ (M : ℕ) := Nat.le_mul_of_pos_right _ n.succ_pos
  have hm : SeparatesClasses hN h m := hm₀ _ m₀.le_succ
  have hqI : ∀ l, (q l : ℂ) ≠ Complex.I := fun l hl => hq l ⟨1, by simpa using hl.symm⟩
  obtain ⟨φ', hφ', ρ₁, w₁, hw₁, hdet⟩ := exists_det_pointOperator_ne_zero hκ hglue hm.exists_ne_zero
    hm.separates b hf hfc hq hqq (eventually_hasNoPolarEndomorphism hg hh hqI hρ₀)
  obtain ⟨Δ, hΔ, hΔw⟩ := exists_discriminant b hc hφ' (K := M) (by
    rw [Fintype.card_option]
    rfl)
  let e := Module.finBasis ℂ (vacuaFibre hN M (mirrorMarking h))
  have he : Submodule.span ℂ (range fun i => (e i).1) = vacuaFibre hN M (mirrorMarking h) := by
    have h1 := congrArg (Submodule.map (Submodule.subtype _)) e.span_eq
    rwa [Submodule.map_span, ← range_comp, Submodule.map_top, Submodule.range_subtype] at h1
  have hirr : ∀ p, W.value M Δ p ≠ 0 → Q.proj p ∈ irreducibleModuli g N 0 := fun p hp => by
    obtain ⟨ρ, hρ⟩ := Quotient.exists_rep (Q.proj p)
    obtain ⟨w, hw⟩ := hglue ρ
    by_contra h1
    have : Nonempty (Fin (g - 1)) := ⟨⟨0, by omega⟩⟩
    have h2 := (hW ρ w p hw hρ.symm).apply_eq M Δ hΔ
    rw [hΔw, det_pointOperator_eq_zero_of_not_isIrreducible hg hh b hc hq hφ' hw
      fun h3 => h1 (hρ ▸ h3)] at h2
    exact mul_ne_zero (pow_ne_zero _ (hW ρ w p hw hρ.symm).ne_zero) hp h2.symm
  refine ⟨M, _, fun i => (e i).1, Δ, ⟨(hm₀ M (by omega)).isAmple hW hglue,
    (hm₀ (M + 1 : ℕ+) (by rw [PNat.add_coe]; omega)).isAmple hW hglue, he, hΔ, hirr,
      fun p a hp ha => exists_holomorphicLift (fun i => W.mem_globalSections M _ (e i).2)
        (p₀ := ⟨p, hirr p hp⟩) ha fun v hv => ?_⟩, ρ₁, w₁, hw₁, hΔw w₁ ▸ hdet⟩
  obtain ⟨ρ, hρ⟩ := (isOpenQuotientMap_toModuli (g := g) (n := N) (d := 0)).surjective
    (Q.projIrr ⟨p, hirr p hp⟩)
  obtain ⟨w, hw⟩ := hglue ρ.1
  have hρp : Q.proj p = Rep.toModuli ρ.1 := (congrArg Subtype.val hρ).symm
  have h1 := hW ρ.1 w p hw hρp
  have hdet : (Matrix.of fun i j =>
      φ' i (pointOperator hN m b c j (loopOrbitVector hN m w))).det ≠ 0 := by
    rw [← hΔw, h1.apply_eq M Δ hΔ]
    exact mul_ne_zero (pow_ne_zero _ h1.ne_zero) hp
  obtain ⟨a', ha'⟩ : ∃ a', φ' a' (loopOrbitVector hN m w) ≠ 0 := by
    by_contra! h2
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero none h2)
  have ha'' : W.value m (φ' a') p ≠ 0 := right_ne_zero_of_mul (h1.apply_eq m _ (hφ' a') ▸ ha')
  refine dproj_eq_zero_of_det_ne_zero hκ hw hρ.symm (Fintype.card_fin _) b c hdet
    (fun i => W.mem_globalSections m _ (hφ' i)) (fun i ρ w p hw hp => ?_) ha'' fun i =>
      W.mfderiv_div_eq_zero rfl he ha hv (hφ' i) (hφ' a') ha''
  rw [(hW ρ w p hw hp).apply_eq m _ (hφ' i), inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ (hκ.ne_zero ρ w p hw hp))]
  rfl

end LaszloVacuum

end
