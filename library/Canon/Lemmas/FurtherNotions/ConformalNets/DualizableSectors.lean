/-
Vacuum sectors are dualisable, vertical fusion keeps dualisability, and the adjoint is the
conjugate.
-/
import Canon.ConformalNet.Adjunction
import Canon.Lemmas.ConformalNet.Dual.SectorConjugate
import Canon.Lemmas.ConformalNet.ProperlyInfinite
import Canon.Lemmas.FurtherNotions.VonNeumann.BimoduleAdjoints
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VerticalExistence
import Canon.Lemmas.VonNeumann.AdjunctionExpectation
import Canon.Lemmas.VonNeumann.AdjunctionStandard
import Canon.Lemmas.VonNeumann.ConjugateBimodule.Conjugation
import Canon.Lemmas.VonNeumann.CyclicSeparatingVector

/-!
# Dualisable sectors

A vacuum sector is adjoint to itself. Adjoints of bimodules compose, so a vertical fusion of
dualisable sectors between defects of conformal nets is dualisable. When an irreducible net is not
scalar, the algebras of both halves of a sector are properly infinite, and the adjoint of a
dualisable sector is its conjugate, the sector turned upside down.

## Main results

* `FurtherNotions.isDualizable_of_isVacuum`: vacuum sectors.
* `FurtherNotions.isDualizable_of_isVerticalFusion`: vertical fusions.
* `FurtherNotions.nonempty_adjunction_turned`: the conjugate is the adjoint.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FurtherNotions

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A B : Net} {D E F : BicolouredNet A B}

/-- **Vacuum sectors are dualisable.** -/
theorem isDualizable_of_isVacuum {H : Sector D D} (h : H.IsVacuum) : H.IsDualizable := by
  obtain ⟨S, U, hl, hr⟩ := h
  obtain ⟨a⟩ := nonempty_adjunction_standard S
  exact ⟨H, S, S, nonempty_adjunction_congr a U hl hr U hl hr⟩

/-- **A vertical fusion of dualisable sectors is dualisable.** -/
theorem isDualizable_of_isVerticalFusion (hA : A.IsConformal) (hB : B.IsConformal)
    (hD : D.IsDefect) (hE : E.IsDefect) (hF : F.IsDefect) {H : Sector D E} {K : Sector E F}
    {L : Sector D F} (hH : H.IsDualizable) (hK : K.IsDualizable)
    (h : Sector.IsVerticalFusion H K L) : L.IsDualizable := by
  obtain ⟨H', S, T, ⟨a⟩⟩ := hH
  obtain ⟨K', T', U, ⟨b⟩⟩ := hK
  obtain ⟨T'', R, V, hVl, hVr⟩ := h
  obtain ⟨L', r, hr⟩ := FieldTheoryResults.ConformalNets.exists_fusedSector hA hB hF hE hD T'' K' H'
  obtain ⟨W, hW⟩ := FieldTheoryResults.ConformalNets.exists_unitary_of_iso r.iso hr
  obtain ⟨a'⟩ := a.nonempty_congrStandard S T''
  obtain ⟨b'⟩ := b.nonempty_congrStandard T'' U
  obtain ⟨c⟩ := nonempty_adjunction_fusion a' b' R r.product
  refine ⟨L', S, U, nonempty_adjunction_congr c V hVl hVr W (fun x v => ?_) fun y v => ?_⟩
  · rw [hW, hW]; exact DFunLike.congr_fun (r.iso.hom.comp_left x) v
  · rw [hW, hW]; exact DFunLike.congr_fun (r.iso.hom.comp_right y) v

/-- If an irreducible conformal net has an element that is no scalar, each of its algebras contains
two isometries with orthogonal ranges. -/
theorem exists_two_isometries (hA : A.IsConformal) (hirr : A.IsIrreducible)
    (hns : ∃ (I : Interval) (x : (A.alg I).Elements), ∀ c : ℂ, x ≠ c • 1) (J : Interval) :
    ∃ s t : (A.alg J).Elements, star s * s = 1 ∧ star t * t = 1 ∧ star s * t = 0 := by
  obtain ⟨I, x, hx⟩ := hns
  rcases hA.forall_scalar_or_exists_two_isometries hirr J with h | ⟨s, hs, t, ht, h₁, h₂, h₃⟩
  · obtain ⟨c, hc⟩ := h _ (A.map (Interval.affine I J) x).2
    refine absurd ?_ (hx c)
    calc x = A.map (Interval.affine J I) (A.map (Interval.affine I J) x) := by
          rw [← A.map_comp, Interval.affine_comp_affine_self, A.map_id]
      _ = A.map (Interval.affine J I) (c • 1) := congrArg _ (Subtype.ext hc)
      _ = c • 1 := by rw [map_smul, A.map_one]
  · exact ⟨⟨s, hs⟩, ⟨t, ht⟩, Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃⟩

open BiInterval (standard isUpper_standard isLower_standard_reverse)

/-- A white interval of the lower half acts from the right. -/
theorem exists_right_eq_white (H : Sector D E) {J : Interval} (hJ : J.IsWhite) (h : J.hi ≤ -1)
    (x : (A.alg J).Elements) : ∃ y, (H.toBimodule.right y).unop = H.white J hJ x := by
  have h' : standard.reverse.lo ≤ -2 - J.hi := by
    show (-1 : ℝ) ≤ -2 - J.hi
    linarith
  refine ⟨E.map (BicolouredNet.flipBack standard)
    (E.white (BiInterval.WhiteEmb.below hJ.1 h') x), ?_⟩
  show H.lower _ isLower_standard_reverse (E.map standard.flip (E.map _ _)) = _
  rw [← E.map_comp, ← H.lower_white hJ isLower_standard_reverse h' x]
  exact congrArg (H.lower _ isLower_standard_reverse) (E.map_id _ _)

/-- **The conjugate is the adjoint.** -/
theorem nonempty_adjunction_turned (hA : A.IsConformal) (hirr : A.IsIrreducible)
    (hns : ∃ (I : Interval) (x : (A.alg I).Elements), ∀ c : ℂ, x ≠ c • 1) {H : Sector D E}
    [hH : TopologicalSpace.SeparableSpace H.space]
    [TopologicalSpace.SeparableSpace (D.alg standard).space]
    {S : StandardForm (D.alg standard).alg} {T : StandardForm (E.alg standard).alg}
    {K : Sector E D} (a : Bimodule.Adjunction S T H.toBimodule K.toBimodule)
    {j : H.space ≃ₗᵢ⋆[ℂ] H.space} (hj : ∀ v, j (j v) = v) :
    Nonempty (Bimodule.Adjunction S T H.toBimodule (H.turned hj).toBimodule) := by
  have : TopologicalSpace.SeparableSpace H.toBimodule.space := hH
  obtain ⟨E₀, C, hE, hEn, -, hC, hb⟩ := a.triangle.exists_expectation_leftImage
  let I₁ : Interval := ⟨-1, -(1 / 2), by norm_num⟩
  let I₂ : Interval := ⟨-(3 / 2), -1, by norm_num⟩
  have hI₁ : I₁.IsWhite := ⟨show (-2 : ℝ) < -1 by norm_num, show (-(1 / 2) : ℝ) < 0 by norm_num⟩
  have hI₂ : I₂.IsWhite := ⟨show (-2 : ℝ) < -(3 / 2) by norm_num, show (-1 : ℝ) < 0 by norm_num⟩
  obtain ⟨s, t, h₁, h₂, h₃⟩ := exists_two_isometries hA hirr hns I₁
  obtain ⟨s', t', h₁', h₂', h₃'⟩ := exists_two_isometries hA hirr hns I₂
  have hup : ∀ x, H.white _ hI₁ x ∈ H.toBimodule.rightCommutant := fun x =>
    Bimodule.leftImage_le_rightCommutant _ (IsNormalMap.mem_range.2
      ⟨_, H.upper_white hI₁ isUpper_standard le_rfl x⟩)
  have hlow : ∀ x, H.white _ hI₂ x ∈ H.toBimodule.rightCommutant.commutant := fun x => by
    obtain ⟨y, hy⟩ := exists_right_eq_white H hI₂ le_rfl x
    exact hy ▸ H.toBimodule.right_mem_commutant_rightCommutant y
  have key : ∀ {J : Interval} (π : (A.alg J).Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space)) {x y z},
      star x * y = z → star (π x) * π y = π z := fun π x y z h => by
    rw [← map_star, ← map_mul, h]
  obtain ⟨Ω, hΩ⟩ := exists_isCyclicSeparating_of_isometries H.toBimodule.rightCommutant
    (hup s) (hup t) ((key _ h₁).trans (map_one _)) ((key _ h₂).trans (map_one _))
    ((key _ h₃).trans (map_zero _)) (hlow s') (hlow t') ((key _ h₁').trans (map_one _))
    ((key _ h₂').trans (map_one _)) ((key _ h₃').trans (map_zero _))
  rw [Sector.turned_toBimodule]
  exact Bimodule.IndexExpectation.nonempty_adjunction_conjugate hΩ ⟨E₀, C, hC, hE, hEn, hb⟩ S T j hj

end FurtherNotions

end
