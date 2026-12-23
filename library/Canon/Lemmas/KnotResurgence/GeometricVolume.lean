/-
The volume of a hyperbolic manifold from its geometric shapes.
-/
import Canon.KnotResurgence.GeometricShape
import Canon.Lemmas.Hyperbolic.StructureLift
import Canon.Lemmas.FurtherNotions.ShapedTriangulation.Mirror
import Canon.Lemmas.FurtherNotions.UnorderedGluing.LiftOrientation
import Canon.Lemmas.FurtherNotions.UnorderedGluing.Volume

/-!
# The volume of the geometric shapes

The developed tetrahedra of an oriented ideal triangulation all preserve the orientation of
hyperbolic space or all reverse it, so the sum of the Bloch–Wigner dilogarithms of their shapes is
the volume up to sign.  For the geometric shapes it is positive, hence the volume.

## Main results

* `TuraevViro.GluedTetrahedra.abs_sum_blochWigner`: the sum is the volume up to sign.
* `TuraevViro.GluedTetrahedra.IsGeometricShape.exists_sum_blochWigner`: for geometric shapes it is
  the volume.
-/

noncomputable section

open DecoratedSimplex FiniteTypeFoundations FiniteTypeFoundations.LocalDegree Hyperbolic Matrix
open FurtherNotions FurtherNotions.UnorderedGluing TuraevViro.IdealDeveloping
open scoped ComplexConjugate MatrixGroups OnePoint

namespace FurtherNotions.UnorderedGluing

/-- The reflection of hyperbolic space reverses the standard class. -/
theorem carries_reflection (u : E3) :
    Carries stdClass (-stdClass) (fun v => !₂[v 0, -v 1, v 2]) u := by
  have h := carries_of_semiconj_reflect (s := fun v => !₂[v 0, -v 1, v 2])
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)).toHomeomorph
    (fun v => PiLp.ext fun i => ?_) u
  · rwa [neg_one_zsmul] at h
  · fin_cases i
    · simp [DoubleModels.reflect_apply_of_ne]
    · simp [DoubleModels.reflect_apply_zero]
    · simp [DoubleModels.reflect_apply_of_ne, Equiv.swap_apply_of_ne_of_ne]

variable {N : Type*} [TopologicalSpace N] {T : TuraevViro.GluedTetrahedra N}
  {hI : ∀ t a, T.ideal t a} {S : CompleteStructure (InteriorSpace T)}
  {str : T.Tet → OpenTruncated → Hyperbolic.UpperHalfSpace} {q : T.Tet → Fin 4 → OnePoint ℂ}

/-- **The mirror images of lifts** are lifts for the mirror image of the structure. -/
theorem IsLifted.mirror (hL : IsLifted hI S str q) :
    IsLifted hI (S.moved reflection) (fun t x => reflection (str t x))
      fun t a => (q t a).map conj where
  continuous t := reflection.continuous.comp (hL.continuous t)
  proj t x := (proj_moved_apply S _ _).trans (hL.proj t x)
  face f := by
    obtain ⟨A, hA, h1, h2⟩ := hL.face f
    refine ⟨SpecialLinearGroup.map (starRingEnd ℂ) A, ⟨_, hA, ?_⟩, fun x hx => ?_, fun b hb => ?_⟩
    · exact (Mirror.pslIsometry_conj (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ)).symm
    · have h := DFunLike.congr_fun (reflection_mul_moebius_mul_reflection A)
        (reflection (str (T.side (f, false)).1 x))
      rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, Mirror.reflection_reflection,
        h1 x hx] at h
      exact h.symm
    · rw [Mirror.moebiusAtInfinity_conj, h2 b hb]

/-- The dilogarithm changes its sign under complex conjugation. -/
private theorem blochWigner_conj (z : ℂ) :
    Complex.blochWigner (conj z) = -Complex.blochWigner z := by
  rcases eq_or_ne z.im 0 with h0 | h0
  · rw [Complex.conj_eq_iff_im.2 h0, show z = (z.re : ℂ) from Complex.ext rfl h0,
      FurtherTheory.QuadType.blochWigner_ofReal, neg_zero]
  have h1 : ∀ w : ℂ, w.im ≠ 0 → w ≠ 0 ∧ w ≠ 1 := fun w hw =>
    ⟨fun e => hw (by simp [e]), fun e => hw (by simp [e])⟩
  have h := wignerShape_of_eq_conj (z := ⟨z, h1 z h0⟩) (w := ⟨conj z, h1 _ (by simpa using h0)⟩)
    (Complex.mem_slitPlane_iff.2 (.inr (by simpa using h0))) rfl
  rwa [← blochWignerHom_symbol, ← blochWignerHom_symbol, blochWignerHom_symbol_eq,
    blochWignerHom_symbol_eq] at h

/-- **The volume is the sum of the Bloch–Wigner dilogarithms** of the cross-ratios of the points at
infinity of lifts that reverse orientation. -/
theorem IsLifted.sum_blochWigner (hT : T.IsOrientedIdeal) (hL : IsLifted hT.1 S str q)
    (hq : ∀ t, Function.Injective (q t)) (hΓ : S.IsOriented) (hvol : S.volume < ⊤)
    (hdeg : ∀ t, ∀ u ∈ openSimplex, Carries stdClass (-stdClass) (liftCoord (str t)) u) :
    ∑ t, Complex.blochWigner (PreBloch.crossRatio (q t 0) (q t 1) (q t 3) (q t 2)) =
      S.volume.toReal := by
  obtain ⟨k, m, l, g, a, b, h⟩ := Checks.ChernSimonsMetric.exists_isCuspCoordinates hΓ hvol.ne
  obtain ⟨A⟩ := CompleteStructure.exists_admissibleData hΓ h
  have hφ := A.hasDegreeOne hΓ h
  obtain ⟨F, hF, hs⟩ := h.exists_flattenings hΓ A.homeo.continuous A.idealization hφ.isOrientation
  obtain ⟨v, p, hv, hvp, hp, hne, hside⟩ := hL.exists_vectors hq hΓ h
  let D : T.Tet → Simplex 4 := fun t => .ofVertices (fun a => v (p t a)) (hne t)
  have e := hL.sum_tetValue isAlternatingCocycle_blochWigner hT hq hΓ h hdeg hv hvp hp (D := D)
    (fun t a => rfl) (fun t i b c hb hc => by
      obtain ⟨B, hB⟩ := hside t i
      simp only [D, Simplex.ofVertices, EmbeddingLike.apply_eq_iff_eq, ← hB b hb,
        ← hB c hc, areaSq_smul]) hφ A.idealization hF hs
  have hvol' := hφ.blochWignerHom_eq_volume hΓ h hvol A.idealization
  simp only [map_sum, map_zsmul, blochWignerHom_symbol_eq, ← hF] at hvol'
  rw [← hvol', e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← ratio_eq_of_point (fun a => (hvp _).trans (hp t a)) (hne t)]
  refine (blochWigner_permute (Equiv.swap 2 3) (D t)).trans ?_
  rw [Equiv.Perm.sign_swap (by decide)]
  simp [tetValue]

end FurtherNotions.UnorderedGluing

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {x : X}
  {r : FundamentalGroup X x →* ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- A structure with a holonomy representation is oriented. -/
theorem CompleteStructure.IsHolonomy.isOriented (h : S.IsHolonomy r) : S.IsOriented := by
  intro g hg
  obtain ⟨q₀, hq, hr⟩ := h
  obtain ⟨γ, L, h0, hL, h1⟩ := S.exists_loop_of_mem hq hg
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective
    (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
  have hA' := hr γ
  rw [← hA] at hA'
  have e : (moebius A)⁻¹ q₀ = g⁻¹ q₀ := (hA'.2 L h0 hL).symm.trans h1
  have hfix : (g * (moebius A)⁻¹) q₀ = q₀ := by
    rw [IsometryEquiv.mul_apply, e, IsometryEquiv.apply_inv_self]
  exact ⟨A, (mul_inv_eq_one.1 (S.free _ (S.Γ.mul_mem hg (S.Γ.inv_mem hA'.1)) q₀ hfix)).symm⟩

end Hyperbolic

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}
  {S : CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ} {x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ}
  {ρ : FundamentalGroup M x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- **The volume up to sign**: the sum of the Bloch–Wigner dilogarithms of shapes that develop with
the holonomy of a complete structure. -/
theorem abs_sum_blochWigner (hT : T.IsOrientedIdeal) (hvol : S.volume < ⊤)
    (hρ : S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)))
    (hz : T.HasDevelopingHolonomy z ρ) :
    |∑ t, Complex.blochWigner (z t)| = S.volume.toReal := by
  obtain ⟨str, g, hL⟩ := FurtherNotions.UnorderedGluing.exists_isLifted (hI := hT.1) hρ hz
  have hΓ := hρ.isOriented
  have hq : ∀ t, Function.Injective fun a => moebiusAtInfinity (g t) (idealVertices (z t) a) :=
    fun t => (moebiusAtInfinity_injective (g t)).comp
      (idealVertices_injective (hz.1 t).1 (hz.1 t).2)
  obtain ⟨k, m, l, g', a, b, h⟩ := Checks.ChernSimonsMetric.exists_isCuspCoordinates hΓ hvol.ne
  rcases hL.carries_or_carries_neg hT hq hΓ h with hdeg | hdeg
  · have hv : (S.moved reflection).volume = S.volume := by
      rw [CompleteStructure.moved, CompleteStructure.transport_volume,
        CompleteStructure.conjugate_volume]
    have hc : ∀ t a, (moebiusAtInfinity (g t) (idealVertices (z t) a)).map conj =
        moebiusAtInfinity (SpecialLinearGroup.map (starRingEnd ℂ) (g t))
          (idealVertices (conj (z t)) a) := fun t a => by
      rw [← Mirror.moebiusAtInfinity_conj]
      fin_cases a <;> simp [idealVertices]
    have hq' : ∀ t, Function.Injective fun a =>
        (moebiusAtInfinity (g t) (idealVertices (z t) a)).map conj := fun t =>
      (Option.map_injective (star_injective (R := ℂ))).comp (hq t)
    have h1 := hL.mirror.sum_blochWigner hT hq' (Mirror.isHolonomy_moved hρ).isOriented
      (hv.trans_lt hvol) fun t u hu => by
        refine ((hdeg t u hu).comp (carries_reflection _)).congr ?_
        filter_upwards [isOpen_openSimplex.mem_nhds hu] with w hw
        rw [Function.comp_apply, liftCoord_apply _ hw, liftCoord_apply _ hw]
        ext i
        fin_cases i <;> simp [UpperHalfSpace.coordinates, reflection_apply_z, reflection_apply_t]
    simp only [hc, crossRatio_moebiusAtInfinity, crossRatio_idealVertices, blochWigner_conj,
      Finset.sum_neg_distrib] at h1
    rw [← abs_neg, h1, hv, abs_of_nonneg ENNReal.toReal_nonneg]
  · have h1 := hL.sum_blochWigner hT hq hΓ hvol hdeg
    simp only [crossRatio_moebiusAtInfinity, crossRatio_idealVertices] at h1
    rw [h1, abs_of_nonneg ENNReal.toReal_nonneg]

/-- **The volume is the sum of the Bloch–Wigner dilogarithms** of the geometric shapes. -/
theorem IsGeometricShape.exists_sum_blochWigner (h : T.IsGeometricShape z) :
    ∃ (S : CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ) (x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ)
      (ρ : FundamentalGroup M x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      S.volume < ⊤ ∧
      S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) ∧
      T.HasDevelopingHolonomy z ρ ∧ ∑ t, Complex.blochWigner (z t) = S.volume.toReal := by
  obtain ⟨hz, hpos, S, x₀, ρ, hvol, hρ, hdev⟩ := h
  exact ⟨S, x₀, ρ, hvol, hρ, hdev, (abs_of_pos hpos).symm.trans
    (abs_sum_blochWigner hz.1 hvol hρ hdev)⟩

end TuraevViro.GluedTetrahedra

end
