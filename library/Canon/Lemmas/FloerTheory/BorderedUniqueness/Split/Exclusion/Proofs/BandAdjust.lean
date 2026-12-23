/-
Lemmas only: classes of triangles near the thin ones, changed by periodic classes of bands.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleProduct
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.HS.TriangleNonneg
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FloerAnalysis.SURG.BandScale
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex

/-!
# Classes beside thin triangles

The product of thin triangles has index zero and a non-negative domain on their images.  When the
second and third family are two waves in bands, a periodic class of the bands spliced at the second
vertex changes the jumps on the second family by any numbers, keeps the index, and keeps the domain
outside any thinner strips that still hold the waves.

## Main results

* `FloerTheory.BorderedUniqueness.IsThinTriangles.exists_class`: the class of the thin triangles.
* `FloerTheory.BorderedUniqueness.exists_adjusted_class`: the change by periodic classes.
-/

open Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace FloerAnalysis
open Manifold3
open FloerAnalysis.Isotopy (IsBandFamily bandCurve waveGraph wave)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {m : ℕ} {α β γ : Fin m → Circle → S} {xL yL vL : Fin m → S}
  {Ψ : Fin m → C(closedBall (0 : ℂ) 1, S)}

/-- **The class of the thin triangles** has index zero and a non-negative domain that vanishes
exactly off their images. -/
theorem IsThinTriangles.exists_class {U P : Set S}
    (h : IsThinTriangles U P α β γ xL yL vL Ψ) :
    ∃ (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        (SymmetricProductSpace.mk xL) (SymmetricProductSpace.mk yL) (SymmetricProductSpace.mk vL))
      (f : S → ℤ), IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 0 ∧
      HS.IsTriangleMultiplicities α β γ ψ f ∧
      HS.IsTriangleDomain α β γ (SymmetricProductSpace.mk xL) (SymmetricProductSpace.mk yL)
        (SymmetricProductSpace.mk vL) f ∧
      ∀ p, p ∉ circleSet α → p ∉ circleSet β → p ∉ circleSet γ →
        0 ≤ f p ∧ (f p = 0 ↔ ∀ k, p ∉ range (Ψ k)) := by
  obtain ⟨hα, hβ, hγ⟩ := h.isCurveFamily
  have hW := h.isWhitneyTriangle_thinPart
  obtain ⟨hsm, hhol⟩ := h.isHolomorphicDisk_thinPart
  obtain ⟨f, hf, hnn, hmult⟩ := HS.exists_nonneg_isTriangleDomain hα hβ hγ (B := univ)
    (V := univ) (J := fun _ => StandardDisk.smulI 0) isOpen_univ (subset_univ _)
    (fun _ _ _ _ _ => rfl) (fun p hp => ⟨p, mem_connectedComponentIn hp, mem_univ p⟩)
    (ψ := Quot.mk _ ⟨thinPart Ψ, hW⟩) (u := thinPart Ψ) ⟨hW, rfl, hsm, fun z hz => hhol z hz⟩
  refine ⟨Quot.mk _ ⟨thinPart Ψ, hW⟩, f, ?_, fun p h₁ h₂ h₃ => (hmult p
      (fun h' => (mem_iUnion.1 h').elim h₁) (fun h' => (mem_iUnion.1 h').elim h₂)
      (fun h' => (mem_iUnion.1 h').elim h₃) _).2 rfl, hf,
    fun p h₁ h₂ h₃ => ⟨hnn p ⟨⟨trivial, fun h' => h'.elim h₁ h₂⟩, h₃⟩, fun h0 => ?_,
      fun hp => ?_⟩⟩
  · choose χ hχ hstr using h.exists_straight
    choose hsrc σa σb σc La Lb Lc mx my mv ea ec eb cA cC cB tA tC tB kx ky kv km using fun k =>
      (⟨(hstr k).mem_source, (hstr k).exists_angles⟩ : _ ∧ _)
    have hsrc' : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension (Ψ k) z ∈ (χ k).source :=
      fun k z hz => by rw [diskExtension, dif_pos hz]; exact hsrc k _
    have he : ∀ k (t : ℝ), (χ k).symm (χ k (diskExtension (Ψ k) (Complex.exp (t * Complex.I)))) =
        diskExtension (Ψ k) (Complex.exp (t * Complex.I)) := fun k t =>
      (χ k).left_inv (hsrc' k _ (mem_closedBall_zero_iff.2
        (Complex.norm_exp_ofReal_mul_I t).le))
    refine isTriangleIndex_immersedTriangle (h := fun k => (χ k).symm)
      (w := fun k z => χ k (diskExtension (Ψ k) z))
      (fun k => isImmersedChart_of_mem_maximalAtlas (hχ k))
      (fun k => (χ k).continuousOn.comp (MultiplicityUnique.continuousOn_diskExtension (Ψ k))
        (hsrc' k))
      (fun k z hz => (χ k).map_source (hsrc' k z hz))
      (fun i j hij => (h.disjoint hij).mono (image_subset_iff.2 fun z hz => ?_)
        (image_subset_iff.2 fun z hz => ?_))
      (fun z => ?_) hW hα hβ hγ 1 1 1
      (fun t ht k => (ea k t ht).trans (he k t).symm) (fun t ht k => (ec k t ht).trans (he k t).symm)
      (fun t ht k => (eb k t ht).trans (he k t).symm) cA cC cB (fun t ht k => tA k t ht)
      (fun t ht k => tC k t ht) (fun t ht k => tB k t ht) kx ky kv km
    · show (χ i).symm (χ i (diskExtension (Ψ i) z)) ∈ range (Ψ i)
      rw [(χ i).left_inv (hsrc' i z hz), diskExtension, dif_pos hz]
      exact mem_range_self _
    · show (χ j).symm (χ j (diskExtension (Ψ j) z)) ∈ range (Ψ j)
      rw [(χ j).left_inv (hsrc' j z hz), diskExtension, dif_pos hz]
      exact mem_range_self _
    · refine (thinPart_apply z).trans (congrArg _ (funext fun k => ?_))
      rw [(χ k).left_inv (hsrc' k _ z.2), Pinch.diskExtension_coe]
  · rintro k ⟨z, rfl⟩
    refine Stab.notMem_points_of_triangle (J := fun _ => StandardDisk.smulI 0) (w := Ψ k z)
      (a := range ∘ α) (b := range ∘ β) (c := range ∘ γ) (mem_connectedComponentIn ?_)
      ⟨univ, isOpen_univ, fun _ _ => mem_univ _, fun _ _ _ _ _ => rfl⟩ hW hsm
      (fun z hz => hhol z hz) ((hmult _ h₁ h₂ h₃ 0).2 h0.symm) z
      (by rw [thinPart_apply]; exact mem_points_mk.2 ⟨k, rfl⟩)
    simp only [Function.comp_apply, iUnion_union_distrib]
    exact fun h => h.elim (fun h => h.elim h₁ h₂) h₃
  · refine ((hmult p h₁ h₂ h₃ 0).1 (Stab.isTriangleMultiplicity_zero_of_notMem hW
      fun z hz => ?_)).symm
    rw [thinPart_apply] at hz
    obtain ⟨k, hk⟩ := mem_points_mk.1 hz
    exact hp k ⟨z, hk⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A wave in a band is the wave scaled up in the band scaled down. -/
theorem bandCurve_scale {ι : Type*} (G : ι → ℝ × ℝ → S) {τ : ℝ} (hτ : τ ≠ 0) (v : ℝ × ℝ) :
    bandCurve (fun i q => G i (q.1, τ * q.2)) (v.1 / τ, v.2 / τ) = bandCurve G v := by
  funext i
  refine congrArg Manifold.circleDescent (funext fun t => ?_)
  show G i (t, τ * wave _ t) = G i (t, wave v t)
  congr 2
  simp only [wave]
  field_simp

variable {d : ℕ} {K : Set S} {G : Fin d → ℝ × ℝ → S} {v v' : ℝ × ℝ}
  {a b c : Fin d → Circle → S} {x y v₀ : SymmetricProductSpace S d}

/-- **The change by periodic classes.**  At waves in strips of height `τ` the jumps on the second
family change by any numbers, with the index kept and the domain kept outside the strips. -/
theorem exists_adjusted_class (hG : IsBandFamily K G) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (hv : |v.1| + |v.2| < τ) (hv' : |v'.1| + |v'.2| < τ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c)
    (hab : CurveFamily.Crosses a b) (hbc : CurveFamily.Crosses b c)
    (hac : CurveFamily.Crosses a c) (σ : Equiv.Perm (Fin d)) (hbG : b = bandCurve G v ∘ σ)
    (hcG : c = bandCurve G v' ∘ σ) (hyb : y ∈ torus (range ∘ b)) (hyc : y ∈ torus (range ∘ c))
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v₀}
    {μ : ℤ} (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) {f : S → ℤ}
    (hf : HS.IsTriangleMultiplicities a b c ψ f) (n : Fin d → ℤ) :
    ∃ (ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v₀)
      (P : S → ℤ), IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ' μ ∧
      HS.IsTriangleMultiplicities a b c ψ' (P + f) ∧
      (∀ p, (∀ k, p ∉ range (b k)) → (∀ k, p ∉ range (c k)) →
        (∀ i q, |(q : ℝ × ℝ).2| < τ → G i q ≠ p) → P p = 0) ∧
      (∀ u ∈ offCurves (range ∘ b) (range ∘ c),
        ∀ u' ∈ connectedComponentIn (offCurves (range ∘ b) (range ∘ c)) u, P u' = P u) ∧
      (∀ k t, (∀ j, b k (Circle.exp t) ∉ range (c j)) → HasJump P (b k) t (n k)) ∧
      ∀ k t, (∀ j, c k (Circle.exp t) ∉ range (b j)) → HasJump P (c k) t (-n k) := by
  set G' : Fin d → ℝ × ℝ → S := fun i q => G i (q.1, τ * q.2)
  have hG' : IsBandFamily K G' :=
    { isBand := fun i => Surgery.isBand_scale (hG.isBand i) hτ.1 hτ.2
      eq_of_apply_eq := fun i j p q hp hq => hG.eq_of_apply_eq i j _ _
        (Surgery.abs_mul_lt hτ.1 hτ.2 hp) (Surgery.abs_mul_lt hτ.1 hτ.2 hq)
      notMem := fun i p hp => hG.notMem i _ (Surgery.abs_mul_lt hτ.1 hτ.2 hp) }
  have hsmall : ∀ {w : ℝ × ℝ}, |w.1| + |w.2| < τ → |w.1 / τ| + |w.2 / τ| < 1 := fun hw => by
    rwa [abs_div, abs_div, abs_of_pos hτ.1, ← add_div, div_lt_one hτ.1]
  have hcomp : ∀ {w : ℝ × ℝ} {e : Fin d → Circle → S}, e = bandCurve G w ∘ σ → ∀ i,
      e (σ.symm i) = bandCurve G' (w.1 / τ, w.2 / τ) i := fun {w e} he i => by
    rw [he, Function.comp_apply, Equiv.apply_symm_apply, bandCurve_scale G hτ.1.ne']
  obtain ⟨φ, P, hP, hφ, hout, hjb, hjc⟩ := hG'.exists_periodicClass_of_bands (hsmall hv)
    (hsmall hv') hb hc hbc (e := ⇑σ.symm) σ.symm.injective (hcomp hbG) (hcomp hcG)
    (fun k hk => absurd ⟨σ k, σ.symm_apply_apply k⟩ hk) hyb hyc n
    (fun k hk => absurd ⟨σ k, σ.symm_apply_apply k⟩ hk)
  have hoff : ∀ {p : S}, (∀ k, p ∉ range (b k)) → (∀ k, p ∉ range (c k)) →
      p ∈ offCurves (range ∘ b) (range ∘ c) := fun h₁ h₂ h =>
    h.elim (fun h => (mem_iUnion.1 h).elim h₁) fun h => (mem_iUnion.1 h).elim h₂
  refine ⟨spliceSecond φ ψ, P, ?_, fun p h₁ h₂ h₃ => ?_, fun p h₂ h₃ hp => hout p ?_ ?_,
    fun u hu u' hu' => hP.eq_of_mem_connectedComponentIn
      (fun k => (isCompact_range (hb.continuous k)).isClosed)
      (fun k => (isCompact_range (hc.continuous k)).isClosed) hu hu', hjb, hjc⟩
  · have := Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hφ hμ
    rwa [zero_add] at this
  · exact isTriangleMultiplicity_spliceSecond (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
      h₁ h₂ h₃ ((hP p (hoff h₂ h₃) _).2 rfl) (hf p h₁ h₂ h₃)
  · exact hoff h₂ h₃
  · intro i q hq
    refine hp i _ ?_
    rw [abs_mul, abs_of_pos hτ.1]
    exact mul_lt_of_lt_one_right hτ.1 hq

end FloerTheory.BorderedUniqueness

end
