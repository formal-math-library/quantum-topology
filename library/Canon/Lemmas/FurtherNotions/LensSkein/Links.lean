/-
The tensor product presentation of the skein module of a lens space, read on framed links.
-/
import Canon.Lemmas.Skein.LensSpace.Conclusion
import Canon.Lemmas.Manifold3.LensSpace.ProjectionSplitting
import Canon.Manifold3.OrientedLensSpace

/-!
# Framed links in a lens space and the tensor product of Frohman and Gelca

`Skein.LensSkein R A a b p q` is the tensor product of the skein modules of two solid tori over
the skein algebra of the torus.  Here it is compared with the skein module of framed links in the
oriented lens space `L(p, q)`: the two are linearly isomorphic, and the class `1 ⊗ αᵏ` is the
class of `k` parallel copies of one framing of the core of a solid torus of the splitting of genus
one.

## Main results

* `FurtherNotions.LensSkein.exists_isFramingOf_axis`: the core of a tube has a framing whose parallel
  copies are the images of the powers of the longitude under the torus shell.
* `FurtherNotions.LensSkein.exists_isFramingOf_core`: the same for a chart of the open solid torus.
* `FurtherNotions.LensSkein.exists_linearEquiv`: the comparison.
-/

open Set Function Polynomial Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LensSkein

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four
attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R] (A : Rˣ)

/-- Let `π : ℝ³ → M` be an orientation-preserving tube and `N` a unit normal field along its axis.
The flat band in the directions of `N` is a framing of the core of the tube, and for every `k` the
class of a framed link made of `k` parallel copies of it is the image of the power `(1, 0)_T ^ k`
of the longitude under the torus shell of the tube. -/
theorem exists_isFramingOf_axis (o : Manifold.Orientation I M)
    {π : EuclideanSpace ℝ (Fin 3) → M} (hπ : IsLatticeCover I π KCF.axisLattice)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    {N : ℝ → EuclideanSpace ℝ (Fin 3)} (hN : KCF.IsAxisNormal N) :
    ∃ K : FramedLink I M, K.IsFramingOf (range fun s : ℝ => π !₂[s, 0, 0]) ∧
      ∀ (k : ℕ) (L : FramedLink I M), L.IsCableOf k K → SkeinModule.mk o R A L =
        SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (KCF.shell π N)
          (torusThreaded R A (1, 0) ^ k) := by
  have hF := KCF.isBandFamilyMod_flatBand hN
  refine ⟨hπ.link hF, ⟨inferInstance, inferInstance, 1, _, hπ.isBandFamily hF,
    (hπ.coe_link hF).trans (bandSet_comp _ _).symm, ?_⟩, fun k L hL => ?_⟩
  · ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨0, s, by rw [KCF.flatBand_axis]⟩
    · rintro ⟨-, s, rfl⟩
      exact ⟨s, by rw [KCF.flatBand_axis]⟩
  · obtain ⟨n, b, hb, hK, rfl⟩ := hL
    have h10 : IsCoprime (1 : ℤ) 0 := isCoprime_one_left
    have hd : ∀ s t : ℝ, 0 < deriv (fun r => ((s, r) : ℝ × ℝ).2) t := fun s t => by
      have d : HasDerivAt (fun r : ℝ => ((s, r) : ℝ × ℝ).2) 1 t := hasDerivAt_id t
      rw [d.deriv]
      exact one_pos
    have he : ∀ s t : ℝ, 0 < deriv (fun r => Real.exp ((s, r) : ℝ × ℝ).2) t := fun s t => by
      rw [(Real.hasDerivAt_exp t).deriv]
      exact Real.exp_pos t
    rw [← thread_X_pow o A (fun _ => k) b, ← threadLink_eq o A _ hb hK,
      KCF.threadLink_link_eq o A hπ _ hF,
      KCF.thread_radialBand_eq o A hπ _ contDiff_snd (Real.contDiff_exp.comp contDiff_snd)
        (fun _ _ => rfl) (fun _ _ => rfl) hd he hN]
    have e : (fun (_ : Fin 1) (p : ℝ × ℝ) => π (KCF.radialBand (Real.exp ∘ Prod.snd) N p)) =
        fun _ p => KCF.shell π N (torusSlopeBand 1 0 p) := by
      funext _ p
      rw [KCF.shell_torusSlopeBand_one hπ hN]
      simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Knot.normalRot_zero]
      rfl
    rw [e, ← SkeinModule.map_thread_comp (KCF.contMDiff_shell hπ hN) (KCF.injective_shell hπ hN)
      (KCF.preserves_shell hπ hN ho) _ (isBandFamily_torusSlopeBand h10),
      thread_torusSlopeBand_eq_aeval A h10, aeval_X_pow]

/-- Let `T` be a chart of the open solid torus in `M`.  Its core has a framing such that for every
`k` the class of a framed link made of `k` parallel copies of it is the image of the power
`(1, 0)_T ^ k` of the longitude under `T` after the torus shell. -/
theorem exists_isFramingOf_core (o : Manifold.Orientation I M) {T : (Circle × ℝ) × ℝ → M}
    (hT : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ T) (hTinj : Injective T)
    (hTo : (thickenedOrientation annulusOrientation).Preserves o T) :
    ∃ K : FramedLink I M, K.IsFramingOf (T '' {x | x.1.2 = 0 ∧ x.2 = 0}) ∧
      ∀ (k : ℕ) (L : FramedLink I M), L.IsCableOf k K → SkeinModule.mk o R A L =
        SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (T ∘ Lens.shell)
          (torusThreaded R A (1, 0) ^ k) := by
  rw [← Lens.range_tubeCover_axis, ← Lens.shell_tubeCover hT hTinj hTo]
  exact exists_isFramingOf_axis A o (Lens.isLatticeCover_tubeCover hT hTinj hTo)
    (Lens.preserves_tubeCover hT hTo) KCF.isAxisNormal_const

omit [T2Space M] in
/-- The oriented lens space `L(p, q)` has a presentation by the sphere of `ℝ⁴`, whose composition
with the real coordinates is a projection of the sphere of `ℂ²` onto the lens space. -/
theorem exists_isCover {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
    (h : Manifold3.IsOrientedLensSpace p q o) :
    ∃ π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      Lens.IsCover p q o π ∧
        Manifold3.IsLensSpaceProjection I p q (π ∘ Manifold3.complexSphereHomeomorph) := by
  obtain ⟨-, π, hπ, ho⟩ := h
  have hc : Manifold3.complexCoordinates = Manifold3.complexSphereHomeomorph := rfl
  rw [hc] at hπ
  have e :
      (π ∘ Manifold3.complexSphereHomeomorph) ∘ Manifold3.complexSphereHomeomorph.symm = π := by
    funext x
    simp
  refine ⟨π, ⟨?_, hπ.2.1.of_comp, ho, fun x y => ?_⟩, hπ⟩
  · rw [← e]
    exact hπ.1.contMDiff.comp Lens.contMDiff_complexSphereHomeomorph_symm
  · have h := hπ.eq_iff_exists_zpow (Manifold3.complexSphereHomeomorph.symm x)
      (Manifold3.complexSphereHomeomorph.symm y)
    simpa only [comp_apply, Homeomorph.apply_symm_apply, Lens.complexSphereHomeomorph_symm_zero,
      Lens.complexSphereHomeomorph_symm_one] using h

/-- **The tensor product of Frohman and Gelca is the skein module of the lens space.**  Let
`(M, o)` be the oriented lens space `L(p, q)` and `(a p; b q)` an integer matrix of determinant
`-1`.  Then `M` is the union of two solid tori `V` and `W` with common boundary, and for some
framing `K` of a core `c` of `V` the tensor product `Skein.LensSkein R A a b p q` is linearly
isomorphic to the skein module of framed links in `M`, the class `1 ⊗ αᵏ` corresponding to the
class of every framed link made of `k` parallel copies of `K`. -/
theorem exists_linearEquiv {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
    (h : Manifold3.IsOrientedLensSpace p q o) {a b : ℤ} (hdet : a * q - b * p = -1) :
    ∃ (V W c : Set M) (K : FramedLink I M)
      (e : Skein.LensSkein R A a b p q ≃ₗ[R] SkeinModule o R A),
      Manifold3.IsHeegaardSplitting 1 V W ∧ Manifold3.IsSolidTorusCore V c ∧ K.IsFramingOf c ∧
        ∀ (k : ℕ) (L : FramedLink I M), L.IsCableOf k K →
          e (Skein.LensSkein.corePow R A a b p q k) = SkeinModule.mk o R A L := by
  have hp := h.1
  obtain ⟨π, hπ, hπ'⟩ := exists_isCover h
  obtain ⟨e, he⟩ := Lens.exists_linearEquiv_lensSkein R A hπ hp.ne' hdet
  obtain ⟨K, hK, hL⟩ := exists_isFramingOf_core A o (hπ.contMDiff_tubeChart hp.ne')
    (hπ.injective_tubeChart hp.ne') (hπ.preserves_tubeChart hp.ne')
  have hc := Lens.image_comp_symm_setOf (π ∘ Manifold3.complexSphereHomeomorph) fun _ w => w = 0
  refine ⟨_, _, _, K, e, hπ'.isHeegaardSplitting hp, hπ'.isSolidTorusCore hp, ?_, fun k L hkL => ?_⟩
  · rw [← hc]
    rw [hπ.image_tubeChart_core_and hp.ne'] at hK
    have e : (π ∘ Manifold3.complexSphereHomeomorph) ∘
        Manifold3.complexSphereHomeomorph.symm = π := by
      funext x
      simp
    rw [e]
    exact hK
  · rw [he, hL k L hkL]
    rfl

end FurtherNotions.LensSkein

end
