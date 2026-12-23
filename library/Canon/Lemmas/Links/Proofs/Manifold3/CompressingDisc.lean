/-
Smooth and topological compressing discs of a surface in a three-manifold.
-/
import Canon.Bridge.Proofs.Surface.LoopCondition
import Canon.Lemmas.Checks.Manifold3.Proofs.SmoothCompression
import Canon.Lemmas.Manifold3.LevelSurface
import Canon.Lemmas.Surface.Primitive
import Canon.Lemmas.Surface.SphereSimplyConnected
import Canon.Manifold3.WeakReducibility

/-!
# Smooth and topological compressing discs

`Canon.IsCompressingDisc S f` speaks of a topological embedding `f` of the closed Euclidean disc,
`Manifold3.IsCompressingDisc S D` of a subset `D` that is a smoothly embedded closed disc.  The
second is the smooth case of the first: the boundary circle of a disc depends on its image alone,
so for an embedding with a smooth image both say the same.  A smooth closed surface in a closed
orientable three-manifold has a disc of the one kind exactly when it has one of the other.  The
discs themselves can differ, since a topological disc may have a corner.

## Main results

* `Published.Links.CompressingDisc.isCompressingDisc_iff_of_isSmoothDisc`: the two notions agree
  for embedded discs with a smooth image.
* `Published.Links.CompressingDisc.isCompressingDisc_iff`: the smooth notion in terms of the
  topological one.
* `Published.Links.CompressingDisc.exists_isCompressingDisc_iff`: the same closed surfaces are
  compressible.
* `Published.Links.CompressingDisc.isCompressingDisc_cone` and
  `Published.Links.CompressingDisc.not_isCompressingDisc_cone`: a cone across a cylinder is a
  topological compressing disc and no smooth one.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Published.Links.CompressingDisc

open Manifold3 (discToComplex norm_discToComplex image_rim_comp_discToComplex
  boundsDisk_preimage_iff)

/-- A homeomorphism of the closed disc maps interior points to interior points. -/
theorem norm_lt_one_of_homeomorph (e : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) : ‖(e z : ℂ)‖ < 1 := by
  have h := Brouwer.isOpen_image_ball_of_continuous_of_injective (E := ℂ) (F := ℂ) rfl
    (ι := (id : ℂ → ℂ)) continuous_id Function.injective_id
    (fun q : ℂ => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ _⟩) (f := fun w => (e w : ℂ))
    (by fun_prop) (Subtype.val_injective.comp e.injective)
  have hsub : (fun w => (e w : ℂ)) '' {x | ‖(x : ℂ)‖ < 1} ⊆ closedBall 0 1 := by
    rintro _ ⟨w, -, rfl⟩
    exact (e w).2
  have hmem := interior_maximal hsub h ⟨z, hz, rfl⟩
  rw [interior_closedBall _ one_ne_zero] at hmem
  exact mem_ball_zero_iff.1 hmem

/-- A homeomorphism of the closed disc preserves the boundary circle. -/
theorem norm_eq_one_iff_of_homeomorph (e : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (z : closedBall (0 : ℂ) 1) : ‖(e z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  have hle : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ ≤ 1 := fun w => mem_closedBall_zero_iff.1 w.2
  constructor <;> intro h <;> by_contra hne
  · exact (norm_lt_one_of_homeomorph e ((hle z).lt_of_ne hne)).ne h
  · have := norm_lt_one_of_homeomorph e.symm ((hle (e z)).lt_of_ne hne)
    rw [e.symm_apply_apply] at this
    exact this.ne h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {S D C : Set M} {f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}

/-- A smooth disc is the image of an embedding of the closed Euclidean disc that maps the rim
onto its boundary circle. -/
theorem exists_isEmbedding_of_isSmoothDisc (h : Manifold3.IsSmoothDisc D C) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M, IsEmbedding f ∧ range f = D ∧
      f '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} = C := by
  obtain ⟨F, ⟨U, -, hU, hF⟩, hinj, -, rfl, rfl⟩ := h
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hg : IsEmbedding fun z : closedBall (0 : ℂ) 1 => F z :=
    ((hF.continuousOn.mono hU).domRestrict.isClosedEmbedding hinj.injective).isEmbedding
  refine ⟨(fun z : closedBall (0 : ℂ) 1 => F z) ∘ discToComplex,
    hg.comp discToComplex.isEmbedding, ?_, ?_⟩
  · rw [discToComplex.surjective.range_comp, image_eq_range]
  · rw [image_rim_comp_discToComplex]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] in
/-- Two embedded discs with the same image have the same boundary circle. -/
theorem image_rim_eq_of_range_eq {g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}
    (hf : IsEmbedding f) (hg : IsEmbedding g) (h : range f = range g) :
    f '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} =
      g '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
  let e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    (hf.toHomeomorph.trans (Homeomorph.setCongr h)).trans hg.toHomeomorph.symm
  have he : ∀ p, g (e p) = f p := fun p =>
    congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply ⟨f p, h ▸ mem_range_self p⟩)
  have hn : ∀ p, ‖(e p : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔
      ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 := fun p => by
    have := norm_eq_one_iff_of_homeomorph ((discToComplex.symm.trans e).trans discToComplex)
      (discToComplex p)
    simpa [norm_discToComplex] using this
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨e p, (hn p).2 hp, he p⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨e.symm p, (hn _).1 (by rwa [e.apply_symm_apply]), ?_⟩
    rw [← he, e.apply_symm_apply]

/-- **Smooth and topological compressing discs.**  Let `f` be an embedded closed disc whose image is
a smooth disc.  Then `f` is a compressing disc of `S` in the sense of `Canon.IsCompressingDisc`
exactly when its image is one in the sense of `Manifold3.IsCompressingDisc`. -/
theorem isCompressingDisc_iff_of_isSmoothDisc (hf : IsEmbedding f)
    (h : ∃ C, Manifold3.IsSmoothDisc (range f) C) :
    Canon.IsCompressingDisc S f ↔ Manifold3.IsCompressingDisc S (range f) := by
  obtain ⟨C, hC⟩ := h
  let R : Set (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1}
  have hrim : ∀ {C'}, Manifold3.IsSmoothDisc (range f) C' → C' = f '' R := fun h' => by
    obtain ⟨g, hg, hgf, rfl⟩ := exists_isEmbedding_of_isSmoothDisc h'
    exact image_rim_eq_of_range_eq hg hf hgf
  have hpre : f ⁻¹' S = R ↔ f '' R = range f ∩ S := by
    rw [inter_comm, ← image_preimage_eq_inter_range]
    exact ⟨fun h => by rw [h], fun h => (hf.injective.image_injective h).symm⟩
  have hdisc : f '' R = range f ∩ S →
      (Surface.BoundsDisk (X := ↥S) (Subtype.val ⁻¹' range f) ↔
        Canon.BoundsDiscIn S (f '' R)) := fun h => by
    rw [← boundsDisk_preimage_iff (h.le.trans inter_subset_right), h, preimage_inter,
      Subtype.coe_preimage_self, inter_univ]
  constructor
  · rintro ⟨-, hS, hno⟩
    have h := hpre.1 hS
    exact ⟨h ▸ hrim hC ▸ hC, fun hb => hno ((hdisc h).1 hb)⟩
  · rintro ⟨hS, hno⟩
    have h := (hrim hS).symm
    exact ⟨hf, hpre.2 h, fun hb => hno ((hdisc h).2 hb)⟩

/-- A subset is a compressing disc of `S` in the sense of `Manifold3.IsCompressingDisc` exactly when
it is a smooth disc and the image of a compressing disc in the sense of
`Canon.IsCompressingDisc`. -/
theorem isCompressingDisc_iff :
    Manifold3.IsCompressingDisc S D ↔
      (∃ C, Manifold3.IsSmoothDisc D C) ∧ ∃ f, range f = D ∧ Canon.IsCompressingDisc S f := by
  constructor
  · intro h
    obtain ⟨f, hf, rfl, -⟩ := exists_isEmbedding_of_isSmoothDisc h.1
    exact ⟨⟨_, h.1⟩, f, rfl, (isCompressingDisc_iff_of_isSmoothDisc hf ⟨_, h.1⟩).2 h⟩
  · rintro ⟨h, f, rfl, hf⟩
    exact (isCompressingDisc_iff_of_isSmoothDisc hf.1 h).1 hf

/-- **Compressible surfaces.**  A smooth closed orientable surface of a closed orientable
three-manifold has a compressing disc in the sense of `Canon.IsCompressingDisc` exactly when it has
one in the sense of `Manifold3.IsCompressingDisc`. -/
theorem exists_isCompressingDisc_iff {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] [CompactSpace N]
    [IsManifold (𝓡 3) ∞ N] (hor : Manifold.IsOrientableB (𝓡 3) N) {S : Set N}
    (hS : Manifold3.IsSmoothSurface S) {g : ℕ} (hT : Surface.IsOfType ↥S g 0 0) :
    (∃ f, Canon.IsCompressingDisc S f) ↔ ∃ D, Manifold3.IsCompressingDisc S D := by
  refine ⟨fun h => ?_, fun ⟨D, hD⟩ => (isCompressingDisc_iff.1 hD).2.imp fun _ h => h.2⟩
  have hS2 : Canon.IsTopologicalManifoldWithBoundary 2 S := hT.isOrientableManifold_other.1
  obtain ⟨f, hf⟩ := h
  have hinj : ¬ Manifold3.IsPi1Injective S := fun h =>
    Canon.IsPi1Injective.not_isCompressingDisc h hS2 f hf
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · refine absurd (fun x => ?_) hinj
    have := hT.subsingleton_fundamentalGroup_zero x
    exact Function.injective_of_subsingleton _
  · by_contra! hno
    exact hinj ((Checks.SmoothCompression.isClosedIncompressibleSurface_iff hor hS hg hT).1
      ⟨hS, ⟨g, hg, hT⟩, hno⟩)

/-! ### A compressing disc with a corner -/

/-- The cylinder about the vertical axis of space. -/
def cylinder : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 0 ^ 2 + q 1 ^ 2 = 1}

/-- The cone on the unit circle, a disc of space with a corner at its apex. -/
def cone (p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(p : EuclideanSpace ℝ (Fin 2)) 0, (p : EuclideanSpace ℝ (Fin 2)) 1,
    1 - ‖(p : EuclideanSpace ℝ (Fin 2))‖]

/-- The cylinder is a smooth surface of space. -/
theorem isSmoothSurface_cylinder : Manifold3.IsSmoothSurface cylinder := by
  have hF : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 ^ 2 + q 1 ^ 2 - 1 := by fun_prop
  have hset : cylinder = {q | q 0 ^ 2 + q 1 ^ 2 - 1 = 0} := by
    ext q
    exact sub_eq_zero.symm
  rw [hset]
  refine Manifold3.exists_flat_chart_zeroSet hF fun q hq h0 => ?_
  -- the derivative along the ray through the point is `2`
  have hline : HasDerivAt (fun t : ℝ => t • q) q 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const q
  have h1 := (hF.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 1 hline (by simp)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) 2 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).sub_const 1
  have h3 : (fun t : ℝ => t ^ 2 - 1) =
      (fun q : EuclideanSpace ℝ (Fin 3) => q 0 ^ 2 + q 1 ^ 2 - 1) ∘ fun t : ℝ => t • q := by
    ext t
    simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-t ^ 2) * hq
  rw [h0, ← h3] at h1
  exact two_ne_zero (h2.unique h1)

/-- The cone is a compressing disc of the cylinder in the sense of `Canon.IsCompressingDisc`. -/
theorem isCompressingDisc_cone : Canon.IsCompressingDisc cylinder cone := by
  have hnorm : ∀ p : EuclideanSpace ℝ (Fin 2), p 0 ^ 2 + p 1 ^ 2 = ‖p‖ ^ 2 := fun p => by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let R : Set (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1}
  have hpre : cone ⁻¹' cylinder = R := by
    ext p
    show (p : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 ↔ _
    rw [hnorm]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero
  have hcone : Continuous cone := by unfold cone; fun_prop
  refine ⟨(hcone.isClosedEmbedding fun p q h => ?_).isEmbedding, hpre, fun h => ?_⟩
  · refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    · exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  · rw [← boundsDisk_preimage_iff (image_subset_iff.2 hpre.ge)] at h
    -- cylindrical coordinates
    let φ : cylinder → Circle × ℝ := fun q => (⟨(q.1 0 : ℂ) + (q.1 1 : ℂ) * Complex.I,
      mem_sphere_zero_iff_norm.2 <| (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 <| by
        rw [Complex.sq_norm, Complex.normSq_add_mul_I]
        exact q.2⟩, q.1 2)
    have hφ : IsEmbedding φ := by
      let g : Circle × ℝ → EuclideanSpace ℝ (Fin 3) := fun w => !₂[(w.1 : ℂ).re, (w.1 : ℂ).im, w.2]
      have hg : g ∘ φ = Subtype.val := by
        funext q
        ext i
        fin_cases i <;> simp [g, φ]
      refine IsEmbedding.of_comp (g := g) ?_ (by fun_prop) (hg ▸ IsEmbedding.subtypeVal)
      exact (Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop)
    refine Surface.not_boundsDisk_annulus_level 0 ?_
    convert h.image hφ using 1
    ext ⟨u, t⟩
    constructor
    · rintro rfl
      let v : EuclideanSpace ℝ (Fin 2) := !₂[(u : ℂ).re, (u : ℂ).im]
      have hv : ‖v‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 <| by
        have hu := Complex.sq_norm (u : ℂ)
        rw [Circle.norm_coe, one_pow, Complex.normSq_apply, ← sq, ← sq] at hu
        exact (hnorm v).symm.trans hu.symm
      let p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨v, mem_closedBall_zero_iff.2 hv.le⟩
      refine ⟨⟨cone p, hpre.ge hv⟩, ⟨p, hv, rfl⟩, Prod.ext (Circle.ext ?_) ?_⟩
      · simp [φ, cone, p, v, Complex.re_add_im]
      · simp [φ, cone, p, hv]
    · rintro ⟨q, ⟨p, hp, hpq⟩, hq⟩
      have h1 : q.1 2 = t := congrArg Prod.snd hq
      have h2 : ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 := hp
      show t = 0
      rw [← h1, ← hpq]
      simp [cone, h2]

/-- The cone is no smooth disc: it is no compressing disc in the sense of
`Manifold3.IsCompressingDisc`. -/
theorem not_isCompressingDisc_cone : ¬ Manifold3.IsCompressingDisc cylinder (range cone) := by
  rintro ⟨⟨F, ⟨U, hU, hBU, hF⟩, -, himm, hD, hC⟩, -⟩
  let o : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨0, by simp⟩
  obtain ⟨z, hz, hzo⟩ : cone o ∈ F '' closedBall 0 1 := hD.ge (mem_range_self o)
  have hz1 : ‖z‖ ≠ 1 := fun h => by
    have h1 := (hC.le ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩).2
    rw [hzo] at h1
    simp [cylinder, cone, o] at h1
  have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 z := by
    refine mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hz).lt_of_ne hz1))) ball_subset_closedBall
  have hd : DifferentiableAt ℝ F z :=
    (hF.contDiffOn.contDiffAt (hU.mem_nhds (hBU hz))).differentiableAt (by simp)
  have hinj : Function.Injective (fderiv ℝ F z) := by
    rw [← mfderiv_eq_fderiv]
    exact himm z hz
  have key : ∀ l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, (∀ p, l (cone p) ≤ l (cone o)) →
      ∀ v, l (fderiv ℝ F z v) = 0 := fun l hl v => by
    have hmax : IsLocalMax (fun w => l (F w)) z := by
      filter_upwards [hnhds] with w hw
      obtain ⟨p, hp⟩ := hD.le ⟨w, hw, rfl⟩
      rw [hzo, ← hp]
      exact hl p
    have h0 := hmax.fderiv_eq_zero
    have h1 := (l.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    exact congrArg (fun T : ℂ →L[ℝ] ℝ => T v) (h1.symm.trans h0)
  have hle : ∀ (p : EuclideanSpace ℝ (Fin 2)) i, |p i| ≤ ‖p‖ := fun p i => PiLp.norm_apply_le p i
  let x : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have h1 := key (x 2 + x 0) fun p => by
    have := (abs_le.1 (hle p 0)).2
    simp [x, cone, o]
    linarith
  have h2 := key (x 2 - x 0) fun p => by
    have := (abs_le.1 (hle p 0)).1
    simp [x, cone, o]
    linarith
  have h3 := key (x 2 + x 1) fun p => by
    have := (abs_le.1 (hle p 1)).2
    simp [x, cone, o]
    linarith
  refine one_ne_zero (α := ℂ) (hinj (Eq.trans ?_ (map_zero _).symm))
  have e1 := h1 1
  have e2 := h2 1
  have e3 := h3 1
  simp [x] at e1 e2 e3
  ext i
  fin_cases i
  · show fderiv ℝ F z 1 0 = 0
    linarith
  · show fderiv ℝ F z 1 1 = 0
    linarith
  · show fderiv ℝ F z 1 2 = 0
    linarith

end Published.Links.CompressingDisc
