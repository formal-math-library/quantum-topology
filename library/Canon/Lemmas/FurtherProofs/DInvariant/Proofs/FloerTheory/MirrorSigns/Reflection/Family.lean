import Canon.Lemmas.HeegaardFloer.Conjugation.PathTransfer
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MirrorSigns.Reflection.Rep

/-!
# Reflections of the moves of representatives

The reflection of the strip commutes with moving in time, so it carries changes of frame and
continuous families to changes of frame and continuous families with the same ends.  It carries a
sum with spheres for `J` to one for `-J_{1-s}`, the coordinates on the cokernels being conjugated.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.mirrorBorder_transport_reframe`: changes of
  frame.
* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.isContinuousFamily_mirrorRep`: families.
* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.isSphereSum_mirrorRep`: sums with spheres. -/

open scoped Manifold ContDiff

open Set HeegaardFloer FloerAnalysis SingularInstanton

open HeegaardFloer.Conjugation (reflectStrip reflectStrip_reflectStrip reflectStrip_mem_strip_iff
  contDiff_reflectStrip reflectDeriv)
open FurtherProofs.DInvariant.HeegaardFloer.Conjugation (mirrorPath)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.MirrorSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- A change of frame commutes with the reflection of right-hand sides. -/
theorem mirrorOut_reframe (r q : StripRep d X) (c : ℝ) (f : ℝ × ℝ → Fin d → ℂ) :
    mirrorOut d (r.reframe q c f) = (mirrorRep r).reframe (mirrorRep q) c (mirrorOut d f) := by
  funext p
  simp [StripRep.reframe, Conjugation.reflectStrip]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- A change of frame commutes with the reflection of unknowns. -/
theorem mirrorBack_reframe (r q : StripRep d X) (c : ℝ) (f : ℝ × ℝ → Fin d → ℂ) :
    mirrorBack d (r.reframe q c f) = (mirrorRep r).reframe (mirrorRep q) c (mirrorBack d f) := by
  funext p
  simp [StripRep.reframe, Conjugation.reflectStrip]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- A reflected border carried by a change of frame. -/
theorem mirrorBorder_transport_reframe (r q : StripRep d X) (c : ℝ) (b : StripBorder d) :
    mirrorBorder (b.transport (r.reframe q c) (q.reframe r (-c))) =
      (mirrorBorder b).transport ((mirrorRep r).reframe (mirrorRep q) c)
        ((mirrorRep q).reframe (mirrorRep r) (-c)) := by
  have hback : ∀ u, q.reframe r (-c) (mirrorBack d u) =
      mirrorBack d ((mirrorRep q).reframe (mirrorRep r) (-c) u) := fun u => by
    have h := mirrorBack_reframe q r (-c) (mirrorBack d u)
    rw [mirrorBack_mirrorBack] at h
    rw [← h, mirrorBack_mirrorBack]
  obtain ⟨m, n, ψ, Q, M⟩ := b
  simp only [mirrorBorder, Border.transport, mirrorOut_reframe, hback]
  rfl

/-- The reflected path depends continuously on the path. -/
theorem continuous_mirrorPath [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] :
    @Continuous (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
      (smoothPathTopology 𝓘(ℝ, Fin d → ℂ)) (smoothPathTopology 𝓘(ℝ, Fin d → ℂ)) mirrorPath :=
  (Conjugation.continuous_neg_path).comp (Duality.continuous_reversePath _)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A uniform end keeps its side under the reflection. -/
theorem hasUniformEnd_mirrorRep {r : ℝ → StripRep d X} {z : X} {σ : ℤˣ}
    (h : StripRep.HasUniformEnd r z σ) :
    StripRep.HasUniformEnd (fun τ => mirrorRep (r τ)) z σ := fun ε hε => by
  obtain ⟨R, hR⟩ := h ε hε
  refine ⟨R, fun τ hτ s hs t t' ht ht' => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hR τ hτ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ t t' ht ht'
  simp only [frameInChart_mirrorRep, map_mirrorRep, potential_mirrorRep, Conjugation.reflectStrip]
  exact ⟨h1, h2, h3, by rwa [neg_sub_neg, norm_sub_rev]⟩

/-- **A continuous family reflects to one** with the same ends. -/
theorem isContinuousFamily_mirrorRep {r : ℝ → StripRep d X} {x y : X}
    (h : StripRep.IsContinuousFamily r x y) :
    StripRep.IsContinuousFamily (fun τ => mirrorRep (r τ)) x y := by
  obtain ⟨h1, h2, hx, hy⟩ := h
  have hc := contDiff_reflectStrip.continuous
  refine ⟨h1.comp (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a.1, reflectStrip a.2.1, a.2.2))
      (continuous_fst.prodMk ((hc.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))).continuousOn
      fun a ha => ⟨ha.1, reflectStrip_mem_strip_iff.2 ha.2.1, ha.2.2⟩,
    (h2.comp (f := fun a : ℝ × ℝ × ℝ => (a.1, reflectStrip a.2))
      (continuous_fst.prodMk (hc.comp continuous_snd)).continuousOn
      fun a ha => ⟨ha.1, reflectStrip_mem_strip_iff.2 ha.2⟩).neg, hasUniformEnd_mirrorRep hx,
    hasUniformEnd_mirrorRep hy⟩

/-- A reflected representative with a smooth frame has one. -/
theorem isFramed_mirrorRep {r : StripRep d X} (h : r.IsFramed) : (mirrorRep r).IsFramed :=
  ⟨fun _ hq => h.1 _ (reflectStrip_mem_strip_iff.2 hq),
    h.2.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (reflectStrip a.1, a.2))
      ((contDiff_reflectStrip.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
      fun _ ha => ⟨reflectStrip_mem_strip_iff.2 ha.1, ha.2⟩⟩

section Sphere

/-- The sphere reflected in the imaginary axis. -/
def mirrorSphere : C(OnePoint ℂ, OnePoint ℂ) :=
  ⟨(Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)).onePointCongr,
    (Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)).onePointCongr.continuous⟩

/-- The difference of reflected points is the reflected difference. -/
theorem equivRealProd_symm_reflectStrip_sub (c q : ℝ × ℝ) :
    Complex.equivRealProd.symm q - Complex.equivRealProd.symm (reflectStrip c) =
      -(starRingEnd ℂ) (Complex.equivRealProd.symm (reflectStrip q) -
        Complex.equivRealProd.symm c) := by
  apply Complex.ext <;>
    simp [Complex.equivRealProd_symm_apply, Conjugation.reflectStrip] <;> ring

/-- The distance of reflected points. -/
theorem distFrom_reflectStrip (c q : ℝ × ℝ) :
    StripRep.distFrom (reflectStrip c) q = StripRep.distFrom c (reflectStrip q) := by
  simp only [StripRep.distFrom, equivRealProd_symm_reflectStrip_sub, norm_neg, Complex.norm_conj]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A reflected map with a sphere attached. -/
theorem attachSphere_reflectStrip (u : ℝ × ℝ → X) (S : OnePoint ℂ → X) (c : ℝ × ℝ) (ρ : ℝ)
    (q : ℝ × ℝ) :
    StripRep.attachSphere (fun p => u (reflectStrip p)) (fun w => S (mirrorSphere w))
        (reflectStrip c) ρ q = StripRep.attachSphere u S c ρ (reflectStrip q) := by
  simp only [StripRep.attachSphere, equivRealProd_symm_reflectStrip_sub, norm_neg,
    Complex.norm_conj]
  split_ifs
  · rfl
  · congr 1
    simp [Conjugation.reflectStrip, Prod.ext_iff]
    ring
  · refine congrArg S ?_
    show (Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)).onePointCongr _ = _
    simp [map_neg, map_ofNat]
    ring

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A sphere spliced into a map is spliced into the reflected map. -/
theorem isSpliced_reflectStrip {u w : ℝ × ℝ → X} {S : C(OnePoint ℂ, X)} {c : ℝ × ℝ} {ρ : ℝ}
    (h : StripRep.IsSpliced u w S c ρ) :
    StripRep.IsSpliced (fun p => u (reflectStrip p)) (fun p => w (reflectStrip p))
      (S.comp mirrorSphere) (reflectStrip c) ρ := by
  obtain ⟨hρ, hdisc, hinf, H, hH, hH'⟩ := h
  refine ⟨hρ, fun q hq => ?_, ?_, fun τ p => H τ (reflectStrip p), ?_, fun q hq => ?_⟩
  · obtain ⟨⟨h1, h2⟩, -⟩ := hdisc (reflectStrip q) (by rwa [← distFrom_reflectStrip])
    simp only [Conjugation.reflectStrip_fst] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  · show S ((Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)).onePointCongr OnePoint.infty) =
      u (reflectStrip (reflectStrip c))
    rw [reflectStrip_reflectStrip]
    exact hinf
  · exact hH.comp (f := fun a : ℝ × ℝ × ℝ => (a.1, reflectStrip a.2))
      (continuous_fst.prodMk (contDiff_reflectStrip.continuous.comp
        continuous_snd)).continuousOn fun a ha => ⟨ha.1, reflectStrip_mem_strip_iff.2 ha.2⟩
  · obtain ⟨h0, h1, h2⟩ := hH' (reflectStrip q) (reflectStrip_mem_strip_iff.2 hq)
    refine ⟨h0.trans ?_, h1, fun hd τ hτ => h2 (by rwa [← distFrom_reflectStrip]) τ hτ⟩
    exact (attachSphere_reflectStrip u S c ρ q).symm

/-- The conjugates of coordinates on cokernels. -/
def conjCoordinate {n : ℕ} (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ) (k : Fin n) :
    (Fin d → ℂ) →L[ℝ] ℂ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (v k)

/-- The value of a conjugated coordinate. -/
@[simp]
theorem conjCoordinate_apply {n : ℕ} (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ) (k : Fin n)
    (w : Fin d → ℂ) : conjCoordinate v k w = (starRingEnd ℂ) (v k w) := rfl

variable {r r' : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {n : ℕ}
  {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
  {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

/-- **A sum with spheres reflects to one** for the path `-J_{1-s}`. -/
theorem isSphereSum_mirrorRep (h : r.IsSphereSum J r' M p v) :
    (mirrorRep r).IsSphereSum (mirrorPath J) (mirrorRep r') (fun q => M (reflectStrip q))
      (fun k => reflectStrip (p k)) (conjCoordinate v) where
  almostComplex s hs x w := by
    show (show Fin d → ℂ from -J (1 - s) x (-J (1 - s) x w)) = -w
    rw [map_neg, neg_neg]
    exact h.almostComplex (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ x w
  isFramed := ⟨isFramed_mirrorRep h.isFramed.1, isFramed_mirrorRep h.isFramed.2⟩
  exists_sphere := by
    obtain ⟨S, c, ρ, hS, hp, hout⟩ := h.exists_sphere
    refine ⟨S.comp mirrorSphere, reflectStrip c, ρ, isSpliced_reflectStrip hS,
      fun k => by rw [distFrom_reflectStrip, reflectStrip_reflectStrip]; exact hp k,
      fun q hq hd => ?_⟩
    exact hout (reflectStrip q) (reflectStrip_mem_strip_iff.2 hq)
      (by rwa [← distFrom_reflectStrip])
  injective := (Function.Involutive.injective reflectStrip_reflectStrip).comp h.injective
  contDiffOn := h.contDiffOn.comp contDiff_reflectStrip.contDiffOn
    fun _ hq => reflectStrip_mem_strip_iff.2 hq
  map_complexStructure q hq w := by
    have := h.map_complexStructure (reflectStrip q) (reflectStrip_mem_strip_iff.2 hq) w
    simp only [map_mirrorRep, frame_mirrorRep, coframe_mirrorRep, mirrorPath]
    erw [map_neg, map_neg, map_neg]
    exact congrArg Neg.neg this
  bijective q hq hne := h.bijective _ (reflectStrip_mem_strip_iff.2 hq) fun ⟨k, hk⟩ =>
    hne ⟨k, by simp only [hk, reflectStrip_reflectStrip]⟩
  surjective k := Complex.conjCLE.surjective.comp (h.surjective k)
  eq_zero_iff k w := by
    simp only [reflectStrip_reflectStrip, conjCoordinate_apply, map_eq_zero]
    exact h.eq_zero_iff k w
  simpleZero k := by
    obtain ⟨S, c, ρ, ⟨-, hdisc, -⟩, hp, -⟩ := h.exists_sphere
    have hq : reflectStrip (p k) ∈ HeegaardFloer.strip := reflectStrip_mem_strip_iff.2
      ⟨Ioo_subset_Icc_self (hdisc _ (hp k).le).1, mem_univ _⟩
    have hd : ∀ a, fderivWithin ℝ (fun q => M (reflectStrip q)) HeegaardFloer.strip
        (reflectStrip (p k)) a = fderivWithin ℝ M HeegaardFloer.strip (p k) (reflectDeriv a) :=
      fun a => by
        rw [show (fun q => M (reflectStrip q)) = M ∘ reflectStrip from rfl,
          fderivWithin_mirror_apply _ hq, reflectStrip_reflectStrip]
    obtain ⟨w, h1, h2, h3⟩ := h.simpleZero k
    have e1 : reflectDeriv (1, 0) = -((1, 0) : ℝ × ℝ) := by simp
    have e2 : reflectDeriv (0, 1) = ((0, 1) : ℝ × ℝ) := by simp
    refine ⟨w, by rwa [reflectStrip_reflectStrip], ?_, ?_⟩
    · simp only [hd, e1, map_neg, neg_apply, conjCoordinate_apply, map_eq_zero, ne_eq, neg_eq_zero]
      exact h2
    · simp only [hd, e1, e2, map_neg, neg_apply, conjCoordinate_apply, h3, map_mul, Complex.conj_I,
        mul_neg, neg_mul]
  apply_complexStructure k w := by
    have := h.apply_complexStructure k w
    have hs : 1 - (reflectStrip (p k)).1 = (p k).1 := by
      rw [Conjugation.reflectStrip_fst, sub_sub_cancel]
    show (starRingEnd ℂ) (v k (r'.coframe (reflectStrip (reflectStrip (p k)))
      (-J (1 - (reflectStrip (p k)).1) (r'.map (reflectStrip (reflectStrip (p k))))
        (r'.frame (reflectStrip (reflectStrip (p k))) w)))) = Complex.I * (starRingEnd ℂ) (v k w)
    generalize hq : reflectStrip (reflectStrip (p k)) = a
    rw [reflectStrip_reflectStrip] at hq
    subst hq
    rw [hs]
    erw [map_neg, map_neg, map_neg, this, map_mul, Complex.conj_I, neg_mul, neg_neg]
  operator_comp ξ hξ := by
    have he : mirrorBack d (fun q => M (reflectStrip q) (ξ q)) =
        fun q => M q (mirrorBack d ξ q) := by
      funext q
      simp
    rw [operator_mirrorRep r' J, he,
      h.operator_comp _ (show mirrorBack d ξ ∈ stripSections d from
        Conjugation.reflectSection_mem_stripSections _ hξ),
      operator_mirrorRep r J]
    funext q
    simp

end Sphere

end FurtherProofs.DInvariant.FloerTheory.MirrorSigns

end
