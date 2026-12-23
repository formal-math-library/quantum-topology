/-
The index of triangles under diffeomorphisms of the surface.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Section
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CarriedValue
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.ConjugatePush
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.TriangleIdentity
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.DiffeoMultiplicity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex

/-!
# The index of triangles under diffeomorphisms

An orientation preserving diffeomorphism of surfaces, which need not be holomorphic, carries index
data to index data: the push by conjugation, the field by the derivative and the section by the
fourth power of the complex linear part.  The crossing values change by turns of the systems, which
cancel around a triangle, and the pairings are kept.  So the number `μ - 2 n_z` of a Whitney
triangle is kept.

## Main definitions

* `FloerTheory.AbsoluteGrading.mapTriangleClass`: the class of the image triangle.

## Main results

* `FloerTheory.AbsoluteGrading.exists_carriedIndexData`: the carried data.
* `FloerTheory.AbsoluteGrading.hasShiftedIndex_mapTriangleClass`: the number is kept.
-/

noncomputable section

open Set Metric FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField HeegaardFloer
  HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily SymmetricProductSpace
open FloerAnalysis.SymFamily (symmetricMap symmetricMap_mk mapsTo_symmetricMap
  hasMultiplicity_symmetricMap)
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.AbsoluteGrading

section Classes

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {Tα Tβ Tγ : Set X}
  {Tα' Tβ' Tγ' : Set X'} {x y v : X}

/-- The image of a Whitney triangle is one. -/
theorem isWhitneyTriangle_map (f : C(X, X')) (hα : MapsTo f Tα Tα') (hβ : MapsTo f Tβ Tβ')
    (hγ : MapsTo f Tγ Tγ') {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) :
    IsWhitneyTriangle Tα' Tβ' Tγ' (f x) (f y) (f v) (f.comp u) := by
  obtain ⟨hx, hy, hv, ha, hb, hc⟩ := hu
  exact ⟨fun z h => congrArg f (hx z h), fun z h => congrArg f (hy z h),
    fun z h => congrArg f (hv z h), fun z h h' => hα (ha z h h'),
    fun z h h' h'' => hβ (hb z h h' h''), fun z h h' h'' => hγ (hc z h h' h'')⟩

/-- The class of the image triangle. -/
def mapTriangleClass (f : C(X, X')) (hα : MapsTo f Tα Tα') (hβ : MapsTo f Tβ Tβ')
    (hγ : MapsTo f Tγ Tγ') (ψ : TriangleClass Tα Tβ Tγ x y v) :
    TriangleClass Tα' Tβ' Tγ' (f x) (f y) (f v) :=
  Quot.map (fun u => ⟨f.comp u.1, isWhitneyTriangle_map f hα hβ hγ u.2⟩)
    (fun _ _ ⟨H⟩ => ⟨{ toHomotopy := (ContinuousMap.Homotopy.refl f).comp H.toHomotopy
                       prop' := fun t => isWhitneyTriangle_map f hα hβ hγ (H.prop t) }⟩) ψ

end Classes

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T] {d : ℕ}
  (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) {I : IndexData S} {W : Set S} {z : S}

omit [Nonempty S] [Nonempty T] in
/-- **The data carried by a diffeomorphism.** -/
theorem exists_carriedIndexData [CompactSpace S] (hφ : IsOrientationPreservingOn φ univ)
    (hI : IsIndexData I W z) :
    ∃ I', IsIndexData I' (φ '' W) (φ z) ∧
      IsCarriedData φ.toHomeomorph.toOpenPartialHomeomorph I I' univ ∧
      (∀ t p, I'.push t (φ p) = φ (I.push t p)) ∧
      ∑ q ∈ I'.zeros, I'.sign q = ∑ q ∈ I.zeros, I.sign q ∧
      ∀ q ∈ I'.zeros, φ.symm q ∈ I.zeros := by
  classical
  have hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ).det :=
    fun p => hφ p (mem_univ p)
  have hdet' : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm p : ℂ →L[ℝ] ℂ).det :=
    BP.det_mfderiv_symm_pos φ hdet
  obtain ⟨V', hV', hval⟩ := exists_conjugatePush φ hI.push
  set I' : IndexData T := ⟨fun t q => φ (I.push t (φ.symm q)), I.time, V', moveSection φ I.sect,
    I.zeros.image φ, I.sign ∘ φ.symm⟩
  have hpush : ∀ t p, I'.push t (φ p) = φ (I.push t p) := fun t p =>
    congrArg (fun r => φ (I.push t r)) (φ.symm_apply_apply p)
  refine ⟨I', ⟨hV', isContinuousField_of_isPush hV', hI.ne_zero,
    fun χ hχ => continuousOn_quarticComponent_moveSection φ hI.sect hχ, fun q => ?_,
    fun q hq => ?_, mem_image_of_mem φ hI.basepoint_mem⟩,
    ⟨subset_univ _, rfl, fun t _ p _ => ⟨mem_univ _, hpush t p⟩, fun p _ => hval p,
      fun p _ => moveSection_apply φ I.sect p⟩, hpush, ?_, fun q hq => ?_⟩
  · obtain ⟨p, rfl⟩ := φ.surjective q
    show moveSection φ I.sect (φ p) = 0 ↔ φ p ∈ I.zeros.image φ
    rw [moveSection_eq_zero_iff φ hdet, hI.zero_iff, Finset.mem_image]
    exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨_, h, e⟩ => φ.injective e ▸ h⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨hs, L, hL, hLs⟩ := hI.sign p hp
    refine ⟨by simpa [I'] using hs, ?_⟩
    simpa [I'] using
      exists_hasFDerivAt_moveSection φ hdet hdet' ((hI.zero_iff p).2 hp) hL hLs
  · show ∑ q ∈ I.zeros.image φ, I.sign (φ.symm q) = _
    rw [Finset.sum_image fun p _ q _ h => (show Function.Injective (⇑φ) from φ.injective) h]
    simp
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    rwa [φ.symm_apply_apply]

variable {I' : IndexData T} {a b c g : Fin d → Circle → S}

omit [RiemannSurface S] [RiemannSurface T] [Nonempty S] [Nonempty T] in
/-- A carried system is a system with the carried data. -/
theorem IsSystemData.carried (hφ : IsOrientationPreservingOn φ univ)
    (hc : IsCarriedData φ.toHomeomorph.toOpenPartialHomeomorph I I' univ)
    (hpush : ∀ t p, I'.push t (φ p) = φ (I.push t p)) (hg : IsSystemData I W z g)
    (hG : IsCurveFamily fun k => φ ∘ g k) :
    IsSystemData I' (φ '' W) (φ z) fun k => φ ∘ g k := by
  have hU : ⋃ k, range (φ ∘ g k) = φ '' ⋃ k, range (g k) := by
    simp only [image_iUnion, range_comp]
  have hconj : I'.push = fun t q => φ (I.push t (φ.symm q)) := by
    funext t q
    rw [← hpush, φ.apply_symm_apply]
  refine ⟨hG, fun k t => ?_, fun k t => ?_, ?_, ?_, ?_⟩
  · have hf := hc.field (g k t) (mem_univ _)
    have hs : I'.field ((φ ∘ g k) t) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (g k t) : ℂ →L[ℝ] ℂ) (I.field (g k t)) := hf
    rw [velocity_map (hg.family.contMDiff k) (φ.mdifferentiable (by simp) _), hs]
    exact mul_pos (by norm_num) (lt_of_lt_of_eq
      (mul_pos (hφ _ (mem_univ _)) (by simpa only [one_mul] using hg.pointsTo k t))
      (MOV.im_conj_mul_apply _ _ _).symm)
  · have h : I'.sect (φ (g k t)) = holFactor φ (g k t) ^ 4 * I.sect (g k t) :=
      hc.sect (g k t) (mem_univ _)
    show I'.sect (φ (g k t)) ≠ 0
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ (holFactor_ne_zero (hφ _ (mem_univ _))))
      (hg.sect_ne_zero k t)
  · rw [hU]
    rintro ⟨p, hp, e⟩
    exact hg.basepoint_notMem (φ.injective e ▸ hp)
  · rw [hU, hconj, hc.time]
    exact pushApart_conjugate φ hg.self subset_rfl subset_rfl
  · rw [hU, hconj, hc.time]
    exact pushApart_conjugate φ hg.points subset_rfl subset_rfl

omit [RiemannSurface S] [RiemannSurface T] [Nonempty S] [Nonempty T] in
/-- A carried tether is a tether with the carried data. -/
theorem IsTether.carried (hc : IsCarriedData φ.toHomeomorph.toOpenPartialHomeomorph I I' univ)
    (hpush : ∀ t p, I'.push t (φ p) = φ (I.push t p)) {τ : Tether S d}
    (hτ : IsTether I.push I.time W g z τ) :
    IsTether I'.push I'.time (φ '' W) (fun k => φ ∘ g k) (φ z) (τ.map φ) := by
  classical
  have hconj : I'.push = fun t q => φ (I.push t (φ.symm q)) := by
    funext t q
    rw [← hpush, φ.apply_symm_apply]
  refine ⟨fun h => ?_, fun γ hγ => ?_, fun k => mem_image_of_mem φ (hτ.base_mem k)⟩
  · refine Eq.trans ?_ (hτ.boundary fun p => h (φ p))
    rw [Tether.map, chainBoundary, chainBoundary, Finsupp.linearCombination_mapDomain]
    rfl
  · obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hγ)
    have hp := hτ.pushable δ hδ
    refine ⟨φ.continuous.comp hp.continuous, mem_image_of_mem φ hp.start_mem,
      mem_image_of_mem φ hp.end_mem, ?_⟩
    rw [hconj, hc.time]
    exact pushApart_conjugate φ hp.apart subset_rfl (range_comp φ δ).subset

omit [RiemannSurface S] [RiemannSurface T] [Nonempty S] [Nonempty T] in
/-- The diffeomorphism carries the torus of a family to that of the carried family. -/
theorem mapsTo_torus_carried (g : Fin d → Circle → S) :
    MapsTo (symmetricMap φ) (torus (range ∘ g)) (torus (range ∘ fun k => φ ∘ g k)) :=
  mapsTo_symmetricMap φ fun k => (range_comp φ (g k)).symm.subset

variable {x y v : SymmetricProductSpace S d}

/-- **The number `μ - 2 n_z` is kept** by an orientation preserving diffeomorphism, for systems
with index data. -/
theorem hasShiftedIndex_mapTriangleClass [CompactSpace S]
    (hφ : IsOrientationPreservingOn φ univ) (hI : IsIndexData I W z)
    (hA : IsSystemData I W z a) (hB : IsSystemData I W z b) (hC : IsSystemData I W z c)
    (ha : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a k))
    (hb : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b k))
    (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
    (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c) {τa τb τc : Tether S d}
    (hτa : IsTether I.push I.time W a z τa) (hτb : IsTether I.push I.time W b z τb)
    (hτc : IsTether I.push I.time W c z τc)
    (hxW : ∀ p ∈ points x, p ∈ W) (hyW : ∀ p ∈ points y, p ∈ W) (hvW : ∀ p ∈ points v, p ∈ W)
    (hsum : ∑ q ∈ I.zeros, I.sign q = 4 * (2 - 2 * (d : ℤ)))
    (hconn : ∀ q ∈ I.zeros, ∃ δ : ℝ → S, Continuous δ ∧ δ 0 = z ∧ δ 1 = q ∧
      ∀ t, δ t ∉ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)))
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v} {F : ℤ}
    (hF : HasShiftedIndex z ψ F) :
    HasShiftedIndex (φ z) (mapTriangleClass (symmetricMap φ) (mapsTo_torus_carried φ a)
      (mapsTo_torus_carried φ b) (mapsTo_torus_carried φ c) ψ) F := by
  obtain ⟨μ, m, hμ, ⟨u, hu, rfl, hm⟩, rfl⟩ := hF
  have hfam : ∀ {g : Fin d → Circle → S}, IsCurveFamily g →
      (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g k)) →
      IsCurveFamily fun k => φ ∘ g k := fun {g} hg hs =>
    Diag.isCurveFamily_of_isSmoothEmbedding (fun k => (hs k).diffeomorph_comp φ)
      fun i j hij => by
        simp only [range_comp]
        exact disjoint_image_of_injective φ.injective (hg.disjoint hij)
  have hxab := MOV.crosses_comp φ (fun k => (ha k).contMDiff) (fun k => (hb k).contMDiff) hab
  have hxbc := MOV.crosses_comp φ (fun k => (hb k).contMDiff) (fun k => (hc k).contMDiff) hbc
  have hxac := MOV.crosses_comp φ (fun k => (ha k).contMDiff) (fun k => (hc k).contMDiff) hac
  have fa := hfam hA.family ha
  have fb := hfam hB.family hb
  have fc := hfam hC.family hc
  have hu' := isWhitneyTriangle_map (symmetricMap φ) (mapsTo_torus_carried φ a)
    (mapsTo_torus_carried φ b) (mapsTo_torus_carried φ c) hu
  obtain ⟨μ', hμ', -⟩ := Polygon.existsUnique_isTriangleIndex fa fb fc hxab hxbc hxac
    (Quot.mk _ ⟨(symmetricMap φ).comp u, hu'⟩)
  have hn' := hasMultiplicity_symmetricMap φ hφ hm
  refine ⟨μ', m, hμ', ⟨_, hu', rfl, hn'⟩, ?_⟩
  obtain ⟨I', hI', hcar, hpush, hsum', hzero⟩ := exists_carriedIndexData φ hφ hI
  have hA' := hA.carried φ hφ hcar hpush fa
  have hB' := hB.carried φ hφ hcar hpush fb
  have hC' := hC.carried φ hφ hcar hpush fc
  have hτa' := hτa.carried φ hcar hpush
  have hτb' := hτb.carried φ hcar hpush
  have hτc' := hτc.carried φ hcar hpush
  -- boundary lifts of the triangle and of its image
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := a) (b := b) (c := c) hu
  obtain ⟨va, hva⟩ : ∃ r, IsBoundaryLift a u (-(π / 2)) (π / 2) r :=
    exists_isBoundaryLift hA.family (hedge 0 (by omega))
  obtain ⟨vc, hvc⟩ : ∃ r, IsBoundaryLift c u (π / 2) π r :=
    exists_isBoundaryLift hC.family (hedge 1 (by omega))
  obtain ⟨vb, hvb⟩ : ∃ r, IsBoundaryLift b u π (3 * π / 2) r :=
    exists_isBoundaryLift hB.family (hedge 2 (by omega))
  have hlift : ∀ {g : Fin d → Circle → S} {t₀ t₁ : ℝ} {r : Fin d → ℝ → ℝ},
      IsBoundaryLift g u t₀ t₁ r →
      IsBoundaryLift (fun k => φ ∘ g k) ((symmetricMap φ).comp u) t₀ t₁ r := fun h =>
    ⟨h.1, fun t ht => by
      have hmem : Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := by
        simp [Complex.norm_exp_ofReal_mul_I]
      have e := congrArg (symmetricMap φ) (h.2 t ht)
      rw [symmetricMap_mk] at e
      refine e.trans ?_
      simp [diskExtension, hmem]⟩
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices hu
  have hπ := Real.pi_pos
  obtain ⟨-, e⟩ := shiftedIndex_eq_of_lifts hI hA hB hC hab hbc hac hτa hτb hτc hxW hyW hvW hsum
    hconn hu hva hvc hvb rfl rfl rfl rfl rfl rfl ⟨μ, m, hμ, ⟨u, hu, rfl, hm⟩, rfl⟩
  have hpts : ∀ {q : SymmetricProductSpace S d}, (∀ p ∈ points q, p ∈ W) →
      ∀ p ∈ points (symmetricMap φ q), p ∈ φ '' W := fun {q} hq p hp => by
    obtain ⟨r, rfl⟩ := mk_surjective q
    rw [symmetricMap_mk] at hp
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
    exact mem_image_of_mem φ (hq _ (mem_points_mk.2 ⟨k, rfl⟩))
  obtain ⟨-, e'⟩ := shiftedIndex_eq_of_lifts hI' hA' hB' hC' hxab hxbc hxac hτa' hτb' hτc'
    (hpts hxW) (hpts hyW) (hpts hvW) (hsum'.trans hsum) (fun q hq => by
      obtain ⟨δ, hδ, h₀, h₁, hoff⟩ := hconn _ (hzero q hq)
      refine ⟨φ ∘ δ, φ.continuous.comp hδ, congrArg φ h₀,
        (congrArg φ h₁).trans (φ.apply_symm_apply q), fun t ht => hoff t ?_⟩
      simp only [Function.comp_apply, range_comp, ← image_iUnion, ← image_union] at ht
      exact (show Function.Injective (⇑φ) from φ.injective).mem_set_image.1 ht)
    hu' (hlift hva) (hlift hvc) (hlift hvb) rfl rfl rfl rfl rfl rfl
    ⟨μ', m, hμ', ⟨_, hu', rfl, hn'⟩, rfl⟩
  -- the vertices of the lifts
  have hx₁ := ((hva.2 _ (left_mem_Icc.2 (neg_le_self (div_nonneg hπ.le zero_le_two)))).trans
    ((congrArg (diskExtension u) exp_neg_pi_div_two_mul_I).trans hfx))
  have hx₂ := ((hvb.2 _ (right_mem_Icc.2 (by linarith))).trans
    ((congrArg (diskExtension u) exp_three_pi_div_two_mul_I).trans hfx))
  have hy₁ := ((hvb.2 _ (left_mem_Icc.2 (by linarith))).trans
    ((congrArg (diskExtension u) Complex.exp_pi_mul_I).trans hfy))
  have hy₂ := ((hvc.2 _ (right_mem_Icc.2 (half_le_self hπ.le))).trans
    ((congrArg (diskExtension u) Complex.exp_pi_mul_I).trans hfy))
  have hv₁ := ((hva.2 _ (right_mem_Icc.2 (neg_le_self (div_nonneg hπ.le zero_le_two)))).trans
    ((congrArg (diskExtension u) exp_pi_div_two_mul_I').trans hfv))
  have hv₂ := ((hvc.2 _ (left_mem_Icc.2 (half_le_self hπ.le))).trans
    ((congrArg (diskExtension u) exp_pi_div_two_mul_I').trans hfv))
  have hW : ∀ {g : Fin d → Circle → S} {θ : Fin d → ℝ} {q : SymmetricProductSpace S d},
      mk (fun k => g k (Circle.exp (θ k))) = q → (∀ p ∈ points q, p ∈ W) →
      ∀ k, g k (Circle.exp (θ k)) ∈ W := fun hq h k => h _ (hq ▸ mem_points_mk.2 ⟨k, rfl⟩)
  have hφ' : IsOrientationPreservingOn φ.toHomeomorph.toOpenPartialHomeomorph
      φ.toHomeomorph.toOpenPartialHomeomorph.source := hφ
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ.toHomeomorph.toOpenPartialHomeomorph
      φ.toHomeomorph.toOpenPartialHomeomorph.source :=
    (φ.contMDiff.of_le (by simp)).contMDiffOn
  have hval := fun {g g' : Fin d → Circle → S} {τ τ' : Tether S d} {θ θ' : Fin d → ℝ}
      (hg : IsSystemData I W z g) (hg' : IsSystemData I W z g')
      (hτ : IsTether I.push I.time W g z τ) (hτ' : IsTether I.push I.time W g' z τ')
      (hθ : ∀ k, g k (Circle.exp (θ k)) ∈ W) (hθ' : ∀ k, g' k (Circle.exp (θ' k)) ∈ W)
      (hm : mk (fun k => g k (Circle.exp (θ k))) = mk fun k => g' k (Circle.exp (θ' k))) =>
    crossingValue_carried hsm hφ' hcar hI hI' hg hg' (subset_univ _) (subset_univ _) hτ hτ'
      (fun _ _ => subset_univ _) (fun _ _ => subset_univ _) hθ hθ' hm
  have hpair : ∀ {P Q : Chain S}, IsPushable I.push I.time W P → IsPushable I.push I.time W Q →
      pairing I'.push I'.time (Finsupp.mapDomain (fun γ => φ ∘ γ) P)
        (Finsupp.mapDomain (fun γ => φ ∘ γ) Q) = pairing I.push I.time P Q := fun hP hQ => by
    rw [hcar.time]
    exact pairing_mapDomain isOpen_univ (φ.contMDiff.of_le (by simp)).contMDiffOn
      (fun p _ => hφ p (mem_univ p)) φ.injective.injOn hI.push hI.ne_zero hP hQ
      (fun _ _ => subset_univ _) fun t _ δ _ r => ⟨mem_univ _, hpush t (δ r)⟩
  have hcoe : ∀ (τ : Tether S d), τ.map φ.toHomeomorph.toOpenPartialHomeomorph = τ.map φ :=
    fun _ => rfl
  rw [← hcoe τa, ← hcoe τb, ← hcoe τc] at e'
  rw [show (fun k => φ ∘ a k) = fun k => φ.toHomeomorph.toOpenPartialHomeomorph ∘ a k from rfl,
    show (fun k => φ ∘ b k) = fun k => φ.toHomeomorph.toOpenPartialHomeomorph ∘ b k from rfl,
    show (fun k => φ ∘ c k) = fun k => φ.toHomeomorph.toOpenPartialHomeomorph ∘ c k from rfl,
    hval hA hB hτa hτb (hW hx₁ hxW) (hW hx₂ hxW) (hx₁.trans hx₂.symm),
    hval hB hC hτb hτc (hW hy₁ hyW) (hW hy₂ hyW) (hy₁.trans hy₂.symm),
    hval hA hC hτa hτc (hW hv₁ hvW) (hW hv₂ hvW) (hv₁.trans hv₂.symm)] at e'
  simp only [position_map, ← Finsupp.mapDomain_sub] at e'
  have hP := (hτa.isPushable_position hA.family.continuous hA.points (hW hx₁ hxW)).sub
    (hτb.isPushable_position hB.family.continuous hB.points (hW hx₂ hxW))
  have hQ := (hτb.isPushable_position hB.family.continuous hB.points (hW hy₁ hyW)).sub
    (hτc.isPushable_position hC.family.continuous hC.points (hW hy₂ hyW))
  erw [hpair hP hQ] at e'
  have key : (((μ - 2 * m : ℤ)) : ℚ) = ((μ' - 2 * m : ℤ) : ℚ) := by
    push_cast at e e' ⊢
    linarith
  exact_mod_cast key

end FloerTheory.AbsoluteGrading

end
