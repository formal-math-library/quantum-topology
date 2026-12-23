/-
Invariance of the Liouville measure under automorphisms that preserve the pairing.
-/
import Canon.Lemmas.Goldman.Ergodicity.LiouvilleExistence
import Canon.Lemmas.Goldman.Ergodicity.MappingClass

/-!
# Invariance of the Liouville measure

An automorphism of the group that preserves the pairing of cocycles pushes a Liouville measure of
the pairing forward to a Liouville measure; as that measure is unique, it is preserved.

## Main results

* `Goldman.IsLiouvilleMeasure.map_outAction`: the push-forward is a Liouville measure.
-/

open Set Filter Function MeasureTheory LieGroup.ChartCalculus
open CharacterVariety (HomConj outAction)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

universe u

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : Type u}
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {g : ℕ}

omit [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The preimage of classes under the action of an automorphism. -/
theorem preimage_outAction_image {P : Type*} (α : MulAut π) (ρ : P → (π →* G)) (A : Set P) :
    outAction (G := G) (QuotientGroup.mk α : MulAut π ⧸ (MulAut.conj : π →* MulAut π).range) ⁻¹'
        ((fun y => HomConj.mk (ρ y)) '' A) =
      (fun y => HomConj.mk ((ρ y).comp α.toMonoidHom)) '' A := by
  ext z
  obtain ⟨φ, rfl⟩ : ∃ φ, HomConj.mk φ = z := ⟨_, Quotient.out_eq z⟩
  have h : ∀ y : P, HomConj.mk ((ρ y).comp α.toMonoidHom) = HomConj.mk φ ↔
      HomConj.mk (ρ y) = HomConj.mk (φ.comp (α⁻¹ : MulAut π).toMonoidHom) := fun y => by
    simp only [homConj_mk_eq_iff]
    refine exists_congr fun k => ?_
    constructor <;> intro hk <;> refine MonoidHom.ext fun γ => ?_
    · have := DFunLike.congr_fun hk ((α⁻¹ : MulAut π) γ)
      simpa using this
    · have := DFunLike.congr_fun hk (α γ)
      simpa using this
  simp only [mem_preimage, outAction_mk, mem_image, h]

variable (e : π ≃* SurfaceGroup g) {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y) {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hnd : ∀ a, (∀ b, Bc a b = 0) → a = 0)
  {U : Set (π →* G)} (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)

include e hBc hB hsym hnd hUW in
/-- **The push-forward by an automorphism that preserves the pairing is a Liouville measure.** -/
theorem IsLiouvilleMeasure.map_outAction [PreconnectedSpace G]
    {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
      @Measure (HomConj π G) (borel (HomConj π G))}
    (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν) (α : MulAut π)
    (hU : ∀ φ : π →* G, φ.comp α.toMonoidHom ∈ U ↔ φ ∈ U)
    (hpair : ∀ φ ∈ U, ∀ u v : π → E,
      (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (φ a) (u b)) →
      (∀ a b, v (a * b) = v a + chartAd 𝓘(ℝ, E) (φ a) (v b)) →
        cupSum Bc (φ.comp (α⁻¹ : MulAut π).toMonoidHom) c (fun γ => u ((α⁻¹ : MulAut π) γ))
          (fun γ => v ((α⁻¹ : MulAut π) γ)) = cupSum Bc φ c u v) :
    letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    IsLiouvilleMeasure 𝓘(ℝ, E) B c U (Measure.map
      (outAction (QuotientGroup.mk α : MulAut π ⧸ (MulAut.conj : π →* MulAut π).range)) ν) := by
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : BorelSpace (HomConj π G) := ⟨rfl⟩
  have hf := (isHomeomorph_outAction (G := G)
    (QuotientGroup.mk α : MulAut π ⧸ (MulAut.conj : π →* MulAut π).range))
  have hme := hf.homeomorph.measurableEmbedding
  refine ⟨hν.1, ?_, fun n V ρ hV hρ hρU A hAV hAm hAi => ?_, hν.2.2.2⟩
  · refine (hme.map_apply ν _).trans (measure_mono_null ?_ hν.2.1)
    rintro z hz ⟨φ, hφ, rfl⟩
    refine hz ⟨_, (hU _).1 ?_, rfl⟩
    convert hφ using 1
    ext γ
    simp
  refine (hme.map_apply ν _).trans ?_
  show ν (outAction (G := G) (QuotientGroup.mk α :
    MulAut π ⧸ (MulAut.conj : π →* MulAut π).range) ⁻¹' _) = _
  rw [preimage_outAction_image,
    hν.2.2.1 n V (fun y => (ρ y).comp α.toMonoidHom) hV (fun γ => hρ (α γ))
    (fun y hy => ⟨(hU _).2 (hρU y hy).1, by
      rw [finrank_H1_eq_orbitSpaceDim e Bc hB hsym hnd (hUW ((hU _).2 (hρU y hy).1)),
        ← finrank_H1_eq_orbitSpaceDim e Bc hB hsym hnd (hUW (hρU y hy).1), (hρU y hy).2]⟩)
    A hAV hAm ?_]
  · refine setLIntegral_congr_fun hAm fun y hy => ?_
    have hy' : ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (fun w => ρ w γ) y :=
      fun γ => (hρ γ).contMDiffAt (hV.mem_nhds (hAV hy))
    show ENNReal.ofReal _ = ENNReal.ofReal _
    rw [pairingDensity_eq_sqrt_cupSum B Bc hBc c hy',
      pairingDensity_eq_sqrt_cupSum B Bc hBc c (ρ := fun w => (ρ w).comp α.toMonoidHom)
        fun γ => hy' (α γ)]
    refine congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => ENNReal.ofReal (Real.sqrt |M.det|)) ?_
    ext i j
    simp only [Matrix.of_apply]
    have hcoc : ∀ v a b, rightLogDeriv 𝓘(ℝ, E) (fun w => (ρ w).comp α.toMonoidHom (a * b)) y v =
        rightLogDeriv 𝓘(ℝ, E) (fun w => (ρ w).comp α.toMonoidHom a) y v +
          chartAd 𝓘(ℝ, E) ((ρ y).comp α.toMonoidHom a)
            (rightLogDeriv 𝓘(ℝ, E) (fun w => (ρ w).comp α.toMonoidHom b) y v) := fun v a b =>
      (DFunLike.congr_fun (rightLogDeriv_map_mul 𝓘(ℝ, E)
        (ρ := fun w => (ρ w).comp α.toMonoidHom) (fun γ => hy' (α γ)) a b) v).trans rfl
    rw [← hpair _ ((hU _).2 (hρU y (hAV hy)).1) _ _ (hcoc _) (hcoc _),
      show ((ρ y).comp α.toMonoidHom).comp (α⁻¹ : MulAut π).toMonoidHom = ρ y from
        MonoidHom.ext fun γ => by simp]
    congr <;> funext γ <;> simp
  · intro y hy z hz h
    refine hAi hy hz ?_
    have hid : ∀ φ : π →* G,
        (φ.comp α.toMonoidHom).comp (α⁻¹ : MulAut π).toMonoidHom = φ := fun φ =>
      MonoidHom.ext fun γ => by simp
    show HomConj.mk (ρ y) = HomConj.mk (ρ z)
    rw [← hid (ρ y), ← hid (ρ z), ← outAction_mk, ← outAction_mk]
    exact congrArg (outAction _) h

end Goldman
