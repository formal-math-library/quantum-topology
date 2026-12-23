/-
Diffeomorphisms that carry one circle to another give diffeomorphisms of the capped surfaces.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappingNormalForm
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedSurface
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DiscExtension

/-!
# Diffeomorphisms after surgery

The smooth structure of a capped surface near the two new points comes from a band about the circle.
A diffeomorphism that carries one circle to another therefore gives a diffeomorphism of the capped
surfaces only after a change near the circle, which is isotopic to the identity.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_induces`: the diffeomorphism of the capped surfaces;
* `FurtherProofs.FloerNaturality.Cut.exists_induces_of_range_eq`: two cuts along one circle.
-/

noncomputable section

open Set Filter Function Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface}

/-- The end of an isotopy off the basepoint is a trivial diffeomorphism of the based surface. -/
theorem BasedSurface.exists_diffeo_of_isIsotopicToIdIn {U : Set F} {f : F → F}
    (hf : IsIsotopicToIdIn (𝓡 2) U f) (hU : F.point ∉ U) :
    ∃ k : Diffeo F F, ⇑k = f ∧ k.IsTrivial := by
  obtain ⟨Φ, h1, h2, h0, rfl, K, -, hKU, hΦK⟩ := hf
  have hiso : IsSmoothlyIsotopicToId (𝓡 2) {F.point} (Φ 1) :=
    ⟨fun p => Φ p.1 p.2, fun p => (Φ p.1).symm p.2, h1, h2, fun t x => (Φ t).symm_apply_apply x,
      fun t x => (Φ t).apply_symm_apply x,
      fun t p hp => by rw [mem_singleton_iff.1 hp]; exact hΦK t _ fun h => hU (hKU h), h0,
      fun x => rfl⟩
  exact ⟨⟨Φ 1, hiso.isOrientationPreserving _, hΦK 1 _ fun h => hU (hKU h)⟩, rfl, hiso⟩

/-- A diffeomorphism of based surfaces from one that preserves the orientation at one point. -/
theorem BasedSurface.exists_diffeo (Φ : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F') (hp : Φ F.point = F'.point) {x : F}
    (hx : PreservesOrientationAt F.surface.orientation F'.surface.orientation Φ x) :
    ∃ k : Diffeo F F', k.toDiffeomorph = Φ :=
  ⟨⟨Φ, fun y => hx.of_isPreconnected isPreconnected_univ
    (fun y _ => Φ.contMDiff.contMDiffAt.of_le (by simp))
    (fun y _ => (Φ.mfderivToContinuousLinearEquiv (by simp) y).bijective) (mem_univ _)
    (mem_univ y), hp⟩, rfl⟩

namespace Cut

variable (K : Cut F)

/-- The two caps of the surface that is cut along the circle. -/
def disc : Bool → EuclideanSpace ℝ (Fin 2) → K.base
  | true => K.cap.disc₁
  | false => K.cap.disc₂

/-- The caps are smooth discs. -/
theorem isLocalDiffeomorph_disc (b : Bool) : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (K.disc b) := by
  cases b
  · exact K.cap.isLocalDiffeomorph_disc₂
  · exact K.cap.isLocalDiffeomorph_disc₁

/-- The centres of the caps. -/
theorem range_disc_zero : (range fun b => K.disc b 0) = K.cap.centres := by
  ext y
  simp only [mem_range, Bool.exists_bool, CutAndCap.centres]
  exact ⟨fun h => h.elim (fun h => .inr h.symm) fun h => .inl h.symm,
    fun h => h.elim (fun h => .inr h.symm) fun h => .inl h.symm⟩

/-- The sides of the band are the punctured caps. -/
theorem toFun_band {q : ℝ × ℝ} (hq : q.2 ≠ 0) :
    K.cap.toFun (K.cap.band q) = K.disc (decide (0 < q.2)) (turnPolar (q.1, |q.2|)) := by
  rcases hq.lt_or_gt with h | h
  · rw [K.cap.toFun_band_neg q h, abs_of_neg h, decide_eq_false h.not_gt]
    rfl
  · rw [K.cap.toFun_band_pos q h, abs_of_pos h, decide_eq_true h]
    rfl

/-- The band off its core misses the circle. -/
theorem band_notMem {q : ℝ × ℝ} (hq : q.2 ≠ 0) : K.cap.band q ∉ K.curve.range :=
  K.cap.isAnnularBand_band.image_prod_subset_compl K.cap.band_core (S := {0}ᶜ) (fun h => h rfl)
    ⟨q, ⟨mem_univ _, hq⟩, rfl⟩

/-- A point of a punctured cap comes from the band. -/
theorem exists_band_eq (b : Bool) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ∃ q : ℝ × ℝ, q.2 ≠ 0 ∧ decide (0 < q.2) = b ∧ |q.2| = ‖v‖ ∧ turnPolar (q.1, |q.2|) = v ∧
      K.cap.toFun (K.cap.band q) = K.disc b v := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h : ∀ s : ℝ, |s| = ‖v‖ → s ≠ 0 → decide (0 < s) = b →
      ∃ q : ℝ × ℝ, q.2 ≠ 0 ∧ decide (0 < q.2) = b ∧ |q.2| = ‖v‖ ∧ turnPolar (q.1, |q.2|) = v ∧
        K.cap.toFun (K.cap.band q) = K.disc b v := fun s hs hs0 hb => by
    have ht : turnPolar ((Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * Real.pi), |s|) = v :=
      hs ▸ turnPolar_arg v
    exact ⟨((Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * Real.pi), s), hs0, hb, hs, ht, by
      rw [K.toFun_band hs0, ht, hb]⟩
  cases b
  · exact h (-‖v‖) (by rw [abs_neg, abs_norm]) (by simpa using hv) (by simp)
  · exact h ‖v‖ (abs_norm v) hv'.ne' (by simpa using hv)

end Cut

/-- The plane is reflected when the angle changes its sign. -/
theorem exists_reflection_turnPolar {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ t r : ℝ,
      A (turnPolar (t, r)) = turnPolar (σ * t, r) := by
  rcases hσ with rfl | rfl
  · exact ⟨.refl ℝ _, fun t r => by simp⟩
  · refine ⟨Complex.orthonormalBasisOneI.repr.symm.trans
      (Complex.conjLIE.trans Complex.orthonormalBasisOneI.repr), fun t r => ?_⟩
    simp [turnPolar, ← Complex.exp_conj, map_ofNat]

namespace Cut

variable {K : Cut F} {K' : Cut F'}

/-- A diffeomorphism that carries the band of one cut near the circle to that of another, up to
signs, gives a diffeomorphism of the capped surfaces. -/
theorem exists_induces_of_band (g : Diffeo F F') {σ τ ε : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) (hε : 0 < ε)
    (hg : ∀ q : ℝ × ℝ, |q.2| < ε → g (K.cap.band q) = K'.cap.band (σ * q.1, τ * q.2)) :
    ∃ h : Diffeo K.base K'.base, K.Induces K' g h := by
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hcore : ∀ t, g (K.curve t) = K'.curve (σ * t) := fun t => by
    have h := hg (t, 0) (by simpa using hε)
    rwa [K.cap.band_core, mul_zero, K'.cap.band_core] at h
  have himage : g '' K.curve.range = K'.curve.range := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨σ * t, (hcore t).symm⟩
    · rintro _ ⟨t, rfl⟩
      refine ⟨K.curve (σ * t), ⟨_, rfl⟩, ?_⟩
      rw [hcore, ← mul_assoc, hσσ, one_mul]
  have hmem : ∀ x, g x ∈ K'.curve.range ↔ x ∈ K.curve.range := fun x => by
    rw [← himage]
    exact g.toDiffeomorph.injective.mem_set_image
  have hmem' : ∀ x, g.toDiffeomorph.symm x ∈ K.curve.range ↔ x ∈ K'.curve.range := fun x => by
    rw [← hmem]
    exact iff_of_eq (congrArg (· ∈ K'.curve.range) (g.toDiffeomorph.apply_symm_apply x))
  obtain ⟨A, hA⟩ := exists_reflection_turnPolar hσ
  let s : Bool → Bool := fun b => if τ = 1 then b else !b
  have hs : ∀ q : ℝ × ℝ, q.2 ≠ 0 → decide (0 < τ * q.2) = s (decide (0 < q.2)) := fun q hq => by
    rcases hτ with rfl | rfl
    · simp [s]
    · have h1 : ¬(-1 : ℝ) = 1 := by norm_num
      rcases hq.lt_or_gt with h | h
      · rw [decide_eq_true (by linarith), decide_eq_false h.not_gt]
        simp [s, h1]
      · rw [decide_eq_false (by linarith), decide_eq_true h]
        simp [s, h1]
  have hss : ∀ b, s (s b) = b := fun b => by
    by_cases h : τ = 1 <;> simp [s, h]
  let d' : Bool → EuclideanSpace ℝ (Fin 2) → K'.base := fun b v => K'.disc (s b) (A v)
  have hr : (range fun b => K.disc b 0) = K.cap.centres := K.range_disc_zero
  have hr' : (range fun b => d' b 0) = K'.cap.centres := by
    rw [← K'.range_disc_zero]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨b, rfl⟩
      exact ⟨s b, by simp only [d', map_zero]⟩
    · rintro _ ⟨b, rfl⟩
      exact ⟨s b, by simp only [d', map_zero, hss]⟩
  -- the maps off the centres
  let f : K.base → K'.base := fun y => K'.cap.toFun (g (K.cap.invFun y))
  let f' : K'.base → K.base := fun y => K.cap.toFun (g.toDiffeomorph.symm (K'.cap.invFun y))
  have hf : ∀ y ∉ K.cap.centres, ContMDiffAt (𝓡 2) (𝓡 2) ∞ f y := fun y hy =>
    (CutAndCap.contMDiffAt_toFun fun h => K.cap.mapsTo_invFun hy ((hmem _).1 h)).comp y
      (g.toDiffeomorph.contMDiff.contMDiffAt.comp y (CutAndCap.contMDiffAt_invFun hy))
  have hf' : ∀ y ∉ K'.cap.centres, ContMDiffAt (𝓡 2) (𝓡 2) ∞ f' y := fun y hy =>
    (CutAndCap.contMDiffAt_toFun fun h => K'.cap.mapsTo_invFun hy ((hmem' _).1 h)).comp y
      (g.toDiffeomorph.symm.contMDiff.contMDiffAt.comp y (CutAndCap.contMDiffAt_invFun hy))
  have hfm : MapsTo f K.cap.centresᶜ K'.cap.centresᶜ := fun y hy =>
    K'.cap.mapsTo_toFun fun h => K.cap.mapsTo_invFun hy ((hmem _).1 h)
  have hfm' : MapsTo f' K'.cap.centresᶜ K.cap.centresᶜ := fun y hy =>
    K.cap.mapsTo_toFun fun h => K'.cap.mapsTo_invFun hy ((hmem' _).1 h)
  have hff : LeftInvOn f' f K.cap.centresᶜ := fun y hy => by
    have h1 : g (K.cap.invFun y) ∉ K'.curve.range := fun h =>
      K.cap.mapsTo_invFun hy ((hmem _).1 h)
    simp only [f, f']
    rw [K'.cap.leftInvOn h1, g.toDiffeomorph.symm_apply_apply, K.cap.rightInvOn hy]
  have hff' : RightInvOn f' f K'.cap.centresᶜ := fun y hy => by
    have h1 : g.toDiffeomorph.symm (K'.cap.invFun y) ∉ K.curve.range := fun h =>
      K'.cap.mapsTo_invFun hy ((hmem' _).1 h)
    simp only [f, f']
    rw [K.cap.leftInvOn h1, g.toDiffeomorph.apply_symm_apply, K'.cap.rightInvOn hy]
  have hd : ∀ b, ∀ᶠ v in 𝓝[≠] 0, f (K.disc b v) = d' b v := fun b => by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε), self_mem_nhdsWithin] with v hv
      hv0
    obtain ⟨q, hq, hqb, hqv, hqv', hqd⟩ := K.exists_band_eq b hv0
    have h1 : |q.2| < ε := hqv ▸ mem_ball_zero_iff.1 hv
    have hτq : τ * q.2 ≠ 0 := mul_ne_zero (by rcases hτ with rfl | rfl <;> norm_num) hq
    have h2 : |τ * q.2| = |q.2| := by rcases hτ with rfl | rfl <;> simp
    simp only [f, d']
    rw [← hqd, K.cap.leftInvOn (K.band_notMem hq), hg q h1, K'.toFun_band hτq, hs q hq, hqb, h2,
      ← hA, hqv']
  obtain ⟨Φ, hΦ, -⟩ := exists_diffeomorph_of_discs (d := K.disc) (d' := d')
    (fun b => K.isLocalDiffeomorph_disc b 0)
    (fun b => (A.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0).comp (K := 𝓡 2)
      (P := K'.base) (K'.isLocalDiffeomorph_disc (s b) _))
    (hr ▸ hf) (hr' ▸ hf') (hr ▸ hr' ▸ hfm) (hr ▸ hr' ▸ hfm') (hr ▸ hff) (hr' ▸ hff') hd
  rw [hr] at hΦ
  have hfK : ∀ x ∉ K.curve.range, Φ (K.cap.toFun x) = K'.cap.toFun (g x) := fun x hx => by
    rw [hΦ _ (K.cap.mapsTo_toFun hx)]
    exact congrArg (fun x => K'.cap.toFun (g x)) (K.cap.leftInvOn hx)
  have hy : K.cap.toFun F.point ∉ K.cap.centres := K.cap.mapsTo_toFun K.notMem
  have hgp : g (K.cap.invFun (K.cap.toFun F.point)) ∉ K'.curve.range := fun h =>
    K.cap.mapsTo_invFun hy ((hmem _).1 h)
  have ho : PreservesOrientationAt K.base.surface.orientation K'.base.surface.orientation Φ
      (K.cap.toFun F.point) := by
    have h1 : PreservesOrientationAt K.base.surface.orientation F.surface.orientation K.cap.invFun
        (K.cap.toFun F.point) := CutAndCap.preservesOrientationAt_invFun hy
    have h2 : PreservesOrientationAt K.base.surface.orientation F'.surface.orientation
        (g ∘ K.cap.invFun) (K.cap.toFun F.point) :=
      PreservesOrientationAt.comp (g.isOrientationPreserving _) h1
        (g.toDiffeomorph.contMDiff.mdifferentiable (by simp) _)
        ((CutAndCap.contMDiffAt_invFun hy).mdifferentiableAt (by simp))
    have h3 : PreservesOrientationAt K.base.surface.orientation K'.base.surface.orientation f
        (K.cap.toFun F.point) :=
      PreservesOrientationAt.comp (K'.cap.preservesOrientationAt _ hgp) h2
        ((CutAndCap.contMDiffAt_toFun hgp).mdifferentiableAt (by simp))
        ((g.toDiffeomorph.contMDiff.contMDiffAt.comp _
          (CutAndCap.contMDiffAt_invFun hy)).mdifferentiableAt (by simp))
    exact h3.congr (eventually_of_mem (CutAndCap.isOpen_compl_centres.mem_nhds hy)
      fun y hy => hΦ y hy)
  obtain ⟨h, rfl⟩ := BasedSurface.exists_diffeo (F := K.base) (F' := K'.base) Φ
    ((hfK _ K.notMem).trans (congrArg K'.cap.toFun g.map_point)) ho
  exact ⟨h, himage, hfK⟩

/-- **A diffeomorphism that carries one circle to another** induces a diffeomorphism of the capped
surfaces after a change near the circle that is isotopic to the identity. -/
theorem exists_induces (g : Diffeo F F') (hg : g '' K.curve.range = K'.curve.range) {U : Set F'}
    (hU : IsOpen U) (hKU : K'.curve.range ⊆ U) :
    ∃ (k : Diffeo F' F') (h : Diffeo K.base K'.base), k.IsTrivial ∧ (∀ x ∉ U, k x = x) ∧
      K.Induces K' (g.trans k) h := by
  have hcore : (range fun x : ℝ => (g.toDiffeomorph ∘ K.cap.band) (x, 0)) =
      range fun x : ℝ => K'.cap.band (x, 0) := by
    simp only [comp_apply, K.cap.band_core, K'.cap.band_core]
    exact (range_comp g K.curve.toFun).trans hg
  obtain ⟨σ, τ, hσ, hτ, f, hf, ε, hε, hlin⟩ :=
    (K.cap.isAnnularBand_band.diffeomorph_comp g.toDiffeomorph).exists_isIsotopicToIdIn_linear
      K'.cap.isAnnularBand_band hcore (hU.inter isOpen_compl_singleton) (V := U ∩ {F'.point}ᶜ)
      fun x => ⟨hKU ⟨x, (K'.cap.band_core x).symm⟩, fun h => K'.notMem ⟨x, by
        rw [← mem_singleton_iff.1 h, K'.cap.band_core]⟩⟩
  obtain ⟨k, rfl, hk⟩ := BasedSurface.exists_diffeo_of_isIsotopicToIdIn hf fun h => h.2 rfl
  obtain ⟨h, hh⟩ := exists_induces_of_band (g.trans k) hσ hτ hε hlin
  exact ⟨k, h, hk, fun x hx => hf.apply_of_notMem fun h => hx h.1, hh⟩

/-- **Two cuts along one circle**: a trivial diffeomorphism induces a diffeomorphism of the capped
surfaces. -/
theorem exists_induces_of_range_eq {K K' : Cut F} (hK : K.curve.range = K'.curve.range) {U : Set F}
    (hU : IsOpen U) (hKU : K.curve.range ⊆ U) :
    ∃ (g : Diffeo F F) (h : Diffeo K.base K'.base), g.IsTrivial ∧ (∀ x ∉ U, g x = x) ∧
      K.Induces K' g h := by
  obtain ⟨k, h, hk, hkU, hh⟩ := exists_induces (K := K) (K' := K') (Diffeo.refl F)
    ((image_id _).trans hK) hU (hK ▸ hKU)
  exact ⟨k, h, hk, hkU, hh.1, hh.2⟩

end Cut

end FurtherProofs.FloerNaturality

end
