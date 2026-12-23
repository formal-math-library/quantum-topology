/-
Solid tori round the boundary of a meridian disk.
-/
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CircleCoordinates
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.OrientedTube
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.MeridianLink
import Canon.Lemmas.FurtherProofs.SingularModel.Meridian
import Canon.Lemmas.FurtherProofs.SingularModel.ModelSubmersion
import Canon.Lemmas.FurtherProofs.SingularModel.RingTube

/-!
# Solid tori round the boundary of a meridian disk

The boundary of a meridian disk of a link in the 3-sphere is the core of a solid torus in which the
radius of the disk is a radius.  Two complex functions which describe the link and this radius are
the coordinates of the solid torus.

## Main result

* `FurtherProofs.SingularModel.exists_isRingTube`
-/

open scoped Manifold ContDiff Quaternion Topology
open Function Manifold Metric Set Filter SingularInstanton Module

noncomputable section

namespace FurtherProofs.SingularModel

open SingularCube

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n}
  {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}

/-- On the boundary of the disk the first number is a submersion. -/
private theorem surjective_mfderiv (D : MeridianDisk K i t v) {Ψ : ℍ[ℝ] → ℂ × ℂ}
    (h : IsModelMap D.arcLink Ψ) (hΨ : ∀ z, ‖z‖ = 1 → Ψ (diskMap D z) = (0, z)) (a : Circle) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ)
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (Ψ (toQuaternion y)).1) (D a)) := by
  obtain ⟨s, hs⟩ := (Complex.norm_eq_one_iff a).1 a.norm_coe
  obtain ⟨T, hT, hT0, hT1⟩ := h.exists_surjective_mfderiv (Fin.last n) s
  rw [D.arcLink_link_last, D.circle_apply, hs] at hT0 hT1
  have hΨa : Ψ (toQuaternion (D a)) = (0, (a : ℂ)) := hΨ a a.norm_coe
  obtain rfl : T = .fst ℝ ℂ ℂ := hT.resolve_left fun h => a.coe_ne_zero (by
    rw [h, hΨa] at hT0
    exact hT0)
  exact hT1

/-- The boundary of the disk has a solid torus with the coordinates given by the map. -/
private theorem exists_tube (D : MeridianDisk K i t v) {Ψ : ℍ[ℝ] → ℂ × ℂ}
    (h : IsModelMap D.arcLink Ψ) (hΨ : ∀ z, ‖z‖ = 1 → Ψ (diskMap D z) = (0, z))
    {O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hO : IsOpen O)
    (hD : ∀ a : Circle, D a ∈ O) :
    ∃ (τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (δ : ℝ), 0 < δ ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ ∧ Injective τ ∧ closure (range τ) ⊆ O ∧
      (∀ a, τ (a, 0) = D a) ∧ ∀ x, (Ψ (toQuaternion (τ x))).2 ≠ 0 ∧ Ψ (toQuaternion (τ x)) =
        ((δ / √(1 + ‖x.2‖ ^ 2) : ℝ) * x.2, ‖(Ψ (toQuaternion (τ x))).2‖ * (x.1 : ℂ)) := by
  let f (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ × ℂ := Ψ (toQuaternion y)
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ f :=
    (h.contDiff.comp contDiff_toQuaternion).contMDiff.comp contMDiff_coe_sphere
  have hfD (a : Circle) : f (D a) = (0, (a : ℂ)) := hΨ a a.norm_coe
  have hf1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y).1 := contDiff_fst.contMDiff.comp hf
  have hf2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y).2 := contDiff_snd.contMDiff.comp hf
  have hc : ContMDiff (𝓡 1) (𝓡 3) ∞ fun a : Circle => D a := D.contMDiff.comp contMDiff_circle_coe
  have hcK := isCompact_range hc.continuous
  have hne : IsOpen {y | (f y).2 ≠ 0} := isOpen_ne_fun hf2.continuous continuous_const
  have hdir (a : Circle) : PlanarDomain.dir (f (D a)).2 = a := by
    rw [hfD, ← one_mul (a : ℂ), ← Complex.ofReal_one, PlanarDomain.dir_mul_coe one_pos]
  obtain ⟨O', hO', hDO', hO'O⟩ := normal_exists_closure_subset hcK.isClosed (hO.inter hne)
    (range_subset_iff.2 fun a => ⟨hD a, by
      show (f (D a)).2 ≠ 0
      rw [hfD]
      exact a.coe_ne_zero⟩)
  obtain ⟨V, -, hKV, hVO, hVi, δ, hδ, hτ⟩ := exists_tube_of_coordinates (I := 𝓡 3) hcK
    (Θ := fun y => (PlanarDomain.dir (f y).2, (f y).1)) (by
      rintro _ ⟨a, rfl⟩
      refine isLocalDiffeomorphAt_prodMk hc hf1 (fun a => by rw [hfD]) ?_ hdir
        (surjective_mfderiv D h hΨ a)
      filter_upwards [hne.mem_nhds (hO'O (subset_closure (hDO' ⟨a, rfl⟩))).2] with y hy
        using (PlanarDomain.contMDiffAt_dir hy).comp y (hf2 y))
    (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      have h1 := congrArg Prod.fst hab
      simp only [hdir] at h1
      rw [h1])
    (fun a => ⟨D a, ⟨a, rfl⟩, Prod.ext (hdir a) (congrArg Prod.fst (hfD a))⟩) hO' hDO'
  obtain ⟨τ, hτ, hτi, hτV, hΘτ⟩ := hτ δ hδ le_rfl
  have hτO (x) : τ x ∈ closure O' := subset_closure (hVO (hτV ⟨x, rfl⟩))
  refine ⟨τ, δ, hδ, hτ, hτi, (closure_mono (hτV.trans hVO)).trans
    (hO'O.trans inter_subset_left), fun a => hVi (hτV ⟨_, rfl⟩) (hKV ⟨a, rfl⟩) ?_, fun x =>
      ⟨(hO'O (hτO x)).2, ?_⟩⟩
  · exact (hΘτ (a, 0)).trans (Prod.ext (hdir a).symm ((smul_zero _).trans
      (congrArg Prod.fst (hfD a)).symm))
  · have h1 := Prod.ext_iff.1 (hΘτ x)
    refine Prod.ext (h1.2.trans (Complex.real_smul)) ?_
    rw [← h1.1]
    exact (PlanarDomain.norm_mul_dir (hO'O (hτO x)).2).symm

/-- **A solid torus round the boundary of a meridian disk**, in which the radius of the disk is a
radius. -/
theorem exists_isRingTube (D : MeridianDisk K i t v)
    {O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hO : IsOpen O)
    (hD : ∀ a : Circle, D a ∈ O) :
    ∃ (Ψ : ℍ[ℝ] → ℂ × ℂ) (τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsRingTube D.arcLink Ψ τ ∧ closure (range τ) ⊆ O ∧
        (range fun a => τ (a, 0)) = range fun a : Circle => D a := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Ψ, h, hΨD, -⟩ := exists_isModelMap D
  have hΨ (z : ℂ) (hz : ‖z‖ = 1) : Ψ (diskMap D z) = (0, z) := by simp [hΨD z hz.le, hz]
  let Q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℍ[ℝ] := fun y => toQuaternion y
  have hQ : Continuous Q := contDiff_toQuaternion.continuous.comp continuous_subtype_val
  have hK : IsClosed K.carrier := isClosed_iUnion_of_finite fun j => (K.isCompact_range j).isClosed
  have hW : IsOpen {x | ∀ᶠ y in 𝓝 x, y ∈ D.arcLink.complement → Ψ y ∈ twoCone} :=
    isOpen_setOfPred_eventually_nhds
  have hDL (a : Circle) : D a ∈ D.arcLink.link.carrier := by
    rw [carrier_arcLink]
    exact .inr ⟨a, mem_sphere_zero_iff_norm.2 a.norm_coe, rfl⟩
  obtain ⟨τ, δ, hδ, hτ, hτi, hτO, hτD, hΨτ⟩ := exists_tube D h hΨ
    (hO.inter (hK.isOpen_compl.inter (hW.preimage hQ))) fun a => ⟨hD a, by
      intro h1
      obtain ⟨j, s, hs⟩ := mem_iUnion.1 h1
      exact a.coe_ne_zero (D.eq_zero_of_apply_eq a.norm_coe.le hs.symm), by
      obtain ⟨j, s, hs⟩ := mem_iUnion.1 (hDL a)
      exact h.eventually_mem _ (.inl ⟨j, s, congrArg Q hs.symm⟩)⟩
  obtain ⟨σ, hσ⟩ := exists_preserves_tonguePoint (sphereOrientation 3) hτ
  let R : (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) :=
    (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr
      σ.toLinearEquiv.toContinuousLinearEquiv.toDiffeomorph
  have hR (x) : R x = (x.1, σ x.2) := rfl
  have hσr (z : ℂ) (r : ℝ) : σ z = r ↔ z = r := by
    have h1 := σ.injective.eq_iff (a := z) (b := (r : ℂ))
    rwa [show σ (r : ℂ) = r from σ.commutes r] at h1
  have hL (x) : τ (R x) ∈ D.arcLink.link.carrier ↔ x.2 = 0 := by
    rw [carrier_arcLink]
    constructor
    · rintro (h1 | ⟨z, hz, h1⟩)
      · exact absurd h1 (hτO (subset_closure ⟨_, rfl⟩)).2.1
      · have h2 := hτD ⟨z, hz⟩
        have h3 := congrArg Prod.snd (hτi (h2.trans h1))
        exact (map_eq_zero_iff σ σ.injective).1 h3.symm
    · intro hx
      rw [hR, hx, map_zero, hτD]
      exact .inr ⟨x.1, mem_sphere_zero_iff_norm.2 x.1.norm_coe, rfl⟩
  refine ⟨Ψ, τ ∘ R, ⟨h, fun x => IsLocalDiffeomorphAt.comp (𝓡 3) _ (R.isLocalDiffeomorph x) (hτ _),
    hτi.comp R.injective, hσ, hL, fun x => ?_, ?_, σ, ?_⟩, ?_, ?_⟩
  · have h1 := (hΨτ (R x)).2
    have hc := norm_pos_iff.2 (hΨτ (R x)).1
    have hb : 0 < δ / √(1 + ‖(R x).2‖ ^ 2) := by positivity
    constructor
    · rintro ⟨s, hs, hsx⟩
      change D s = τ (R x) at hsx
      rcases hs.1.eq_or_lt with rfl | h0
      · refine absurd ?_ (hτO (subset_closure ⟨R x, rfl⟩)).2.1
        rw [← hsx, Complex.ofReal_zero, D.apply_zero]
        exact mem_iUnion.2 ⟨i, t, rfl⟩
      rcases hs.2.eq_or_lt with rfl | h2
      · have h3 := hτi (((hτD 1).trans (by simp)).trans hsx)
        exact ⟨(congrArg Prod.fst h3).symm, 0, le_rfl, (hσr _ _).1
          ((congrArg Prod.snd h3).symm.trans Complex.ofReal_zero.symm)⟩
      · obtain ⟨⟨h3, h4⟩, h5, -⟩ := h.arc s ⟨h0, h2⟩
        have h6 := Prod.ext_iff.1 h5
        rw [show toQuaternion (D.arcLink.arcCoe s) = Q (τ (R x)) from congrArg Q hsx] at h3 h4 h6
        simp only [imPair_apply, Q] at h3 h4 h6
        rw [h1] at h3 h4 h6
        simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Prod.fst_zero, Prod.snd_zero,
          mul_eq_zero, hb.ne', hc.ne', false_or, mul_pos_iff_of_pos_left hb,
          mul_pos_iff_of_pos_left hc] at h3 h4 h6
        refine ⟨Circle.ext (Complex.ext ?_ h6.2), (σ x.2).re, h3.le, (hσr _ _).1
          (Complex.ext rfl h6.1)⟩
        have h7 := Circle.normSq_coe x.1
        rw [Complex.normSq_apply, show (x.1 : ℂ).im = 0 from h6.2, mul_zero, add_zero] at h7
        exact (mul_self_eq_one_iff.1 h7).resolve_right fun h8 => by
          linarith [show 0 < (x.1 : ℂ).re from h4]
    · rintro ⟨hx, r, hr, hxr⟩
      have h2 : R x = (1, (r : ℂ)) := Prod.ext hx ((hσr _ _).2 hxr)
      rcases hr.eq_or_lt with rfl | hr
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [comp_apply, h2, Complex.ofReal_zero, hτD]
        exact congrArg D (by simp)
      have h3 : Q (τ (R x)) ∈ D.arcLink.singularSet := by
        by_contra h3
        have h4 := (hτO (subset_closure ⟨R x, rfl⟩)).2.2.self_of_nhds
          ⟨(norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 (τ (R x)).2), h3⟩
        rw [h1, h2] at h4
        rcases h4.2.2 with h5 | h5 | h5 | h5
        · simp at h5
        · simp only [Complex.re_ofReal_mul, Complex.ofReal_re] at h5
          exact h5.not_ge (by positivity)
        · simp at h5
        · simp only [Complex.re_ofReal_mul, Circle.coe_one, Complex.one_re] at h5
          exact h5.not_ge (by positivity)
      have hQi {y z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : Q y = Q z) : y = z :=
        Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective h)
      rcases h3 with ⟨j, s, hs⟩ | ⟨s, hs, hsx⟩
      · have h4 := (hL x).1 (mem_iUnion.2 ⟨j, s, (hQi hs).symm⟩)
        exact absurd (hxr.symm.trans h4) (Complex.ofReal_ne_zero.2 hr.ne')
      · exact ⟨s, hs, (hQi hsx).symm⟩
  · refine eventually_nhdsSet_iff_forall.2 fun y hy => ?_
    filter_upwards [hQ.continuousAt.eventually (eventually_eventually_nhds.2 (hτO (closure_mono
      (range_comp_subset_range R τ) hy)).2.2)] with z hz using hz.self_of_nhds
  · refine ⟨fun x => δ / √(1 + ‖(R x).2‖ ^ 2), fun x => ‖(Ψ (Q (τ (R x)))).2‖, ?_, ?_, fun x =>
      ⟨by positivity, norm_pos_iff.2 (hΨτ (R x)).1, (hΨτ (R x)).2⟩⟩
    · have h1 : ContDiff ℝ ∞ fun z : ℂ => δ / √(1 + ‖z‖ ^ 2) := contDiff_const.div
        ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z => by positivity)
        fun z => by positivity
      exact h1.contMDiff.comp (contMDiff_snd.comp R.contMDiff)
    · have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun x => (Ψ (Q (τ (R x)))).2 :=
        (contDiff_snd.comp (h.contDiff.comp contDiff_toQuaternion)).contMDiff.comp
          (contMDiff_coe_sphere.comp (hτ.contMDiff.comp R.contMDiff))
      exact fun x => (contDiffAt_norm ℝ (hΨτ (R x)).1).contMDiffAt.comp x (h1 x)
  · exact (closure_mono (range_comp_subset_range R τ)).trans (hτO.trans inter_subset_left)
  · exact congrArg range (funext fun a => by rw [comp_apply, hR, map_zero, hτD])

end FurtherProofs.SingularModel
