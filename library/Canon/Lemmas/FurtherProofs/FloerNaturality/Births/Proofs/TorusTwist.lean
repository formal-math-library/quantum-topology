/-
Twists about the circle of a handle, read on the torus of the handle.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.BandTwistUnique
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BendTheory
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutInduces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SewnBase
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TorusMarking
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.TorusPiece

/-!
# Twists of a handle

A surface sewn to a torus is read on a based surface with a cut along the first coordinate circle of
the torus. Up to isotopy off the basepoint, a twist about this circle is a twist of the torus, the
identity near the circle and on the disc at the puncture.

Route: the twist of a band beside the circle is isotopic to one about the circle, and twists of two
bands about one circle are isotopic, up to the sense of turning.

## Main results

* `FurtherProofs.FloerNaturality.Cut.IsTwist.exists_torusTwist`
-/

noncomputable section

open Set Metric Function Canon CobordismLow FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open FloerAnalysis.PairBlend
open scoped Manifold ContDiff Real

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- The twist of a band is isotopic to the one about the line at height minus one. -/
private theorem exists_twist_eq_comp_lower {F : BasedSurface} {b : ℝ × ℝ → F}
    (hb : IsAnnularBand (𝓡 2) b) {V : Set F} (hV : ∀ q, b q ∈ V) (n : ℤ) :
    ∃ k, IsIsotopicToIdIn (𝓡 2) V k ∧
      Band.twist b n = k ∘ Band.twist (fun q => b (q.1, q.2 - 1)) n := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => (p.2.1, p.2.2 - 1 + p.1) := by fun_prop
  obtain ⟨k, hk, h⟩ := exists_twist_eq_comp (V := V) (e := fun t q => b (q.1, q.2 - 1 + t))
    (hb.contMDiff.comp (hs.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)))
    (fun t => hb.comp_height (φ := fun s => s - 1 + t) (by fun_prop) (fun _ _ h => by simpa using h)
      fun s => by simp) (fun _ _ _ => hV _) n
  exact ⟨k, hk, by simpa using h⟩

/-- A band beside the first coordinate circle of the torus. -/
private def torusBand (q : ℝ × ℝ) : AngleTorus :=
  AngleTorus.proj ((2 * π * q.1 : ℝ) + (squeezeLine 1 (q.2 + 1) : ℝ) * Complex.I)

/-- It is a band. -/
private theorem isAnnularBand_torusBand : IsAnnularBand 𝓘(ℝ, ℂ) torusBand := by
  set L : ℝ × ℝ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight Complex.I with hL
  have hLq : ∀ q, L q = (2 * π * q.1 : ℝ) + (q.2 : ℝ) * Complex.I := fun q => by simp [hL]
  have hπ := Real.pi_gt_three
  have hB : IsBandOn ℂ (fun q => AngleTorus.proj (L q)) 1 := by
    refine ⟨one_pos, fun q _ => (hasMFDerivAt_proj _).1.comp q L.contDiff.contMDiff.contMDiffAt,
      fun x s => ?_, fun p hp q hq h => ?_, fun q _ => ?_⟩
    · rw [hLq, hLq, AngleTorus.proj_ofReal_add, AngleTorus.proj_ofReal_add, mul_add, mul_one,
        Circle.exp_add, Circle.exp_two_pi, mul_one]
    · rw [hLq, hLq, AngleTorus.proj_ofReal_add, AngleTorus.proj_ofReal_add] at h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
      have h2 := OneHandle.eq_zero_of_exp_eq_one (y := p.2 - q.2)
        (by rw [Circle.exp_sub, show Circle.exp p.2 = Circle.exp q.2 from congrArg Prod.snd h,
          div_self']) (by
          have := abs_lt.1 (show |p.2| < 1 from hp)
          have := abs_lt.1 (show |q.2| < 1 from hq)
          exact abs_lt.2 ⟨by linarith, by linarith⟩)
      refine ⟨sub_eq_zero.1 h2, -m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
      push_cast
      linarith
    · rw [show (fun q => AngleTorus.proj (L q)) = AngleTorus.proj ∘ L from rfl,
        ((hasMFDerivAt_proj _).2.comp q L.hasFDerivAt.hasMFDerivAt).mfderiv]
      refine ⟨(injective_iff_map_eq_zero L).2 fun v hv => ?_, fun z =>
        ⟨((z.re / (2 * π), z.im) : ℝ × ℝ), ?_⟩⟩
      · have h1 := congrArg Complex.re ((hLq v).symm.trans hv)
        have h2 := congrArg Complex.im ((hLq v).symm.trans hv)
        simp at h1 h2
        exact Prod.ext h1 h2
      · refine (hLq _).trans ?_
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
        exact Complex.re_add_im z
  have h := hB.isBand_squeezeLine.1.comp_height (φ := fun s => s + 1) (by fun_prop)
    (add_left_injective 1) fun s => by simp
  simp only [hLq] at h
  exact h

/-- It is off the disc at the puncture. -/
private theorem torusBand_notMem (q : ℝ × ℝ) :
    torusBand q ∉ (torusCoordinates.coord 0).source := fun h => by
  refine proj_notMem_hole le_rfl (.inr ?_) ⟨centredLift (torusBand q), mem_closedBall_zero_iff.2
    ((mem_torusCoordinates_source _).1 h).le, centredProj_centredLift _⟩
  simpa using abs_squeezeLine_lt one_pos (q.2 + 1)

/-- Its twist is the identity near the circle. -/
private theorem twist_torusBand_proj (n : ℤ) {z : ℂ} (hz : |z.im| < 1 / 4) :
    Band.twist torusBand n (AngleTorus.proj z) = AngleTorus.proj z := by
  refine twist_eq_self_of_notMem isAnnularBand_torusBand _ ?_
  rintro ⟨q, ⟨-, hq, -⟩, h⟩
  have h1 : (1 : ℝ) / 4 < squeezeLine 1 (q.2 + 1) := by
    refine lt_of_lt_of_le ?_ ((strictMono_squeezeLine one_pos).monotone
      (show (2 : ℝ)⁻¹ ≤ q.2 + 1 by linarith))
    have h2 := Real.arctan_inv_2_add_arctan_inv_3
    have h3 := Real.arctan_strictMono (show (3 : ℝ)⁻¹ < 2⁻¹ by norm_num)
    rw [squeezeLine, one_mul, div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos]
    linarith
  have h2 := abs_lt.1 (abs_squeezeLine_lt one_pos (q.2 + 1))
  have h3 := abs_lt.1 hz
  have h4 : Circle.exp (squeezeLine 1 (q.2 + 1)) = Circle.exp z.im := by
    rw [torusBand, AngleTorus.proj_ofReal_add] at h
    exact congrArg Prod.snd h
  have h5 := OneHandle.eq_zero_of_exp_eq_one (y := squeezeLine 1 (q.2 + 1) - z.im)
    (by rw [Circle.exp_sub, h4, div_self'])
    (abs_lt.2 ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)
  linarith

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c : BoundaryCoordinates X 1}

omit [RiemannSurface X] in
/-- It is in the piece of the torus. -/
private theorem torusBand_mem (hc : (c.coord 0).target = ball 0 4) (q : ℝ × ℝ) :
    torusBand q ∈ (newMap c).source := by
  rw [newMap_source c hc]
  exact notMem_small_disc _ (torusBand_notMem q)

/-- It is a band of the sewn surface. -/
private theorem isAnnularBand_newMap (hc : (c.coord 0).target = ball 0 4) {F : BasedSurface}
    (d : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) :
    IsAnnularBand (𝓡 2) fun q => d (newMap c (torusBand q)) := by
  have hnew := torusBand_mem hc
  have hβ := isAnnularBand_torusBand
  have hs := contMDiffOn_real (contMDiffOn_newMap c).1
  refine ⟨d.contMDiff.comp (hs.comp_contMDiff hβ.contMDiff hnew), fun x s =>
    congrArg (d ∘ newMap c) (hβ.periodic x s), fun p q h =>
      hβ.injective_mod p q ((newMap c).injOn (hnew p) (hnew q) (d.injective h)), fun q => ?_⟩
  have hn := hs.contMDiffAt ((newMap c).open_source.mem_nhds (hnew q))
  rw [show (fun q => d (newMap c (torusBand q))) = d ∘ newMap c ∘ torusBand from rfl,
    mfderiv_comp q (d.mdifferentiable (by simp) _)
      ((hn.mdifferentiableAt (by simp)).comp q (hβ.contMDiff.mdifferentiableAt (by simp))),
    mfderiv_comp q (hn.mdifferentiableAt (by simp)) (hβ.contMDiff.mdifferentiableAt (by simp))]
  exact (d.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp
    ((Stab.bijective_mfderiv (newMap c) (contMDiffOn_newMap c).1 (contMDiffOn_newMap c).2
      (hnew q)).comp (hβ.bijective_mfderiv q))

/-- **Twists about the circle of a handle** are twists of its torus, up to isotopy. -/
theorem Cut.IsTwist.exists_torusTwist (hc : (c.coord 0).target = ball 0 4) {w : X}
    (hw : w ∉ (c.coord 0).source) {F : BasedSurface}
    {d : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd : F.IsReadOn (oldMap c w) d) {K : Cut F}
    (hK : K.curve.range = d '' (newMap c '' range torusLower)) {f : Diffeo F F}
    (hf : K.IsTwist f) :
    ∃ (φ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
      (hφ : ∀ y ∈ (torusCoordinates.coord 0).source, φ y = y) (g : Diffeo F F),
      (∀ z : ℂ, |z.im| < 1 / 4 → φ (AngleTorus.proj z) = AngleTorus.proj z) ∧ g.IsTrivial ∧
        ∀ x, f (d x) = g (d (extendTorusDiffeomorph hφ hc x)) := by
  obtain ⟨b, n, -, hb, hbK, hbF, hf, -⟩ := hf
  have hnew := torusBand_mem hc
  have hβ := isAnnularBand_torusBand
  have he := isAnnularBand_newMap hc d
  have heF : ∀ q, d (newMap c (torusBand q)) ∈ ({F.point}ᶜ : Set F) := fun q h => by
    rw [mem_singleton_iff, ← hd.map_point] at h
    have hws : w ∈ (oldMap c).source := by
      rw [oldMap_source]
      exact notMem_small_disc _ hw
    exact hw (coord_of_oldMap_eq_newMap c hws (hnew q) (d.injective h).symm).1
  -- both twists are moved to the circle
  have hbF' : ∀ q, b q ∈ ({F.point}ᶜ : Set F) := fun q h => hbF ⟨q, h⟩
  obtain ⟨k₁, hk₁, h₁⟩ := exists_twist_eq_comp_lower hb hbF' n
  have hlow : ∀ {b : ℝ × ℝ → F}, IsAnnularBand (𝓡 2) b →
      IsAnnularBand (𝓡 2) fun q => b (q.1, q.2 - 1) := fun hb =>
    hb.comp_height (φ := fun s => s - 1) (by fun_prop) sub_left_injective fun s => by simp
  have hes := hlow he
  obtain ⟨m, -, hm⟩ := exists_twist_eq_of_core (hlow hb) hes (by
    simp only [zero_sub]
    have hr : (fun x : ℝ => d (newMap c (torusBand (x, -1)))) =
        d ∘ newMap c ∘ torusLower ∘ Circle.exp ∘ fun x => 2 * π * x := funext fun x => by
      simp only [torusBand, comp_apply, neg_add_cancel, squeezeLine_zero,
        AngleTorus.proj_ofReal_add, Circle.exp_zero]
      rfl
    rw [hbK, hK, hr, range_comp, range_comp, range_comp, (Circle.exp_surjective.comp
      (mul_left_surjective₀ Real.two_pi_pos.ne')).range_eq, image_univ]) isOpen_compl_singleton
    (range_subset_iff.2 fun q => hbF' _) (range_subset_iff.2 fun q => heF _)
  obtain ⟨k₂, k₃, hk₂, hk₃, h₂⟩ := hm n
  obtain ⟨k₄, hk₄, h₄⟩ := exists_twist_eq_comp_lower he heF (m * n)
  obtain ⟨k₅, hk₅, h₅, -⟩ := hk₄.exists_inverse
  obtain ⟨T, hT, -⟩ := exists_twist_diffeomorph hes (m * n)
  have hTF : T F.point = F.point := by
    rw [hT]
    exact Band.twist_of_notMem (fun ⟨q, hq⟩ => heF _ hq) _
  obtain ⟨φ, hφ, -⟩ := exists_twist_diffeomorph hβ (m * n)
  obtain ⟨g, hg, hgt⟩ := BasedSurface.exists_diffeo_of_isIsotopicToIdIn
    (hk₁.comp (hk₂.comp ((hk₃.conj T (by
      rw [image_compl_eq (f := ⇑T) T.bijective, image_singleton, hTF])).comp hk₅))) (by simp)
  have hφ₀ : ∀ y ∉ range torusBand, φ y = y := fun y hy => by
    rw [hφ]
    exact Band.twist_of_notMem hy _
  have hφ₁ : ∀ y ∈ (torusCoordinates.coord 0).source, φ y = y := fun y hy =>
    hφ₀ y (by rintro ⟨q, rfl⟩; exact torusBand_notMem q hy)
  refine ⟨φ, hφ₁, g, fun z hz => hφ ▸ twist_torusBand_proj _ hz, hgt, fun x => ?_⟩
  have hx : d (extendTorusDiffeomorph hφ₁ hc x) =
      Band.twist (fun q => d (newMap c (torusBand q))) (m * n) (d x) := by
    by_cases h : x ∈ range fun q => newMap c (torusBand q)
    · obtain ⟨q, rfl⟩ := h
      rw [extendTorusDiffeomorph_newMap hφ₁ hc (hnew q), hφ, Band.twist_apply hβ,
        Band.twist_apply he]
    · refine (congrArg d ?_).trans
        (Band.twist_of_notMem (fun ⟨q, hq⟩ => h ⟨q, d.injective hq⟩) _).symm
      by_cases hx : x ∈ (newMap c).target
      · rw [← (newMap c).right_inv hx, extendTorusDiffeomorph_newMap hφ₁ hc
          ((newMap c).map_target hx), hφ₀]
        rintro ⟨q, hq⟩
        exact h ⟨q, (congrArg (newMap c) hq).trans ((newMap c).right_inv hx)⟩
      · exact if_neg hx
  rw [hg, hf, h₁, hx, h₄]
  simp only [comp_apply]
  rw [h₅, h₂]
  simp only [comp_apply]
  rw [← hT, T.symm_apply_apply]

end FurtherProofs.FloerNaturality

end
