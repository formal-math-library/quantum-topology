/-
The value of a relative link which is immersed in the surface is the class of its diagram.
-/
import Canon.Lemmas.Analysis.NormalBand
import Canon.Lemmas.Skein.RelFibred.LinkValue
import Canon.Lemmas.Skein.RelFibred.ThinRegular

/-!
# The value of a flat link

Let `p : W → F` be a smoothly fibred map with a section from an oriented three-manifold to a
surface, with framed points in standard position on the boundary.  The value of a relative link with
collared rectangles (`Skein.RelFibred.IsRelLinkValue`) is read from a position of the link in which
its thin germs are regular.  This file computes it for *flat* links, whose bands are immersed in the
surface along their centre lines.  If the centre lines of a flat link have regular shadows, then its
thin germs are regular.  So the value can be read from the link itself, and since a flat link has no
half twists, it is the class of the diagram of the centre lines.

The centre line of the thin germ of a rectangle runs along the centre line of the rectangle and
comes back beside it.  Near one point of the centre line the rectangle is embedded in the surface,
so that the shadow of the thin centre line has no double points there, and near a crossing of the
centre lines the thin centre lines cross transversally.

## Main results

* `Skein.RelFibred.exists_isRegularGerm_thinGerm_of_flat`: the thin germs of a flat link are
  regular.
* `Skein.RelFibred.IsRelLinkValue.eq_mk_of_flat`: the value of a flat link.
-/

open scoped Manifold ContDiff Topology
open Function Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

/-- The velocity of a smooth family of curves depends continuously on the curve and the
parameter. -/
theorem continuousAt_deriv_snd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ : ℝ × ℝ → V} {z₀ : ℝ × ℝ} (h : ContDiffAt ℝ ∞ Φ z₀) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (fun t => Φ (z.1, t)) z.2) z₀ := by
  have h1 : ContinuousAt (fun z => fderiv ℝ Φ z (0, 1)) z₀ :=
    (h.fderiv_right (m := ∞) le_rfl).continuousAt.clm_apply continuousAt_const
  refine h1.congr ?_
  filter_upwards [(h.of_le (m := 1) (by simp)).eventually (by simp)] with z hz
  exact ((hz.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (l := Φ) z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv.symm

section Track

variable {n m : ℕ} {δ : ℝ}

/-- The track of the thin centre line of the band `x`: the point of the parameter plane of the band
at which the thin germ of width `w` has the point with the parameter `t` of its centre line. -/
def thinTrack (δ : ℝ) (x : Fin (n + m)) (z : ℝ × ℝ) : ℝ × ℝ :=
  Fin.addCases (motive := fun _ => ℝ × ℝ) (fun _ => (z.2, 0))
    (fun _ => (Real.stadiumLam δ z.2, Real.stadiumHeight z.1 z.2)) x

/-- The tracks in the closed bands. -/
theorem thinTrack_castAdd (δ : ℝ) (i : Fin n) :
    thinTrack δ (Fin.castAdd m i) = fun z => (z.2, 0) :=
  funext fun _ => Fin.addCases_left i

/-- The tracks in the rectangles are the centre lines of the stadiums. -/
theorem thinTrack_natAdd (δ : ℝ) (j : Fin m) : thinTrack δ (Fin.natAdd n j) =
    fun z => (Real.stadiumLam δ z.2, Real.stadiumHeight z.1 z.2) :=
  funext fun _ => Fin.addCases_right j

/-- The centre lines of the thin germs run along the tracks. -/
theorem thinGerm_apply_zero {W : Type*} (δ w t : ℝ) (b : Fin n → ℝ × ℝ → W)
    (a : Fin m → ℝ × ℝ → W) (x : Fin (n + m)) :
    thinGerm δ w b a x (t, 0) = relGerm b a x (thinTrack δ x (w, t)) := by
  induction x using Fin.addCases with
  | left i => simp [thinTrack_castAdd, relGerm_castAdd]
  | right j => simp [thinTrack_natAdd, relGerm_natAdd, Real.stadium_apply_zero]

/-- The tracks depend smoothly on the width and the parameter. -/
theorem contDiff_thinTrack (δ : ℝ) (x : Fin (n + m)) : ContDiff ℝ ∞ (thinTrack δ x) := by
  induction x using Fin.addCases with
  | left i =>
    rw [thinTrack_castAdd]
    fun_prop
  | right j =>
    rw [thinTrack_natAdd]
    have h : (fun z : ℝ × ℝ => Real.stadiumHeight z.1 z.2) =
        fun z => z.1 * Real.stadiumHeight 1 z.2 := by
      funext z
      simp [Real.stadiumHeight]
    refine ((Real.contDiff_stadiumLam δ).comp contDiff_snd).prodMk ?_
    rw [h]
    exact contDiff_fst.mul ((Real.contDiff_stadiumHeight 1).comp contDiff_snd)

/-- At the width zero the tracks are the centre lines. -/
theorem thinTrack_zero (hδ : 0 < δ) (hδ' : δ < 1 / 2) (x : Fin (n + m)) (t : ℝ) :
    thinTrack δ x (0, t) = ((thinTrack δ x (0, t)).1, 0) ∧
      window (relPer n m) x ∈ 𝓝 (thinTrack δ x (0, t)).1 := by
  induction x using Fin.addCases with
  | left i => simp [thinTrack_castAdd, window_mem_nhds_iff]
  | right j =>
    have h := (Real.stadium_mem hδ hδ' (w := δ / 4) (by linarith) le_rfl (t, 0)).1
    rw [Real.stadium_apply_zero] at h
    rw [thinTrack_natAdd, window_mem_nhds_iff]
    exact ⟨by simp [Real.stadiumHeight], Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩⟩

/-- For positive width the tracks are embedded closed curves. -/
theorem exists_int_of_thinTrack_eq (hδ : 0 < δ) (hδ' : δ < 1 / 2) {w : ℝ} (hw : 0 < w)
    {x : Fin (n + m)} {t t' : ℝ} (h : thinTrack δ x (w, t) = thinTrack δ x (w, t')) :
    ∃ k : ℤ, t' = t + k := by
  induction x using Fin.addCases with
  | left i =>
    rw [thinTrack_castAdd] at h
    exact ⟨0, by simpa using (congrArg Prod.fst h).symm⟩
  | right j =>
    rw [thinTrack_natAdd] at h
    refine Real.exists_int_eq_add_of_stadium_eq hδ hδ' hw ?_
    rw [Real.stadium_apply_zero, Real.stadium_apply_zero]
    exact h

end Track

variable {F : Type*} [TopologicalSpace F]

/-- A germ which is immersed in a chart of the surface is not vertical, and the shadow of its centre
line moves. -/
theorem deriv_ne_zero_and_twistDet_ne_zero_of_injective {W : Type*} {p : W → F} {N : ℕ}
    {g : Fin N → ℝ × ℝ → W} {x : Fin N} {t : ℝ}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (h : DifferentiableAt ℝ (fun q => e (p (g x q))) (t, 0))
    (hi : Injective (fderiv ℝ (fun q => e (p (g x q))) (t, 0))) :
    deriv (fun t => e (p (g x (t, 0)))) t ≠ 0 ∧ twistDet p e g x t ≠ 0 :=
  deriv_ne_zero_and_twistDet_ne_zero_of_flat (θ := id) (κ := id) (S := univ) h hi
    (hasDerivAt_id _) one_ne_zero (hasDerivAt_id _) one_ne_zero rfl
    (h.comp t (f := fun t => (t, (0 : ℝ))) (by fun_prop))
    uniqueDiffWithinAt_univ (mem_univ _) (fun _ _ => rfl) (.of_forall fun _ => rfl)

variable [ChartedSpace (EuclideanHalfSpace 2) F]

/-- A map into a surface with injective differential at a point has injective derivative there in
smooth coordinates of the surface. -/
theorem injective_fderiv_chart {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {f : E' → F} {q : E'} (hf : ContMDiffAt 𝓘(ℝ, E') (𝓡∂ 2) ∞ f q)
    (hi : Injective (mfderiv 𝓘(ℝ, E') (𝓡∂ 2) f q)) (hq : f q ∈ e.source) :
    ContDiffAt ℝ ∞ (fun q => e (f q)) q ∧ Injective (fderiv ℝ (fun q => e (f q)) q) := by
  have hl := he.isLocalDiffeomorphAt hq
  have h1 : ContMDiffAt 𝓘(ℝ, E') (𝓡 2) ∞ (e ∘ f) q := hl.contMDiffAt.comp q hf
  refine ⟨h1.contDiffAt, ?_⟩
  have h2 : HasMFDerivAt 𝓘(ℝ, E') (𝓡 2) (e ∘ f) q _ :=
    HasMFDerivAt.comp q (hl.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  change Injective (fderiv ℝ (e ∘ f) q)
  rw [← mfderiv_eq_fderiv, h2.mfderiv]
  exact (hl.mfderivToContinuousLinearEquiv (n := ∞) (by simp)).injective.comp hi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {δ δ₀ : ℝ}

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The thin centre lines have period `1`. -/
theorem relGerm_thinTrack_add_int (hba : IsRelBandGerm I s χ δ₀ b a) (x : Fin (n + m)) (w t : ℝ)
    (z : ℤ) :
    relGerm b a x (thinTrack δ x (w, t + z)) = relGerm b a x (thinTrack δ x (w, t)) := by
  have h : Periodic (fun t => relGerm b a x (thinTrack δ x (w, t))) 1 := fun t => by
    induction x using Fin.addCases with
    | left i => simpa [thinTrack_castAdd] using hba.isBandGerm.2.1 i t 0
    | right j =>
      have h := Real.stadium_add_one δ w t 0
      rw [Real.stadium_apply_zero, Real.stadium_apply_zero] at h
      simp only [thinTrack_natAdd, h]
  simpa using h.int_mul z t

/-- The shadow of a thin centre line depends continuously on the width and the parameter. -/
theorem continuousAt_proj_thinGerm (hps : IsSectioned I (𝓡∂ 2) p s)
    (hba : IsRelBandGerm I s χ δ₀ b a) (hδ : 0 < δ) (hδ' : δ < 1 / 2) (x : Fin (n + m)) (t₀ : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => p (thinGerm δ z.1 b a x (z.2, 0))) (0, t₀) := by
  simp only [thinGerm_apply_zero]
  obtain ⟨e1, hσ⟩ := thinTrack_zero hδ hδ' x t₀
  have hsm := (hba.eventually_contMDiffAt_relGerm hσ).self_of_nhds.continuousAt
  rw [← e1] at hsm
  exact hps.contMDiff_proj.continuous.continuousAt.comp
    (hsm.comp (contDiff_thinTrack δ x).continuous.continuousAt)

/-- A crossing of the centre lines of a clean link lies off the collars, where the stadium moves
along the centre line. -/
theorem deriv_thinTrack_ne_zero (hps : IsSectioned I (𝓡∂ 2) p s) (hba : IsRelBandGerm I s χ δ₀ b a)
    (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀) (hδ' : δ < 1 / 2) (hcl : IsClean p s χ δ b a) {x y : Fin (n + m)}
    {t₀ t₁ : ℝ}
    (h : p (relGerm b a x (thinTrack δ x (0, t₀))) = p (relGerm b a y (thinTrack δ y (0, t₁))))
    (hS : ¬ SameParam (relPer n m) x y (thinTrack δ x (0, t₀)).1 (thinTrack δ y (0, t₁)).1) :
    deriv (fun t => (thinTrack δ x (0, t)).1) t₀ ≠ 0 := by
  obtain ⟨e1, hσ⟩ := thinTrack_zero hδ hδ' x t₀
  obtain ⟨e2, hσ'⟩ := thinTrack_zero hδ hδ' y t₁
  rw [e1, e2] at h
  have hσ := mem_of_mem_nhds hσ
  have hσ' := mem_of_mem_nhds hσ'
  have hz : p (relGerm b a x ((thinTrack δ x (0, t₀)).1, 0)) ∉ zone χ δ := fun hz => by
    obtain ⟨i, τ, hτ, e3⟩ := hcl x _ hσ hz
    obtain ⟨i', τ', hτ', e4⟩ := hcl y _ hσ' (h ▸ hz)
    refine hS (hba.sameParam hσ hσ' ?_)
    rw [e3, e4, collarBand, collarBand, hps.proj_section, hps.proj_section] at h
    rw [e3, e4, collarBand, collarBand, h]
  induction x using Fin.addCases with
  | left i => simp [thinTrack_castAdd]
  | right j =>
    simp only [thinTrack_natAdd, relGerm_natAdd] at hz hσ ⊢
    obtain ⟨K, -, hK⟩ := Real.exists_stadium_thin hδ hδ'
    refine ((hK 1 one_pos).1 t₀ ?_).2.2.1
    rw [window_eq_Icc (relPer_natAdd j)] at hσ
    obtain ⟨i, i', hc⟩ := hba.isCollared.2.2 j
    by_contra hcon
    rw [mem_Icc, not_and_or, not_le, not_le] at hcon
    refine hz ?_
    rcases hcon with h1 | h1
    · rw [(hc _ ⟨hσ.1, h1.le.trans hδ₀⟩ 0 (by simp)).1]
      exact proj_collarBand_mem_zone hps.proj_section i hσ.1 h1.le (by simp)
    · have h2 := (hc (1 - Real.stadiumLam δ t₀) ⟨by linarith [hσ.2], by linarith⟩ 0 (by simp)).2
      rw [sub_sub_cancel] at h2
      rw [h2]
      exact proj_collarBand_mem_zone hps.proj_section i' (by linarith [hσ.2]) (by linarith)
        (by simp)

variable [IsManifold I ∞ W] {o : Manifold.Orientation I W}

/-- **Near one point of the centre lines** the shadows of the thin centre lines meet only where the
thin centre lines do. -/
theorem eventually_eq_of_sameParam (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hba : IsRelBandGerm I s χ δ₀ b a)
    (him : ∀ x σ, window (relPer n m) x ∈ 𝓝 σ →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => p (relGerm b a x q)) (σ, 0)))
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) {x y : Fin (n + m)} {t₀ t₁ : ℝ}
    (hS : SameParam (relPer n m) x y (thinTrack δ x (0, t₀)).1 (thinTrack δ y (0, t₁)).1) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, t₀, t₁), 0 < z.1 →
      p (relGerm b a x (thinTrack δ x (z.1, z.2.1))) =
        p (relGerm b a y (thinTrack δ y (z.1, z.2.2))) → x = y ∧ ∃ k : ℤ, z.2.2 = z.2.1 + k := by
  obtain ⟨rfl, hS⟩ := hS
  obtain ⟨e1, hσ⟩ := thinTrack_zero hδ hδ' x t₁
  -- the two parameters are at the same place up to an integer
  obtain ⟨k, hk⟩ : ∃ k : ℤ, thinTrack δ x (0, t₀ + k) = thinTrack δ x (0, t₁) := by
    induction x using Fin.addCases with
    | left i =>
      simp only [thinTrack_castAdd, relPer_castAdd, true_and] at hS ⊢
      rcases hS with rfl | ⟨k, rfl⟩
      · exact ⟨0, by simp⟩
      · exact ⟨k, rfl⟩
    | right j =>
      have h1 := (thinTrack_zero hδ hδ' (Fin.natAdd n j : Fin (n + m)) t₀).1
      simp only [relPer_natAdd, Bool.false_eq_true, false_and, or_false] at hS
      exact ⟨0, by rw [e1, hS, Int.cast_zero, add_zero]; exact h1⟩
  have hsm := (hba.eventually_contMDiffAt_relGerm hσ).self_of_nhds
  obtain ⟨e, ψ, hψ, hsrc⟩ := hp.1 _ (hba.isInteriorPoint_relGerm hσ)
  obtain ⟨hE, hEi⟩ := injective_fderiv_chart (hp.2 e ψ hψ)
    (hps.contMDiff_proj.contMDiffAt.comp _ hsm) (him x _ hσ) hsrc
  obtain ⟨U, hU, hinj⟩ :=
    NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt (hE.hasStrictFDerivAt (by simp)) hEi
  rw [← e1] at hU
  have hc := (contDiff_thinTrack δ x).continuous
  have c1 : ContinuousAt (fun z : ℝ × ℝ × ℝ => thinTrack δ x (z.1, z.2.1 + k)) (0, t₀, t₁) :=
    (hc.comp (by fun_prop)).continuousAt
  have c2 : ContinuousAt (fun z : ℝ × ℝ × ℝ => thinTrack δ x (z.1, z.2.2)) (0, t₀, t₁) :=
    (hc.comp (by fun_prop)).continuousAt
  filter_upwards [c1.eventually_mem (by rw [hk]; exact hU), c2.eventually_mem hU] with z h1 h2 hw h
  rw [← relGerm_thinTrack_add_int hba x _ _ k] at h
  obtain ⟨l, hl⟩ := exists_int_of_thinTrack_eq hδ hδ' hw (hinj h1 h2 (congrArg e h))
  exact ⟨rfl, k + l, by rw [hl]; push_cast; ring⟩

/-- Near the centre lines the thin germs are immersed in the surface. -/
theorem eventually_twistDet_thinGerm_ne_zero (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hba : IsRelBandGerm I s χ δ₀ b a)
    (him : ∀ x σ, window (relPer n m) x ∈ 𝓝 σ →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => p (relGerm b a x q)) (σ, 0)))
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (x : Fin (n + m)) (t₀ : ℝ) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t₀), 0 < z.1 → ∃ e ψ, IsFibreChart o p e ψ ∧
      p (thinGerm δ z.1 b a x (z.2, 0)) ∈ e.source ∧
      deriv (fun t => e (p (thinGerm δ z.1 b a x (t, 0)))) z.2 ≠ 0 ∧
      twistDet p e (thinGerm δ z.1 b a) x z.2 ≠ 0 := by
  obtain ⟨e1, hσ⟩ := thinTrack_zero hδ hδ' x t₀
  have hsm := hba.eventually_contMDiffAt_relGerm hσ
  obtain ⟨e, ψ, hψ, hsrc⟩ := hp.1 _ (hba.isInteriorPoint_relGerm hσ)
  obtain ⟨hE, hEi⟩ := injective_fderiv_chart (hp.2 e ψ hψ)
    (hps.contMDiff_proj.contMDiffAt.comp _ hsm.self_of_nhds) (him x _ hσ) hsrc
  have h1 : ∀ᶠ q in 𝓝 (((thinTrack δ x (0, t₀)).1, 0) : ℝ × ℝ), p (relGerm b a x q) ∈ e.source ∧
      DifferentiableAt ℝ (fun q => e (p (relGerm b a x q))) q ∧
      Injective (fderiv ℝ (fun q => e (p (relGerm b a x q))) q) := by
    refine (((hps.contMDiff_proj.continuous.continuousAt.comp
      hsm.self_of_nhds.continuousAt).eventually_mem (e.open_source.mem_nhds hsrc)).and ?_)
    refine Filter.Eventually.and ?_ ?_
    · filter_upwards [(hE.of_le (m := 1) (by simp)).eventually (by simp)] with q hq
        using hq.differentiableAt one_ne_zero
    · exact (hE.fderiv_right (m := ∞) le_rfl).continuousAt.eventually_mem
        (ContinuousLinearMap.isOpen_injective.mem_nhds hEi)
  rw [← e1] at h1
  filter_upwards [(contDiff_thinTrack δ x).continuous.continuousAt.eventually h1] with z hz hw
  obtain ⟨h2, h3, h4⟩ := hz
  refine ⟨e, ψ, hψ, by rwa [thinGerm_apply_zero], ?_⟩
  -- the thin germ is the composition of the band with the stadium
  obtain ⟨S, L, hS, hL, hSL, hS0⟩ : ∃ (S : ℝ × ℝ → ℝ × ℝ) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ),
      thinGerm δ z.1 b a x = (fun q => relGerm b a x (S q)) ∧ Injective L ∧
        HasFDerivAt S L (z.2, 0) ∧ S (z.2, 0) = thinTrack δ x z := by
    induction x using Fin.addCases with
    | left i =>
      exact ⟨id, ContinuousLinearMap.id ℝ _, by simp, injective_id, hasFDerivAt_id _,
        by simp [thinTrack_castAdd]⟩
    | right j =>
      exact ⟨Real.stadium δ z.1, _, by simp, Real.injective_fderiv_stadium hδ hδ' hw z.2,
        ((Real.contDiff_stadium hδ hδ' hw).differentiable (by simp) _).hasFDerivAt,
        by simp [thinTrack_natAdd, Real.stadium_apply_zero]⟩
  rw [← hS0] at h3 h4
  have h5 : HasFDerivAt (fun q => e (p (thinGerm δ z.1 b a x q)))
      ((fderiv ℝ (fun q => e (p (relGerm b a x q))) (S (z.2, 0))).comp L) (z.2, 0) := by
    rw [hS]
    exact h3.hasFDerivAt.comp _ hSL
  exact deriv_ne_zero_and_twistDet_ne_zero_of_injective h5.differentiableAt
    (by rw [h5.fderiv]; exact h4.comp hL)

/-- The velocity of the shadow of a thin centre line depends continuously on the width and the
parameter, and for width zero it is a multiple of the velocity of the shadow of the centre line. -/
theorem continuousAt_deriv_thinGerm (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hba : IsRelBandGerm I s χ δ₀ b a) (hδ : 0 < δ) (hδ' : δ < 1 / 2) (x : Fin (n + m)) (t₀ : ℝ)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}
    (hψ : IsFibreChart o p e ψ) (hsrc : p (relGerm b a x (thinTrack δ x (0, t₀))) ∈ e.source) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (fun t => e (p (thinGerm δ z.1 b a x (t, 0)))) z.2)
        (0, t₀) ∧
      deriv (fun t => e (p (thinGerm δ 0 b a x (t, 0)))) t₀ =
        deriv (fun t => (thinTrack δ x (0, t)).1) t₀ •
          deriv (fun σ => e (p (relGerm b a x (σ, 0)))) (thinTrack δ x (0, t₀)).1 := by
  simp only [thinGerm_apply_zero]
  obtain ⟨e1, hσ⟩ := thinTrack_zero hδ hδ' x t₀
  have hsm := (hba.eventually_contMDiffAt_relGerm hσ).self_of_nhds
  rw [← e1] at hsm
  have hE : ContDiffAt ℝ ∞ (fun q => e (p (relGerm b a x q))) (thinTrack δ x (0, t₀)) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (e ∘ fun q => p (relGerm b a x q))
        (thinTrack δ x (0, t₀)) :=
      ContMDiffAt.comp _ ((hp.2 e ψ hψ).isLocalDiffeomorphAt hsrc).contMDiffAt
        (hps.contMDiff_proj.contMDiffAt.comp _ hsm)
    exact h1.contDiffAt
  refine ⟨continuousAt_deriv_snd (Φ := fun z => e (p (relGerm b a x (thinTrack δ x z))))
    (hE.comp _ (contDiff_thinTrack δ x).contDiffAt), ?_⟩
  have h2 : (fun t => e (p (relGerm b a x (thinTrack δ x (0, t))))) =
      (fun σ => e (p (relGerm b a x (σ, 0)))) ∘ fun t => (thinTrack δ x (0, t)).1 :=
    funext fun t => by rw [comp_apply, ← (thinTrack_zero hδ hδ' x t).1]
  have h3 : DifferentiableAt ℝ (fun σ => e (p (relGerm b a x (σ, 0))))
      (thinTrack δ x (0, t₀)).1 := by
    rw [e1] at hE
    exact DifferentiableAt.comp (g := fun q => e (p (relGerm b a x q))) _
      (hE.differentiableAt (by simp)) (by fun_prop)
  have h4 : DifferentiableAt ℝ (fun t => (thinTrack δ x (0, t)).1) t₀ :=
    (((contDiff_thinTrack δ x).differentiable (by simp)).comp (by fun_prop)).fst t₀
  rw [h2]
  exact (h3.hasDerivAt.scomp t₀ h4.hasDerivAt).deriv

/-- **Near a crossing** of the centre lines the thin centre lines cross transversally. -/
theorem eventually_linearIndependent_thinGerm (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hba : IsRelBandGerm I s χ δ₀ b a)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) {x y : Fin (n + m)} {t₀ t₁ : ℝ}
    (hx : deriv (fun t => (thinTrack δ x (0, t)).1) t₀ ≠ 0)
    (hy : deriv (fun t => (thinTrack δ y (0, t)).1) t₁ ≠ 0)
    (h : p (relGerm b a x (thinTrack δ x (0, t₀))) = p (relGerm b a y (thinTrack δ y (0, t₁))))
    (hS : ¬ SameParam (relPer n m) x y (thinTrack δ x (0, t₀)).1 (thinTrack δ y (0, t₁)).1) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, t₀, t₁), ∃ e ψ, IsFibreChart o p e ψ ∧
      p (thinGerm δ z.1 b a x (z.2.1, 0)) ∈ e.source ∧
      LinearIndependent ℝ ![deriv (fun t => e (p (thinGerm δ z.1 b a x (t, 0)))) z.2.1,
        deriv (fun t => e (p (thinGerm δ z.1 b a y (t, 0)))) z.2.2] := by
  obtain ⟨e1, hσ⟩ := thinTrack_zero hδ hδ' x t₀
  obtain ⟨e2, hσ'⟩ := thinTrack_zero hδ hδ' y t₁
  obtain ⟨e, ψ, hψ, hsrc⟩ := hp.1 _ (hba.isInteriorPoint_relGerm hσ)
  have hli := hreg.2.1 e ψ hψ x y _ (mem_of_mem_nhds hσ) _ (mem_of_mem_nhds hσ') (mem_univ _) hsrc
    (by beta_reduce; rw [← e1, ← e2]; exact h) hS
  rw [← e1] at hsrc
  obtain ⟨c1, d1⟩ := continuousAt_deriv_thinGerm hp hps hba hδ hδ' x t₀ hψ hsrc
  obtain ⟨c2, d2⟩ := continuousAt_deriv_thinGerm hp hps hba hδ hδ' y t₁ hψ (h ▸ hsrc)
  have c3 : ContinuousAt (fun z : ℝ × ℝ × ℝ => planeDet
      (deriv (fun t => e (p (thinGerm δ z.1 b a x (t, 0)))) z.2.1)
      (deriv (fun t => e (p (thinGerm δ z.1 b a y (t, 0)))) z.2.2)) (0, t₀, t₁) := by
    have h1 := ContinuousAt.comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (x := (0, t₀, t₁)) c1
      (by fun_prop)
    have h2 := ContinuousAt.comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) (x := (0, t₀, t₁)) c2
      (by fun_prop)
    have hk : ∀ {f : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (k : Fin 2),
        ContinuousAt f (0, t₀, t₁) → ContinuousAt (fun z => f z k) (0, t₀, t₁) := fun k hf =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.comp hf
    exact ((hk 0 h1).mul (hk 1 h2)).sub ((hk 1 h1).mul (hk 0 h2))
  have h0 : planeDet (deriv (fun t => e (p (thinGerm δ 0 b a x (t, 0)))) t₀)
      (deriv (fun t => e (p (thinGerm δ 0 b a y (t, 0)))) t₁) ≠ 0 := by
    have h1 := mul_ne_zero (mul_ne_zero hx hy) (planeDet_ne_zero_of_linearIndependent hli)
    rw [d1, d2]
    convert h1 using 1
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  have c4 := ContinuousAt.comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (x := (0, t₀, t₁))
    (continuousAt_proj_thinGerm hps hba hδ hδ' x t₀) (by fun_prop)
  filter_upwards [c3.eventually_ne h0, c4.eventually_mem (e.open_source.mem_nhds (by
    rw [comp_apply, thinGerm_apply_zero]; exact hsrc))] with z hz hz'
  exact ⟨e, ψ, hψ, hz', linearIndependent_of_planeDet_ne_zero hz⟩

variable [T2Space W] [T2Space F]

/-- **The thin germs of a flat link are regular.**  Let `(b, a)` be a parametrised relative link
with collared rectangles whose bands are immersed in the surface along their centre lines, and let
the centre lines have regular shadows.  Then for all small sizes `δ` and all widths `w` which are
small with respect to `δ` the thin germ of sizes `δ`, `w` is a regular band germ. -/
theorem exists_isRegularGerm_thinGerm_of_flat (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (h : IsRelLinkParam I univ ξ b a) (hcol : IsCollared s χ δ₀ a)
    (him : ∀ x σ, window (relPer n m) x ∈ 𝓝 σ →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => p (relGerm b a x q)) (σ, 0)))
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧ ∀ δ ∈ Ioc 0 δ₁, IsClean p s χ δ b a ∧ ∃ w₀ : ℝ, 0 < w₀ ∧
      w₀ ≤ δ / 4 ∧ ∀ w ∈ Ioc 0 w₀, IsRegularGerm o p (thinGerm δ w b a) := by
  have hba : IsRelBandGerm I s χ δ₀ b a := h.isRelBandGerm hst hcol
  obtain ⟨δ₁, -, -, hδ₁, hδ₁₀, -, -, -, hcl, -⟩ := exists_thin_bound hps o hst h hcol
  refine ⟨δ₁, hδ₁, hδ₁₀.le, fun δ hδ => ⟨hcl δ hδ, ?_⟩⟩
  have hδ₀ : δ ≤ δ₀ := hδ.2.trans hδ₁₀.le
  have hδ' : δ < 1 / 2 := hδ₀.trans_lt hcol.2.1
  have hcl := hcl δ hδ
  replace hδ := hδ.1
  have hC : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  -- the limits of the centre lines for width zero
  have hcont := fun x t₀ => continuousAt_proj_thinGerm hps hba hδ hδ' (b := b) (a := a) x t₀
  have hsame : ∀ x y t₀ t₁, (p (relGerm b a x (thinTrack δ x (0, t₀))) =
      p (relGerm b a y (thinTrack δ y (0, t₁))) →
        SameParam (relPer n m) x y (thinTrack δ x (0, t₀)).1 (thinTrack δ y (0, t₁)).1) →
      ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, t₀, t₁), 0 < z.1 →
        p (thinGerm δ z.1 b a x (z.2.1, 0)) = p (thinGerm δ z.1 b a y (z.2.2, 0)) →
        x = y ∧ ∃ k : ℤ, z.2.2 = z.2.1 + k := fun x y t₀ t₁ h => by
    by_cases h0 : p (relGerm b a x (thinTrack δ x (0, t₀))) =
      p (relGerm b a y (thinTrack δ y (0, t₁)))
    · simp only [thinGerm_apply_zero]
      exact eventually_eq_of_sameParam hp hps hba him hδ hδ' (h h0)
    · have c1 := ContinuousAt.comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (x := (0, t₀, t₁))
        (hcont x t₀) (by fun_prop)
      have c2 := ContinuousAt.comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) (x := (0, t₀, t₁))
        (hcont y t₁) (by fun_prop)
      have h1 := (c1.ne_iff_eventually_ne c2).1 (by simpa only [comp_apply, thinGerm_apply_zero])
      filter_upwards [h1] with z hz _ hxy using absurd hxy hz
  -- velocities and twists
  have H1 : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ x : Fin (n + m), ∀ t ∈ Icc (0 : ℝ) 1, 0 < w → ∃ e ψ,
      IsFibreChart o p e ψ ∧ p (thinGerm δ w b a x (t, 0)) ∈ e.source ∧
      deriv (fun t => e (p (thinGerm δ w b a x (t, 0)))) t ≠ 0 ∧
      twistDet p e (thinGerm δ w b a) x t ≠ 0 :=
    Filter.eventually_all.2 fun x => hC.eventually_forall_of_forall_eventually fun t _ =>
      eventually_twistDet_thinGerm_ne_zero hp hps hba him hδ hδ' x t
  -- double points
  have H2 : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ x y : Fin (n + m), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < w →
      p (thinGerm δ w b a x (q.1, 0)) = p (thinGerm δ w b a y (q.2, 0)) →
      (x = y ∧ ∃ k : ℤ, q.2 = q.1 + k) ∨ ∃ e ψ, IsFibreChart o p e ψ ∧
        p (thinGerm δ w b a x (q.1, 0)) ∈ e.source ∧
        LinearIndependent ℝ ![deriv (fun t => e (p (thinGerm δ w b a x (t, 0)))) q.1,
          deriv (fun t => e (p (thinGerm δ w b a y (t, 0)))) q.2] := by
    refine Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun y =>
      (hC.prod hC).eventually_forall_of_forall_eventually fun q _ => ?_
    by_cases h0 : p (relGerm b a x (thinTrack δ x (0, q.1))) =
        p (relGerm b a y (thinTrack δ y (0, q.2))) →
          SameParam (relPer n m) x y (thinTrack δ x (0, q.1)).1 (thinTrack δ y (0, q.2)).1
    · filter_upwards [hsame x y q.1 q.2 h0] with z hz hw hxy using Or.inl (hz hw hxy)
    · obtain ⟨h0, hS⟩ := Classical.not_imp.1 h0
      filter_upwards [eventually_linearIndependent_thinGerm hp hps hba hreg hδ hδ'
        (deriv_thinTrack_ne_zero hps hba hδ hδ₀ hδ' hcl h0 hS)
        (deriv_thinTrack_ne_zero hps hba hδ hδ₀ hδ' hcl h0.symm fun h => hS h.symm) h0 hS]
        with z hz _ _ using Or.inr hz
  -- triple points
  have H3 : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ x y z : Fin (n + m),
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < w →
      p (thinGerm δ w b a x (q.1, 0)) = p (thinGerm δ w b a y (q.2.1, 0)) →
      p (thinGerm δ w b a y (q.2.1, 0)) = p (thinGerm δ w b a z (q.2.2, 0)) →
      (x = y ∧ ∃ k : ℤ, q.2.1 = q.1 + k) ∨ (y = z ∧ ∃ k : ℤ, q.2.2 = q.2.1 + k) ∨
        (x = z ∧ ∃ k : ℤ, q.2.2 = q.1 + k) := by
    refine Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun y =>
      Filter.eventually_all.2 fun z =>
        (hC.prod (hC.prod hC)).eventually_forall_of_forall_eventually fun q _ => ?_
    obtain ⟨e1, hσ1⟩ := thinTrack_zero hδ hδ' x q.1
    obtain ⟨e2, hσ2⟩ := thinTrack_zero hδ hδ' y q.2.1
    obtain ⟨e3, hσ3⟩ := thinTrack_zero hδ hδ' z q.2.2
    have h0 := hreg.2.2 x y z _ (mem_of_mem_nhds hσ1) _ (mem_of_mem_nhds hσ2) _
      (mem_of_mem_nhds hσ3) (mem_univ _)
    beta_reduce at h0
    rw [← e1, ← e2, ← e3] at h0
    by_cases h12 : p (relGerm b a x (thinTrack δ x (0, q.1))) =
        p (relGerm b a y (thinTrack δ y (0, q.2.1))) →
          SameParam (relPer n m) x y (thinTrack δ x (0, q.1)).1 (thinTrack δ y (0, q.2.1)).1
    · have c : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => (z.1, z.2.1, z.2.2.1)) (0, q) := by fun_prop
      filter_upwards [c.eventually (hsame x y q.1 q.2.1 h12)] with z hz hw h1 _
        using Or.inl (hz hw h1)
    by_cases h23 : p (relGerm b a y (thinTrack δ y (0, q.2.1))) =
        p (relGerm b a z (thinTrack δ z (0, q.2.2))) →
          SameParam (relPer n m) y z (thinTrack δ y (0, q.2.1)).1 (thinTrack δ z (0, q.2.2)).1
    · have c : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => (z.1, z.2.2.1, z.2.2.2)) (0, q) := by fun_prop
      filter_upwards [c.eventually (hsame y z q.2.1 q.2.2 h23)] with z hz hw _ h2
        using Or.inr (Or.inl (hz hw h2))
    obtain ⟨h12, hS12⟩ := Classical.not_imp.1 h12
    obtain ⟨h23, hS23⟩ := Classical.not_imp.1 h23
    have h13 := ((h0 h12 h23).resolve_left hS12).resolve_left hS23
    have c : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => (z.1, z.2.1, z.2.2.2)) (0, q) := by fun_prop
    filter_upwards [c.eventually (hsame x z q.1 q.2.2 fun _ => h13)] with z hz hw h1 h2
      using Or.inr (Or.inr (hz hw (h1.trans h2)))
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1 (H1.and (H2.and H3))
  refine ⟨min (ε / 2) (δ / 4), lt_min (half_pos hε) (by linarith), min_le_right _ _, fun w hw => ?_⟩
  have hwε : w ≤ ε / 2 := hw.2.trans (min_le_left _ _)
  obtain ⟨h1, h2, h3⟩ := hall (y := w) (by
    rw [dist_zero_right, Real.norm_of_nonneg hw.1.le]
    linarith)
  have hband : IsBandGerm I (thinGerm δ w b a) :=
    isBandGerm_thinGerm h hδ hδ' hw.1 (hw.2.trans (min_le_right _ _))
  have hcs := hband.isCoreSystem
  -- the parameters in the unit interval are enough
  have hfr : ∀ t : ℝ, ∃ t₀ ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, t = t₀ + k := fun t =>
    ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ⌊t⌋, (Int.fract_add_floor t).symm⟩
  have hg : ∀ x t (k : ℤ), thinGerm δ w b a x (t + k, 0) = thinGerm δ w b a x (t, 0) :=
    hcs.apply_add_intCast
  have hd : ∀ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) x t (k : ℤ),
      deriv (fun t => e (p (thinGerm δ w b a x (t, 0)))) (t + k) =
        deriv (fun t => e (p (thinGerm δ w b a x (t, 0)))) t := fun e x t k =>
    deriv_add_intCast (fun t => by simpa using congrArg (fun v => e (p v)) (hg x t 1)) k t
  have hint : ∀ {x y : Fin (n + m)} {t t' : ℝ} {k k' : ℤ}, (x = y ∧ ∃ l : ℤ, t' = t + l) →
      x = y ∧ ∃ l : ℤ, t' + k' = t + k + l := by
    rintro x y t t' k k' ⟨rfl, l, rfl⟩
    exact ⟨rfl, l + k' - k, by push_cast; ring⟩
  refine ⟨hband, isRegularOver_of_exists_isFibreChart hcs ?_ ?_ ?_, ?_⟩
  · intro x t _
    obtain ⟨t, ht, k, rfl⟩ := hfr t
    obtain ⟨e, ψ, hψ, hs, hv, -⟩ := h1 x t ht hw.1
    exact ⟨e, ψ, hψ, by rwa [hg], by rwa [hd]⟩
  · intro x y t t' _ hxy hne
    obtain ⟨t, ht, k, rfl⟩ := hfr t
    obtain ⟨t', ht', k', rfl⟩ := hfr t'
    rw [hg, hg] at hxy
    obtain ⟨e, ψ, hψ, hs, hv⟩ := (h2 x y (t, t') ⟨ht, ht'⟩ hw.1 hxy).resolve_left
      fun h => hne (hint h)
    exact ⟨e, ψ, hψ, by rwa [hg], by rwa [hd, hd]⟩
  · intro x y z t t' t'' _ hxy hyz
    obtain ⟨t, ht, k, rfl⟩ := hfr t
    obtain ⟨t', ht', k', rfl⟩ := hfr t'
    obtain ⟨t'', ht'', k'', rfl⟩ := hfr t''
    rw [hg, hg] at hxy hyz
    exact (h3 x y z (t, t', t'') ⟨ht, ht', ht''⟩ hw.1 hxy hyz).imp hint (Or.imp hint hint)
  · intro e ψ hψ x t hs h0
    obtain ⟨t₀, ht₀, k, rfl⟩ := hfr t
    obtain ⟨e', ψ', hψ', hs', -, hv⟩ := h1 x t₀ ht₀ hw.1
    have hi := hband.2.2.2.2 x (t₀ + k)
    have h4 := hψ.twistDet_eq_zero_of_twistDet_eq_zero hψ' hband.1 x (hψ.mem_range _ hi hs)
      (hψ'.mem_range _ hi (by rwa [hg])) h0
    rw [twistDet_add_intCast x (hband.2.1 x)] at h4
    exact absurd h4 hv

/-- **The value of a flat link** is the class of its diagram.  Let `(b, a)` be a parametrised
relative link with collared rectangles whose bands are immersed in the surface along their centre
lines, and let the centre lines have regular shadows with the diagram `D`.  Then `D` represents the
value of the link. -/
theorem IsRelLinkValue.eq_mk_of_flat [IsManifold (𝓡∂ 2) ∞ F] (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (h : IsRelLinkParam I univ ξ b a) (hcol : IsCollared s χ δ₀ a)
    (him : ∀ x σ, window (relPer n m) x ∈ 𝓝 σ →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => p (relGerm b a x q)) (σ, 0)))
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop} {Bd : Set F} {D : SurfaceDiagram Bd}
    (hD : IsShadowDiagramOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) D)
    {x : LoopSkein T R A Bd} (hx : IsRelLinkValue I R A T o p s ξ χ (bandSet b ∪ arcSet a) x) :
    x = LoopSkein.mk T R A D := by
  have hba : IsRelBandGerm I s χ δ₀ b a := h.isRelBandGerm hst hcol
  obtain ⟨δ₁, hδ₁, -, hth⟩ := exists_isRegularGerm_thinGerm_of_flat hp hps hst h hcol him hreg
  obtain ⟨δ₂, w₂, hδ₂, hw₂, hv⟩ := hx n m b a δ₀ h hcol rfl
  obtain ⟨-, w₀, hw₀, hw₀δ, hr⟩ := hth (min δ₁ δ₂) ⟨lt_min hδ₁ hδ₂, min_le_left _ _⟩
  have hv := hv (min δ₁ δ₂) ⟨lt_min hδ₁ hδ₂, min_le_right _ _⟩ (min w₀ w₂)
    ⟨lt_min hw₀ hw₂, min_le_right _ _⟩ ((min_le_left _ _).trans hw₀δ)
    (fun _ => Diffeomorph.refl I W ∞) contMDiff_snd (fun _ => rfl) (fun _ _ _ => rfl)
    (hr _ ⟨lt_min hw₀ hw₂, min_le_left _ _⟩)
  refine IsValueOn.unique hp hps hst hba hreg hv
    ⟨D, 0, hD, ⟨∅, 0, fun y => iff_of_false (Finset.notMem_empty y) ?_, by simp, rfl⟩, by simp⟩
  rintro ⟨hy, e, ψ, hψ, hs, h0⟩
  have hσ := hba.window_mem_nhds_of_mem_source hps hst hψ
    (Icc_subset_window _ _ (countWindow_subset_Icc _ _ hy)) hs
  obtain ⟨h1, h2⟩ := injective_fderiv_chart (hp.2 e ψ hψ) (hps.contMDiff_proj.contMDiffAt.comp _
    (hba.eventually_contMDiffAt_relGerm hσ).self_of_nhds) (him _ _ hσ) hs
  exact (deriv_ne_zero_and_twistDet_ne_zero_of_injective (h1.differentiableAt (by simp)) h2).2 h0

end Skein.RelFibred
