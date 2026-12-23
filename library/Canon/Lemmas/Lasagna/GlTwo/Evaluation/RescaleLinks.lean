/-
Links and agreements of rescaled capped systems.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.Similarity
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Rescale
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.SphereCongr

/-!
# Rescaled links

At one time a scaling is a similarity of space, so it carries level links to level links.  Two
images of one capped system under scalings that are equal at parameters of each agree there, and
an image under a scaling that is the identity at a parameter agrees with the system itself.

## Main results

* `Lasagna.GlTwo.LevelScaling.exists_isImage_family`: the links of images.
* `AgreeRound.refl_level`: agreement round a level.
* `CappedSystem.agreeAt_rescale_rescale`, `CappedSystem.agreeAt_rescale`: agreeing images.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

/-- A map agrees with itself round a regular level. -/
theorem AgreeRound.refl_level (g : S3 → S3) {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {W : LevelFamily Q} {q : Q} (hq : W.IsRegular q) :
    AgreeRound g g (Knot.stereoInv '' {x | (q, x) ∈ W.carrier}) := by
  obtain ⟨L, hL⟩ := LevelFamily.exists_isLevelLink hq
  rw [← hL.1]
  exact AgreeRound.refl_of_isClosed g
    (L.2.isCompact_carrier.image Knot.contMDiff_stereoInv.continuous).isClosed
    (q := Knot.spherePole) fun ⟨x, _, e⟩ => Knot.stereoInv_ne_spherePole x e

namespace LevelScaling

variable {P Q Q' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] (Λ : LevelScaling Q) {φ : Q → P}
  (hφ : ContDiff ℝ ∞ φ) {W : LevelFamily (P × ℝ)}

/-- **A level link of an image is seen by the similarity as a level link of the family.** -/
theorem exists_isImage_family (hW : ∀ p, W.IsSurfaceOver p) {q : Q × ℝ} {M : SpaceLink}
    (hq : (φ q.1, Λ.time q) ∈ W.dom) (hM : (Λ.family hφ hW).IsLevelLink q M) :
    ∃ N, W.IsLevelLink (φ q.1, Λ.time q) N ∧
      RoundLink.IsImage (similarity (Λ.origin q.1).1 (Λ.spread (q.1, Λ.time q))⁻¹
        (inv_pos.2 (Λ.spread_pos' _))) M.round N.round := by
  set o := (Λ.origin q.1).1
  set r := Λ.spread (q.1, Λ.time q)
  have hr : 0 < r := Λ.spread_pos' _
  obtain ⟨N, hN, -⟩ := exists_image (similarity o r⁻¹ (inv_pos.2 hr)) M fun i t => by
    rw [similarity_stereoInv]
    exact Knot.stereoInv_ne_spherePole _
  refine ⟨N, ?_, hN⟩
  obtain ⟨e, θ, hθ⟩ := hN
  have hp : ∀ i t, N.2 (e i) (θ i t) = r⁻¹ • (M.2 i t - o) := fun i t => by
    refine Knot.stereoInv_injective ?_
    have h := (hθ i).2.2.2 t
    rw [round_apply, round_apply, similarity_stereoInv] at h
    exact h.symm
  have hsurj : ∀ i, Function.Surjective (θ i) := fun i =>
    surjective_of_add_two_pi (hθ i).1.continuous (hθ i).2.2.1
  have hmem : ∀ x, x ∈ M.2.carrier ↔ ((φ q.1, Λ.time q), r⁻¹ • (x - o)) ∈ W.carrier := fun x =>
    (Set.ext_iff.1 hM.1 x).trans ((Λ.mem_family hφ (hW := hW)).trans (and_iff_right hq))
  refine ⟨?_, fun U g hg j s hU a b ha hb => ?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨i, rfl⟩ := e.surjective j
      obtain ⟨t, rfl⟩ := hsurj i s
      rw [mem_ofPred_eq, hp]
      exact (hmem _).1 (mem_iUnion.2 ⟨i, t, rfl⟩)
    · intro hy
      have hx : o + r • y ∈ M.2.carrier := by
        rw [hmem, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
        exact hy
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨e i, θ i t, by rw [hp, ht, add_sub_cancel_left, inv_smul_smul₀ hr.ne']⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  obtain ⟨t, rfl⟩ := hsurj i s
  rw [hp] at hU ha hb
  have hE : ∀ v : R3, fderiv ℝ (g ∘ Λ.pull φ) (q, M.2 i t) (0, r • v) =
      fderiv ℝ g ((φ q.1, Λ.time q), r⁻¹ • (M.2 i t - o)) (0, v) := fun v => by
    rw [Λ.fderiv_comp_pull hφ hg (show Λ.pull φ (q, M.2 i t) ∈ U from hU),
      Λ.fderiv_pull_space hφ, inv_smul_smul₀ hr.ne']
    rfl
  have key := hM.2 _ _ ⟨U, g, hg, rfl, rfl⟩ i t ⟨⟨hq, mem_univ _⟩, hU⟩ (r • a) (r • b)
    ((hE a).trans ha) ((hE b).trans hb)
  have h1 : HasDerivAt (fun s => r⁻¹ • (M.2 i s - o)) (r⁻¹ • deriv (M.2 i) t) t :=
    (((M.2.contDiff i).differentiable (by simp) t).hasDerivAt.sub_const o).const_smul r⁻¹
  have h2 : HasDerivAt (fun s => N.2 (e i) (θ i s))
      (deriv (θ i) t • deriv (N.2 (e i)) (θ i t)) t :=
    (((N.2.contDiff (e i)).differentiable (by simp) _).hasDerivAt).scomp t
      ((hθ i).1.differentiable (by simp) t).hasDerivAt
  have he := (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => (hp i s).symm)).unique h1
  have hv : deriv (M.2 i) t = (r * deriv (θ i) t) • deriv (N.2 (e i)) (θ i t) := by
    rw [mul_smul, he, smul_inv_smul₀ hr.ne']
  rw [hv, show planeDet ((r * deriv (θ i) t) • deriv (N.2 (e i)) (θ i t)) (r • a) (r • b) =
      (r * r * r * deriv (θ i) t) * planeDet (deriv (N.2 (e i)) (θ i t)) a b by
    simp [planeDet]; ring] at key
  exact (pos_iff_pos_of_mul_pos key).1 (mul_pos (mul_pos (mul_pos hr hr) hr) ((hθ i).2.1 t))

variable (Λ' : LevelScaling Q') {φ' : Q' → P} (hφ' : ContDiff ℝ ∞ φ') {γ : ℝ → Q × ℝ}
  {γ' : ℝ → Q' × ℝ}

/-- Paths under the same points have the same levels in two images. -/
theorem agreeAlong_family (hW hW' : ∀ p, W.IsSurfaceOver p) (hγ : ContDiff ℝ ∞ γ)
    (hd : ∀ t, γ t ∈ (Λ.family hφ hW).dom) (hd' : ∀ t, γ' t ∈ (Λ'.family hφ' hW').dom)
    (heq : ∀ z, Λ.pull φ (pathPoint γ z) = Λ'.pull φ' (pathPoint γ' z)) :
    LevelFamily.AgreeAlong (Λ.family hφ hW) γ (Λ'.family hφ' hW') γ' := by
  refine ⟨fun z => ?_, ?_⟩
  · rw [Λ.mem_family hφ (hW := hW), Λ'.mem_family hφ' (hW := hW'), heq z]
    exact and_congr_left' ⟨fun _ => hd z.2, fun _ => hd' z.2⟩
  rintro z hz _ _ _ _ ⟨U, g, hg, rfl, rfl⟩ ⟨U', g', hg', rfl, rfl⟩ hU hU' a b ha hb
  set F := Λ.pull φ ∘ pathPoint γ
  have hF : ContDiff ℝ ∞ F :=
    (Λ.contDiff_pull hφ).comp (LevelFamily.contDiff_pathPoint hγ)
  have hu : F z ∈ U := hU.2
  have hu' : F z ∈ U' := by
    show Λ.pull φ _ ∈ U'
    rw [heq z]
    exact hU'.2
  have hd : ∀ V f, W.IsEquation V f → F z ∈ V →
      ∀ v, fderiv ℝ (f ∘ F) z v = fderiv ℝ f (F z) (fderiv ℝ F z v) := fun V f hf hV v => by
    obtain ⟨hVo, hfs, -, -⟩ := W.isEquation' V f hf
    rw [fderiv_comp z ((hfs.contDiffAt (hVo.mem_nhds hV)).differentiableAt (by simp))
      (hF.differentiable (by simp) z)]
    rfl
  rw [show (g' ∘ Λ'.pull φ') ∘ pathPoint γ' = g' ∘ F from
    funext fun y => congrArg g' (heq y).symm, hd U' g' hg' hu', hd U' g' hg' hu']
  change fderiv ℝ (g ∘ F) z _ = _ at ha
  change fderiv ℝ (g ∘ F) z _ = _ at hb
  rw [hd U g hg hu] at ha hb
  exact W.compatible' U g U' g' hg hg' _ hz.2 hu hu' _ _ ha hb

/-- Paths that the map of an image carries to each other have the same levels. -/
theorem agreeAlong_family_self (hW : ∀ p, W.IsSurfaceOver p) {α : ℝ → P × ℝ}
    (hα : ContDiff ℝ ∞ α) (hγ : ContDiff ℝ ∞ γ) (hd : ∀ t, γ t ∈ (Λ.family hφ hW).dom)
    (heq : ∀ z, Λ.pull φ (pathPoint γ z) = pathPoint α z) :
    LevelFamily.AgreeAlong W α (Λ.family hφ hW) γ := by
  unfold family
  exact LevelFamily.agreeAlong_comap hα hγ (fun z _ => ⟨hd z.2, mem_univ _⟩) fun z _ => heq z

end LevelScaling

namespace CappedSystem

variable {P Q Q' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] {ι : Type} [DecidableEq ι]
  (X : CappedSystem P ι) {φ : Q → P} (hφ : ContDiff ℝ ∞ φ) {Λ : LevelScaling Q}
  {hΛ : ∀ q i t, t < X.height i (φ q) + X.cap i (φ q) → Λ.spread (q, t) = Λ.factor q}
  {φ' : Q' → P} (hφ' : ContDiff ℝ ∞ φ') {Λ' : LevelScaling Q'}
  {hΛ' : ∀ q i t, t < X.height i (φ' q) + X.cap i (φ' q) → Λ'.spread (q, t) = Λ'.factor q}
  {q : Q} {q' : Q'}

/-- **Images under scalings that are equal at parameters of each agree there.** -/
theorem agreeAt_rescale_rescale (e : φ q = φ' q') (ho : Λ.origin q = Λ'.origin q')
    (hf : Λ.factor q = Λ'.factor q') (hs : ∀ t, Λ.spread (q, t) = Λ'.spread (q', t)) :
    (X.rescale hφ Λ hΛ).AgreeAt (X.rescale hφ' Λ' hΛ') q q' := by
  have ht : ∀ u, Λ.time (q, u) = Λ'.time (q', u) := fun u => by
    simp only [LevelScaling.time, ho, hf]
  have hpull : ∀ u (x : R3), Λ.pull φ ((q, u), x) = Λ'.pull φ' ((q', u), x) := fun u x => by
    simp only [LevelScaling.pull, e, ho, ht, hs]
  refine ⟨fun i => ?_, fun i => ?_, fun J g hg hd hd' => ?_, fun i g hg hd hd' => ?_⟩
  · show (Λ.origin q).2 + _ = (Λ'.origin q').2 + _
    rw [ho, hf, e]
  · show (Λ.origin q).1 + _ = (Λ'.origin q').1 + _
    rw [ho, hf, e]
  · exact Λ.agreeAlong_family hφ Λ' hφ' (X.isSurfaceOver' J) (X.isSurfaceOver' J)
      (contDiff_const.prodMk hg) hd hd' fun z => hpull (g z.2) z.1
  · exact Λ.agreeAlong_family hφ Λ' hφ' (X.sect_isSurfaceOver i) (X.sect_isSurfaceOver i)
      (contDiff_const.prodMk hg) hd hd' fun z => hpull (g z.2) z.1

/-- **An image under a scaling that is the identity at a parameter agrees with the system.** -/
theorem agreeAt_rescale {p : P} (e : φ q = p) (ho : Λ.origin q = 0) (hf : Λ.factor q = 1)
    (hs : ∀ t, Λ.spread (q, t) = 1) : X.AgreeAt (X.rescale hφ Λ hΛ) p q := by
  have ht : ∀ u, Λ.time (q, u) = u := fun u => by simp [LevelScaling.time, ho, hf]
  have hpull : ∀ u (x : R3), Λ.pull φ ((q, u), x) = ((p, u), x) := fun u x => by
    simp [LevelScaling.pull, e, ho, ht, hs]
  refine ⟨fun i => ?_, fun i => ?_, fun J g hg hd hd' => ?_, fun i g hg hd hd' => ?_⟩
  · show _ = (Λ.origin q).2 + _
    simp [ho, hf, e]
  · show _ = (Λ.origin q).1 + _
    simp [ho, hf, e]
  · exact Λ.agreeAlong_family_self hφ (X.isSurfaceOver' J) (contDiff_const.prodMk hg)
      (contDiff_const.prodMk hg) hd' fun z => hpull (g z.2) z.1
  · exact Λ.agreeAlong_family_self hφ (X.sect_isSurfaceOver i) (contDiff_const.prodMk hg)
      (contDiff_const.prodMk hg) hd' fun z => hpull (g z.2) z.1

end CappedSystem

end Lasagna.GlTwo

end
