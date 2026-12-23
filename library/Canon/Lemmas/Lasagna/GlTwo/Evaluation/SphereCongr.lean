/-
Values between links of the sphere of capped systems that agree.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Congr
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.SphereValue

/-!
# Ends that agree round the links

Two capped systems that agree at parameters, with ends whose diffeomorphisms agree round each
section and round the top level on the image of an open half sphere, give one value between links
of the sphere.

## Main definitions and results

* `Lasagna.GlTwo.AgreeRound g g' S`: the maps agree on an image of a half sphere that holds `S`.
* `AgreeRound.of_ball`, `AgreeRound.of_outside`, `AgreeRound.of_cap`: balls and their outsides.
* `AgreeRound.refl_of_isClosed`: any map agrees with itself round a closed set that is not the
  whole sphere.
* `SphereTheory.transport_relabel_congr`: the isomorphisms then agree on relabelled classes.
* `SphereEnds.sphereValue_congr`: one value between links of the sphere.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- The maps `g` and `g'` of the sphere agree round the set `S`: on the preimage of the half
sphere `x₀ > 0` under some diffeomorphism that keeps the orientation, and `S` lies there. -/
def AgreeRound (g g' : S3 → S3) (S : Set S3) : Prop :=
  ∃ φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3,
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ ∧
      (∀ z ∈ S, 0 < (φ z : EuclideanSpace ℝ (Fin 4)) 0) ∧
      ∀ z, 0 < (φ z : EuclideanSpace ℝ (Fin 4)) 0 → g z = g' z

namespace AgreeRound

variable {g g' : S3 → S3} {S S' : Set S3}

theorem symm (h : AgreeRound g g' S) : AgreeRound g' g S :=
  let ⟨φ, hφ, hS, he⟩ := h
  ⟨φ, hφ, hS, fun z hz => (he z hz).symm⟩

theorem mono (h : AgreeRound g g' S) (hS' : S' ⊆ S) : AgreeRound g g' S' :=
  let ⟨φ, hφ, hS, he⟩ := h
  ⟨φ, hφ, fun z hz => hS z (hS' hz), he⟩

/-- Maps that agree round a set agree on it. -/
theorem eq_on (h : AgreeRound g g' S) {z : S3} (hz : z ∈ S) : g z = g' z :=
  let ⟨_, _, hS, he⟩ := h
  he z (hS z hz)

/-- A map before both moves the set back. -/
theorem comp_right (h : AgreeRound g g' S) {f : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hf : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) f) :
    AgreeRound (g ∘ f) (g' ∘ f) (f ⁻¹' S) :=
  let ⟨φ, hφ, hS, he⟩ := h
  ⟨f.trans φ, hf.diffeomorph_trans hφ, fun z hz => hS (f z) hz, fun z hz => he (f z) hz⟩

/-- A map after both keeps the set. -/
theorem comp_left (h : AgreeRound g g' S) (f : S3 → S3) : AgreeRound (f ∘ g) (f ∘ g') S :=
  let ⟨φ, hφ, hS, he⟩ := h
  ⟨φ, hφ, hS, fun z hz => congrArg f (he z hz)⟩

/-- Agreement on a round ball of space. -/
theorem of_ball {o : R3} {r : ℝ} (hr : 0 < r)
    (he : ∀ u, ‖u - o‖ < r → g (Knot.stereoInv u) = g' (Knot.stereoInv u))
    (hS : ∀ z ∈ S, ∃ u, ‖u - o‖ < r ∧ Knot.stereoInv u = z) : AgreeRound g g' S := by
  refine ⟨ballMap o r hr, preserves_ballMap o hr, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := hS z hz
    exact (ballMap_pos_iff o hr u).2 hu
  · have hne : z ≠ Knot.spherePole := fun e => by
      rw [e, spherePole_eq_pole, ballMap_pole_zero o hr] at hz
      linarith
    rw [← Knot.stereoInv_stereoProj_of_ne_spherePole hne] at hz ⊢
    exact he _ ((ballMap_pos_iff o hr _).1 hz)

/-- Agreement outside a closed round ball of space, the point at infinity included. -/
theorem of_outside {o : R3} {r : ℝ} (hr : 0 < r) (hpole : g Knot.spherePole = g' Knot.spherePole)
    (he : ∀ u, r < ‖u - o‖ → g (Knot.stereoInv u) = g' (Knot.stereoInv u))
    (hS : ∀ z ∈ S, z = Knot.spherePole ∨ ∃ u, r < ‖u - o‖ ∧ Knot.stereoInv u = z) :
    AgreeRound g g' S := by
  have key : ∀ z, 0 < ((ballMap o r hr).trans (pencilTurn 0 (-1)) z :
      EuclideanSpace ℝ (Fin 4)) 0 ↔ (ballMap o r hr z : EuclideanSpace ℝ (Fin 4)) 0 < 0 :=
    fun z => by
      show 0 < (pencilTurn 0 (-1) (ballMap o r hr z) : EuclideanSpace ℝ (Fin 4)) 0 ↔ _
      rw [pencilTurn_apply_zero (by norm_num)]
      simp
  refine ⟨(ballMap o r hr).trans (pencilTurn 0 (-1)),
    (preserves_ballMap o hr).diffeomorph_trans (preserves_pencilTurn 0 (-1)), fun z hz => ?_,
    fun z hz => ?_⟩
  · rw [key]
    rcases hS z hz with rfl | ⟨u, hu, rfl⟩
    · rw [spherePole_eq_pole, ballMap_pole_zero o hr]
      norm_num
    · exact (ballMap_neg_iff o hr u).2 hu
  · by_cases hne : z = Knot.spherePole
    · rw [hne, hpole]
    rw [key, ← Knot.stereoInv_stereoProj_of_ne_spherePole hne, ballMap_neg_iff] at hz
    rw [← Knot.stereoInv_stereoProj_of_ne_spherePole hne]
    exact he _ hz

/-- Agreement outside a round cap of the sphere. -/
theorem of_cap (q : S3) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2)
    (he : ∀ z, ε < dist z q → g z = g' z) (hS : ∀ z ∈ S, ε < dist z q) : AgreeRound g g' S := by
  set T := Pole.sphereTurn q
  set c := 1 - ε ^ 2 / 2 with hc
  have h1 : c < 1 := by nlinarith
  have h2 : -1 < c := by nlinarith
  have hd : ∀ z, ε < dist z q ↔ (T z : EuclideanSpace ℝ (Fin 4)) 3 < c := fun z => by
    have hiso : dist (T z : EuclideanSpace ℝ (Fin 4)) (T q : EuclideanSpace ℝ (Fin 4)) =
        dist z q := (Pole.turn q).isometry.dist_eq _ _
    have hsq : dist z q ^ 2 = 2 - 2 * (T z : EuclideanSpace ℝ (Fin 4)) 3 := by
      have hn : ‖(T z : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.1 (T z).2, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at hn
      rw [← hiso, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
        Pole.sphereTurn_self]
      simp [Pole.pole, -Pole.coe_sphereTurn]
      linarith
    constructor <;> intro h <;> nlinarith [dist_nonneg (x := z) (y := q)]
  set r := Real.sqrt ((1 + c) / (1 - c)) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))
  have hlt : ∀ u : R3, (Knot.stereoInv u : EuclideanSpace ℝ (Fin 4)) 3 < c ↔ ‖u - 0‖ < r :=
    fun u => by
      rw [stereoInv_three_eq, sub_zero, hr, Real.lt_sqrt (norm_nonneg u),
        lt_div_iff₀ (by linarith), div_lt_iff₀ (by positivity)]
      constructor <;> intro h <;> linarith
  have hpole : (Knot.spherePole : S3).1 3 = 1 := by simp [spherePole_eq_pole, Pole.pole]
  have key : ∀ z, 0 < (T.trans (ballMap 0 r hr0) z : EuclideanSpace ℝ (Fin 4)) 0 ↔
      (T z : EuclideanSpace ℝ (Fin 4)) 3 < c := fun z => by
    show 0 < (ballMap 0 r hr0 (T z) : EuclideanSpace ℝ (Fin 4)) 0 ↔ _
    by_cases hne : T z = Knot.spherePole
    · rw [hne]
      constructor <;> intro h
      · rw [spherePole_eq_pole, ballMap_pole_zero 0 hr0] at h
        linarith
      · linarith [hpole]
    · rw [← Knot.stereoInv_stereoProj_of_ne_spherePole hne, ballMap_pos_iff, hlt]
  exact ⟨T.trans (ballMap 0 r hr0),
    (Pole.preserves_sphereTurn q).diffeomorph_trans (preserves_ballMap 0 hr0),
    fun z hz => (key z).2 ((hd z).1 (hS z hz)), fun z hz => he z ((hd z).2 ((key z).1 hz))⟩

/-- A map agrees with itself round a closed set that is not the whole sphere. -/
theorem refl_of_isClosed (g : S3 → S3) (hS : IsClosed S) {q : S3} (hq : q ∉ S) :
    AgreeRound g g S := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (hS.isOpen_compl.mem_nhds hq)
  have h := lt_min hε two_pos
  refine of_cap q (half_pos h) ((half_lt_self h).trans_le (min_le_right _ _)) (fun _ _ => rfl)
    fun z hz => ?_
  have hle : ε ≤ dist z q := not_lt.1 fun hlt => hsub hlt hz
  exact (half_lt_self h).trans_le ((min_le_left _ _).trans hle)

end AgreeRound

/-- Diffeomorphisms that agree round a level link give one class for all parametrisations of it. -/
theorem SphereTheory.transport_relabel_congr {k : Type} [Field k] {A : SpaceTheory k}
    (B : SphereTheory A) {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q}
    {q : Q} (hq : W.IsRegular q) {g g' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hg' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g')
    (hag : AgreeRound g g' (Knot.stereoInv '' {x | (q, x) ∈ W.carrier})) {L M : SpaceLink}
    (hL : W.IsLevelLink q L) (hM : W.IsLevelLink q M) {K : RoundLink}
    (iL : RoundLink.IsImage g L.round K) (iM : RoundLink.IsImage g' M.round K) (n : ℤ)
    (y : A.space L n) :
    B.transport g' hg' M.round K iM n ((B.chart M n).symm (A.relabel hq hL hM n y)) =
      B.transport g hg L.round K iL n ((B.chart L n).symm y) := by
  have hsub : ∀ N, W.IsLevelLink q N → ∀ z ∈ N.2.carrier,
      Knot.stereoInv z ∈ Knot.stereoInv '' {x | (q, x) ∈ W.carrier} := fun N hN z hz =>
    ⟨z, hN.1 ▸ hz, rfl⟩
  have iM' : RoundLink.IsImage g M.round K := by
    obtain ⟨e, θ, hθ⟩ := iM
    refine ⟨e, θ, fun i => ⟨(hθ i).1, (hθ i).2.1, (hθ i).2.2.1, fun t => ?_⟩⟩
    rw [← (hθ i).2.2.2 t, round_apply]
    exact hag.eq_on (hsub M hM _ (mem_iUnion.2 ⟨i, t, rfl⟩))
  obtain ⟨φ, hφ, hS, he⟩ := hag
  rw [← B.transport_congr_side hg hg' hφ he (fun z hz => hS _ (hsub M hM z hz)) iM' iM n _]
  exact B.transport_pathMap hq.isTransversal_const (φ := fun _ => g)
    (g.symm.contMDiff.comp contMDiff_snd) (K := K) (fun _ => ⟨L, hL, iL⟩) hL hM rfl rfl hg hg iL iM' n y

namespace CappedSystem.SphereEnds

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {ι : Type} [DecidableEq ι] {X : CappedSystem P ι} {Y : CappedSystem P' ι}
  {τ : ℝ} {K : ι → RoundLink} {R : RoundLink} (E : X.SphereEnds τ K R) (E' : Y.SphereEnds τ K R)
  {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) {p : P} {p' : P'}

/-- Where the diffeomorphisms of sections agree the classes of the sphere do. -/
theorem sectMap_sectClass (h : X.AgreeAt Y p p') {i : ι} {a : ℝ} (ha : (p, a) ∈ (X.sect i).dom)
    (hb : (p', a) ∈ (Y.sect i).dom)
    (hag : AgreeRound (E.input i (p, a)) (E'.input i (p', a))
      (Knot.stereoInv '' {x | ((p', a), x) ∈ (Y.sect i).carrier})) (n : ℤ)
    (x : B.space (K i) n) :
    h.sectMap A ha hb n (E.sectClass B ha n x) = E'.sectClass B hb n x := by
  refine (B.chart (Y.sectLink hb) n).symm.injective ?_
  refine (B.transport (E'.input i (p', a)) (E'.input_preserves' i _ hb) (Y.sectLink hb).round (K i)
    (E'.input_image' i _ hb _ (Y.isLevelLink_sectLink hb)) n).injective ?_
  refine (B.transport_relabel_congr (Y.sect_regular' i _ hb) (E.input_preserves' i _ ha)
    (E'.input_preserves' i _ hb) hag _ _
    (E.input_image' i _ ha _ (X.isLevelLink_sectLink ha)) _ n _).trans ?_
  simp [sectClass]

/-- Where the diffeomorphisms of the top agree the classes in the sphere do. -/
theorem topClass_linkMap (h : X.AgreeAt Y p p')
    (hag : AgreeRound (E.output p) (E'.output p')
      (Knot.stereoInv '' {x | ((p', τ), x) ∈ (Y.family ∅).carrier})) (n : ℤ)
    (y : A.space (X.link (E.isLevel' p)) n) :
    E'.topClass B p' n (h.linkMap A (E.isLevel' p) (E'.isLevel' p') n y) = E.topClass B p n y :=
  B.transport_relabel_congr (E'.isLevel' p').isRegular (E.output_preserves' p)
    (E'.output_preserves' p') hag _ _
    (E.output_image' p _ (X.isLevelLink_link (E.isLevel' p))) _ n y

variable (Bp : BallProduct A) [Fintype ι] [FiniteDimensional ℝ P] [FiniteDimensional ℝ P']

/-- **Systems that agree, with ends that agree round the links, have one value between links of
the sphere.** -/
theorem sphereValue_congr (h : X.AgreeAt Y p p') {a : ι → ℝ}
    (ha : ∀ i, (p, a i) ∈ (X.sect i).dom) (hb : ∀ i, (p', a i) ∈ (Y.sect i).dom)
    (hin : ∀ i, AgreeRound (E.input i (p, a i)) (E'.input i (p', a i))
      (Knot.stereoInv '' {x | ((p', a i), x) ∈ (Y.sect i).carrier}))
    (hout : AgreeRound (E.output p) (E'.output p')
      (Knot.stereoInv '' {x | ((p', τ), x) ∈ (Y.family ∅).carrier}))
    {d : ι → ℤ} {r : ι → ℕ} {m : ℤ} (hr : Function.Injective r) (e : ∑ i, d i = m) :
    E'.sphereValue B Bp p' r e = E.sphereValue B Bp p r e := by
  ext v
  rw [E'.sphereValue_eq B Bp hr e hb, E.sphereValue_eq B Bp hr e ha,
    ← E.topClass_linkMap E' B h hout, ← h.value_congr Bp ha hb _ _ hr e]
  simp only [E.sectMap_sectClass E' B h (ha _) (hb _) (hin _)]

end CappedSystem.SphereEnds

end Lasagna.GlTwo

end
