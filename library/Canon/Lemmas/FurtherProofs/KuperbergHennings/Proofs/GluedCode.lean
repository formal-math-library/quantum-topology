/-
Heegaard diagrams of open books from the arcs of the page.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.ArcCode
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.ArcDiagram
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.ChartInclusion
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.GluedDiagram
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SlabCrossing
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.TurnedGluing
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.TurnedRotation

/-!
# The diagram of an open book

The diagram of the open book with trivial monodromy gives a diagram of the open book whose monodromy
is the end of an isotopy of the page.  Its crossings are those of the lines above the slots with the
images of the lines below the slots.
-/

open Set Filter Topology Kuperberg
open scoped Manifold ContDiff Real
open Complex (I)
open FarFloer.Contact (spaceCoord)
open Manifold.SpunDomain (Space)

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ} {Ψ : PageIsotopy n}

section Code

variable {m : ℕ} {line image : Fin m → Fin n} {height depth : Fin m → ℝ}
  {lineList imageList : Fin n → List (Fin m)} {number : Fin m → ℤ}

/-- The crossings of the arcs are in the part of the page in which monodromies move points. -/
theorem IsArcCode.mem_movedPart
    (h : IsArcCode Ψ line image height depth lineList imageList number) (x : Fin m) :
    ((line x).val + height x * I : ℂ) ∈ movedPart n ∧
      ((image x).val + (-depth x : ℝ) * I : ℂ) ∈ movedPart n := by
  have h1 := h.toFun_eq x
  have h2 := h.height_pos x
  have h3 := h.depth_pos x
  have h4 : ((image x).val + (-depth x : ℝ) * I : ℂ) = (image x).val - depth x * I := by
    push_cast
    ring
  have h5 : ((image x).val - depth x * I : ℂ) ≠ (line x).val + height x * I := fun h0 => by
    have := congrArg Complex.im h0
    simp at this
    linarith
  rw [h4]
  refine ⟨by_contra fun hc => h5 ?_, by_contra fun hc => h5 ?_⟩
  · have h6 := Ψ.toFun_one_of_notMem hc
    rw [← h1] at h6
    exact (Function.LeftInverse.injective (Ψ.inv_toFun 1) h6).symm.trans h1
  · rw [← h1, Ψ.toFun_one_of_notMem hc]

end Code

/-- The points of a circle in the slab are on its passage. -/
theorem IsPassage.exists_of_eq {X : Type*} {κ : Space → X} {Q K : Set ℂ} {δ : ℝ} {c : Circle → X}
    {x t₀ t₁ : ℝ} {y : ℝ → ℝ} (h : IsPassage κ Q K δ c x t₀ t₁ y) (hκ : InjOn κ (slabBox Q δ))
    (hKQ : K ⊆ Q) (hδ : 0 < δ) {z : Circle} {p : Space} (hp : p ∈ slabBox K δ) (hz : c z = κ p) :
    ∃ t ∈ Icc t₀ t₁, Circle.exp t = z ∧ spaceCoord p = (x + y t * I, 0) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico 0 (2 * π), Circle.exp t = z := by
    refine ⟨toIcoMod Real.two_pi_pos 0 (z : ℂ).arg, ?_, ?_⟩
    · simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (z : ℂ).arg
    · rw [toIcoMod, Circle.periodic_exp.sub_zsmul_eq, Circle.exp_arg]
  have ht' : t ∈ Icc t₀ t₁ := by
    by_contra hc
    exact h.notMem t ⟨Ico_subset_Icc_self ht, hc⟩ ⟨p, hp, hz.symm⟩
  refine ⟨t, ht', rfl, ?_⟩
  have h1 : spaceCoord.symm (x + y t * I, (0 : ℝ)) ∈ slabBox Q δ :=
    ⟨h.mem t ht', lt_of_eq_of_lt abs_zero hδ⟩
  rw [hκ ⟨hKQ hp.1, hp.2⟩ h1 (hz.symm.trans (h.apply_eq t ht')),
    ContinuousLinearEquiv.apply_symm_apply]

namespace TrivialBookDiagram

variable {D : TrivialBookDiagram n} {ε : ℝ} {G : D.space.carrier → Space ≃ₗ[ℝ] Space}
  {N : BordismB.ClosedOrientedManifold 3} {j₁ j₂ : D.space.carrier → N.carrier}
  {k : N.carrier → ℝ} {F : (q : N.carrier) → Space ≃ₗ[ℝ] TangentSpace (𝓡 3) q}

/-- The rotation and the twist of the framing of the glued manifold along a lower circle. -/
theorem IsTurnedGluing.exists_lower_rotation (H : D.IsTurnedGluing Ψ ε G N j₁ j₂ k F) (i : Fin n) :
    ∃ (t₀ t₁ : ℝ) (y ϑ ψ : ℝ → ℝ) (ψ₀ : ℝ) (m m' : ℤ),
      IsPassage D.slabChart D.region (movedPart n) D.height (D.lower i) i.val t₀ t₁ y ∧
      1 < y t₀ ∧ |y t₁| < 1 / 15 ∧
      IsCircleRotation F k (j₁ ∘ D.lower i) (-1) ϑ ψ (1 / 2) ψ₀ ∧
      ∀ t ∈ Ioo t₀ t₁, y t ∈ Icc (1 / 15) 1 →
        ϑ t = -(1 / 4) - Complex.arg (D.direction 0) / (2 * π) + m ∧ ψ t = 1 / 4 + m' := by
  obtain ⟨t₀, t₁, y, hy, h₀, h₁⟩ := (D.exists_isPassage i).1
  obtain ⟨ϑ, ψ, ψ₀, hc⟩ := D.lower_rotation i
  obtain ⟨m, m', hm⟩ := D.exists_rotation_eq hc hy (a := 1 / 15) (b := 1) fun s hs => by
    have h := add_mul_I_mem_movedPart i (s := s)
      (by rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.1)
      (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)
    exact_mod_cast h
  refine ⟨t₀, t₁, y, ϑ, ψ, ψ₀, m, m', hy, h₀, h₁, ?_, hm⟩
  have hL := H.isLevelGluing
  exact isCircleRotation_comp (U := {y | D.level y < ε / 2})
    (isOpen_lt D.contMDiff_level.continuous continuous_const) hL.isLocalDiffeomorphAt_fst
    H.frame_fst hL.contMDiff hL.apply_fst
    (fun z => (D.level_lower i z).trans_lt (half_pos H.pos)) hc

/-- The rotation and the twist of the framing of the glued manifold along an upper circle: the
rotation has the angle `b` of the image of the line below the slot. -/
theorem IsTurnedGluing.exists_upper_rotation (H : D.IsTurnedGluing Ψ ε G N j₁ j₂ k F) (i : Fin n)
    {b : ℝ → ℝ} (hb : Continuous b)
    (hb' : ∀ s : ℝ, deriv (fun s : ℝ => Ψ.toFun 1 (i.val + s * I)) s =
      ‖deriv (fun s : ℝ => Ψ.toFun 1 (i.val + s * I)) s‖ * Complex.exp (b s * I))
    (hb₁ : ∀ s, 1 < |s| → b s = π / 2) (hb₀ : ∀ s, |s| < 1 / 15 → b s = π / 2) :
    ∃ (t₀ t₁ : ℝ) (y ϑ ψ : ℝ → ℝ) (ψ₀ : ℝ) (m m' : ℤ),
      IsPassage D.slabChart D.region (movedPart n) D.height (D.upper i) i.val t₀ t₁ y ∧
      |y t₀| < 1 / 15 ∧ y t₁ < -1 ∧
      IsCircleRotation F k (j₂ ∘ D.upper i) 1 ϑ ψ (1 / 2) ψ₀ ∧
      ∀ t ∈ Ioo t₀ t₁, y t ∈ Icc (-1) (-(1 / 15)) →
        ϑ t = -(1 / 4) - Complex.arg (D.direction 0) / (2 * π) + m + (b (y t) - π / 2) / (2 * π) ∧
          ψ t = 1 / 4 + m' := by
  obtain ⟨t₀, t₁, y, hy, h₀, h₁⟩ := (D.exists_isPassage i).2
  obtain ⟨ϑ, ψ, ψ₀, hc⟩ := D.upper_rotation i
  obtain ⟨m, m', hm⟩ := D.exists_rotation_eq hc hy (a := -1) (b := -(1 / 15)) fun s hs => by
    have h := add_mul_I_mem_movedPart i (s := s)
      (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2])
      (abs_le.2 ⟨hs.1, by linarith [hs.2]⟩)
    exact_mod_cast h
  have h₁' : 1 < |y t₁| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hc' := H.isTurn.isCircleRotation H.pos H.lt hc hy (b := b)
    (fun h => by
      have := (abs_of_add_mul_I_mem_movedPart (j := i) (s := y t₀) (by exact_mod_cast h)).1
      linarith)
    (fun h => by
      have := (abs_of_add_mul_I_mem_movedPart (j := i) (s := y t₁) (by exact_mod_cast h)).2
      linarith) hb (by exact_mod_cast hb') (hb₀ _ h₀) (hb₁ _ h₁')
  refine ⟨t₀, t₁, y, fun t => ϑ t + (b (y (projIcc t₀ t₁ hy.lt.le t)) - π / 2) / (2 * π), ψ, ψ₀, m,
    m', hy, h₀, h₁, ?_, fun t ht hyt => ⟨?_, (hm t ht hyt).2⟩⟩
  · have hL := H.isLevelGluing
    exact isCircleRotation_comp (U := {y | -(ε / 2) < D.level y})
      (isOpen_lt continuous_const D.contMDiff_level.continuous) hL.isLocalDiffeomorphAt_snd
      H.frame_snd hL.contMDiff hL.apply_snd
      (fun z => (neg_neg_of_pos (half_pos H.pos)).trans_eq (D.level_upper i z).symm) hc'
  · dsimp only
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht), (hm t ht hyt).1]

/-- The glued manifold has the slab about the page `0` of the lower half. -/
theorem IsTurnedGluing.isSlabChart (H : D.IsTurnedGluing Ψ ε G N j₁ j₂ k F) :
    IsSlabChart N k D.region (ε / 2) (j₁ ∘ D.slabChart) := by
  have hL := H.isLevelGluing
  have hpos := H.pos
  have hlt := H.lt
  have hQ : ∀ x ∈ slabBox D.region (ε / 2), x ∈ slabBox D.region D.height := fun x hx =>
    ⟨hx.1, hx.2.trans (by linarith)⟩
  have hlev : ∀ x ∈ slabBox D.region (ε / 2), D.level (D.slabChart x) < ε / 2 := fun x hx => by
    rw [D.isSlabChart.apply_eq x (hQ x hx)]
    exact (abs_lt.1 hx.2).2
  refine ⟨D.isSlabChart.isOpen, fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · exact (hL.apply_fst _ (hlev x hx)).trans (D.isSlabChart.apply_eq x (hQ x hx))
  · exact D.isSlabChart.injOn (hQ x hx) (hQ y hy) (hL.injOn_fst (hlev x hx) (hlev y hy) hxy)
  · exact (D.isSlabChart.isLocalDiffeomorphAt x (hQ x hx)).comp _ _
      (hL.isLocalDiffeomorphAt_fst _ (hlev x hx))
  · exact (hL.preservesAt_fst _ (hlev x hx)).comp (D.isSlabChart.preservesAt x (hQ x hx))
      ((hL.isLocalDiffeomorphAt_fst _ (hlev x hx)).mdifferentiableAt (by simp))
      ((D.isSlabChart.isLocalDiffeomorphAt x (hQ x hx)).mdifferentiableAt (by simp))

/-- The upper circles run along the images of the lines below the slots. -/
theorem IsTurnedGluing.upper_eq (H : D.IsTurnedGluing Ψ ε G N j₁ j₂ k F) {j : Fin n} {t₀ t₁ : ℝ}
    {b : ℝ → ℝ}
    (hb : IsPassage D.slabChart D.region (movedPart n) D.height (D.upper j) j.val t₀ t₁ b) {t : ℝ}
    (ht : t ∈ Icc t₀ t₁) : (j₂ ∘ D.upper j) (Circle.exp t) =
      (j₁ ∘ D.slabChart) (spaceCoord.symm (Ψ.toFun 1 (j.val + b t * I), 0)) := by
  have h1 : |D.level (D.upper j (Circle.exp t))| < ε / 2 := by
    rw [D.level_upper, abs_zero]
    exact half_pos H.pos
  have h2 : spaceCoord.symm (((j.val : ℝ) : ℂ) + b t * I, (0 : ℝ)) ∈ slabBox D.region D.height :=
    ⟨hb.mem t ht, lt_of_eq_of_lt abs_zero D.height_pos⟩
  refine (H.isLevelGluing.snd_eq _ h1).trans (congrArg j₁ ?_)
  rw [hb.apply_eq t ht]
  refine (D.isSlabChart.slabTwist_apply _ h2).trans ?_
  rw [planeMap, ContinuousLinearEquiv.apply_symm_apply]
  norm_cast

/-- A lower circle and an upper circle cross where the image of the line below the slot crosses the
line above the slot. -/
theorem IsTurnedGluing.exists_isHeegaardCrossing (H : D.IsTurnedGluing Ψ ε G N j₁ j₂ k F)
    {i j : Fin n} {s₀ s₁ t₀ t₁ : ℝ} {a b : ℝ → ℝ}
    (ha : IsPassage D.slabChart D.region (movedPart n) D.height (D.lower i) i.val s₀ s₁ a)
    (hb : IsPassage D.slabChart D.region (movedPart n) D.height (D.upper j) j.val t₀ t₁ b)
    {s t : ℝ} (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁)
    (hst : Ψ.toFun 1 (j.val + b t * I) = i.val + a s * I)
    (hre : (deriv (fun r : ℝ => Ψ.toFun 1 (j.val + r * I)) (b t)).re ≠ 0) :
    ∃ σ : ℤˣ, Manifold3.IsHeegaardCrossing N.orientation {q | k q ≤ 0} {q | 0 ≤ k q}
      (j₁ ∘ D.lower i) (j₂ ∘ D.upper j) (Circle.exp s) (Circle.exp t) σ := by
  have hline : ∀ (x : ℝ) {c : ℝ → ℝ}, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun r => (x + c r * I : ℂ) :=
    fun x c hc => contDiff_const.add ((Complex.ofRealCLM.contDiff.comp hc).mul contDiff_const)
  have hφ := Ψ.contDiff_toFun_apply 1
  refine H.isSlabChart.exists_isHeegaardCrossing (half_pos H.pos)
    (H.isLevelGluing.isHeegaardDiagram D.contMDiff_level.continuous (half_pos H.pos)
      D.isHeegaardDiagram) (a := fun r => i.val + a r * I)
    (b := fun r => Ψ.toFun 1 (j.val + b r * I)) (by exact_mod_cast hline i.val ha.contDiff)
    (hφ.comp (by exact_mod_cast hline j.val hb.contDiff)) ?_ ?_ hst.symm
    (by exact_mod_cast ha.mem s (Ioo_subset_Icc_self hs)) (fun r => by simp) ?_ ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact_mod_cast congrArg j₁ (ha.apply_eq r (Ioo_subset_Icc_self hr))
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact H.upper_eq hb (Ioo_subset_Icc_self hr)
  · have h1 : HasDerivAt (fun r : ℝ => (i.val + a r * I : ℂ)) (deriv a s * I) s :=
      ((((ha.contDiff.differentiable (by simp)) s).hasDerivAt.ofReal_comp).mul_const I).const_add _
    rw [h1.deriv]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (ha.deriv_neg s (Ioo_subset_Icc_self hs)).ne)
      Complex.I_ne_zero
  · have h1 : DifferentiableAt ℝ (fun r : ℝ => Ψ.toFun 1 (j.val + r * I)) (b t) :=
      ((hφ.comp (by exact_mod_cast hline j.val contDiff_id)).differentiable (by simp)) _
    have h2 : HasDerivAt (fun r : ℝ => Ψ.toFun 1 (j.val + b r * I))
        (deriv b t • deriv (fun r : ℝ => Ψ.toFun 1 (j.val + r * I)) (b t)) t :=
      h1.hasDerivAt.scomp t ((hb.contDiff.differentiable (by simp)) t).hasDerivAt
    rw [h2.deriv, Complex.smul_re]
    exact smul_ne_zero (hb.deriv_neg t (Ioo_subset_Icc_self ht)).ne hre

/-- The circles cross at a right angle if the image of the line below the slot is horizontal
there. -/
theorem IsTurnedGluing.inner_frameVelocity (H : D.IsTurnedGluing Ψ ε G N j₁ j₂ k F)
    {i j : Fin n} {s₀ s₁ t₀ t₁ : ℝ} {a b : ℝ → ℝ}
    (ha : IsPassage D.slabChart D.region (movedPart n) D.height (D.lower i) i.val s₀ s₁ a)
    (hb : IsPassage D.slabChart D.region (movedPart n) D.height (D.upper j) j.val t₀ t₁ b)
    {s t : ℝ} (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁)
    (hsK : (i.val + a s * I : ℂ) ∈ movedPart n) (htK : (j.val + b t * I : ℂ) ∈ movedPart n)
    (him : (deriv (fun r : ℝ => Ψ.toFun 1 (j.val + r * I)) (b t)).im = 0) :
    inner ℝ (frameVelocity F (j₁ ∘ D.lower i) s) (frameVelocity F (j₂ ∘ D.upper j) t) = 0 := by
  have hL := H.isLevelGluing
  obtain ⟨_, _, _, hc, -⟩ := D.lower_rotation i
  obtain ⟨_, _, _, hc', -⟩ := D.upper_rotation j
  have h1 : frameVelocity F (j₁ ∘ D.lower i) s = frameVelocity D.frame (D.lower i) s :=
    frameVelocity_comp (U := {y | D.level y < ε / 2}) hL.isLocalDiffeomorphAt_fst H.frame_fst hc
      ((D.level_lower i _).trans_lt (half_pos H.pos))
  have h2 : frameVelocity F (j₂ ∘ D.upper j) t =
      frameVelocity (fun y => (G y).trans (D.frame y)) (D.upper j) t :=
    frameVelocity_comp (U := {y | -(ε / 2) < D.level y}) hL.isLocalDiffeomorphAt_snd H.frame_snd hc'
      ((neg_neg_of_pos (half_pos H.pos)).trans_eq (D.level_upper j _).symm)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, deriv (fun r : ℝ => Ψ.toFun 1 (j.val + r * I)) (b t) = r :=
    ⟨_, Complex.ext rfl him⟩
  rw [h1, h2, D.frameVelocity_of_isPassage ha hs (by exact_mod_cast hsK),
    H.isTurn.frameVelocity_of_isPassage H.pos hb ht (by exact_mod_cast htK)]
  push_cast
  rw [hr]
  set d := (D.direction 0)⁻¹
  have h3 : ∀ z w : ℂ, inner ℝ (spaceCoord.symm (z, (0 : ℝ))) (spaceCoord.symm (w, (0 : ℝ))) =
      z.re * w.re + z.im * w.im := fun z w => by
    simp [spaceCoord_symm_apply, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  rw [h3]
  simp
  ring

/-- The common points of a lower and an upper circle are crossings of the arcs. -/
theorem IsTurnedGluing.exists_of_eq (H : D.IsTurnedGluing Ψ ε G N j₁ j₂ k F)
    {i j : Fin n} {s₀ s₁ t₀ t₁ : ℝ} {a b : ℝ → ℝ}
    (ha : IsPassage D.slabChart D.region (movedPart n) D.height (D.lower i) i.val s₀ s₁ a)
    (hb : IsPassage D.slabChart D.region (movedPart n) D.height (D.upper j) j.val t₀ t₁ b)
    {z w : Circle} (hzw : (j₁ ∘ D.lower i) z = (j₂ ∘ D.upper j) w) :
    ∃ s ∈ Icc s₀ s₁, ∃ t ∈ Icc t₀ t₁, Circle.exp s = z ∧ (i.val + a s * I : ℂ) ∈ movedPart n ∧
      (j.val + b t * I : ℂ) ∈ movedPart n ∧ Ψ.toFun 1 (j.val + b t * I) = i.val + a s * I := by
  have hoff : ∀ p ∉ movedPart n, Ψ.toFun 1 p = p := fun p hp => Ψ.toFun_one_of_notMem hp
  have hinj : Function.Injective (Ψ.toFun 1) := Function.LeftInverse.injective (Ψ.inv_toFun 1)
  have h1 : |D.level (D.upper j w)| < ε / 2 := by
    rw [D.level_upper, abs_zero]
    exact half_pos H.pos
  have h2 : D.level (D.twist Ψ (D.upper j w)) = D.level (D.upper j w) :=
    (D.isSlabMap_twist Ψ (d := ε / 2) (by linarith [H.lt, H.pos])).apply_eq _ h1
  have h3 : D.lower i z = D.twist Ψ (D.upper j w) :=
    H.isLevelGluing.injOn_fst ((D.level_lower i z).trans_lt (half_pos H.pos))
      ((h2.trans (D.level_upper j w)).trans_lt (half_pos H.pos))
        (hzw.trans (H.isLevelGluing.snd_eq _ h1))
  by_cases hK : D.upper j w ∈ D.slabChart '' slabBox (movedPart n) D.height
  · obtain ⟨p, hp, hpw⟩ := hK
    obtain ⟨t, ht, -, hpt⟩ := hb.exists_of_eq D.isSlabChart.injOn D.movedPart_subset D.height_pos hp
      hpw.symm
    rw [← hpw] at h3
    have h4 : D.twist Ψ (D.slabChart p) = D.slabChart (planeMap (Ψ.toFun 1) p) :=
      D.isSlabChart.slabTwist_apply _ ⟨D.movedPart_subset hp.1, hp.2⟩
    have h5 : planeMap (Ψ.toFun 1) p ∈ slabBox (movedPart n) D.height :=
      ⟨by rw [spaceCoord_planeMap]; exact mem_of_eq_off subset_rfl hinj hoff hp.1, hp.2⟩
    obtain ⟨s, hs, hsz, hps⟩ := ha.exists_of_eq D.isSlabChart.injOn D.movedPart_subset D.height_pos
      h5 (h3.trans h4)
    have h6 := hp.1
    have h7 := h5.1
    rw [hpt] at h6
    rw [hps] at h7
    rw [spaceCoord_planeMap, hpt] at hps
    refine ⟨s, hs, t, ht, hsz, by exact_mod_cast h7, by exact_mod_cast h6, ?_⟩
    exact_mod_cast congrArg Prod.fst hps
  · exact absurd (h3.trans (D.isSlabChart.slabTwist_of_notMem hoff hK)) (D.disjoint i j z w)

end TrivialBookDiagram

end FurtherProofs.KuperbergHennings
