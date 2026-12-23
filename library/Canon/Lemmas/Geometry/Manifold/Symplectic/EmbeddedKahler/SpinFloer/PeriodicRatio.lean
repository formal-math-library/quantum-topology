/-
Strips from a common point of two simply connected submanifolds to itself, with spin frames.
-/
import Canon.Lemmas.FloerApplications.Signs.Moving.EndFields
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.Regauge
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.SplicedFrame
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Edges
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.StripGauge
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.ConstantBoundary
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SimplyConnected

/-!
# Strips from a common point to itself

Between simply connected submanifolds every class of strips from a common point to itself contains
the constant strip with a sphere spliced in.  The frame that turns at the point is a spin frame
along both, and the operators are the same.  So there a system of orientations agrees with the
signs of the normal forms.

## Main results

* `SpinFloer.isSpinFrame_one`: strips that stand still outside a disc.
* `SpinFloer.exists_periodic`: the strip with a sphere.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SeidelSmith
open FarFloer.Signs (lead_complexPath_eq)
open SeidelSmith.StripIndex (IsEndBasis IsPhasedPair)
open scoped Manifold ContDiff

noncomputable section

namespace SpinFloer

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {T₀ T₁ : Set M} {A₀ : SpinSubmanifold d T₀}
  {A₁ : SpinSubmanifold d T₁} (c : Caps A₀ A₁) {x : ↥(T₀ ∩ T₁)} {r : StripRep d M}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)}

/-- A complex linear frame that turns at the common point `x` on the edges and beyond some time is
a spin frame. -/
theorem isSpinFrame_one (hI : ∀ p ∈ strip, Commute (r.frame p) (Gauge.mulI d)) {R : ℝ}
    (hout : ∀ p : ℝ × ℝ, p.1 = 0 ∨ p.1 = 1 ∨ R ≤ |p.2| →
      r.map p = x ∧ r.frame p = c.base x * TR.endRotation (c.angle x) p.1) :
    IsSpinFrame c r x x 0 fun _ => 1 := by
  have hend (σ : ℤˣ) : ConvergesAtEnd (fun p => r.frameInChart (x : M) p * 1)
      (fun s => c.base x * TR.endRotation (c.angle x) s) σ := by
    refine ((EndLimit.of_fst (contDiffOn_const.mul (contDiffOn_rotation (c.angle x))) σ).congr
      (T₀ := R) fun p _ hp => ?_).convergesAtEnd
    have hσ : ((σ : ℤ) : ℝ) * p.2 ≤ |p.2| := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa using le_abs_self p.2
      · simpa using neg_le_abs p.2
    obtain ⟨e, e'⟩ := hout p (Or.inr (Or.inr (hp.trans hσ)))
    show chartDeriv (x : M) (r.map p) * r.frame p * 1 = _
    rw [e, e', chartDeriv_self, mul_one, one_mul]
  refine ⟨contDiffOn_const, fun _ _ => Function.bijective_id, fun p hp v =>
    DFunLike.congr_fun (hI p hp).eq v, ?_, ?_, hend (-1), (shiftEnd_zero (c.angle x)).symm ▸ hend 1⟩
  · convert A₀.isSpinEdge_refl (c.fst x) using 1
    · exact funext fun t => (hout (1, t) (by simp)).1.trans (c.incl_fst x).symm
    · funext t v
      rw [(hout (1, t) (by simp)).2, c.rotation]
      rfl
  · convert A₁.isSpinEdge_refl (c.snd x) using 1
    · exact funext fun t => (hout (0, t) (by simp)).1.trans (c.incl_snd x).symm
    · funext t v
      rw [(hout (0, t) (by simp)).2]
      simp

variable [T2Space M] {o : CoherentOrientation 𝒥 T₀ T₁}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- The strip that stands still at a common point, in the frame that turns there. -/
def still (x : ↥(T₀ ∩ T₁)) : StripRep d M :=
  frameRep (fun _ => (x : M)) (fun q => c.base x * TR.endRotation (c.angle x) q.1)
    fun _ => diagI (c.angle x)

/-- Over the constant class a system of orientations agrees with the signs of the normal forms. -/
theorem hasNormalRatio_still (h : IsStraightPair (d := d) T₀ T₁) (hJ : complexPath d M ∈ 𝒥)
    (hs : IsSignSystem fun _ _ => sgn)
    (hx : IsEndBasis (d := d) T₀ T₁ (x : M) (c.base x) (c.angle x)) :
    IsNormalStrip (Quot.mk _ ⟨_, isWhitneyDisk_const x.2⟩ : WhitneyClass T₀ T₁ (x : M) x)
        (c.angle x) (c.angle x) (still c x) ∧
      HasNormalRatio (x := x) (y := x) o sgn (Quot.mk _ ⟨_, isWhitneyDisk_const x.2⟩)
        (complexPath d M) (still c x) 1 := by
  set φ : WhitneyClass T₀ T₁ (x : M) x := Quot.mk _ ⟨_, isWhitneyDisk_const x.2⟩
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : M) (v : Fin d → ℂ),
      complexPath d M s q v = (Complex.I • v : Fin d → ℂ) := fun s _ => complexPath_apply s
  have hr : IsNormalStrip φ (c.angle x) (c.angle x) (still c x) :=
    ⟨h.isOver_const x.2 hx, fun p _ v =>
      DFunLike.congr_fun (hx.commute.mul_left (commute_endRotation (c.angle x) p.1)).eq v,
      isPotential_diagI _, hx.isGeneric, hx.isGeneric⟩
  obtain ⟨ε, hε⟩ := hr.exists_hasNormalRatio (o := o) hJ hi
    (hs.isModelSign _ _ hx.isGeneric hx.isGeneric)
  obtain ⟨T, hT⟩ := hε.glue (R := 0) hJ hi hs hr hr (fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩)
    (fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩)
    (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun _ _ => rfl) hε
  have h1 : juxtapose φ φ = φ :=
    congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun p => ite_self _))
  have h2 := (hT T le_rfl).2
  rw [glue_self_of_static fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, h1, Int.units_mul_self] at h2
  exact ⟨hr, h2⟩

/-- **Over every class from a common point to itself** there is a strip with a spin frame at which a
system of orientations agrees with the signs of the normal forms. -/
theorem exists_periodic [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [SimplyConnectedSpace T₀]
    [SimplyConnectedSpace T₁] (h : IsStraightPair (d := d) T₀ T₁)
    {ν : M → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {g₀ g₁ : M → ℝ} (hν : IsPhasedPair ν T₀ T₁ g₀ g₁)
    (hJ : complexPath d M ∈ 𝒥) (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexPath d M))
    (hs : IsSignSystem fun _ _ => sgn)
    (hx : ∃ B θ, IsEndBasis (d := d) T₀ T₁ (x : M) B θ) (φ : WhitneyClass T₀ T₁ (x : M) x) :
    ∃ r : StripRep d M, IsNormalStrip φ (c.angle x) (c.angle x) r ∧
      IsSpinFrame c r x x 0 (fun _ => 1) ∧ (r.potential = fun _ => diagI (c.angle x)) ∧
      HasNormalRatio o sgn φ (complexPath d M) r 1 := by
  have hx' : IsEndBasis (d := d) T₀ T₁ (x : M) (c.base x) (c.angle x) :=
    shiftEnd_zero (c.angle x) ▸ c.isEndBasis x hx 0
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : M) (v : Fin d → ℂ),
      complexPath d M s q v = (Complex.I • v : Fin d → ℂ) := fun s _ => complexPath_apply s
  obtain ⟨h₀, hε⟩ := hasNormalRatio_still c (o := o) h hJ hs hx'
  obtain ⟨w, hw, hwx, rfl⟩ := exists_eq_mk_of_simplyConnected x.2 φ
  rcases eq_or_ne d 0 with rfl | hd
  · have := ChartedSpace.discreteTopology (Fin 0 → ℂ) M
    have hconst : w = ContinuousMap.const _ (x : M) := ContinuousMap.ext fun z =>
      ((Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected).constant
        w.continuous).trans (hwx ⟨1, by simp⟩ (by simp))
    subst hconst
    exact ⟨still c x, h₀, isSpinFrame_one c (R := 0) (fun p hp => ContinuousLinearMap.ext
      fun v => h₀.map_smul_I p hp v) fun _ _ => ⟨rfl, rfl⟩, rfl, hε⟩
  have : NeZero d := ⟨hd⟩
  obtain ⟨r, hr, hc, S, c₀, ρ, hS, hout⟩ := h.exists_isSpliced hν x.2 hx' hw hwx
  have hfar (p : ℝ × ℝ) (hp : p.1 = 0 ∨ p.1 = 1 ∨ |c₀.2| + ρ ≤ |p.2|) :
      ρ ≤ StripRep.distFrom c₀ p := by
    by_contra! hlt
    obtain ⟨h1, -⟩ := hS.2.1 p hlt.le
    rcases hp with hp | hp | hp
    · exact absurd h1.1 (by simp [hp])
    · exact absurd h1.2 (by simp [hp])
    · have h2 := (Complex.abs_im_le_norm _).trans_lt hlt
      simp at h2
      linarith [abs_sub_abs_le_abs_sub p.2 c₀.2]
  have hF : IsSpinFrame c r x x 0 fun _ => 1 :=
    isSpinFrame_one c (fun p _ => hc p) fun p hp => hout p (hfar p hp)
  have hn : IsNormalStrip (Quot.mk _ ⟨w, hw⟩ : WhitneyClass T₀ T₁ (x : M) x) (c.angle x) (c.angle x)
      (r.map, r.frame, r.coframe, fun _ => diagI (c.angle x)) := by
    have hG := hF.isStripGauge hr
    rw [shiftEnd_zero] at hG
    refine isNormalStrip_of_gauge hr hG hx' hx' (fun p _ => ⟨rfl, ?_, ?_⟩) (isPotential_diagI _)
    · exact (mul_one _).symm
    · rw [Ring.inverse_one, one_mul]
      rfl
  refine ⟨_, hn, ⟨hF.1, hF.2, hF.3, hF.4, hF.5, hF.6, hF.7⟩, rfl, fun f hf => ?_⟩
  exact (sign_eq_of_isSpliced o hJ hI h₀.isOver hn.isOver
    (fun p hp => lead_complexPath_eq (h₀.isOver.2.1 p hp).2 (h₀.map_smul_I p hp))
    (fun p hp => lead_complexPath_eq (hn.isOver.2.1 p hp).2 (hn.map_smul_I p hp)) (fun _ _ => rfl) hS
    (fun p _ hp => hout p hp) (h₀.isFraming hi hf)).trans (hε f hf)

end SpinFloer
