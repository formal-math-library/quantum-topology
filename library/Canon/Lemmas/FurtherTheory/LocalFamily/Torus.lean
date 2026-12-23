/-
Local universal families of one-pointed tori.
-/
import Canon.Lemmas.FurtherTheory.LocalFamily.Transition
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Counts
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.TorusBallFamily

/-!
# Local universal families in `M̄_{1,1}`

Tori with a point whose moduli are near a generic one form a local universal family, in which every
curve has two automorphisms.  The square torus has more automorphisms than its neighbours, so it
is the centre of no local universal family.

## Main results

* `exists_isLocalFamily_tori`: such families exist.
* `not_isLocalFamily_squareTorus`: none is centred at the square torus.
-/

open Set Metric Filter Topology Function
open StableMappingClass StableMappingClass.Moduli StableMappingClass.Recon
open scoped ContDiff

noncomputable section

namespace FurtherTheory

open StableNodalCurve (IsBallFamily IsLocalFamily)

/-- The automorphisms of a torus with a point at the origin are the multiplications of its
periods. -/
theorem automorphismCount_torus {τ : ℂ} {C : StableNodalCurve 1 1}
    (hC : IsPointedTorus τ ![0] C) :
    C.automorphismCount = {c : ℂ | MapsPeriods c τ τ}.ncard := by
  rw [hC.automorphismCount_eq (i := 0) rfl, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun c =>
    and_iff_left fun j => by fin_cases j; simpa using isPeriod_zero τ)

/-- A generic torus with a point has two automorphisms. -/
theorem automorphismCount_generic {τ : ℂ} (h₀ : 0 < τ.im) (hgen : IsGenericModulus τ)
    {C : StableNodalCurve 1 1} (hC : IsPointedTorus τ ![0] C) : C.automorphismCount = 2 := by
  rw [automorphismCount_torus hC, setOf_mapsPeriods_eq h₀ hgen,
    ncard_pair (by norm_num : (1 : ℂ) ≠ -1)]

/-- The charts at all points of `M̄_{1,1}` lift families. -/
theorem exists_chart_one_one (x : StableNodalCurve.Moduli 1 1) :
    ∃ c : OrbifoldChart 1 (StableNodalCurve.Moduli 1 1), x ∈ c.target ∧ LiftsFamilies c := by
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨c, hc0, -, -, hlift, -⟩ := exists_orbifoldChart (g := 1) (n := 1) (by norm_num) C
  exact ⟨c, ⟨0, c.zero_mem, hc0⟩, hlift⟩

/-- **Tori near a generic one form a local universal family with two automorphisms at every
point.** -/
theorem exists_isLocalFamily_tori {τ₀ : ℂ} (h₀ : 0 < τ₀.im) (hgen : IsGenericModulus τ₀) :
    ∃ φ C, IsLocalFamily (g := 1) (n := 1) 1 φ C ∧
      φ (ballCentre 1) = torusClass τ₀ ![0] ∧ ∀ b, (C b).automorphismCount = 2 := by
  obtain ⟨weight, chart, hatlas, -, hlift⟩ := exists_isOrbifoldAtlas_of (g := 1) (n := 1) (d := 1)
    (P := fun _ => True) fun C => (exists_orbifoldChart (g := 1) (n := 1) (by norm_num) C).imp
      fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, trivial⟩
  obtain ⟨ε, hε, hball⟩ := eventually_nhds_iff_ball.1
    (eventually_eq_of_torusClass_one h₀ hgen)
  set δ := min ε (τ₀.im) with hδ
  have hδ0 : 0 < δ := lt_min hε h₀
  set b₀ : Fin 1 → ℂ := fun _ => τ₀
  have hin : ∀ b ∈ ball b₀ δ, ‖b 0 - τ₀‖ < δ := fun b hb =>
    (norm_le_pi_norm (b - b₀) 0).trans_lt (mem_ball_iff_norm.1 hb)
  have him : ∀ b ∈ ball b₀ δ, 0 < (b 0).im := fun b hb => by
    have h1 := (abs_le.1 (Complex.abs_im_le_norm (b 0 - τ₀))).1
    have h2 := (hin b hb).trans_le (min_le_right _ _)
    rw [Complex.sub_im] at h1
    linarith
  have hinj : InjOn (fun b : Fin 1 → ℂ => torusClass (b 0) ![0]) (ball b₀ δ) :=
    fun x hx y hy hxy => funext fun j => by
      fin_cases j
      refine (hball (x 0, y 0) ?_ hxy).symm
      rw [← ball_prod_same]
      exact ⟨mem_ball_iff_norm.2 ((hin x hx).trans_le (min_le_left _ _)),
        mem_ball_iff_norm.2 ((hin y hy).trans_le (min_le_left _ _))⟩
  obtain ⟨hemb, -⟩ := exists_openEmbedding_torusClass (t := fun b : Fin 1 → ℂ => b 0)
    (p := fun _ => ![0]) hatlas (fun x => (hlift x).1) isOpen_ball
    (contDiff_apply ℂ ℂ (0 : Fin 1)).contDiffOn (fun _ => contDiffOn_const)
    (fun b hb => isAdmissibleTorus_one (him b hb)) hinj hδ0 (Subset.refl _)
  have hmem : ∀ b : Fin 1 → ℂ, b ∈ ball (0 : Fin 1 → ℂ) 1 →
      b₀ + (δ : ℂ) • b ∈ ball b₀ δ := fun b hb => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hδ0.le]
    exact mul_lt_of_lt_one_right hδ0 (mem_ball_zero_iff.1 hb)
  choose C hC using fun b : BallBase 1 =>
    (isAdmissibleTorus_one (x := 0) (him _ (hmem b b.2))).exists_isPointedTorus
  have hfam : IsLocalFamily (g := 1) (n := 1) 1
      (fun b : BallBase 1 => torusClass ((b₀ + (δ : ℂ) • b.1) 0) ![0]) C :=
    ⟨hemb, fun b => torusClass_eq (hC b),
      isBallFamily_of_tori (τ := fun b => (b₀ + (δ : ℂ) • b) 0) (a := fun j _ => ![0] j)
        (((contDiff_apply ℂ ℂ (0 : Fin 1)).comp
          (contDiff_const.add (contDiff_id.const_smul (δ : ℂ)))).contDiffOn)
        (fun b hb => him _ (hmem b hb)) (fun _ => contDiffOn_const) hC⟩
  refine ⟨_, C, hfam, by simp [b₀], fun b => ?_⟩
  have hcentre := hC (ballCentre 1)
  rw [show (b₀ + (δ : ℂ) • (ballCentre 1 : BallBase 1).1) 0 = τ₀ by simp [b₀]] at hcentre
  rw [IsLocalFamily.automorphismCount_eq (g := 1) (n := 1) hfam b (ballCentre 1)]
  exact automorphismCount_generic h₀ hgen hcentre

/-- The square torus has at least three automorphisms. -/
theorem automorphismCount_squareTorus_ne_two {C : StableNodalCurve 1 1}
    (hC : IsPointedTorus Complex.I ![0] C) : C.automorphismCount ≠ 2 := by
  rw [automorphismCount_torus hC]
  intro h
  have hI : MapsPeriods Complex.I Complex.I Complex.I := by
    refine ⟨Complex.I_ne_zero, fun z => ⟨?_, ?_⟩⟩
    · rintro ⟨m, k, hmk⟩
      refine ⟨k, -m, ?_⟩
      have : z = -Complex.I * (Complex.I * z) := by
        linear_combination z * Complex.I_mul_I
      rw [this, hmk]
      push_cast
      linear_combination -(k : ℂ) * Complex.I_mul_I
    · rintro ⟨m, k, rfl⟩
      exact ⟨-k, m, by push_cast; linear_combination (k : ℂ) * Complex.I_mul_I⟩
  obtain ⟨a, b, -, hs⟩ := ncard_eq_two.1 h
  have h1 : (1 : ℂ) ∈ ({a, b} : Set ℂ) := hs ▸ mapsPeriods_one _
  have h2 : (-1 : ℂ) ∈ ({a, b} : Set ℂ) := hs ▸ mapsPeriods_neg_one _
  have h3 : Complex.I ∈ ({a, b} : Set ℂ) := hs ▸ hI
  simp only [mem_insert_iff, mem_singleton_iff] at h1 h2 h3
  have e12 : (1 : ℂ) ≠ -1 := by norm_num
  have e13 : (1 : ℂ) ≠ Complex.I := fun e => by simpa using congrArg Complex.im e
  have e23 : (-1 : ℂ) ≠ Complex.I := fun e => by simpa using congrArg Complex.im e
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    first
    | exact e12 (h1.trans h2.symm)
    | exact e13 (h1.trans h3.symm)
    | exact e23 (h2.trans h3.symm)

/-- **No local universal family is centred at the square torus**, whose automorphisms move the
parameters. -/
theorem not_isLocalFamily_squareTorus {φ : BallBase 1 → StableNodalCurve.Moduli 1 1}
    {C : BallBase 1 → StableNodalCurve 1 1} (h : IsLocalFamily (g := 1) (n := 1) 1 φ C) :
    φ (ballCentre 1) ≠ torusClass Complex.I ![0] := fun hcentre => by
  have hcont := continuousOn_torusClass (t := fun b : Fin 1 → ℂ => b 0) (p := fun _ => ![0])
    exists_chart_one_one
    (show IsOpen {b : Fin 1 → ℂ | 0 < (b 0).im} from
      isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply 0)))
    (contDiff_apply ℂ ℂ (0 : Fin 1)).contDiffOn (fun _ => contDiffOn_const)
    fun b hb => isAdmissibleTorus_one hb
  have hat : ContinuousAt (fun b : Fin 1 → ℂ => torusClass (b 0) ![0]) (fun _ => Complex.I) :=
    hcont.continuousAt ((isOpen_lt continuous_const
      (Complex.continuous_im.comp (continuous_apply 0))).mem_nhds (by simp))
  have hev : ∀ᶠ τ in 𝓝 Complex.I, torusClass τ ![0] ∈ range φ ∧ 0 < τ.im := by
    have h1 : ∀ᶠ τ in 𝓝 Complex.I, torusClass τ ![0] ∈ range φ :=
      (hat.comp (f := fun τ : ℂ => fun _ : Fin 1 => τ) (x := Complex.I)
        (continuous_pi fun _ => continuous_id).continuousAt).eventually
        (h.1.isOpen_range.mem_nhds ⟨_, hcentre⟩)
    have h2 : ∀ᶠ τ in 𝓝 Complex.I, 0 < τ.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simp)
    exact h1.and h2
  obtain ⟨U, hUsub, hU, hIU⟩ := _root_.mem_nhds_iff.1 hev
  obtain ⟨τ, hτU, hgen⟩ := dense_isGenericModulus.inter_open_nonempty U hU ⟨_, hIU⟩
  obtain ⟨⟨b, hb⟩, him⟩ := hUsub hτU
  obtain ⟨D, hD⟩ := (isAdmissibleTorus_one (x := 0) him).exists_isPointedTorus
  obtain ⟨Q, hQ⟩ :=
    (isAdmissibleTorus_one (x := 0) (τ := Complex.I) (by simp)).exists_isPointedTorus
  refine automorphismCount_squareTorus_ne_two hQ ?_
  rw [← automorphismCount_eq_of_mk_eq (h.2.2.1 (ballCentre 1)) hQ.1
      ((h.2.1 _).symm.trans (hcentre.trans (torusClass_eq hQ))),
    IsLocalFamily.automorphismCount_eq (g := 1) (n := 1) h (ballCentre 1) b,
    automorphismCount_eq_of_mk_eq (h.2.2.1 b) hD.1
      ((h.2.1 _).symm.trans (hb.trans (torusClass_eq hD)))]
  exact automorphismCount_generic him hgen hD

end FurtherTheory
