/-
The calculus of signs of framed problems with one end.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ChangeHomotopy
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FrameSections
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PathSign

/-!
# Signs of problems with one end

A framed Cauchy-Riemann problem on the half plane that is the operator `top` far out has exactly one
sign against it, whichever change of frame is used.  The sign is constant in families, it changes
with the framing by the relative sign, and the signs against two operators with the same end
multiply.

## Main definitions

* `KnotContact.EndProblem.HasSignIn`: the sign in a given frame.

## Main results

* `KnotContact.EndProblem.existsUnique_hasSign`: the sign exists and is unique.
* `KnotContact.EndProblem.HasSign.of_family`: it is constant in families.
* `KnotContact.EndProblem.HasSign.of_eq_operator`: two framings of one operator.
* `KnotContact.EndProblem.hasSign_self`, `KnotContact.EndProblem.HasSign.trans`: change of the
  operator at infinity.
-/

open Set SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A form does not depend on the parameter. -/
theorem isContinuousForm_const {q : (ℂ → Vec) → ℝ} (hq : q ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) :
    IsContinuousForm fun _ => q := by
  obtain ⟨N, z, l, hz, h⟩ := mem_discForms_iff.1 hq
  exact ⟨N, fun k _ => z k, fun k _ => l k,
    fun k => ⟨continuous_const, continuous_const, fun _ => hz k⟩, fun _ => h⟩

/-- Forms in a continuous family of frames. -/
theorem IsContinuousForm.comp_frame {q : ℝ → (ℂ → Vec) → ℝ} (hq : IsContinuousForm q)
    {Φ : ℝ → ℂ → Vec →L[ℂ] Vec}
    (hΦ : ContinuousOn (fun x : ℝ × ℂ => Φ x.1 x.2) (univ ×ˢ upperHalf)) :
    IsContinuousForm fun t ξ => q t fun z => Φ t z (ξ z) := by
  obtain ⟨N, z, l, hz, h⟩ := hq
  refine ⟨N, z, fun k t => (l k t).comp ((Φ t (z k t)).restrictScalars ℝ), fun k =>
    ⟨(hz k).1, (hz k).2.1.clm_comp ((ContinuousLinearMap.continuous_restrictScalars ℝ).comp
      (hΦ.comp_continuous (continuous_id.prodMk (hz k).1) fun t => ⟨mem_univ _, (hz k).2.2 t⟩)),
      (hz k).2.2⟩, fun t ξ => ?_⟩
  simp [h]

/-- The operator depends only on the term of order zero on the half plane. -/
theorem dbarOperator_eq_of_forall {B B' : ℂ → Vec →L[ℝ] Vec} (h : ∀ z ∈ upperHalf, B z = B' z) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) B = dbarOperator Fin.elim0 B' := by
  funext ξ z
  by_cases hz : z ∈ puncturedHalf (Fin.elim0 : Fin 0 → ℝ)
  · simp only [dbarOperator, if_pos hz, h z hz.1]
  · simp only [dbarOperator, if_neg hz]

/-- A complex linear map that fixes a totally real frame is the identity. -/
theorem eq_id_of_frame {A : Vec →L[ℂ] Vec} {f : (Fin 3 → ℝ) →L[ℝ] Vec}
    (hf : LinearIndependent ℂ fun i => f (Pi.single i 1)) (h : ∀ v, A (f v) = f v) :
    A = .id ℂ Vec := by
  refine ContinuousLinearMap.coe_injective
    ((basisOfLinearIndependentOfCardEqFinrank hf (by simp)).ext fun i => ?_)
  simp [h]

namespace EndProblem

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P P' : EndProblem}
  {top top' : EndOperator} {r : Vec} {σ τ : ℤˣ} {Φ Φ' : ℂ → Vec →L[ℂ] Vec} {s s' : ℤ}

/-- The added unknowns and equations in the frame `Φ`. -/
def gaugedBorder (P : EndProblem) (Φ : ℂ → Vec →L[ℂ] Vec) : Border (ℂ → Vec) (ℂ → Vec) :=
  ⟨P.unknowns, P.equations, fun j z => (Φ z).inverse (P.image j z),
    fun ξ i => P.form i fun z => Φ z (ξ z), 0⟩

/-- In the frame `Φ` the problem has the sign `s`. -/
def HasSignIn (P : EndProblem) (top : EndOperator) (r : Vec) (Φ : ℂ → Vec →L[ℂ] Vec) (s : ℤ) :
    Prop :=
  top.Transports r (fun t z => (1 - t) • gaugePotential Φ P.potential z + t • top.potential z)
    (P.gaugedBorder Φ) top.toProblem.border s

/-- The sign is the one in all frames. -/
theorem hasSign_iff : P.HasSign top r σ ↔ (∃ Φ, P.IsGauge top Φ) ∧
    ∀ Φ, P.IsGauge top Φ → P.HasSignIn top r Φ σ :=
  Iff.rfl

/-- The borders of a framed problem see the half plane alone. -/
theorem IsFramed.border_congr (hf : P.IsFramed r) {A A' : ℂ → Vec → Vec}
    {Q Q' : (ℂ → Vec) → ℂ → Vec} (h : ∀ j, ∀ z ∈ upperHalf, A z (P.image j z) = A' z (P.image j z))
    (h0 : ∀ z, A z 0 = 0) (h0' : ∀ z, A' z 0 = 0) (hQ : ∀ ξ, ∀ z ∈ upperHalf, Q ξ z = Q' ξ z) :
    (⟨P.unknowns, P.equations, fun j z => A z (P.image j z), fun ξ i => P.form i (Q ξ), 0⟩ :
      Border (ℂ → Vec) (ℂ → Vec)) =
      ⟨P.unknowns, P.equations, fun j z => A' z (P.image j z), fun ξ i => P.form i (Q' ξ), 0⟩ := by
  refine congrArg₂ (fun ψ Q => (⟨P.unknowns, P.equations, ψ, Q, 0⟩ : Border (ℂ → Vec) (ℂ → Vec)))
    (funext₂ fun j z => ?_) (funext₂ fun ξ i => ?_)
  · by_cases hz : z ∈ upperHalf
    · exact h j z hz
    · have hi : P.image j z = 0 := (hf.1 j).1 z fun hz' => hz hz'.1
      rw [hi, h0, h0']
  · obtain ⟨N, z, l, hz, hq⟩ := mem_discForms_iff.1 (hf.2.1 i)
    exact (hq _).trans ((Finset.sum_congr rfl fun k _ => by rw [hQ _ _ (hz k)]).trans (hq _).symm)

/-- The sign depends only on the frame on the half plane. -/
theorem HasSignIn.congr (hf : P.IsFramed r) (h : ∀ z ∈ upperHalf, Φ z = Φ' z)
    (hs : P.HasSignIn top r Φ s) : P.HasSignIn top r Φ' s := by
  have e : P.gaugedBorder Φ = P.gaugedBorder Φ' :=
    hf.border_congr (A := fun z => (Φ z).inverse) (A' := fun z => (Φ' z).inverse)
      (fun j z hz => by rw [h z hz]) (fun z => map_zero _) (fun z => map_zero _)
      fun ξ z hz => by rw [h z hz]
  have e' : (fun t : ℝ => dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z =>
      (1 - t) • gaugePotential Φ P.potential z + t • top.potential z) = fun t =>
        dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z =>
          (1 - t) • gaugePotential Φ' P.potential z + t • top.potential z :=
    funext fun t => dbarOperator_eq_of_forall fun z hz => by rw [gaugePotential_congr _ h hz]
  rw [HasSignIn, EndOperator.Transports] at hs ⊢
  rwa [← e, ← e']

/-- **Families of framed problems** have the same sign at both ends, in a family of frames. -/
theorem HasSignIn.eq_of_family (R : EndRealisation top r W E) (htop : top.IsFramed r) {m n : ℕ}
    {F : ℝ → ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℝ → ℂ → Vec →L[ℝ] Vec} {ψ : ℝ → Fin m → ℂ → Vec}
    {q : ℝ → Fin n → (ℂ → Vec) → ℝ} {Φ : ℝ → ℂ → Vec →L[ℂ] Vec}
    (hover : ∀ t, IsOver ⟨F t, B t, m, ψ t, n, q t⟩ top)
    (hg : ∀ t, IsGauge ⟨F t, B t, m, ψ t, n, q t⟩ top (Φ t))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, IsFramed ⟨F t, B t, m, ψ t, n, q t⟩ r)
    (hΦ : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => Φ x.1 x.2) (univ ×ˢ upperHalf))
    (hB : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => B x.1 x.2) (univ ×ˢ upperHalf))
    (hψ : ∀ j, ContinuousOn (fun x : ℝ × ℂ => ψ x.1 j x.2) (univ ×ˢ upperHalf))
    (hq : ∀ i, IsContinuousForm fun t => q t i)
    (hfar : ∃ ρ : ℝ, ∀ t, ∀ z ∈ upperHalf, ρ ≤ ‖z‖ →
      Φ t z = .id ℂ Vec ∧ B t z = top.potential z ∧ ∀ j, ψ t j z = ψ 0 j z)
    (hs : HasSignIn ⟨F 0, B 0, m, ψ 0, n, q 0⟩ top r (Φ 0) s)
    (hs' : HasSignIn ⟨F 1, B 1, m, ψ 1, n, q 1⟩ top r (Φ 1) s') : s = s' := by
  obtain ⟨ρ, hρ⟩ := hfar
  have hb := fun t => (hg t).2.1
  have hsub : Icc (0 : ℝ) 1 ×ˢ upperHalf ⊆ univ ×ˢ upperHalf := prod_mono_left (subset_univ _)
  have hfam : top.IsFamily (Icc (0 : ℝ) 1) fun t => gaugePotential (Φ t) (B t) :=
    ⟨fun t _ => (hg t).gaugePotential_mem (hover t),
      (contDiffOn_gaugePotential hΦ hb hB).continuousOn.mono hsub, ρ + 1, fun t _ z hz h => by
        rw [gaugePotential_of_eventuallyEq hz, (hρ t z hz (by linarith)).2.1]
        have hz' : ∀ᶠ w in 𝓝[upperHalf] z, ρ < ‖w‖ := nhdsWithin_le_nhds
          (continuous_norm.continuousAt.eventually_const_lt (by linarith))
        filter_upwards [self_mem_nhdsWithin, hz'] with w hw hw'
        exact (hρ t w hw hw'.le).1⟩
  have hfr : ∀ t ∈ Icc (0 : ℝ) 1, top.Frames r (gaugedBorder ⟨F t, B t, m, ψ t, n, q t⟩ (Φ t))
      (gaugePotential (Φ t) (B t)) := fun t ht => (hf t ht).gauge (hg t)
  have h1 := hfam.transports_one R (ψ := fun t j z => (Φ t z).inverse (ψ t j z))
    (q := fun t i ξ => q t i fun z => Φ t z (ξ z))
    (fun j => ((contDiffOn_frame_inverse hΦ fun x hx => hb x.1 x.2 hx.2).continuousOn.clm_apply
      (hψ j)).mono hsub)
    ⟨ρ, fun t _ j z hz h => by rw [(hρ t z hz h).1, (hρ 0 z hz h).1, (hρ t z hz h).2.2]⟩
    (fun i => (hq i).comp_frame hΦ.continuousOn) hfr
  have := hfam.eq_mul R ⟨htop.2.2.1, 0, fun _ _ _ => rfl⟩ (hfr 0 (left_mem_Icc.2 zero_le_one))
    (hfr 1 (right_mem_Icc.2 zero_le_one)) htop.2.2.2 h1 hs' hs
  rwa [one_mul] at this

/-- All frames give the same sign. -/
theorem HasSignIn.unique (R : EndRealisation top r W E) (htop : top.IsFramed r)
    (hP : P.IsOver top) (hf : P.IsFramed r) (hΦ : P.IsGauge top Φ) (hΦ' : P.IsGauge top Φ')
    (hs : P.HasSignIn top r Φ s) (hs' : P.HasSignIn top r Φ' s') : s = s' := by
  have hi := fun z hz => isInvertible_of_bijective (hΦ.2.1 z hz)
  have hreal : ∀ s : ℝ, (s : ℂ) ∈ upperHalf := fun s => le_of_eq (Complex.ofReal_im s).symm
  obtain ⟨ρ₁, h₁⟩ := hΦ.2.2.1
  obtain ⟨ρ₃, h₃⟩ := hP.eq_top
  obtain ⟨N, hN, hNb, hN01, hNr, ρ₄, h₄⟩ := exists_homotopy_id
    (M := fun z => (Φ z).inverse.comp (Φ' z))
    (contDiffOn_comp (contDiffOn_frame_inverse hΦ.1 hΦ.2.1) hΦ'.1)
    (fun z hz => (hi z hz).inverse.bijective.comp (hΦ'.2.1 z hz))
    (fun s => eq_id_of_frame (htop.2.1 s) fun v => by
      rw [ContinuousLinearMap.comp_apply, ← hΦ'.2.2.2, hΦ.2.2.2,
        (hi _ (hreal s)).inverse_apply_self])
    (hΦ.2.2.1.inverse.comp hΦ'.2.2.1)
  have hfam : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => (Φ x.2).comp (N (x.1, x.2))) (univ ×ˢ upperHalf) :=
    contDiffOn_comp (hΦ.1.comp contDiff_snd.contDiffOn fun _ h => h.2) hN
  refine HasSignIn.eq_of_family R htop (F := fun _ => P.frame) (B := fun _ => P.potential)
    (ψ := fun _ => P.image) (q := fun _ => P.form) (Φ := fun t z => (Φ z).comp (N (t, z)))
    (fun _ => hP) (fun t => ⟨?_, fun z hz => (hΦ.2.1 z hz).comp (hNb t z hz), ?_, fun s v => ?_⟩)
    (fun _ _ => hf) hfam ?_ (fun j => ?_) (fun i => isContinuousForm_const (hf.2.1 i)) ?_
    (hs.congr hf fun z hz => ?_) (hs'.congr hf fun z hz => ?_)
  · exact hfam.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨mem_univ _, hz⟩
  · exact hΦ.2.2.1.comp ⟨ρ₄, h₄ t⟩
  · dsimp only
    rw [hNr, ContinuousLinearMap.comp_id]
    exact hΦ.2.2.2 s v
  · exact hP.contDiffOn_potential.comp contDiff_snd.contDiffOn fun _ h => h.2
  · exact (puncturedHalf_elim0 ▸ (hf.1 j).2.1).continuousOn.comp continuousOn_snd fun _ h => h.2
  · refine ⟨max (max ρ₁ ρ₄) ρ₃, fun t z hz h => ⟨?_, h₃.2 z hz ((le_max_right _ _).trans h),
      fun _ => rfl⟩⟩
    have h' := (le_max_left _ _).trans h
    rw [h₁ z hz ((le_max_left _ _).trans h'), h₄ t z hz ((le_max_right _ _).trans h')]
    simp
  · rw [(hN01 z hz).1, ContinuousLinearMap.comp_id]
  · rw [(hN01 z hz).2, ← ContinuousLinearMap.comp_assoc, (hi z hz).self_comp_inverse,
      ContinuousLinearMap.id_comp]

/-- In every frame a framed problem has a sign. -/
theorem exists_hasSignIn (R : EndRealisation top r W E) (htop : top.IsFramed r)
    (hP : P.IsOver top) (hf : P.IsFramed r) (hΦ : P.IsGauge top Φ) :
    ∃ σ : ℤˣ, P.HasSignIn top r Φ σ := by
  have hfam := ((EndOperator.isFamily_const (hΦ.gaugePotential_mem hP)).segment
    (EndOperator.isFamily_const ⟨htop.2.2.1, 0, fun _ _ _ => rfl⟩) (continuousOn_id' _) :
      top.IsFamily (Icc (0 : ℝ) 1) _)
  obtain ⟨s, hs⟩ := hfam.exists_transports R (P.gaugedBorder Φ) top.toProblem.border
  have h0 : top.Frames r (P.gaugedBorder Φ) (gaugePotential Φ P.potential) := hf.gauge hΦ
  have h1 : top.Frames r top.toProblem.border top.potential := htop.2.2.2
  have hu := hfam.isUnit R (by simpa only [EndOperator.segment_zero] using h0)
    (by simpa only [EndOperator.segment_one] using h1) hs
  exact ⟨hu.unit, by rwa [hu.unit_spec]⟩

/-- **The sign of a framed problem** exists and is unique. -/
theorem existsUnique_hasSign (R : EndRealisation top r W E) (htop : top.IsFramed r)
    (hP : P.IsOver top) (hf : P.IsFramed r) (hg : ∃ Φ, P.IsGauge top Φ) :
    ∃! σ : ℤˣ, P.HasSign top r σ := by
  obtain ⟨Φ, hΦ⟩ := hg
  obtain ⟨σ, hσ⟩ := exists_hasSignIn R htop hP hf hΦ
  refine ⟨σ, ⟨⟨Φ, hΦ⟩, fun Φ' hΦ' => ?_⟩, fun τ hτ =>
    Units.ext (HasSignIn.unique R htop hP hf hΦ hΦ (hτ.2 Φ hΦ) hσ)⟩
  obtain ⟨σ', hσ'⟩ := exists_hasSignIn R htop hP hf hΦ'
  rw [HasSignIn.unique R htop hP hf hΦ hΦ' hσ hσ']
  exact hσ'

/-- **Families.**  The sign is constant in a smooth family of framed problems. -/
theorem HasSign.of_family (R : EndRealisation top r W E) (htop : top.IsFramed r)
    {m n : ℕ} {F : ℝ → ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℝ → ℂ → Vec →L[ℝ] Vec}
    {ψ : ℝ → Fin m → ℂ → Vec} {q : ℝ → Fin n → (ℂ → Vec) → ℝ} {ρ : ℝ}
    (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 x.2)
    (hB : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => B x.1 x.2) (univ ×ˢ upperHalf))
    (hψ : ∀ j, ContinuousOn (fun x : ℝ × ℂ => ψ x.1 j x.2) (univ ×ˢ upperHalf))
    (hψfar : ∀ t j, ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → ψ t j z = 0)
    (hq : ∀ i, IsContinuousForm fun t => q t i)
    (hfar : ∀ t, (∀ s : ℝ, ρ ≤ |s| → F t s = top.frame s) ∧
      ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → B t z = top.potential z)
    (hr : ∀ t s, LinearIndependent ℂ fun i => F t s (Pi.single i 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, IsFramed ⟨F t, B t, m, ψ t, n, q t⟩ r)
    (h : HasSign ⟨F 0, B 0, m, ψ 0, n, q 0⟩ top r σ) :
    HasSign ⟨F 1, B 1, m, ψ 1, n, q 1⟩ top r σ := by
  obtain ⟨⟨Φ, hΦ⟩, hsign⟩ := h
  obtain ⟨ρ₁, h₁⟩ := hΦ.2.2.1
  obtain ⟨N, hN, hNb, hN0, hNF, ρ₂, h₂⟩ := exists_gauge_of_family hF hr
    fun t s hs => ((hfar t).1 s hs).trans ((hfar 0).1 s hs).symm
  have hover : ∀ t, IsOver ⟨F t, B t, m, ψ t, n, q t⟩ top := fun t =>
    ⟨hF.comp (contDiff_const.prodMk contDiff_id), hr t,
      hB.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨mem_univ _, hz⟩,
      ρ, hfar t⟩
  have hfam : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => (N (x.1, x.2)).comp (Φ x.2)) (univ ×ˢ upperHalf) :=
    contDiffOn_comp hN (hΦ.1.comp contDiff_snd.contDiffOn fun _ h => h.2)
  have hid : ∀ t, ∀ z ∈ upperHalf, max ρ₁ ρ₂ ≤ ‖z‖ → (N (t, z)).comp (Φ z) = .id ℂ Vec :=
    fun t z hz h => by
      rw [h₁ z hz ((le_max_left _ _).trans h), h₂ t z hz ((le_max_right _ _).trans h)]
      simp
  have hg : ∀ t, IsGauge ⟨F t, B t, m, ψ t, n, q t⟩ top fun z => (N (t, z)).comp (Φ z) := fun t =>
    ⟨hfam.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨mem_univ _, hz⟩,
      fun z hz => (hNb t z hz).comp (hΦ.2.1 z hz), ⟨_, hid t⟩, fun s v => by
        rw [ContinuousLinearMap.comp_apply, ← hΦ.2.2.2, hNF]⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨τ, hτ, -⟩ := existsUnique_hasSign R htop (hover 1) (hf 1 h1) ⟨_, hg 1⟩
  have := HasSignIn.eq_of_family R htop hover hg hf hfam hB hψ hq
    ⟨max (max ρ₁ ρ₂) ρ, fun t z hz h => ⟨hid t z hz ((le_max_left _ _).trans h),
      (hfar t).2 z hz ((le_max_right _ _).trans h), fun j =>
        (hψfar t j z hz ((le_max_right _ _).trans h)).trans
          (hψfar 0 j z hz ((le_max_right _ _).trans h)).symm⟩⟩
    (HasSignIn.congr (hf 0 (left_mem_Icc.2 zero_le_one)) (fun z hz => ?_) (hsign Φ hΦ))
    (hτ.2 _ (hg 1))
  · rwa [Units.ext this]
  · rw [hN0 z hz, ContinuousLinearMap.id_comp]

/-- In the identity frame nothing changes. -/
theorem gaugedBorder_id (P : EndProblem) : P.gaugedBorder (fun _ => .id ℂ Vec) = P.border := by
  simp [gaugedBorder, border]
  rfl

/-- The added unknowns and equations in a composite frame, carried back. -/
theorem IsFramed.gaugedBorder_transport (hf : P.IsFramed r)
    (hb : ∀ z ∈ upperHalf, Function.Bijective (Φ' z)) :
    (P.gaugedBorder fun z => (Φ z).comp (Φ' z)).transport (frameMul Φ')
      (frameMul fun z => (Φ' z).inverse) = P.gaugedBorder Φ := by
  have hi := fun z hz => isInvertible_of_bijective (hb z hz)
  exact hf.border_congr (A := fun z v => Φ' z (((Φ z).comp (Φ' z)).inverse v))
    (A' := fun z => (Φ z).inverse)
    (Q := fun ξ z => (Φ z).comp (Φ' z) ((Φ' z).inverse (ξ z))) (Q' := fun ξ z => Φ z (ξ z))
    (fun j z hz => by
      rw [(hi z hz).inverse_comp_apply_of_right, (hi z hz).self_apply_inverse])
    (fun z => by simp) (fun z => map_zero _) fun ξ z hz => by
      rw [ContinuousLinearMap.comp_apply, (hi z hz).self_apply_inverse]

/-- Two framings of one operator: their signs differ by the relative sign. -/
theorem HasSign.of_eq_operator (R : EndRealisation top r W E) (htop : top.IsFramed r)
    (hP : P.IsOver top) (hf : P.IsFramed r) (hf' : P'.IsFramed r) (hF : P'.frame = P.frame)
    (hB : P'.potential = P.potential) (h : P.HasSign top r σ)
    (hτ : relSign (dbarOperator (Fin.elim0 : Fin 0 → ℝ) P.potential)
      (discSections (Fin.elim0 : Fin 0 → ℝ) P.frame r) (discTargets (Fin.elim0 : Fin 0 → ℝ))
      (discForms (Fin.elim0 : Fin 0 → ℝ)) P'.border P.border = (τ : ℤ)) :
    P'.HasSign top r (τ * σ) := by
  have hP' : P'.IsOver top := ⟨hF ▸ hP.1, hF ▸ hP.2, hB ▸ hP.3, by rw [hF, hB]; exact hP.4⟩
  obtain ⟨⟨Φ₀, hΦ₀⟩, hs⟩ := h
  refine ⟨⟨Φ₀, by simpa only [IsGauge, hF] using hΦ₀⟩, fun Φ hΦ' => ?_⟩
  have hΦ : P.IsGauge top Φ := by simpa only [IsGauge, hF] using hΦ'
  have hmem := hΦ.gaugePotential_mem hP
  have hfr : top.Frames r (P.gaugedBorder Φ) (gaugePotential Φ P.potential) := hf.gauge hΦ
  have hfr' : top.Frames r (P'.gaugedBorder Φ) (gaugePotential Φ P.potential) :=
    hB ▸ hf'.gauge hΦ'
  obtain ⟨ν, hν⟩ := exists_hasSignIn R htop hP' hf' hΦ'
  have htr : ∀ {P : EndProblem}, P.IsFramed r → (P.gaugedBorder Φ).transport (frameMul Φ)
      (frameMul fun z => (Φ z).inverse) = P.border := fun {P} h => by
    simpa only [ContinuousLinearMap.id_comp, gaugedBorder_id] using
      h.gaugedBorder_transport (Φ := fun _ => .id ℂ Vec) hΦ.2.1
  obtain ⟨U, C, hU, hout, hback, hC⟩ :=
    R.exists_sectionChange hΦ.1 hΦ.2.1 hΦ.2.2.1 hΦ.2.2.2
  have hrel := C.relSign_transport (hC _ hmem) (f := P'.gaugedBorder Φ) (g := P.gaugedBorder Φ)
    (by rwa [R.coe_source, R.coe_target]) (by rwa [R.coe_source, R.coe_target])
  rw [hout, hback, htr hf', htr hf, hU, R.coe_target, hτ] at hrel
  have hconst := FarFloer.Taubes.transportSign_const (R.realises _ hmem).isLinearMap
    (T0 := R.target) (Q0 := discForms Fin.elim0) (b := P'.gaugedBorder Φ) (c := P.gaugedBorder Φ)
    (by rwa [R.coe_source, R.coe_target])
  rw [R.coe_target, ← hrel, R.coe_source] at hconst
  have key := (EndOperator.isFamily_const hmem).eq_mul R ⟨htop.2.2.1, 0, fun _ _ _ => rfl⟩ hfr' hfr
    htop.2.2.2 hconst (hs Φ hΦ) (by rw [← hB]; exact hν)
  rw [Units.val_mul, ← key]
  exact hν

/-- The operator at infinity has the sign one against itself. -/
theorem hasSign_self (R : EndRealisation top r W E) (htop : top.IsFramed r) :
    top.toProblem.HasSign top r 1 := by
  have hg : top.toProblem.IsGauge top fun _ => .id ℂ Vec :=
    ⟨contDiffOn_const, fun _ _ => Function.bijective_id, ⟨0, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
  have hP : top.toProblem.IsOver top :=
    ⟨htop.1, htop.2.1, htop.2.2.1, 0, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hf : top.toProblem.IsFramed r := htop.2.2.2
  have hmem : top.potential ∈ top.potentials := ⟨htop.2.2.1, 0, fun _ _ _ => rfl⟩
  obtain ⟨σ, hσ, -⟩ := existsUnique_hasSign R htop hP hf ⟨_, hg⟩
  suffices h : σ = 1 by rwa [h] at hσ
  have h1 : top.toProblem.HasSignIn top r (fun _ => .id ℂ Vec) σ := hσ.2 _ hg
  have e : (fun t : ℝ => dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z =>
      (1 - t) • gaugePotential (fun _ => .id ℂ Vec) top.toProblem.potential z +
        t • top.potential z) = fun _ => dbarOperator Fin.elim0 top.potential :=
    funext fun t => dbarOperator_eq_of_forall fun z hz => by
      rw [gaugePotential_of_eventuallyEq hz (Filter.Eventually.of_forall fun _ => rfl)]
      exact Convex.combo_self (sub_add_cancel 1 t) (top.potential z)
  rw [HasSignIn, EndOperator.Transports, gaugedBorder_id, e, ← R.coe_source, ← R.coe_target] at h1
  have hlin := (R.realises _ hmem).isLinearMap
  have hf' : top.Frames r top.toProblem.border top.potential := hf
  rw [EndOperator.Frames, ← R.coe_source, ← R.coe_target] at hf'
  have hc := FarFloer.Taubes.transportSign_const hlin (b := top.toProblem.border) hf'
  rw [relSign_self hf' R.source.zero_mem R.target.zero_mem hlin.map_zero] at hc
  exact Units.ext (h1.eq_sign hc)

/-- **Change of the operator at infinity** by one with the same end. -/
theorem HasSign.trans (R : EndRealisation top r W E) (htop : top.IsFramed r)
    (htop' : top'.IsFramed r) (hover : top'.toProblem.IsOver top) (hP : P.IsOver top)
    (hf : P.IsFramed r) (h : P.HasSign top r σ) (h' : top'.toProblem.HasSign top r τ) :
    P.HasSign top' r (σ * τ) := by
  obtain ⟨Ψ, hΨ⟩ := h'.1
  obtain ⟨Φ, hΦ⟩ := h.1
  have hi := fun z hz => isInvertible_of_bijective (hΨ.2.1 z hz)
  refine ⟨⟨fun z => (Φ z).comp (Ψ z).inverse,
    contDiffOn_comp hΦ.1 (contDiffOn_frame_inverse hΨ.1 hΨ.2.1),
    fun z hz => (hΦ.2.1 z hz).comp (hi z hz).inverse.bijective, hΦ.2.2.1.comp hΨ.2.2.1.inverse,
    fun s v => ?_⟩, fun Φ' hΦ' => ?_⟩
  · have h0 : top'.frame s v = Ψ s (top.frame s v) := hΨ.2.2.2 s v
    rw [h0, ContinuousLinearMap.comp_apply,
      (hi _ (le_of_eq (Complex.ofReal_im s).symm)).inverse_apply_self]
    exact hΦ.2.2.2 s v
  have hΘ : P.IsGauge top fun z => (Φ' z).comp (Ψ z) :=
    ⟨contDiffOn_comp hΦ'.1 hΨ.1, fun z hz => (hΦ'.2.1 z hz).comp (hΨ.2.1 z hz),
      hΦ'.2.2.1.comp hΨ.2.2.1, fun s v => (hΦ'.2.2.2 s v).trans (congrArg (Φ' s) (hΨ.2.2.2 s v))⟩
  have hfam := ((EndOperator.isFamily_const (hΘ.gaugePotential_mem hP)).segment
    (EndOperator.isFamily_const (hΨ.gaugePotential_mem hover)) (continuousOn_id' _) :
      top.IsFamily (Icc (0 : ℝ) 1) _)
  have hft : top'.toProblem.IsFramed r := htop'.2.2.2
  have h0 : top.Frames r (P.gaugedBorder fun z => (Φ' z).comp (Ψ z))
    (gaugePotential (fun z => (Φ' z).comp (Ψ z)) P.potential) := hf.gauge hΘ
  have h1 : top.Frames r (top'.toProblem.gaugedBorder Ψ)
    (gaugePotential Ψ top'.toProblem.potential) := hft.gauge hΨ
  have h2 : top'.toProblem.HasSignIn top r Ψ τ := h'.2 _ hΨ
  have h3 : P.HasSignIn top r (fun z => (Φ' z).comp (Ψ z)) σ := h.2 _ hΘ
  obtain ⟨s, hs⟩ := hfam.exists_transports R (P.gaugedBorder fun z => (Φ' z).comp (Ψ z))
    (top'.toProblem.gaugedBorder Ψ)
  have hστ := hfam.eq_mul R (h := top.toProblem.border) ⟨htop.2.2.1, 0, fun _ _ _ => rfl⟩
    (by simpa only [EndOperator.segment_zero] using h0)
    (by simpa only [EndOperator.segment_one] using h1) htop.2.2.2 hs
    (by simpa only [HasSignIn, EndOperator.segment_one] using h2)
    (by simpa only [HasSignIn, EndOperator.segment_zero] using h3)
  have hs' : s = (σ * τ : ℤˣ) := by
    rw [Units.val_mul, hστ, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
  obtain ⟨U, C, hU, hout, hback, hC⟩ :=
    R.exists_sectionChange hΨ.1 hΨ.2.1 hΨ.2.2.1 hΨ.2.2.2
  have hB : ∀ t : ℝ, ∀ z ∈ upperHalf, gaugePotential Ψ
      (fun z => (1 - t) • gaugePotential Φ' P.potential z + t • top'.potential z) z =
        (1 - t) • gaugePotential (fun z => (Φ' z).comp (Ψ z)) P.potential z +
          t • gaugePotential Ψ top'.toProblem.potential z := fun t z hz => by
    rw [gaugePotential_segment, gaugePotential_comp _ hΦ'.1 hΨ.1 hz (hΦ'.2.1 z hz)]
    rfl
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, C.Intertwines _ _ := fun t ht =>
    hC _ (EndOperator.potentials_congr (fun z hz => (hB t z hz).symm) (hfam.mem t ht))
  simp only [fun t => dbarOperator_eq_of_forall (hB t)] at hint
  rw [EndOperator.Transports, ← R.coe_source, ← R.coe_target] at hs
  have key := C.transportSign hint
    (by rw [R.coe_source, R.coe_target]; simp only [EndOperator.segment_zero]; exact h0)
    (by rw [R.coe_source, R.coe_target]; simp only [EndOperator.segment_one]; exact h1) hs
  have htr := hft.gaugedBorder_transport (Φ := fun _ => .id ℂ Vec) hΨ.2.1
  simp only [ContinuousLinearMap.id_comp, gaugedBorder_id] at htr
  rw [hout, hback, hU, R.coe_target, hf.gaugedBorder_transport hΨ.2.1, htr, hs'] at key
  exact key

end EndProblem

end KnotContact

end
