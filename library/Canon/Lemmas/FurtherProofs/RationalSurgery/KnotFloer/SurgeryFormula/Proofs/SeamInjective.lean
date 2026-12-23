/-
The maps down a seam are injective on hat homology.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamFamilies
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepMove
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepSideKinds

/-!
# The maps down a seam

Read from each family of a seam to the next, every step has a slight side, and at the height of
the basepoint `w` all strands keep half a slot away from the radius of the longitude.  So `w` sees
the lens, and a small wave beside the family makes the hat map of the first corners to the next
family injective in all data that serve the four families.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsSeamChain.isStepSide`: the sides.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_seamInjective`: the injective maps.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K₀}
  {q : ℕ} {n : ℤ} {G : SurgeryGeometry T q n}

namespace IsSeamChain

variable {m a : ℕ} {c ξ : ℝ} {r : ℤ} {v : ℕ → ℝ × ℝ} {γ : ℕ → Circle → G.S} {b : ℕ → ℝ}
  {L : ℕ → ℤ → ℝ → ℝ} (h : G.IsSeamChain m a c ξ r v γ b L)
  (hξ : 0 < ξ) (hξa : 16 * (((a * q : ℕ) + 1) * ξ) ≤ G.ε) (hm : |n| < q * m) {p : ℕ}

include h hξ hξa hm

/-- **The side of a step, read downwards**: the next family is below on the seam, and above at
the end. -/
theorem isStepSide (hp : p ≤ a * q) {δ : ℝ} (hδ : 4 * (((a * q : ℕ) + 1) * ξ) ≤ δ) :
    IsStepSide (L p) (L (p + 1)) (-seamShift q a p) (r + p + seamShift q a p) (-(1 / 2)) δ
      (decide (p < a * q)) := by
  obtain ⟨hεq, -⟩ := G.bounds m hm
  have hpξ : (p : ℝ) * ξ ≤ (a * q : ℕ) * ξ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hξ.le
  have hp0 : 0 ≤ (p : ℝ) * ξ := mul_nonneg (Nat.cast_nonneg p) hξ.le
  rcases hp.lt_or_eq with hlt | rfl
  · rw [h.level_eq p hp, h.level_eq (p + 1) hlt, seamShift, if_pos hlt, decide_eq_true hlt]
    have := (isStepSide_seam (n := n) (m := m) (b := G.b + c) (r := r) (p := p) G.q_pos G.width_pos
      hεq hξ (show ξ < 2 * ξ by linarith) (by linarith)).symm
    exact this.mono (by linarith)
  · rw [h.level_eq _ le_rfl, h.level_top, seamShift, if_neg (lt_irrefl _),
      decide_eq_false (lt_irrefl _),
      show G.b + (c - (a * q : ℕ) * ξ - ξ) = G.b + c - (a * q : ℕ) * ξ - ξ by ring]
    have := (isStepSide_seam_last (n := n) (m := m) (b := G.b + c) (r := r) G.q_pos G.width_pos hεq
      hξ (show ξ < 2 * ξ by linarith) rfl hξ (by linarith)).symm
    exact this.mono (by linarith)

/-- **Neighbouring strands of a seam** are three quarters of a slot apart. -/
theorem level_gap (hp : p ≤ a * q + 1) (k : ℤ) (θ : ℝ) :
    G.ε * (3 / 4) ≤ L p (k + 1) θ - L p k θ := by
  obtain ⟨hεq, -⟩ := G.bounds m hm
  rcases Nat.lt_or_eq_of_le hp with hlt | rfl
  · have hle := Nat.lt_succ_iff.1 hlt
    have hpξ : (p : ℝ) * ξ ≤ (a * q : ℕ) * ξ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hξ.le
    rw [h.level_eq p hle]
    refine le_trans ?_ (stepLevel_gap (ζ := 2 * ξ) (K := 0) G.q_pos G.width_pos hεq
      (fun i => abs_le.2 (residueShift_mem ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ i))
      (fun _ => ⟨le_rfl, le_rfl⟩) k)
    linarith
  · rw [h.level_top]
    exact le_trans (by linarith [G.width_pos]) (twistLevel_gap G.q_pos G.width_pos hεq k)

variable (hc : c < 0) (hc' : -c ≤ G.ε / 2)

include hc hc'

/-- **The rows at the height of `w`** are a slot each, half a slot away from the radius. -/
theorem exists_row (hp : p ≤ a * q + 1) :
    ∃ X X' : ℝ, G.F.s₀ + G.ε / 2 ≤ X ∧ X' + G.ε * q - G.ε + G.ε / 2 ≤ G.F.s₀ + 2 * π ∧
      ∀ j, L p (j + (q + min p (a * q) : ℕ)) (-(1 / 4)) - slotLevel q G.ε j ∈ Icc X X' := by
  obtain ⟨-, -, hlo, -, hπ, hup⟩ := G.bounds m hm
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast G.q_pos
  have hεπ : G.ε < π := lt_of_le_of_lt (le_mul_of_one_le_right G.width_pos.le hq) hπ
  have hξ0 : 0 ≤ ((a * q : ℕ) : ℝ) * ξ := mul_nonneg (Nat.cast_nonneg _) hξ.le
  rcases Nat.lt_or_eq_of_le hp with hlt | rfl
  · have hle := Nat.lt_succ_iff.1 hlt
    have hpξ : (p : ℝ) * ξ ≤ (a * q : ℕ) * ξ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hξ.le
    have hp0 : 0 ≤ (p : ℝ) * ξ := mul_nonneg (Nat.cast_nonneg p) hξ.le
    refine ⟨G.b + c + π - p * ξ - p * (2 * ξ), G.b + c + π - p * ξ + p * (2 * ξ), by linarith,
      by linarith, fun j => ?_⟩
    rw [h.level_eq p hle, min_eq_left hle, Nat.cast_add]
    exact stepLevel_sub_slot_middle G.q_pos fun i =>
      abs_le.2 (residueShift_mem ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ i)
  · refine ⟨G.b + (c - (a * q : ℕ) * ξ - ξ) + π, G.b + (c - (a * q : ℕ) * ξ - ξ) + π,
      by linarith, by linarith, fun j => ?_⟩
    rw [h.level_top, min_eq_right (Nat.le_succ _), Nat.cast_add (R := ℤ) q,
      twistLevel_sub_slot_middle G.q_pos]
    exact ⟨le_rfl, le_rfl⟩

/-- The radius at the height of `w` is half a slot from all strands. -/
theorem radius_apart (hp : p ≤ a * q + 1) (j l : ℤ) :
    G.ε / 2 ≤ |G.F.s₀ + l * (2 * π) - L p j (-(1 / 4))| := by
  obtain ⟨X, X', h₀, h₁, hrow⟩ := h.exists_row hξ hξa hm hc hc' hp
  have := hrow (j - (q + min p (a * q) : ℕ))
  rw [sub_add_cancel] at this
  exact le_abs_sub_of_slot G.q_pos G.width_pos this h₀ h₁ l

/-- The strands next to the radius at the height of `w`. -/
theorem radius_between (hp : p ≤ a * q + 1) :
    L p ((q + min p (a * q) : ℕ) - 1) (-(1 / 4)) < G.F.s₀ ∧
      G.F.s₀ < L p (q + min p (a * q) : ℕ) (-(1 / 4)) := by
  obtain ⟨X, X', h₀, h₁, hrow⟩ := h.exists_row hξ hξa hm hc hc' hp
  have hq := G.q_pos
  have hε := G.width_pos
  have hl := (hrow (-1)).2
  have hr := (hrow 0).1
  rw [show (-1 : ℤ) + (q + min p (a * q) : ℕ) = (q + min p (a * q) : ℕ) - 1 by ring,
    show (-1 : ℤ) = ((q : ℤ) - 1) + (-1) * (q : ℤ) by ring, slotLevel_add_mul hq, slotLevel,
    Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hl
  rw [zero_add, slotLevel, Int.zero_ediv, Int.zero_emod] at hr
  push_cast at hl hr ⊢
  constructor <;> linarith

end IsSeamChain

variable (G) in
/-- **The maps down a seam are injective**: for seams of slight enough steps, each family and the
next have, with the lower circles and some wave off any given finite set off the first family, data
in which the hat map of the corners in one zone is injective on hat homology. -/
theorem exists_seamInjective (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (I : BP.MoveInputs) :
    ∃ w > 0, ∀ {m a : ℕ} {c ξ : ℝ} {r : ℤ} {v : ℕ → ℝ × ℝ} {γ : ℕ → Circle → G.S}
      {b : ℕ → ℝ} {L : ℕ → ℤ → ℝ → ℝ}, G.IsSeamChain m a c ξ r v γ b L → c < 0 → -c ≤ G.ε / 2 →
      0 < ξ → ((a * q : ℕ) + 1) * ξ < w → |n| < q * m → ∀ p ≤ a * q,
      ∀ {W : Set G.S}, W.Finite → Disjoint W (circleSet (waveFamily G.F (v p) (γ p))) →
      ∃ Ω₄ : Fin (G.t + 1) → Circle → G.S,
        let c₄ := ![G.F.lower, waveFamily G.F (v p) (γ p),
          waveFamily G.F (v (p + 1)) (γ (p + 1)), Ω₄]
        CurveFamily.IsCurveFamily Ω₄ ∧ G.F.wPoint ∉ circleSet Ω₄ ∧ G.F.zPoint ∉ circleSet Ω₄ ∧
        G.p ∉ circleSet Ω₄ ∧ Disjoint W (circleSet Ω₄) ∧
        (∀ x : G.S, ∃ U ∈ 𝓝 x, ∃ P : Bool × Bool → Set G.S,
          (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ (⋃ i, ⋃ j, range (c₄ i j))ᶜ) ∧
            U \ (⋃ i, ⋃ j, range (c₄ i j)) ⊆ ⋃ σ, P σ) ∧
        ∃ θc ∈ (if p < a * q then Ioo (-(1 / 2) : ℝ) (-(1 / 4)) else Ioo (1 / 4 : ℝ) (1 / 2)),
          L (p + 1) (r + p + seamShift q a p) θc = L p (r + p) θc ∧
        ∃ θ : ↥(torus (range ∘ c₄ 1) ∩ torus (range ∘ c₄ 2)),
          θ.1 = SymmetricProductSpace.mk (stepCorner G.F (L p) (v p) (v (p + 1)) (r + p) θc) ∧
          ∀ (B : Set G.S) (V : Set (SymmetricProductSpace G.S (G.t + 1)))
            (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun x : G.S => TangentSpace 𝓘(ℝ, ℂ) x)
            (hns : ∃ J, ∀ k l, IsNearlySymmetric (range ∘ c₄ k) (range ∘ c₄ l) B V g J),
            G.F.wPoint ∈ B →
            (∀ x ∉ ⋃ i, ⋃ j, range (c₄ i j),
              ∃ z ∈ B, z ∈ connectedComponentIn (⋃ i, ⋃ j, range (c₄ i j))ᶜ x) →
            (∀ k, Disjoint (closure V) (torus (range ∘ c₄ k))) →
            IsInjectiveTriangle (range ∘ c₄ 0) (range ∘ c₄ 1) (range ∘ c₄ 2)
              (fun _ : Fin 1 => G.F.wPoint) B V g (hns.imp fun _ hJ => hJ 0 1)
              (hns.imp fun _ hJ => hJ 1 2) (hns.imp fun _ hJ => hJ 0 2) θ := by
  obtain ⟨γ₀, ρ, δ, hW, hγ₀, hρη, hδρ, hδε⟩ := G.exists_stepWidth
  refine ⟨δ / 4, by linarith [hW.near_pos],
    fun {m a c ξ r v γ b L} h hc hc' hξ hξw hm p hp {W} hWf hWd => ?_⟩
  have hξa : 16 * (((a * q : ℕ) + 1) * ξ) ≤ G.ε := by linarith [G.width_pos]
  have D := (h.step p hp).symm
  have hp₀ : p ≤ a * q + 1 := hp.trans (Nat.le_succ _)
  have hp₁ : p + 1 ≤ a * q + 1 := Nat.succ_le_succ hp
  have hx := D.wPoint_notMem (h.radius_ne p hp₀) (h.radius_ne (p + 1) hp₁)
  have hU : G.F.wPoint ∈ (circleSet (waveFamily G.F (v p) (γ p)) ∪
      circleSet (waveFamily G.F (v (p + 1)) (γ (p + 1))))ᶜ := fun e => e.elim (hx 1) (hx 2)
  -- a level between two pairs at the height of `w`
  have hreach : ∃ s θ k, |θ| ≤ 3 / 4 ∧
      IsPastPair (L p) (L (p + 1)) (-seamShift q a p) (decide (p < a * q)) k s θ ∧
      G.F.band G.F.μ (s, θ) ∈ connectedComponentIn (circleSet (waveFamily G.F (v p) (γ p)) ∪
        circleSet (waveFamily G.F (v (p + 1)) (γ (p + 1))))ᶜ G.F.wPoint := by
    obtain ⟨h1, h3⟩ := h.radius_between hξ hξa hm hc hc' hp₀
    obtain ⟨h2, h4⟩ := h.radius_between hξ hξa hm hc hc' hp₁
    have e : ((q + min (p + 1) (a * q) : ℕ) : ℤ) + -seamShift q a p =
        (q + min p (a * q) : ℕ) := by
      unfold seamShift
      split_ifs with hlt <;> push_cast <;> omega
    refine ⟨G.F.s₀, -(1 / 4), _, by norm_num,
      isPastPair_of_gap (k := (q + min (p + 1) (a * q) : ℕ) - 1) ?_ h2 ?_ ?_ _,
      mem_connectedComponentIn hU⟩
    · rwa [show ((q + min (p + 1) (a * q) : ℕ) : ℤ) - 1 + -seamShift q a p =
        (q + min p (a * q) : ℕ) - 1 by omega]
    · rwa [sub_add_cancel, e]
    · rwa [sub_add_cancel]
  obtain ⟨M, _, _, _, oM, hM⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T ho
    (p := fun _ => n + q * m) (q := fun _ => (q : ℤ)) fun _ => D.lower.strands.coprime.symm
  have := hM.1
  obtain ⟨Ω₄, hΩ, -, hzΩ, θ₁, hm₁, θ₂, hm₂, he₁, he₂, θ, hθ, hinj⟩ :=
    G.exists_injectiveMove D hW hδρ
      (h.isStepSide hξ hξa hm hp (δ := δ) (by linarith)) le_rfl
      (fun k θ => by linarith [h.level_gap hξ hξa hm hp₀ k θ])
      (fun k θ => by linarith [h.level_gap hξ hξa hm hp₁ k θ, G.width_pos])
      (G.exists_slot_near (h.near p hp₀) hρη) (x := G.F.wPoint) hx
      (fun k hk x hx' e => hk (G.F.band_disjoint G.F.μ k (G.F.s₀, -(1 / 4)) x (by norm_num)
        (hx'.trans_lt (by norm_num)) e).symm)
      (fun y w hw => band_ne_stacked G.frame hW (by norm_num)
        (fun j l => hγ₀.trans (h.radius_apart hξ hξa hm hc hc' hp₀ j l)) hw)
      hreach I (h.admissible_symm hp) hM (Z := {G.F.zPoint, G.p} ∪ W) ((toFinite _).union hWf)
      ((disjoint_insert_left.2 ⟨(h.points_notMem hp 2).2,
        disjoint_singleton_left.2 (h.base_notMem hp 2)⟩).union_left hWd)
  rw [add_neg_cancel_right] at hθ he₁ he₂
  have hQ : ∀ k, ((subfamilies (D.quadruple G.F.wPoint hx) (by norm_num : 2 ≤ 3)
      (f := ![0, 1, 2]) (by decide)).addFamily hΩ).curve k = ![G.F.lower,
        waveFamily G.F (v p) (γ p), waveFamily G.F (v (p + 1)) (γ (p + 1)), Ω₄] k :=
    fun k => by fin_cases k <;> rfl
  obtain ⟨θ', hθ', hI⟩ := exists_isInjectiveTriangle_of_sets
    (fun k => congrArg (fun f : Fin (G.t + 1) → Circle → G.S => range ∘ f) (hQ k)) θ hinj
  refine ⟨Ω₄, isCurveFamily_of_isSmoothEmbedding hΩ.isSmoothEmbedding hΩ.disjoint,
    hΩ.w_notMem ⟨0, one_pos⟩, disjoint_left.1 hzΩ (Or.inl (mem_insert _ _)),
    disjoint_left.1 hzΩ (Or.inl (mem_insert_of_mem _ rfl)),
    hzΩ.mono_left subset_union_right, fun x => ?_, cond (decide (p < a * q)) θ₁ θ₂, ?_, ?_,
    θ', hθ'.trans hθ, fun B V g hns hB hmeet hV => hI B V g hns (fun _ => hB) hmeet hV⟩
  · have := ((subfamilies (D.quadruple G.F.wPoint hx) (by norm_num : 2 ≤ 3) (f := ![0, 1, 2])
      (by decide)).addFamily hΩ).exists_preconnected_cover x
    rwa [funext hQ] at this
  · split_ifs with hlt
    · rwa [decide_eq_true hlt, cond_true]
    · rwa [decide_eq_false hlt, cond_false]
  · cases decide (p < a * q)
    exacts [he₂, he₁]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

end
