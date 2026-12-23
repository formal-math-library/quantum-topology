/-
Hybrids of the stages of a family of loose data.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Moves
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.LooseStable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hybrids of the stages of a family

A hybrid of the stages of a family near a time runs through different times in finitely many
windows of the parameters of the strands and turns the framings there towards given vectors. The
squares are those of one stage and every point is a point of some stage.

## Main definitions and results

* `LatticeConjectures.Removal.hybridShape`: the hybrid.
* `LatticeConjectures.Removal.exists_periodicWindow`: windows.
* `LatticeConjectures.Removal.eventually_isLoose_hybridShape`: hybrids near a time are loose.
* `LatticeConjectures.Removal.exists_hybridFamily`: a path of hybrids is a family.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Removal

/-- A smooth window of period one around a point of the unit interval. -/
theorem exists_periodicWindow (s₀ : ℝ) {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1 / 2) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Periodic χ 1 ∧ (∀ s, χ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s, |s - s₀| ≤ R / 2 → χ s = 1) ∧ ∀ s, R ≤ |s - s₀| → |s - s₀| ≤ 1 - R → χ s = 0 := by
  have hpi := Real.pi_pos
  set c : ℝ → ℝ := fun d => 1 - Real.cos (2 * Real.pi * d) with hc
  have habs : ∀ d, c |d| = c d := fun d => by
    rcases abs_choice d with h | h <;> simp [hc, h]
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → c a ≤ c b := fun a b h1 h2 h3 => by
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := 2 * Real.pi * a) (y := 2 * Real.pi * b)
      (by positivity) (by nlinarith) (by nlinarith)
    simp only [hc]
    linarith
  have hlt : c (R / 2) < c R := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * Real.pi * (R / 2)) (y := 2 * Real.pi * R)
      (by positivity) (by nlinarith) (by nlinarith)
    simp only [hc]
    linarith
  refine ⟨fun s => Real.smoothTransition ((c R - c (s - s₀)) / (c R - c (R / 2))), ?_, fun s => ?_,
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun s hs => ?_, fun s h1 h2 => ?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_const.sub
      (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))).div_const _)
  · simp only [hc]
    rw [show 2 * Real.pi * (s + 1 - s₀) = 2 * Real.pi * (s - s₀) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  · refine Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hlt)).2 ?_)
    linarith [habs (s - s₀), hmono _ _ (abs_nonneg _) hs (by linarith)]
  · refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_
      (sub_pos.2 hlt).le)
    rcases le_total |s - s₀| (1 / 2) with h | h
    · linarith [habs (s - s₀), hmono _ _ hR.le h1 h]
    · have e : c (1 - |s - s₀|) = c |s - s₀| := by
        simp only [hc, mul_sub, mul_one, Real.cos_two_pi_sub]
      linarith [habs (s - s₀), hmono R (1 - |s - s₀|) hR.le (by linarith) (by linarith)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Loose data with other framings, independent of the velocities, periodic on annuli and equal
to the old ones at the ends of the other ribbons, are loose. -/
theorem isLoose_reframe {S : Shape C} (h : S.IsLoose)
    {ν : Fin S.graph.ribbons → ℝ → ℝ × ℝ × ℝ} (hν : ∀ r, ContDiff ℝ ∞ (ν r))
    (hind : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (S.strand r) s, ν r s])
    (hper : ∀ r, S.graph.annular r = true → Periodic (ν r) 1)
    (hend : ∀ r e, ν r (level e) = S.framing r (level e)) :
    (Shape.mk S.graph S.colouring S.strand ν S.plaque).IsLoose where
  closed := h.closed
  strand_contDiff := h.strand_contDiff
  framing_contDiff := hν
  plaque_contDiff := h.plaque_contDiff
  framing_independent := hind
  plaque_immersion := h.plaque_immersion
  annular_periodic r hr := ⟨(h.annular_periodic r hr).1, hper r hr⟩
  strand_injective := h.strand_injective
  plaque_injective := h.plaque_injective
  strand_plaque := h.strand_plaque
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := h.legs_attached c top
    refine ⟨xs, h1, h2, h3.imp fun b x hb => ?_⟩
    exact ⟨hb.1, hb.2.1, show 0 < det3 _ _ (ν b.1 (level b.2)) from (hend b.1 b.2).symm ▸ hb.2.2⟩

variable (F : LooseFamily C) {n : ℕ} (rib : Fin n → Fin F.graph.ribbons) (χ b : Fin n → ℝ → ℝ)
  (e : Fin n → ℝ × ℝ × ℝ) (t₀ : ℝ) (κ : ℝ → ℝ)

/-- The time that a hybrid runs through: a common shift and one shift in each window. -/
def hybridTime (r : Fin F.graph.ribbons) (p : ℝ × (Fin n → ℝ)) (s : ℝ) : ℝ :=
  t₀ + κ (p.1 + ∑ i, if rib i = r then p.2 i * χ i s else 0)

/-- The framing of a hybrid, turned by `l` towards the given vectors in the windows. -/
def hybridFraming (r : Fin F.graph.ribbons) (p : ℝ × (Fin n → ℝ)) (l s : ℝ) : ℝ × ℝ × ℝ :=
  F.framing r (hybridTime F rib χ t₀ κ r p s, s) + ∑ i, if rib i = r then
    (l * b i s) • (e i - F.framing r (hybridTime F rib χ t₀ κ r p s, s)) else 0

/-- The hybrid of the stages. -/
abbrev hybridShape (p : ℝ × (Fin n → ℝ)) (l : ℝ) : Shape C :=
  Shape.mk F.graph F.colouring (fun r s => F.strand r (hybridTime F rib χ t₀ κ r p s, s))
    (fun r s => hybridFraming F rib χ b e t₀ κ r p l s) (fun c q => F.plaque c (t₀ + κ p.1, q))

variable {F rib χ b e t₀ κ}

/-- Outside the windows a hybrid runs at the common time. -/
theorem hybridTime_eq {r : Fin F.graph.ribbons} {s : ℝ} (h : ∀ i, rib i = r → χ i s = 0)
    (p : ℝ × (Fin n → ℝ)) : hybridTime F rib χ t₀ κ r p s = t₀ + κ p.1 := by
  rw [hybridTime, Finset.sum_eq_zero fun i _ => ?_, add_zero]
  split_ifs with hi
  exacts [by rw [h i hi, mul_zero], rfl]

/-- In one window a hybrid runs at the common time shifted by the shift of the window. -/
theorem hybridTime_eq_window {r : Fin F.graph.ribbons} {s : ℝ} {i : Fin n} (hi : rib i = r)
    (h : ∀ j ≠ i, rib j = r → χ j s = 0) (p : ℝ × (Fin n → ℝ)) :
    hybridTime F rib χ t₀ κ r p s = t₀ + κ (p.1 + p.2 i * χ i s) := by
  rw [hybridTime, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), if_pos hi]
  split_ifs with hj'
  exacts [by rw [h j hj hj', mul_zero], rfl]

/-- Without turning the framing is that of the stages. -/
theorem hybridFraming_zero (r : Fin F.graph.ribbons) (p : ℝ × (Fin n → ℝ)) (s : ℝ) :
    hybridFraming F rib χ b e t₀ κ r p 0 s = F.framing r (hybridTime F rib χ t₀ κ r p s, s) := by
  simp [hybridFraming]

/-- Outside the framing windows the framing is that of the stages. -/
theorem hybridFraming_eq {r : Fin F.graph.ribbons} {s : ℝ} (h : ∀ i, rib i = r → b i s = 0)
    (p : ℝ × (Fin n → ℝ)) (l : ℝ) :
    hybridFraming F rib χ b e t₀ κ r p l s = F.framing r (hybridTime F rib χ t₀ κ r p s, s) := by
  rw [hybridFraming, Finset.sum_eq_zero fun i _ => ?_, add_zero]
  split_ifs with hi
  exacts [by rw [h i hi, mul_zero, zero_smul], rfl]

/-- In one framing window the framing is a mixture of that of the stages and the given vector. -/
theorem hybridFraming_eq_window {r : Fin F.graph.ribbons} {s : ℝ} {i : Fin n} (hi : rib i = r)
    (h : ∀ j ≠ i, rib j = r → b j s = 0) (p : ℝ × (Fin n → ℝ)) (l : ℝ) :
    hybridFraming F rib χ b e t₀ κ r p l s =
      (1 - l * b i s) • F.framing r (hybridTime F rib χ t₀ κ r p s, s) + (l * b i s) • e i := by
  rw [hybridFraming, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), if_pos hi]
  · module
  split_ifs with hj'
  exacts [by rw [h j hj hj', mul_zero, zero_smul], rfl]

/-- The hybrid without shifts in the windows and without turning is a stage. -/
theorem hybridShape_zero (q : ℝ) :
    hybridShape F rib χ b e t₀ κ (q, 0) 0 = F.shapeAt (t₀ + κ q) := by
  simp only [hybridShape, hybridFraming_zero, hybridTime, Pi.zero_apply, zero_mul, ite_self,
    Finset.sum_const_zero, add_zero]
  rfl

/-- Every point of a hybrid is a point of a stage whose time is within its range. -/
theorem exists_mem_shapePoints {p : ℝ × (Fin n → ℝ)} {l : ℝ} {x : ℝ × ℝ × ℝ}
    (hx : x ∈ shapePoints (hybridShape F rib χ b e t₀ κ p l)) :
    ∃ u, x ∈ shapePoints (F.shapeAt (t₀ + κ u)) := by
  rcases hx with hx | hx
  · simp only [mem_iUnion, mem_image] at hx
    obtain ⟨r, s, hs, rfl⟩ := hx
    exact ⟨_, strand_mem_shapePoints (S := F.shapeAt _) r hs⟩
  · simp only [mem_iUnion, mem_image] at hx
    obtain ⟨c, q, hq, rfl⟩ := hx
    exact ⟨p.1, plaque_mem_shapePoints (S := F.shapeAt _) c hq⟩

variable (F rib χ b e t₀ κ)

/-- The time of a hybrid is smooth. -/
theorem contDiff_hybridTime (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hκ : ContDiff ℝ ∞ κ)
    (r : Fin F.graph.ribbons) :
    ContDiff ℝ ∞ fun x : (ℝ × (Fin n → ℝ)) × ℝ => hybridTime F rib χ t₀ κ r x.1 x.2 := by
  refine contDiff_const.add (hκ.comp (contDiff_fst.fst.add (ContDiff.sum fun i _ => ?_)))
  by_cases hi : rib i = r
  · simp only [if_pos hi]
    exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst.snd).mul ((hχ i).comp contDiff_snd)
  · simp only [if_neg hi]
    exact contDiff_const

/-- The framing of a hybrid is smooth. -/
theorem contDiff_hybridFraming (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hκ : ContDiff ℝ ∞ κ) (r : Fin F.graph.ribbons) :
    ContDiff ℝ ∞ fun x : (ℝ × (Fin n → ℝ)) × ℝ × ℝ =>
      hybridFraming F rib χ b e t₀ κ r x.1 x.2.1 x.2.2 := by
  have hν : ContDiff ℝ ∞ fun x : (ℝ × (Fin n → ℝ)) × ℝ × ℝ =>
      F.framing r (hybridTime F rib χ t₀ κ r x.1 x.2.2, x.2.2) :=
    (F.framing_contDiff r).comp (((contDiff_hybridTime F rib χ t₀ κ hχ hκ r).comp
      (contDiff_fst.prodMk contDiff_snd.snd)).prodMk contDiff_snd.snd)
  refine hν.add (ContDiff.sum fun i _ => ?_)
  by_cases hi : rib i = r
  · simp only [if_pos hi]
    exact (contDiff_snd.fst.mul ((hb i).comp contDiff_snd.snd)).smul (contDiff_const.sub hν)
  · simp only [if_neg hi]
    exact contDiff_const

variable {F rib χ b e t₀ κ}

/-- **A path of loose hybrids is a family.** -/
theorem exists_hybridFamily (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hκ : ContDiff ℝ ∞ κ) {π : ℝ → (ℝ × (Fin n → ℝ)) × ℝ} (hπ : ContDiff ℝ ∞ π)
    (hloose : ∀ t ∈ Icc (0 : ℝ) 1, (hybridShape F rib χ b e t₀ κ (π t).1 (π t).2).IsLoose) :
    ∃ G : LooseFamily C, ∀ t, G.shapeAt t = hybridShape F rib χ b e t₀ κ (π t).1 (π t).2 :=
  ⟨{ graph := F.graph
     colouring := F.colouring
     strand := fun r x => F.strand r (hybridTime F rib χ t₀ κ r (π x.1).1 x.2, x.2)
     framing := fun r x => hybridFraming F rib χ b e t₀ κ r (π x.1).1 (π x.1).2 x.2
     plaque := fun c x => F.plaque c (t₀ + κ (π x.1).1.1, x.2)
     strand_contDiff := fun r => (F.strand_contDiff r).comp
       (((contDiff_hybridTime F rib χ t₀ κ hχ hκ r).comp
         ((hπ.comp contDiff_fst).fst.prodMk contDiff_snd)).prodMk contDiff_snd)
     framing_contDiff := fun r => (contDiff_hybridFraming F rib χ b e t₀ κ hχ hb hκ r).comp
       ((hπ.comp contDiff_fst).fst.prodMk ((hπ.comp contDiff_fst).snd.prodMk contDiff_snd))
     plaque_contDiff := fun c => (F.plaque_contDiff c).comp
       ((contDiff_const.add (hκ.comp (hπ.comp contDiff_fst).fst.fst)).prodMk contDiff_snd)
     isLoose := hloose }, fun _ => rfl⟩

/-- **Hybrids near a time are loose**, when the windows avoid the ends of the ribbons and the
mixed framings at that time stay independent of the velocities. -/
theorem eventually_isLoose_hybridShape (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hχp : ∀ i, Periodic (χ i) 1) (hbp : ∀ i, Periodic (b i) 1)
    (hκ : ContDiff ℝ ∞ κ) (hκ0 : κ 0 = 0) (hκI : ∀ u, t₀ + κ u ∈ Icc (0 : ℝ) 1) {δ : ℝ}
    (hδ : 0 < δ) (hχend : ∀ i e' s, |s - level e'| < δ → χ i s = 0)
    (hbend : ∀ i e', b i (level e') = 0)
    (hind : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![deriv (fun s => F.strand r (t₀, s)) s, hybridFraming F rib χ b e t₀ κ r 0 l s]) :
    ∀ᶠ p in 𝓝 (0 : ℝ × (Fin n → ℝ)), ∀ l ∈ Icc (0 : ℝ) 1,
      (hybridShape F rib χ b e t₀ κ p l).IsLoose := by
  have hT := contDiff_hybridTime F rib χ t₀ κ hχ hκ
  have hS : ∀ r, ContDiff ℝ ∞ fun x : (ℝ × (Fin n → ℝ)) × ℝ =>
      F.strand r (hybridTime F rib χ t₀ κ r x.1 x.2, x.2) := fun r =>
    (F.strand_contDiff r).comp ((hT r).prodMk contDiff_snd)
  have hT0 : ∀ r s, hybridTime F rib χ t₀ κ r 0 s = t₀ := fun r s => by
    simp [hybridTime, hκ0]
  have hperT : ∀ r p, Periodic (fun s => hybridTime F rib χ t₀ κ r p s) 1 := fun r p s => by
    simp only [hybridTime]
    exact congrArg (fun x => t₀ + κ (p.1 + x)) (Finset.sum_congr rfl fun i _ => by rw [hχp i s])
  have hper : ∀ r, F.graph.annular r = true → ∀ p,
      Periodic (fun s => F.strand r (hybridTime F rib χ t₀ κ r p s, s)) 1 ∧
        Periodic (fun s => F.framing r (hybridTime F rib χ t₀ κ r p s, s)) 1 := fun r hr p => by
    refine ⟨fun s => ?_, fun s => ?_⟩ <;> simp only [hperT r p s]
    exacts [((F.isLoose _ (hκI _)).annular_periodic r hr).1 s,
      ((F.isLoose _ (hκI _)).annular_periodic r hr).2 s]
  have hbase := eventually_isLoose (col := F.colouring)
    (S₀ := fun r x => F.strand r (t₀ + κ x.1.1, x.2))
    (N₀ := fun r x => F.framing r (t₀ + κ x.1.1, x.2))
    (K := fun c x => F.plaque c (t₀ + κ x.1.1, x.2))
    (fun c => (F.plaque_contDiff c).comp
      ((contDiff_const.add (hκ.comp contDiff_fst.fst)).prodMk contDiff_snd))
    (p₀ := (0 : ℝ × (Fin n → ℝ))) (Eventually.of_forall fun p => F.isLoose (t₀ + κ p.1) (hκI p.1))
    (S := fun r x => F.strand r (hybridTime F rib χ t₀ κ r x.1 x.2, x.2))
    (N := fun r x => F.framing r (hybridTime F rib χ t₀ κ r x.1 x.2, x.2)) hδ hS
    (fun r => (F.framing_contDiff r).comp ((hT r).prodMk contDiff_snd))
    (fun r s => by simp [hT0, hκ0]) (fun r s => by simp [hT0, hκ0]) hper
    (fun r _ e' p s hs => by
      simp only [hybridTime_eq (fun i _ => hχend i e' s hs) p]
      exact ⟨trivial, trivial⟩)
  have hopen : ∀ᶠ p in 𝓝 (0 : ℝ × (Fin n → ℝ)), ∀ r, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv (fun s => F.strand r (hybridTime F rib χ t₀ κ r p s, s)) x.1,
        hybridFraming F rib χ b e t₀ κ r p x.2 x.1] := by
    refine eventually_all.2 fun r => (isCompact_Icc.prod isCompact_Icc
      ).eventually_forall_of_forall_eventually fun x hx => ?_
    have hc : Continuous fun z : (ℝ × (Fin n → ℝ)) × ℝ × ℝ =>
        ![fderiv ℝ (fun y : (ℝ × (Fin n → ℝ)) × ℝ =>
            F.strand r (hybridTime F rib χ t₀ κ r y.1 y.2, y.2)) (z.1, z.2.1) (0, 1),
          hybridFraming F rib χ b e t₀ κ r z.1 z.2.2 z.2.1] := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact (((hS r).continuous_fderiv (by simp)).comp
          (continuous_fst.prodMk continuous_snd.fst)).clm_apply continuous_const
      · exact (contDiff_hybridFraming F rib χ b e t₀ κ hχ hb hκ r).continuous.comp
          (continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst))
    have h0 := hind r x.1 hx.1 x.2 hx.2
    have hev := (hc.continuousAt (x := ((0 : ℝ × (Fin n → ℝ)), x.1, x.2))).eventually
      ((isOpen_setOfPred_linearIndependent (𝕜 := ℝ)).mem_nhds
        (show LinearIndependent ℝ
          ![fderiv ℝ (fun y : (ℝ × (Fin n → ℝ)) × ℝ =>
              F.strand r (hybridTime F rib χ t₀ κ r y.1 y.2, y.2)) (0, x.1) (0, 1),
            hybridFraming F rib χ b e t₀ κ r 0 x.2 x.1] by
          rw [← deriv_slice (hS r) 0 x.1]
          simpa only [hT0] using h0))
    filter_upwards [hev] with z hz
    rw [deriv_slice (hS r)]
    exact hz
  filter_upwards [hbase, hopen] with p hp ho l hl
  exact isLoose_reframe hp
    (ν := fun r s => hybridFraming F rib χ b e t₀ κ r p l s)
    (fun r => (contDiff_hybridFraming F rib χ b e t₀ κ hχ hb hκ r).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
    (fun r s hs => ho r (s, l) ⟨hs, hl⟩)
    (fun r hr s => by
      have h1 := (hper r hr p).2 s
      simp only at h1
      simp only [hybridFraming, h1, hbp _ s])
    fun r e' => hybridFraming_eq (fun i _ => hbend i e') p l

end LatticeConjectures.Removal
