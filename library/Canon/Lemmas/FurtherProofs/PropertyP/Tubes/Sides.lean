/-
Data without insertions on halves with two sides.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfData
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfSlicing
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.SideTerm

/-!
# Halves with two sides

A half of a twisted space is the product of the line with a three-manifold at all times off a short
interval, and both ends of the line are its neck.  A term of the connections on the slices, which is
switched off in a longer interval, is a perturbation from which the solutions on unions with the
half are counted.

## Main definitions

* `FurtherProofs.PropertyP.IsProductPart.slicing`: the components of both sides are necks.
* `FurtherProofs.PropertyP.TwistedHalf.HasSides L f A φ τ j s r`: halves with two sides.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.HasSides.isCountData`: the data.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### The slicing -/

section Slicing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {e : Fin 4 → (x : M) → TangentSpace I x}
  {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {s : ℝ}

/-- A component of one side. -/
def sideColumn (τ : M → ℝ) (j : OpenPartialHomeomorph (ℝ × N) M) (s : ℝ)
    (k : ℤˣ × ConnectedComponents N) : Set M :=
  {x | s < ((k.1 : ℤ) : ℝ) * τ x ∧ ((j.symm x).2 : ConnectedComponents N) = k.2}

theorem abs_units_mul (k : ℤˣ) (t : ℝ) : |((k : ℤ) : ℝ) * t| = |t| := by
  rw [abs_mul, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 k.isUnit, Int.cast_one, one_mul]

theorem units_mul_units_mul (k : ℤˣ) (t : ℝ) : ((k : ℤ) : ℝ) * (((k : ℤ) : ℝ) * t) = t := by
  rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]

theorem lt_abs_of_lt_units_mul {k : ℤˣ} {t : ℝ} (h : s < ((k : ℤ) : ℝ) * t) : s < |t| :=
  h.trans_le ((le_abs_self _).trans_eq (abs_units_mul k t))

theorem lt_abs_units_mul (k : ℤˣ) {t : ℝ} (ht : s < t) : s < |((k : ℤ) : ℝ) * t| :=
  (ht.trans_le (le_abs_self t)).trans_eq (abs_units_mul k t).symm

namespace IsProductPart

/-- One side, with another start. -/
theorem exists_side [Nonempty N] (h : IsProductPart G f e {t | s < |t|} τ R j) (k : ℤˣ) (r : ℝ) :
    ∃ j' : OpenPartialHomeomorph (ℝ × N) M, IsProductPart G (fun i y => ((k : ℤ) : ℝ) • f i y) e
      (Ioi (s - r)) (fun x => ((k : ℤ) : ℝ) * τ x - r) (fun y => ((k : ℤ) : ℝ) • R y) j' := by
  have h1 : ∃ Φ : ℝ × N → M, IsCylinder J Eq (fun (g : G) (y : N) => g • y)
      (sliceFrame (fun i y => ((k : ℤ) : ℝ) • f i y) fun y => ((k : ℤ) : ℝ) • R y) e
        (fun x => ((k : ℤ) : ℝ) * τ x) Φ (Ioi s) := by
    rcases Int.units_eq_one_or k with rfl | rfl
    · have h2 : Ioi s ⊆ {t | s < |t|} := fun t ht => lt_of_lt_of_le ht (le_abs_self t)
      exact ⟨j, by simpa using h.isCylinder.mono h2⟩
    · have h2 : Iio (-s) ⊆ {t | s < |t|} := fun t ht =>
        (lt_neg_of_lt_neg ht).trans_le (neg_le_abs t)
      have h3 := (h.isCylinder.mono h2).neg
      have h4 : (fun i y => (-(sliceFrame f R i y).1, (sliceFrame f R i y).2)) =
          sliceFrame (fun i y => -f i y) fun y => -R y :=
        funext fun k => funext fun y => (sliceFrame_neg k y).symm
      rw [Set.neg_Iio, neg_neg, h4] at h3
      exact ⟨_, by simpa using h3⟩
  obtain ⟨Φ, hΦ⟩ := h1
  have h2 := hΦ.shift (-r)
  rw [show (· - -r) ⁻¹' Ioi s = Ioi (s - r) by ext t; simp [sub_lt_iff_lt_add]] at h2
  obtain ⟨j', h3, -⟩ := h2.exists_isProductPart isOpen_Ioi (fun i l => contMDiff_const.mul
    (h.contMDiff_turn i l))
    fun y => by
      rcases Int.units_eq_one_or k with rfl | rfl
      · simpa using h.turn_mem y
      · simpa using neg_mem_specialOrthogonalGroup (h.turn_mem y)
  exact ⟨j', h3⟩

variable (h : IsProductPart G f e {t | s < |t|} τ R j)
include h

theorem symm_apply_side {t : ℝ} (ht : s < |t|) (y : N) : j.symm (j (t, y)) = (t, y) :=
  j.left_inv (h.mem_source (p := (t, y)) ht)

theorem apply_symm_side {x : M} (hx : s < |τ x|) : j (τ x, (j.symm x).2) = x := by
  obtain ⟨y, hy⟩ := h.exists_eq (show τ x ∈ {t | s < |t|} from hx)
  conv_lhs => rw [← hy, h.height (τ x, y) hx, h.symm_apply_side hx, hy]

theorem mem_sideColumn {k : ℤˣ} {t : ℝ} (ht : s < t) (y : N) :
    j (((k : ℤ) : ℝ) * t, y) ∈ sideColumn τ j s (k, (y : ConnectedComponents N)) := by
  have h1 := lt_abs_units_mul k ht
  refine ⟨?_, by rw [h.symm_apply_side h1]⟩
  rw [h.height (_, y) h1, units_mul_units_mul]
  exact ht

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [T2Space N] [CompactSpace N] [LocallyConnectedSpace N]

/-- The components of both sides are necks. -/
theorem isNeck_sideColumn (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)
    (k : ℤˣ × ConnectedComponents N) (r : ℝ) :
    IsNeck he (fun x => ((k.1 : ℤ) : ℝ) * τ x - r) (sideColumn τ j s k) (Ioi (s - r)) := by
  obtain ⟨y, -⟩ := Quotient.exists_rep k.2
  have : Nonempty N := ⟨y⟩
  obtain ⟨j', h1⟩ := h.exists_side k.1 r
  have h2 : IsLocalFrameOn J E' ∞ (fun i y => ((k.1 : ℤ) : ℝ) • f i y) univ := by
    rcases Int.units_eq_one_or k.1 with h2 | h2 <;> rw [h2]
    · simpa using hf
    · simpa using isLocalFrameOn_neg_fun hf
  have h3 := h1.isNeck h2 he isOpen_Ioi ordConnected_Ioi
  have h4 : ∀ x, ((k.1 : ℤ) : ℝ) * τ x - r ∈ Ioi (s - r) ↔ s < ((k.1 : ℤ) : ℝ) * τ x := fun x =>
    sub_lt_sub_iff_right r
  have h5 : ∀ {U : Set (ConnectedComponents N)}, IsOpen ((fun x => ((k.1 : ℤ) : ℝ) * τ x - r) ⁻¹'
      Ioi (s - r) ∩ {x | ((j.symm x).2 : ConnectedComponents N) ∈ U}) := fun {U} => by
    refine ContinuousOn.isOpen_inter_preimage (f := fun x => ((j.symm x).2 : ConnectedComponents N))
      (fun x hx => ?_) h3.isOpen (isOpen_discrete U)
    exact ((ConnectedComponents.continuous_coe.comp continuous_snd).continuousAt.comp
      (j.continuousAt_symm (h.target_eq.superset
        (lt_abs_of_lt_units_mul ((h4 x).1 hx))))).continuousWithinAt
  refine h3.sep (fun x hx => (h4 x).2 hx.1) ?_ ?_
  · convert h5 (U := {k.2}) using 1
    ext x
    exact and_congr_left fun _ => (h4 x).symm
  · convert h5 (U := {k.2}ᶜ) using 1
    ext x
    exact and_congr_right fun hx => (not_congr (and_iff_right ((h4 x).1 hx)))

/-- **The slicing of a manifold with two sides**: the components of both sides are necks, with the
times `τ - r` and `-τ - r`, and the open set consists of the times between `-δ` and `δ`. -/
def slicing (hτ : Continuous τ) (hτG : ∀ (g : G) x, τ (g • x) = τ x)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)
    (hN : ∀ (g : G) (y : N), g • y ∈ connectedComponent y) (hs : 0 ≤ s) {δ : ℝ} (hδ : s < δ) (r : ℝ)
    {σ : M → ℝ} (hσ : ∀ x, 0 < σ x → |τ x| ≤ s) : Slicing G he σ 0 where
  index := ℤˣ × ConnectedComponents N
  free := {x | |τ x| < δ}
  time k x := ((k.1 : ℤ) : ℝ) * τ x - r
  neck k := sideColumn τ j s k
  times _ := Ioi (s - r)
  isNeckSystem :=
    { isOpen := isOpen_lt hτ.abs continuous_const
      isNeck := fun k => h.isNeck_sideColumn hf he k r
      mem_or_exists_mem := fun x => by
        refine (lt_or_ge |τ x| δ).imp_right fun h1 => ?_
        rcases lt_abs.1 (hδ.trans_le h1) with h2 | h2
        · exact ⟨(1, (j.symm x).2), by simpa using h2, rfl⟩
        · exact ⟨(-1, (j.symm x).2), by simpa using h2, rfl⟩
      eq_of_mem := fun k l x hk hl => by
        refine Prod.ext ?_ (hk.2.symm.trans hl.2)
        have h1 := hk.1
        have h2 := hl.1
        rcases Int.units_eq_one_or k.1 with h3 | h3 <;>
          rcases Int.units_eq_one_or l.1 with h4 | h4 <;> rw [h3] at h1 ⊢ <;> rw [h4] at h2 ⊢
        all_goals
          norm_num at h1 h2
          linarith
      smul_mem := fun g x hx => by
        rwa [mem_ofPred_eq, hτG]
      smul_mem_neck := fun k g x hx => by
        have h1 := lt_abs_of_lt_units_mul hx.1
        refine ⟨by rw [hτG]; exact hx.1, ?_⟩
        rw [← hx.2, ← h.apply_symm_side h1, ← h.smul g _ _ h1, h.symm_apply_side h1,
          h.symm_apply_side h1]
        exact ConnectedComponents.coe_eq_coe'.2 (hN g _)
      exists_inter_eq := fun k => ⟨Ioo (-δ - r) (δ - r), isOpen_Ioo, by
        ext x
        refine and_congr_right fun _ => ?_
        rw [mem_preimage, mem_Ioo, sub_lt_sub_iff_right, sub_lt_sub_iff_right, ← abs_lt,
          abs_units_mul]
        rfl⟩
      isPreconnected := fun k O _ hO hOs => by
        refine IsPreconnected.image ?_ _ continuous_quotient_mk'.continuousOn
        obtain ⟨y, hy⟩ := Quotient.exists_rep k.2
        have h2 : sideColumn τ j s k ∩ (fun x => ((k.1 : ℤ) : ℝ) * τ x - r) ⁻¹' O =
            (fun p : ℝ × N => j (((k.1 : ℤ) : ℝ) * p.1, p.2)) ''
              (((· - r) ⁻¹' O ∩ Ioi s) ×ˢ connectedComponent y) := by
          ext x
          constructor
          · rintro ⟨hx, hxO⟩
            refine ⟨(((k.1 : ℤ) : ℝ) * τ x, (j.symm x).2), ⟨⟨hxO, hx.1⟩,
              ConnectedComponents.coe_eq_coe'.1 (hx.2.trans hy.symm)⟩, ?_⟩
            beta_reduce
            rw [units_mul_units_mul, h.apply_symm_side (lt_abs_of_lt_units_mul hx.1)]
          · rintro ⟨p, ⟨⟨hp, hp0⟩, hpy⟩, rfl⟩
            have h3 := h.mem_sideColumn (k := k.1) hp0 p.2
            rw [ConnectedComponents.coe_eq_coe'.2 hpy,
              show (k.1, (y : ConnectedComponents N)) = k from Prod.ext rfl hy] at h3
            refine ⟨h3, ?_⟩
            rw [mem_preimage, h.height (_, p.2) (lt_abs_units_mul k.1 hp0), units_mul_units_mul]
            exact hp
        rw [h2]
        refine (IsPreconnected.prod ?_ isPreconnected_connectedComponent).image _ ?_
        · exact ((hO.preimage_mono fun a b h => sub_le_sub_right h r).inter
            ordConnected_Ioi).isPreconnected
        · exact j.continuousOn.comp (by fun_prop) fun p hp =>
            h.mem_source (p := (_, p.2)) (lt_abs_units_mul k.1 hp.1.2) }
  time_smul k g x _ := by rw [hτG]
  mem_free x hx := (hσ x hx).trans_lt hδ
  notMem_neck k x hx hxk := (hσ x hx).not_gt (lt_abs_of_lt_units_mul hxk.1)

variable {hτ : Continuous τ} {hτG : ∀ (g : G) x, τ (g • x) = τ x}
  {hf : IsLocalFrameOn J E' ∞ f univ} {he : IsLocalFrameOn I E ∞ e univ}
  {hN : ∀ (g : G) (y : N), g • y ∈ connectedComponent y} {hs : 0 ≤ s} {δ : ℝ} {hδ : s < δ} {r : ℝ}
  {σ : M → ℝ} {hσ : ∀ x, 0 < σ x → |τ x| ≤ s} [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [Finite G]
  {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q} {S : SliceTerm hf q} {ht : IsTwist f q} {V : Set N}
  {ρ : ℝ → ℝ}

/-- **Terms on both sides** are perturbations along the slices. -/
theorem isSlicedBy_slicing (hP : P.IsSideTerm S τ R j ρ s) (hS : S.IsLoopSum ht V)
    (hρ : ∀ t, |t| < δ → ρ t = 0) (hPs : ∀ x ∈ P.support, σ x ≤ 0) :
    P.IsSlicedBy (h.slicing hτ hτG hf he hN hs hδ r hσ) := by
  have h1 : ∀ (t : ℝ) (φ : M → ℝ) (b : Fin 4 → M → ℍ[ℝ]),
      sliceForm R j (fun i x => φ x • b i x) t =
        fun i y => φ (j (t, y)) • sliceForm R j b t i y := fun t φ b => by
    simp only [sliceForm, productForm, Finset.smul_sum, smul_comm (φ _)]
    rfl
  refine ⟨⟨fun {B b} hB hb hb0 => ?_, fun {B b φ} hB hb hφ => ?_⟩, hPs⟩ <;> funext i x
  · rcases le_or_gt |τ x| s with hx | hx
    · exact Perturbation.deriv_eq_zero_of_majorant hB hb (hP.majorant_eq_zero _ _ hx) i
    obtain ⟨y, hy⟩ := h.exists_eq (show τ x ∈ {t | s < |t|} from hx)
    refine congrFun (eq_zero_of_sum_selfDualTurn (h.turn_mem y)
      (w := fun k => P.deriv B b k x) fun i => ?_) i
    have h2 := hP.deriv_eq i y hB hb hx
    rw [hy] at h2
    rw [h2]
    by_cases hx' : |τ x| < δ
    · rw [hρ _ hx', zero_smul]
    · have h3 : sliceForm R j b (τ x) = fun i y => (0 : ℝ) • (0 : ℍ[ℝ]) := funext₂ fun i y => by
        have h4 : ∀ k, b k (j (τ x, y)) = 0 := fun k => hb0 k _ fun h4 => hx' (by
          have h5 : |τ (j (τ x, y))| < δ := h4
          rwa [h.height (_, y) hx] at h5)
        simp [sliceForm, productForm, h4]
      rw [h3, hS.deriv_smul (sliceForm R j B (τ x)) (fun _ _ => 0) (φ := fun _ => 0)
        fun _ _ _ => rfl]
      exact (congrArg _ (zero_smul ℝ _)).trans (smul_zero _)
  · have hφb := hb.fun_smul hφ.contMDiff hφ.smul
    rcases le_or_gt |τ x| s with hx | hx
    · rw [Perturbation.deriv_eq_zero_of_majorant hB hb (hP.majorant_eq_zero _ _ hx) i,
        Perturbation.deriv_eq_zero_of_majorant hB hφb (hP.majorant_eq_zero _ _ hx) i, smul_zero]
    obtain ⟨y, hy⟩ := h.exists_eq (show τ x ∈ {t | s < |t|} from hx)
    refine sub_eq_zero.1 (congrFun (eq_zero_of_sum_selfDualTurn (h.turn_mem y)
      (w := fun k => P.deriv B (fun i x => φ x • b i x) k x - φ x • P.deriv B b k x) fun i => ?_) i)
    have h2 := hP.deriv_eq i y hB hb hx
    have h3 := hP.deriv_eq i y hB hφb hx
    rw [hy] at h2 h3
    simp only [smul_sub, Finset.sum_sub_distrib, smul_comm _ (φ x), ← Finset.smul_sum]
    rw [h3, h2, h1, hS.deriv_smul _ _ fun y y' hy' => ?_]
    · beta_reduce
      rw [hy, smul_comm, sub_self]
    · obtain ⟨k, hk⟩ : ∃ k : ℤˣ, s < ((k : ℤ) : ℝ) * τ x := by
        rcases lt_abs.1 hx with h4 | h4
        · exact ⟨1, by simpa using h4⟩
        · exact ⟨-1, by simpa using h4⟩
      have h4 (z : N) : j (τ x, z) ∈ sideColumn τ j s (k, (z : ConnectedComponents N)) := by
        have h5 := h.mem_sideColumn (k := k) hk z
        rwa [units_mul_units_mul] at h5
      refine hφ.eq_of_mem (k, y) _ _ ?_ (h4 y) ?_
      · have h5 := h4 y'
        rwa [ConnectedComponents.coe_eq_coe'.2 hy'] at h5
      · show _ * τ _ - _ = _ * τ _ - _
        rw [h.height (_, y) hx, h.height (_, y') hx]

end IsProductPart

end Slicing

/-! ### The half -/

variable {N M E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace M]
  [ChartedSpace H' M] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) M]
  {g : Fin 3 → (y : N) → TangentSpace J y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}

namespace TwistedHalf

/-- The half `L` is the product of the line with a three-manifold at the times whose absolute value
is larger than `s`.  From the time `r` on both ends of the line are the neck of the half. -/
structure HasSides (L : TwistedHalf g B b) (f : Fin 3 → (y : M) → TangentSpace J y)
    (A : M → Matrix (Fin 4) (Fin 4) ℝ) (φ : ℤˣ → M → N) (τ : L.toPiece → ℝ)
    (j : OpenPartialHomeomorph (ℝ × M) L.toPiece) (s r : ℝ) : Prop where
  isProductPart : IsProductPart (Fin 2 → ℤˣ) f L.toPiece.frame {t | s < |t|} τ A j
  contMDiff_time : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ τ
  time_smul (k : Fin 2 → ℤˣ) (x : L.toPiece) : τ (k • x) = τ x
  exists_eq (z : N) : ∃ k y, φ k y = z
  neck_eq (k : ℤˣ) (t : ℝ) (y : M) : 0 < t → L.neck (t, φ k y) = j (((-k : ℤˣ) : ℤ) * (t + r), y)
  neckTime_eq (x y : L.toPiece) : τ x = τ y → L.neckTime x = L.neckTime y
  abs_le (x : L.toPiece) : 0 < L.time x → |τ x| ≤ s

namespace HasSides

variable {L : TwistedHalf g B b} {f : Fin 3 → (y : M) → TangentSpace J y}
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {φ : ℤˣ → M → N} {τ : L.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) L.toPiece} {s r : ℝ} (h : L.HasSides f A φ τ j s r)
include h

/-- The time on the neck. -/
theorem neckTime_eq_sub (hsr : s ≤ r) {x : L.toPiece} (hx : r < |τ x|) :
    L.neckTime x = |τ x| - r := by
  obtain ⟨k, hk⟩ : ∃ k : ℤˣ, ((k : ℤ) : ℝ) * |τ x| = τ x := by
    rcases abs_choice (τ x) with h1 | h1 <;> rw [h1]
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  have h1 := h.neck_eq (-k) (|τ x| - r) (j.symm x).2 (sub_pos.2 hx)
  rw [neg_neg, sub_add_cancel, hk, h.isProductPart.apply_symm_side (hsr.trans_lt hx)] at h1
  exact (congrArg L.neckTime h1).symm.trans (L.isProductEnd.height (_, _) (sub_pos.2 hx))

/-- Sides with a later start. -/
theorem later [Nonempty N] (d : ℝ≥0) : (L.later d).HasSides f A φ τ j s (r + 2 + d) where
  isProductPart := h.isProductPart
  contMDiff_time := h.contMDiff_time
  time_smul := h.time_smul
  exists_eq := h.exists_eq
  neck_eq k t y ht := by
    rw [later_neck, h.neck_eq k _ y (by positivity)]
    congr 3
    ring
  neckTime_eq x y hxy := congrArg (fun t => lateTime (t - d)) (h.neckTime_eq x y hxy)
  abs_le := h.abs_le

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [IsManifold J ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold J M] [CompactSpace M] [T2Space M] [LocallyConnectedSpace M]
  {hf : IsLocalFrameOn J E' ∞ f univ} {hg : IsLocalFrameOn J E' ∞ g univ}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] {S : SliceTerm hf pairTwist}
  {S' : SliceTerm hg pairTwist} {ht : IsTwist f pairTwist} {V : Set M} {V' : Set N} {a : ℝ}
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {ϑ : Type}

/-- **Data without insertions on a half with two sides**, if the term `S'` on the slices of the neck
is the term `S` on those of the sides. -/
theorem isCountData (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y) (hS : S.IsLoopSum ht V)
    (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) (hV' : ∀ s y, φ s y ∈ V' ↔ y ∈ V)
    (hM : ∀ (g : Fin 2 → ℤˣ) (y : M), g • y ∈ connectedComponent y)
    (hSS' : ∀ X (s : ℤˣ) i y, S'.toFun X i (φ s y) =
      S.toFun (fun i y => -((s : ℤ) : ℝ) • X i (φ s y)) i y)
    (hSd : ∀ X Y (s : ℤˣ) i y, S'.deriv X Y i (φ s y) =
      S.deriv (fun i y => -((s : ℤ) : ℝ) • X i (φ s y))
        (fun i y => -((s : ℤ) : ℝ) • Y i (φ s y)) i y)
    (hs : 0 ≤ s) (hsa : s < a / 2) (har : a ≤ r) (hP : P.IsSideTerm S τ A j (gapCut a) s)
    (hPs : P.support = {x | |τ x| < a / 2 ∨ (j.symm x).2 ∈ V}ᶜ)
    (hW : ∀ x, IsPreconnected ({x | |τ x| < a / 2 ∨ (j.symm x).2 ∈ V} ∩ connectedComponent x))
    (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin ([] : List (Place L.toPiece)).length) ϑ ℂ) :
    L.IsCountData S' V' [] P C := by
  have h0 := h.isProductPart
  have ha : 0 < a := by linarith
  have hτ := h.contMDiff_time.continuous
  have : IsEmpty (Fin ([] : List (Place L.toPiece)).length) := inferInstanceAs (IsEmpty (Fin 0))
  have hs1 : ∀ k : ℤˣ, -((k : ℤ) : ℝ) * -((k : ℤ) : ℝ) = 1 := fun k => by
    rw [neg_mul_neg]
    exact_mod_cast Int.units_coe_mul_self k
  have hk : ∀ k : ℤˣ, (((-k : ℤˣ) : ℤ) : ℝ) = -((k : ℤ) : ℝ) := fun k => by
    rw [Units.val_neg, Int.cast_neg]
  have hr : ∀ {t : ℝ} (k : ℤˣ), 0 < t → s < |((k : ℤ) : ℝ) * (t + r)| := fun {t} k ht =>
    lt_abs_units_mul k (by linarith)
  have hsl : ∀ {t : ℝ} (k : ℤˣ) (X : Fin 4 → L.toPiece → ℍ[ℝ]), 0 < t →
      (fun i y => -((k : ℤ) : ℝ) • sliceForm B L.neck X t i (φ k y)) =
        sliceForm A j X (((-k : ℤˣ) : ℤ) * (t + r)) := fun {t} k X ht => funext₂ fun i y => by
    simp only [sliceForm, productForm, h.neck_eq k t y ht, hB, Matrix.smul_apply, smul_eq_mul,
      Finset.smul_sum, smul_smul, ← mul_assoc, hs1, one_mul]
  have hsd : ∀ (k : ℤˣ) (Q : Matrix (Fin 4) (Fin 4) ℝ),
      selfDualTurn (-((k : ℤ) : ℝ) • Q) = selfDualTurn Q := fun k Q => by
    ext i l
    simp only [selfDualTurn, minor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      mul_mul_mul_comm, hs1, one_mul]
  have hgap : ∀ {t : ℝ} (k : ℤˣ), 0 < t → gapCut a (((k : ℤ) : ℝ) * (t + r)) = 1 :=
    fun {t} k ht => (isGap_gapCut ha).eq_one (by
      rw [abs_units_mul, abs_of_pos (by linarith)]
      linarith)
  have hjW : IsOpen {x | |τ x| < a / 2 ∨ (j.symm x).2 ∈ V} := by
    convert (isOpen_lt hτ.abs continuous_const).union ((continuous_snd.comp_continuousOn
      j.continuousOn_symm).isOpen_inter_preimage j.open_target hV) using 1
    ext x
    exact ⟨fun hx => (lt_or_ge |τ x| (a / 2)).imp_right fun h1 =>
      ⟨h0.target_eq.superset (hsa.trans_le h1), hx.resolve_left h1.not_gt⟩,
        fun hx => hx.imp_right And.right⟩
  choose k y hky using h.exists_eq
  exact
  { isEndTerm :=
      { isLocalOver := fun u v x huv => hP.isLocalOver u v x fun z hz => huv z
          (congrArg (max 0) (h.neckTime_eq z x hz))
        toFun_eq := fun {X t} i z hX ht => by
          obtain ⟨k, y, rfl⟩ := h.exists_eq z
          rw [h.neck_eq k t y ht, hB, hsd, hP.toFun_eq i y hX (hr _ ht), hgap _ ht, hSS',
            hsl k X ht]
        deriv_eq := fun {X Y t} i z hX hY ht => by
          obtain ⟨k, y, rfl⟩ := h.exists_eq z
          rw [h.neck_eq k t y ht, hB, hsd, hP.deriv_eq i y hX hY (hr _ ht), hgap _ ht, hSd,
            hsl k X ht, hsl k Y ht] }
    exists_hasDomain := ⟨0, fun u v huv => funext fun x => by
      rcases le_or_gt |τ x| s with hx | hx
      · rw [hP.majorant_eq_zero u x hx, hP.majorant_eq_zero v x hx]
      · exact hP.isLocalOver u v x fun z hz => huv (not_lt.1 fun h1 =>
          (h.abs_le z h1).not_gt (by rwa [hz]))⟩
    exists_isSlicedBy := ⟨0, h0.slicing hτ h.time_smul hf L.toPiece.isLocalFrameOn hM hs hsa r
      h.abs_le, fun z => (-k z, (y z : ConnectedComponents M)),
      { mem_neck := fun {t} z ht => by
          have h1 := h.neck_eq (k z) t (y z) ht
          rw [hky] at h1
          rw [h1]
          exact h0.mem_sideColumn (by linarith) (y z)
        time_eq := fun {t} z ht => by
          have h1 := h.neck_eq (k z) t (y z) ht
          rw [hky] at h1
          show ((-k z : ℤˣ) : ℤ) * τ (L.neck (t, z)) - r = t
          rw [h1, h0.height (_, y z) (hr _ ht), units_mul_units_mul, add_sub_cancel_right]
        pos := fun {x} z hx hx0 => by
          have h1 : 0 < ((-k z : ℤˣ) : ℤ) * τ x - r := hx0
          have h2 := lt_abs_of_lt_units_mul (sub_pos.1 h1)
          rw [h.neckTime_eq_sub (by linarith) h2]
          exact sub_pos.2 h2
        Ioi_subset := fun _ => Ioi_subset_Ioi (by linarith) },
      h0.isSlicedBy_slicing hP hS (fun t ht => gapCut_eq_zero ha ht.le) fun x hx =>
        not_lt.1 fun h1 => hPs.subset hx (.inl ((h.abs_le x h1).trans_lt hsa))⟩
    isAdmissible := ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      isEmptyElim⟩
    isAt := ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      fun {i} => isEmptyElim i, fun {i} => isEmptyElim i⟩
    runsIn := isEmptyElim
    exists_region_subset := ⟨0, isEmptyElim⟩
    exists_isFreePart := ⟨{x | |τ x| < a / 2 ∨ (j.symm x).2 ∈ V},
      { isOpen := hjW
        smul_mem := fun g x hx => by
          rcases lt_or_ge |τ x| (a / 2) with h1 | h1
          · exact .inl (by rwa [h.time_smul])
          · have h2 : s < |τ x| := hsa.trans_le h1
            refine .inr ?_
            have h3 := hx.resolve_left h1.not_gt
            rw [← h0.apply_symm_side h2, ← h0.smul g _ _ h2, h0.symm_apply_side h2]
            exact hVG g _ h3
        isPreconnected := hW
        neck_mem_iff := fun {t z} ht => by
          obtain ⟨k, y, rfl⟩ := h.exists_eq z
          rw [h.neck_eq k t y ht, mem_ofPred_eq, h0.height (_, y) (hr _ ht),
            h0.symm_apply_side (hr _ ht), hV', abs_units_mul, abs_of_pos (by linarith)]
          exact or_iff_right (by linarith)
        disjoint := by
          rw [hPs]
          exact disjoint_compl_right
        exists_subset := ⟨0, fun x hx => .inl ((h.abs_le x hx).trans_lt hsa)⟩ }, isEmptyElim⟩ }

end HasSides

end TwistedHalf

end FurtherProofs.PropertyP
