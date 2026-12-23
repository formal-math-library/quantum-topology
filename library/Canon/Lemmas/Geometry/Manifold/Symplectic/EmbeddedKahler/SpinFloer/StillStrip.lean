/-
Strips with spin frames that stand still at both ends, and their gluing.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.TurnedStrip
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Edges
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.StripGauge

/-!
# Strips that stand still

Two strips with spin frames that stand still where they meet glue to a strip with a spin frame.
There the ratio of a system of orientations to signs of the normal forms is the product.

## Main definitions

* `SpinFloer.IsStillStrip`: strips with spin frames that stand still at both ends.

## Main results

* `SpinFloer.exists_isStillStrip`: still strips from still maps and frames.
* `SpinFloer.IsStillStrip.exists_glue`: glued strips and their ratios.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open SeidelSmith.StripIndex (IsEndBasis IsStripGauge)
open scoped Manifold ContDiff

noncomputable section

namespace SpinFloer

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {T₀ T₁ : Set M}
  {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁}

/-- The turning frame at a common point ends at the frame of the first submanifold. -/
theorem Caps.base_endRotation_one (c : Caps A₀ A₁) (z : ↥(T₀ ∩ T₁)) (k : ℤ) (v : Fin d → ℂ) :
    (c.base z * TR.endRotation (shiftEnd k (c.angle z)) 1) v = A₀.complexFrame (c.fst z) v := by
  rw [endRotation_shiftEnd_one, c.rotation]
  rfl

/-- It begins at the frame of the second submanifold. -/
theorem Caps.base_endRotation_zero (c : Caps A₀ A₁) (z : ↥(T₀ ∩ T₁)) (a : Fin d → ℝ)
    (v : Fin d → ℂ) : (c.base z * TR.endRotation a 0) v = A₁.complexFrame (c.snd z) v :=
  congrArg (A₁.complexFrame (c.snd z)) (funext fun i => by simp [TR.endRotation_apply])

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- The strip `r` over the class `φ`, whose frame is a spin frame with `k` full turns at the second
end, stands still beyond the time `R`. -/
structure IsStillStrip (c : Caps A₀ A₁) {x y : ↥(T₀ ∩ T₁)} (φ : WhitneyClass T₀ T₁ (x : M) y)
    (k : ℤ) (R : ℝ) (r : StripRep d M) : Prop where
  pos : 0 < R
  isOver : r.IsOver φ
  isSpinFrame : IsSpinFrame c r x y k fun _ => .id ℝ _
  left : ∀ s t : ℝ, t ≤ -R → r.map (s, t) = x ∧
    r.frame (s, t) = c.base x * TR.endRotation (c.angle x) s ∧
    r.potential (s, t) = diagI (c.angle x)
  right : ∀ s t : ℝ, R ≤ t → r.map (s, t) = y ∧
    r.frame (s, t) = c.base y * TR.endRotation (shiftEnd k (c.angle y)) s ∧
    r.potential (s, t) = diagI (shiftEnd k (c.angle y))

variable {c : Caps A₀ A₁} {x y z : ↥(T₀ ∩ T₁)} {φ : WhitneyClass T₀ T₁ (x : M) y}
  {φ' : WhitneyClass T₀ T₁ (y : M) z} {k k' : ℤ} {R : ℝ} {r r' : StripRep d M}

namespace IsStillStrip

/-- Its potential stands still. -/
theorem isStatic (h : IsStillStrip c φ k R r) :
    IsStatic (c.angle x) (shiftEnd k (c.angle y)) R r.potential := fun s t =>
  ⟨fun ht => (h.left s t ht).2.2, fun ht => (h.right s t ht).2.2⟩

/-- Its potential has the angles at the common points as ends. -/
theorem isPotential (h : IsStillStrip c φ k R r) :
    IsPotential (c.angle x) (shiftEnd k (c.angle y)) r.potential :=
  isPotential_of_endLimits h.isOver.2.2.2.1
    ((EndLimit.const _ _).congr (T₀ := R) fun p _ ht =>
      (h.left p.1 p.2 (by simp at ht; linarith)).2.2)
    ((EndLimit.const _ _).congr (T₀ := R) fun p _ ht => (h.right p.1 p.2 (by simpa using ht)).2.2)

/-- It has a normal form. -/
theorem isNormalStrip (h : IsStillStrip c φ k R r) :
    IsNormalStrip φ (c.angle x) (shiftEnd k (c.angle y)) r :=
  ⟨h.isOver, h.isSpinFrame.map_smul_I, h.isPotential, c.isGeneric x, (c.isGeneric y).shiftEnd k⟩

/-- It does not depend on late times. -/
theorem isStaticBeyond (h : IsStillStrip c φ k R r) : r.IsStaticBeyond R := by
  intro s t t' htt ht ht'
  have hR := h.pos
  rcases le_abs.1 ht with h1 | h1 <;> rcases le_abs.1 ht' with h2 | h2
  · obtain ⟨a1, a2, a3⟩ := h.right s t h1
    obtain ⟨b1, b2, b3⟩ := h.right s t' h2
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  · nlinarith
  · nlinarith
  · obtain ⟨a1, a2, a3⟩ := h.left s t (by linarith)
    obtain ⟨b1, b2, b3⟩ := h.left s t' (by linarith)
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩

/-- It stands still beyond every later time. -/
theorem mono (h : IsStillStrip c φ k R r) {R' : ℝ} (hR : R ≤ R') : IsStillStrip c φ k R' r :=
  ⟨h.pos.trans_le hR, h.isOver, h.isSpinFrame, fun s t ht => h.left s t (by linarith),
    fun s t ht => h.right s t (hR.trans ht)⟩

end IsStillStrip

/-- **Still strips** from strips whose maps and spin frames stand still. -/
theorem exists_isStillStrip (hB : ∀ z ∈ T₀ ∩ T₁, ∃ B θ, IsEndBasis (d := d) T₀ T₁ z B θ)
    (hr : r.IsOver φ) {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hG : IsSpinFrame c r x y k G)
    (hl : ∀ p ∈ strip, p.2 ≤ -R → r.map p = x ∧
      r.frame p * G p = c.base x * TR.endRotation (c.angle x) p.1)
    (hl' : ∀ p ∈ strip, R ≤ p.2 → r.map p = y ∧
      r.frame p * G p = c.base y * TR.endRotation (shiftEnd k (c.angle y)) p.1) :
    ∃ (R' : ℝ) (q : StripRep d M), IsStillStrip c φ k R' q := by
  classical
  obtain ⟨S, hS, hS'⟩ := exists_static_potential (c.angle x) (shiftEnd k (c.angle y))
  set q : StripRep d M := (fun p => if p ∈ strip then r.map p else if p.2 ≤ 0 then x else y,
    fun p => if p ∈ strip then r.frame p * G p else if p.2 ≤ 0 then
      c.base x * TR.endRotation (c.angle x) p.1 else
        c.base y * TR.endRotation (shiftEnd k (c.angle y)) p.1,
    fun p => Ring.inverse (G p) * r.coframe p, S)
  have hq : ∀ p ∈ strip, q.map p = r.map p ∧ q.frame p = r.frame p * G p ∧
      q.coframe p = Ring.inverse (G p) * r.coframe p := fun p hp => ⟨if_pos hp, if_pos hp, rfl⟩
  have hn := isNormalStrip_of_gauge hr (hG.isStripGauge hr)
    (by simpa [shiftEnd_zero] using c.isEndBasis x (hB x x.2) 0) (c.isEndBasis y (hB y y.2) k) hq hS
  have hedge : ∀ {T : Set M} {A : SpinSubmanifold d T} {f g : A.Frame} {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      A.IsSpinEdge f g (fun t => r.map (s, t)) (fun t v => r.frame (s, t) (G (s, t) v)) →
      A.IsSpinEdge f g (fun t => q.map (s, t)) fun t => q.frame (s, t) :=
    fun hs ⟨γ, hγ, h⟩ => ⟨γ, hγ, fun t => by
      obtain ⟨e1, e2, -⟩ := hq (_, t) ⟨hs, mem_univ _⟩
      exact ⟨(h t).1.trans e1.symm, fun v => (DFunLike.congr_fun e2 v).trans ((h t).2 v)⟩⟩
  have hend : ∀ {w : M} {σ : ℤˣ} {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      EndLimit (fun p => r.frameInChart w p * G p) l σ →
      ConvergesAtEnd (fun p => (q.frameInChart w p).comp (.id ℝ _)) l σ := fun h =>
    (h.congr (T₀ := 0) fun p hp _ => by
      rw [frameInChart_eq, frameInChart_eq, (hq p hp).1, (hq p hp).2.1]
      rfl).convergesAtEnd
  have hgauge := hG.isStripGauge hr
  refine ⟨max R 1, q, lt_max_of_lt_right one_pos, hn.isOver, ⟨contDiffOn_const,
    fun _ _ => bijective_id, hn.map_smul_I, hedge (right_mem_Icc.2 zero_le_one) hG.edge_fst,
    hedge (left_mem_Icc.2 zero_le_one) hG.edge_snd, hend hgauge.left, hend hgauge.right⟩,
    fun s t ht => ?_, fun s t ht => ?_⟩
  · have h1 : t ≤ -1 := ht.trans (neg_le_neg (le_max_right R 1))
    have h2 : t ≤ -R := ht.trans (neg_le_neg (le_max_left R 1))
    by_cases hp : ((s, t) : ℝ × ℝ) ∈ strip
    · exact ⟨(if_pos hp).trans (hl _ hp h2).1, (if_pos hp).trans (hl _ hp h2).2, (hS' s t).1 h1⟩
    · exact ⟨(if_neg hp).trans (if_pos (by linarith)), (if_neg hp).trans (if_pos (by linarith)),
        (hS' s t).1 h1⟩
  · have h1 : 1 ≤ t := (le_max_right R 1).trans ht
    have h2 : R ≤ t := (le_max_left R 1).trans ht
    by_cases hp : ((s, t) : ℝ × ℝ) ∈ strip
    · exact ⟨(if_pos hp).trans (hl' _ hp h2).1, (if_pos hp).trans (hl' _ hp h2).2, (hS' s t).2 h1⟩
    · exact ⟨(if_neg hp).trans (if_neg (by linarith)), (if_neg hp).trans (if_neg (by linarith)),
        (hS' s t).2 h1⟩

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)} {o : CoherentOrientation 𝒥 T₀ T₁}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} {ε ε' : ℤˣ}

/-- **Still strips glue**, the second one with its frame turned as the first one ends.  The ratio is
the product. -/
theorem IsStillStrip.exists_glue [T2Space M]
    (hB : ∀ z ∈ T₀ ∩ T₁, ∃ B θ, IsEndBasis (d := d) T₀ T₁ z B θ)
    (h : IsStillStrip c φ k R r) (h' : IsStillStrip c φ' k' R r')
    (hs : IsSignSystem fun _ _ => sgn) (hJ : complexPath d M ∈ 𝒥)
    (hε : HasNormalRatio o sgn φ (complexPath d M) r ε)
    (hε' : HasNormalRatio o sgn φ' (complexPath d M) r' ε') :
    ∃ q : StripRep d M, IsSpinFrame c q x z (k + k') (fun _ => .id ℝ _) ∧
      IsNormalStrip (juxtapose φ φ') (c.angle x) (shiftEnd (k + k') (c.angle z)) q ∧
      HasNormalRatio o sgn (juxtapose φ φ') (complexPath d M) q (ε * ε') := by
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : M) (v : Fin d → ℂ),
      complexPath d M s q v = (Complex.I • v : Fin d → ℂ) := fun s _ q v => complexPath_apply s q v
  -- the turned second strip
  set q' := turnStrip k r'
  have hq' : IsNormalStrip φ' (shiftEnd k (c.angle y)) (shiftEnd k (shiftEnd k' (c.angle z))) q' :=
    isNormalStrip_turnStrip h'.isOver (h'.isSpinFrame.isStripGauge h'.isOver)
      (c.isEndBasis y (hB y y.2) k) (by rw [shiftEnd_add]; exact c.isEndBasis z (hB z z.2) _)
      h'.isPotential
  have hqε := hε'.turn hJ hi hs h'.isNormalStrip hq'
  have hl : ∀ s t : ℝ, t ≤ -R → q'.map (s, t) = y ∧
      q'.frame (s, t) = c.base y * TR.endRotation (shiftEnd k (c.angle y)) s := fun s t ht => by
    obtain ⟨e1, e2, -⟩ := h'.left s t ht
    refine ⟨e1, ?_⟩
    show r'.frame (s, t) * _ = _
    rw [e2, mul_assoc, endRotation_mul_shift]
  have hr : ∀ s t : ℝ, R ≤ t → q'.map (s, t) = z ∧
      q'.frame (s, t) = c.base z * TR.endRotation (shiftEnd k (shiftEnd k' (c.angle z))) s :=
    fun s t ht => by
    obtain ⟨e1, e2, -⟩ := h'.right s t ht
    refine ⟨e1, ?_⟩
    show r'.frame (s, t) * _ = _
    rw [e2, mul_assoc, endRotation_mul_shift]
  have hst : q'.IsStaticBeyond R := fun s t t' htt ht ht' => by
    obtain ⟨e1, e2, e3⟩ := h'.isStaticBeyond s t t' htt ht ht'
    refine ⟨e1, congrArg (· * _) e2, ?_⟩
    show turnPotential k r'.potential (s, t) = turnPotential k r'.potential (s, t')
    simp only [turnPotential, e3]
  obtain ⟨T₁, hT₁⟩ := hε.glue hJ hi hs h.isNormalStrip hq' h.isStaticBeyond hst h.isStatic
    (h'.isStatic.turn k) (fun s _ => by
      rw [abs_of_pos h.pos, (h.right s R le_rfl).2.1, (hl s (-R) le_rfl).2]) hqε
  set T := max T₁ R
  obtain ⟨hq, hqe⟩ := hT₁ T (le_max_left _ _)
  have hR := h.pos
  have hT : R ≤ T := le_max_right _ _
  have hedge : ∀ {S : Set M} {A : SpinSubmanifold d S} {f g h : A.Frame} {s : ℝ}, s = 0 ∨ s = 1 →
      A.incl g.1.1 = y →
      (∀ v, (c.base y * TR.endRotation (shiftEnd k (c.angle y)) s) v = A.complexFrame g v) →
      A.IsSpinEdge f g (fun t => r.map (s, t)) (fun t => r.frame (s, t)) →
      A.IsSpinEdge g h (fun t => r'.map (s, t)) (fun t => r'.frame (s, t)) →
      A.IsSpinEdge f h (fun t => (r.glue q' T).map (s, t)) fun t => (r.glue q' T).frame (s, t) := by
    intro S A f g h₀ s hs hg hgv h1 ⟨γ, hγ, hγ'⟩
    have h2 : A.IsSpinEdge g h₀ (fun t => q'.map (s, t)) fun t => q'.frame (s, t) :=
      ⟨γ, hγ, fun t => ⟨(hγ' t).1, fun v => ((hγ' t).2 v).symm ▸
        congrArg (r'.frame (s, t)) (endRotation_shiftEnd_edge k hs v)⟩⟩
    obtain ⟨γ, hγ, hγ'⟩ := h1.glue h2 (fun t (ht : t ≥ T) => by
        obtain ⟨e1, e2, -⟩ := h.right s t (hT.trans ht)
        exact ⟨e1.trans hg.symm, fun v => by rw [e2, hgv]⟩) fun t ht => by
        obtain ⟨e1, e2⟩ := hl s t (by linarith)
        exact ⟨e1.trans hg.symm, fun v => by rw [e2, hgv]⟩
    refine ⟨γ, hγ, fun t => ⟨(hγ' t).1, fun v => ?_⟩⟩
    rw [← (hγ' t).2]
    simp only [StripRep.glue, StripRep.frame]
    split_ifs <;> rfl
  have hend : ∀ {w : M} {σ : ℤˣ} {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ : Fin d → ℝ},
      (∀ s t : ℝ, R + T ≤ ((σ : ℤ) : ℝ) * t → (r.glue q' T).map (s, t) = w ∧
        (r.glue q' T).frame (s, t) = B * TR.endRotation θ s) →
      ConvergesAtEnd (fun p => ((r.glue q' T).frameInChart w p).comp (.id ℝ _))
        (fun s => B.comp (TR.endRotation θ s)) σ := fun {w σ B θ} h => by
    refine ((EndLimit.of_fst (contDiff_const.clm_comp (TR.contDiff_endRotation θ)).contDiffOn
      σ).congr (T₀ := R + T) fun p _ ht => ?_).convergesAtEnd
    obtain ⟨e1, e2⟩ := h p.1 p.2 ht
    rw [frameInChart_eq, show (r.glue q' T).map p = w from e1, chartDeriv_self,
      show (r.glue q' T).frame p = _ from e2]
    rfl
  refine ⟨_, ⟨contDiffOn_const, fun _ _ => bijective_id, hq.map_smul_I,
    hedge (Or.inr rfl) (c.incl_fst y) (c.base_endRotation_one y k) h.isSpinFrame.edge_fst
      h'.isSpinFrame.edge_fst,
    hedge (Or.inl rfl) (c.incl_snd y) (c.base_endRotation_zero y _) h.isSpinFrame.edge_snd
      h'.isSpinFrame.edge_snd, hend fun s t ht => ?_, hend fun s t ht => ?_⟩,
    shiftEnd_add k k' (c.angle z) ▸ hq, hqe⟩
  · have h0 : t ≤ -(R + T) := by simp at ht; linarith
    obtain ⟨e1, e2, -⟩ := h.left s (t + T) (by linarith)
    exact ⟨(if_pos (by linarith : t ≤ 0)).trans e1, (if_pos (by linarith : t ≤ 0)).trans e2⟩
  · have h0 : R + T ≤ t := by simpa using ht
    obtain ⟨e1, e2⟩ := hr s (t - T) (by linarith)
    rw [← shiftEnd_add]
    exact ⟨(if_neg (by linarith : ¬ t ≤ 0)).trans e1, (if_neg (by linarith : ¬ t ≤ 0)).trans e2⟩

end SpinFloer
