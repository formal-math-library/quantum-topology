/-
A stacking of special ribbon graphs is unique up to isotopy.
-/
import Canon.Lemmas.Hecke.FlagIsotopy
import Canon.Lemmas.Hecke.SegmentGlue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Stackings are unique

`IsStacking R₁ R₂ R` prescribes the flags of `R` below and above the height `1/2`.  We show that
these determine all flags of `R`: two stackings of the same pair have the same flags, hence are
isotopic and have one class in the skein module.  The middle height is reached only on the finitely
many end segments of the lower graph, so along a horizontal or vertical segment in the parameters
of a band or annulus the height changes side finitely often; reading the parameters of one graph in
those of the other is therefore monotone.

## Main results

* `Homfly.SpecialRibbonGraph.IsStacking.flags_eq`: two stackings of a pair have the same flags.
* `Homfly.SpecialRibbonGraph.IsStacking.isotopic`: they are isotopic.
* `Homfly.skeinClass_eq_of_isStacking`: they have one class in the skein module.
-/

open Set Topology unitInterval

namespace Homfly

namespace SpecialRibbonGraph

variable {N : ℕ} {ℓ₀ ℓ₁ ℓ₂ : FramedPoints}

section Points

variable (R : SpecialRibbonGraph N ℓ₀ ℓ₁)

/-- The bands and annuli of a graph, without its coupons. -/
noncomputable def strandMap : C((Fin R.bands × I × I) ⊕ (Fin R.annuli × Circle × I), ℂ × ℝ) :=
  R.toFun.comp ⟨Sum.map id Sum.inl, continuous_id.sumMap continuous_inl⟩

/-- A point of a band is either one of those on which the graph is injective or a slot point of
the coupon to which the band is attached there. -/
theorem band_point_cases (b : Fin R.bands) (t s : I) :
    (∀ b' e s', (Sum.inl (b, t, s) : (Fin R.bands × I × I) ⊕ (Fin R.annuli × Circle × I) ⊕
        (Fin R.coupons × I × I)) = .inl (b', if e then 1 else 0, s') →
      (R.attach (b', e)).isLeft) ∨
    ∃ e c j, t = (if e then 1 else 0) ∧ R.attach (b, e) = .inr (c, j) ∧
      R.toFun (.inl (b, t, s)) = R.toFun (.inr (.inr (c, couponSlot N j s, 0))) := by
  by_cases h : ∀ b' e s', (Sum.inl (b, t, s) : (Fin R.bands × I × I) ⊕
      (Fin R.annuli × Circle × I) ⊕ (Fin R.coupons × I × I)) =
        .inl (b', if e then 1 else 0, s') → (R.attach (b', e)).isLeft
  · exact Or.inl h
  · push Not at h
    obtain ⟨b', e, s', he, hl⟩ := h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rcases ha : R.attach (b, e) with p | ⟨c, j⟩
    · simp [ha] at hl
    · have := R.attach_spec b e
      rw [ha] at this
      exact Or.inr ⟨e, c, j, rfl, ha, this s⟩

/-- Two slots with a common point are one slot at one parameter. -/
theorem couponSlot_inj {j j' : Fin N} {s s' : I} (h : couponSlot N j s = couponSlot N j' s') :
    j = j' ∧ s = s' := by
  have hN : (0 : ℝ) < 4 * N := by
    have : 0 < N := j.pos
    positivity
  have hval : ∀ (i : Fin N) (u : I), (couponSlot N i u : ℝ) = (4 * (i : ℝ) + 1 + u) / (4 * N) := by
    intro i u
    have hi : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    have hmem : (4 * (i : ℝ) + 1 + u) / (4 * N) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [u.2.1, (i : ℕ).cast_nonneg (α := ℝ)]) hN.le,
        by rw [div_le_one hN]; linarith [u.2.2]⟩
    rw [couponSlot, projIcc_of_mem zero_le_one hmem]
  have he := congrArg (Subtype.val : I → ℝ) h
  rw [hval, hval, div_left_inj' hN.ne'] at he
  have hj : (j : ℕ) = (j' : ℕ) := by
    rcases lt_trichotomy (j : ℕ) (j' : ℕ) with h' | h' | h'
    · exfalso
      have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h'
      linarith [s.2.2, s'.2.1]
    · exact h'
    · exfalso
      have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h'
      linarith [s.2.1, s'.2.2]
  refine ⟨Fin.ext hj, Subtype.ext ?_⟩
  have : (j : ℝ) = j' := by exact_mod_cast hj
  linarith

/-- A band and an annulus have no point in common. -/
theorem band_ne_annulus (b : Fin R.bands) (t s : I) (z : Fin R.annuli × Circle × I) :
    R.toFun (.inl (b, t, s)) ≠ R.toFun (.inr (.inl z)) := by
  intro h
  rcases R.band_point_cases b t s with hb | ⟨e, c, j, -, -, hc⟩
  · exact absurd (R.injOn hb (fun _ _ _ h' => by simp at h') h) (by simp)
  · exact absurd (R.injOn (fun _ _ _ h' => by simp at h') (fun _ _ _ h' => by simp at h')
      (hc.symm.trans h)) (by simp)

/-- Outside the coupons a graph is injective. -/
theorem strandMap_injective : Function.Injective R.strandMap := by
  rintro (⟨b, t, s⟩ | z) (⟨b', t', s'⟩ | z') h
  · change R.toFun (.inl (b, t, s)) = R.toFun (.inl (b', t', s')) at h
    rcases R.band_point_cases b t s with hb | ⟨e, c, j, rfl, ha, hc⟩ <;>
      rcases R.band_point_cases b' t' s' with hb' | ⟨e', c', j', rfl, ha', hc'⟩
    · simpa using R.injOn hb hb' h
    · exact absurd (R.injOn hb (fun _ _ _ h' => by simp at h') (h.trans hc')) (by simp)
    · exact absurd (R.injOn (fun _ _ _ h' => by simp at h') hb' (hc.symm.trans h)) (by simp)
    · have := R.injOn (fun _ _ _ h' => by simp at h') (fun _ _ _ h' => by simp at h')
        (hc.symm.trans (h.trans hc'))
      simp only [Sum.inr.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, hs, -⟩ := this
      obtain ⟨rfl, rfl⟩ := couponSlot_inj hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (R.attach.injective (ha.trans ha'.symm))
      rfl
  · exact absurd h (R.band_ne_annulus b t s z')
  · exact absurd h.symm (R.band_ne_annulus b' t' s' z)
  · simpa using R.injOn (fun _ _ _ h' => by simp at h') (fun _ _ _ h' => by simp at h') h

/-- The flags outside the coupons: monotone paths in a band or in an annulus. -/
theorem mem_flags_false {f : I → ℂ × ℝ} : (f, false) ∈ R.flags ↔
    (∃ (b : Fin R.bands) (t s : C(I, I)), Monotone t ∧ Monotone s ∧
      f = fun u => R.toFun (.inl (b, t u, s u))) ∨
    ∃ (a : Fin R.annuli) (θ : C(I, ℝ)) (s : C(I, I)), Monotone θ ∧ Monotone s ∧
      f = fun u => R.toFun (.inr (.inl (a, Circle.exp (θ u), s u))) := by
  simp only [flags, pieceFlags, annulusFlags, mem_union, mem_iUnion, mem_ofPred_eq, Prod.mk.injEq]
  simp

/-- The flags in the coupons. -/
theorem mem_flags_true {f : I → ℂ × ℝ} : (f, true) ∈ R.flags ↔
    ∃ (c : Fin R.coupons) (t s : C(I, I)), Monotone t ∧ Monotone s ∧
      f = fun u => R.toFun (.inr (.inr (c, t u, s u))) := by
  simp only [flags, pieceFlags, annulusFlags, mem_union, mem_iUnion, mem_ofPred_eq, Prod.mk.injEq]
  simp

/-- A point outside the coupons is a flag. -/
theorem const_mem_flags_false (z : (Fin R.bands × I × I) ⊕ (Fin R.annuli × Circle × I)) :
    ((fun _ => R.strandMap z : I → ℂ × ℝ), false) ∈ R.flags := by
  rw [mem_flags_false]
  rcases z with ⟨b, t, s⟩ | ⟨a, w, s⟩
  · exact Or.inl ⟨b, .const I t, .const I s, monotone_const, monotone_const, rfl⟩
  · obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = w := ⟨_, Circle.exp_arg w⟩
    exact Or.inr ⟨a, .const I θ, .const I s, monotone_const, monotone_const, rfl⟩

/-- A point of a coupon is a flag. -/
theorem const_mem_flags_true (c : Fin R.coupons) (t s : I) :
    ((fun _ => R.toFun (.inr (.inr (c, t, s))) : I → ℂ × ℝ), true) ∈ R.flags :=
  R.mem_flags_true.2 ⟨c, .const I t, .const I s, monotone_const, monotone_const, rfl⟩

/-- The point of a flag outside the coupons. -/
theorem exists_strandMap_eq {f : I → ℂ × ℝ} (h : (f, false) ∈ R.flags) (u : I) :
    ∃ z, R.strandMap z = f u := by
  rcases R.mem_flags_false.1 h with ⟨b, t, s, -, -, rfl⟩ | ⟨a, θ, s, -, -, rfl⟩
  exacts [⟨.inl (b, t u, s u), rfl⟩, ⟨.inr (a, Circle.exp (θ u), s u), rfl⟩]

end Points

/-- A path stays on one side of the middle height. -/
def OneSided (f : I → ℂ × ℝ) : Prop :=
  (∀ u, (f u).2 ≤ 1 / 2) ∨ ∀ u, 1 / 2 ≤ (f u).2

/-- Two graphs have the same flags on either side of the middle height. -/
def SameHalves (R R' : SpecialRibbonGraph N ℓ₀ ℓ₁) : Prop :=
  ∀ q : (I → ℂ × ℝ) × Bool, OneSided q.1 → (q ∈ R.flags ↔ q ∈ R'.flags)

/-- The middle height is reached outside the coupons only, on finitely many flags lying in it. -/
def HasJunction (R : SpecialRibbonGraph N ℓ₀ ℓ₁) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (P : ι → I → ℂ × ℝ),
    (∀ i, (P i, false) ∈ R.flags) ∧ (∀ i u, (P i u).2 = 1 / 2) ∧
    ∀ (w : ℂ × ℝ) (β : Bool), ((fun _ => w : I → ℂ × ℝ), β) ∈ R.flags → w.2 = 1 / 2 →
      β = false ∧ ∃ i, w ∈ range (P i)

/-- A stacking reaches the middle height only on the upper ends of the lower graph. -/
theorem IsStacking.hasJunction {R₁ : SpecialRibbonGraph N ℓ₀ ℓ₁}
    {R₂ : SpecialRibbonGraph N ℓ₁ ℓ₂} {R : SpecialRibbonGraph N ℓ₀ ℓ₂}
    (h : R₁.IsStacking R₂ R) : HasJunction R := by
  let ι := {q : Fin R₁.bands × Bool // ∃ p, R₁.attach q = .inl (.inr p)}
  have top : ∀ (q : ι) (u : I),
      (R₁.toFun (.inl (q.1.1, if q.1.2 then 1 else 0, u))).2 = 1 := by
    rintro ⟨⟨b, e⟩, p, hp⟩ u
    have := R₁.attach_spec b e
    rw [hp] at this
    obtain ⟨-, w, -, hw⟩ := this
    simp only [hw]
  refine ⟨ι, inferInstance, fun q u => ((R₁.toFun (.inl (q.1.1, if q.1.2 then 1 else 0, u))).1,
    (R₁.toFun (.inl (q.1.1, if q.1.2 then 1 else 0, u))).2 / 2), fun q => ?_,
    fun q u => by simp only [top q u], fun w β hw hh => ?_⟩
  · refine (h.1.symm ▸ ⟨(fun u => R₁.toFun (.inl (q.1.1, if q.1.2 then 1 else 0, u)), false),
      R₁.mem_flags_false.2 (Or.inl ⟨q.1.1, .const I (if q.1.2 then 1 else 0), .id I,
        monotone_const, monotone_id, rfl⟩), rfl⟩ :
        _ ∈ {q ∈ R.flags | ∀ u, (q.1 u).2 ≤ 1 / 2}).1
  · obtain ⟨⟨f, γ⟩, hf, he⟩ := (Set.ext_iff.1 h.1 ((fun _ => w : I → ℂ × ℝ), β)).1
      ⟨hw, fun _ => hh.le⟩
    obtain ⟨he₁, rfl⟩ := Prod.mk.inj he
    have hf0 : ((f 0).1, (f 0).2 / 2) = w := congrFun he₁ 0
    have h2 : (f 0).2 = 1 := by
      have := congrArg Prod.snd hf0
      simp only at this
      linarith
    have ends : ∀ z, R₁.toFun z = f 0 →
        ∃ b e s, z = .inl (b, if e then 1 else 0, s) ∧ (R₁.attach (b, e)).isLeft := fun z hz => by
      rcases (R₁.mem z).2 with h' | h'
      · exact absurd (hz.symm ▸ h2) (ne_of_lt h'.2)
      · exact h'
    cases γ with
    | true =>
      obtain ⟨c, t, s, -, -, rfl⟩ := R₁.mem_flags_true.1 hf
      obtain ⟨b, e, s', hz, -⟩ := ends _ rfl
      simp at hz
    | false =>
      obtain ⟨z, hz⟩ := R₁.exists_strandMap_eq hf 0
      obtain ⟨b, e, s, hz', hl⟩ := ends (Sum.map id Sum.inl z) hz
      have hsp := R₁.attach_spec b e
      rcases ha : R₁.attach (b, e) with (p | p) | p
      · rw [ha] at hsp
        obtain ⟨-, w₀, -, hw₀⟩ := hsp
        have h0 : (f 0).2 = 0 := by
          rw [← hz]
          show (R₁.toFun (Sum.map id Sum.inl z)).2 = 0
          rw [hz', hw₀]
        linarith
      · refine ⟨rfl, ⟨⟨(b, e), p, ha⟩, s, ?_⟩⟩
        rw [← hf0, ← hz]
        show _ = ((R₁.toFun (Sum.map id Sum.inl z)).1, (R₁.toFun (Sum.map id Sum.inl z)).2 / 2)
        rw [hz']
      · simp [ha] at hl

/-- Two stackings of one pair have the same halves. -/
theorem IsStacking.sameHalves {R₁ : SpecialRibbonGraph N ℓ₀ ℓ₁}
    {R₂ : SpecialRibbonGraph N ℓ₁ ℓ₂} {R R' : SpecialRibbonGraph N ℓ₀ ℓ₂}
    (h : R₁.IsStacking R₂ R) (h' : R₁.IsStacking R₂ R') : SameHalves R R' := by
  rintro q (hq | hq)
  · have e := Set.ext_iff.1 (h.1.trans h'.1.symm) q
    exact ⟨fun a => (e.1 ⟨a, hq⟩).1, fun a => (e.2 ⟨a, hq⟩).1⟩
  · have e := Set.ext_iff.1 (h.2.trans h'.2.symm) q
    exact ⟨fun a => (e.1 ⟨a, hq⟩).1, fun a => (e.2 ⟨a, hq⟩).1⟩

section Transfer

variable {R R' : SpecialRibbonGraph N ℓ₀ ℓ₁}

theorem SameHalves.symm (h : SameHalves R R') : SameHalves R' R :=
  fun q hq => (h q hq).symm

/-- A constant path is on one side. -/
theorem oneSided_const (w : ℂ × ℝ) : OneSided (fun _ => w) :=
  (le_total w.2 (1 / 2)).imp (fun h _ => h) fun h _ => h

/-- The graphs have the same points outside the coupons. -/
theorem SameHalves.exists_strandMap (h : SameHalves R R')
    (z : (Fin R.bands × I × I) ⊕ (Fin R.annuli × Circle × I)) :
    ∃ z', R'.strandMap z' = R.strandMap z :=
  R'.exists_strandMap_eq ((h (_, false) (oneSided_const _)).1 (R.const_mem_flags_false z)) 0

/-- The parameters, in the second graph, of the points of the first outside its coupons. -/
noncomputable def SameHalves.param (h : SameHalves R R') :
    C((Fin R.bands × I × I) ⊕ (Fin R.annuli × Circle × I),
      (Fin R'.bands × I × I) ⊕ (Fin R'.annuli × Circle × I)) :=
  ⟨fun z => (h.exists_strandMap z).choose,
    (R'.strandMap.continuous.isClosedEmbedding R'.strandMap_injective).isEmbedding.continuous_iff.2
      (R.strandMap.continuous.congr fun z => (h.exists_strandMap z).choose_spec.symm)⟩

/-- The parameters give back the point. -/
theorem SameHalves.strandMap_param (h : SameHalves R R') (z) :
    R'.strandMap (h.param z) = R.strandMap z :=
  (h.exists_strandMap z).choose_spec

/-- The bands of the first graph are bands of the second. -/
theorem SameHalves.param_band_isLeft (h : SameHalves R R') (b : Fin R.bands) (t s : I) :
    (h.param (.inl (b, t, s))).isLeft := by
  let side : C((Fin R'.bands × I × I) ⊕ (Fin R'.annuli × Circle × I), Bool) :=
    ⟨Sum.elim (fun _ => true) fun _ => false, continuous_const.sumElim continuous_const⟩
  have hside : ∀ z, side z = z.isLeft := fun z => by cases z <;> rfl
  have hconst := PreconnectedSpace.constant (α := I × I) inferInstance
    (f := fun p => side (h.param (.inl (b, p.1, p.2))))
    (side.continuous.comp (h.param.continuous.comp
      (continuous_inl.comp (continuous_const.prodMk continuous_id))))
    (x := (t, s)) (y := (0, s))
  rw [← hside]
  refine hconst.trans ?_
  rcases hz : h.param (.inl (b, 0, s)) with z | z
  · simp [hside]
  exfalso
  have heq : R'.toFun (.inr (.inl z)) = R.toFun (.inl (b, 0, s)) := by
    have := h.strandMap_param (.inl (b, 0, s))
    rw [hz] at this
    exact this
  have hsp := R.attach_spec b false
  rcases ha : R.attach (b, false) with (p | p) | ⟨c, j⟩
  all_goals rw [ha] at hsp
  · obtain ⟨-, w, -, hw⟩ := hsp
    rcases (R'.mem (.inr (.inl z))).2 with h' | ⟨_, _, _, h', -⟩
    · have h0 := congrArg Prod.snd (heq.trans (hw s))
      exact absurd h'.1 (by simp [h0])
    · simp at h'
  · obtain ⟨-, w, -, hw⟩ := hsp
    rcases (R'.mem (.inr (.inl z))).2 with h' | ⟨_, _, _, h', -⟩
    · have h0 := congrArg Prod.snd (heq.trans (hw s))
      exact absurd h'.2 (by simp [h0])
    · simp at h'
  · obtain ⟨c', t', s', -, -, he⟩ := R'.mem_flags_true.1
      ((h (_, true) (oneSided_const _)).1 (R.const_mem_flags_true c (couponSlot N j s) 0))
    exact absurd (R'.injOn (fun _ _ _ h' => by simp at h') (fun _ _ _ h' => by simp at h')
      (heq.trans ((hsp s).trans (congrFun he 0)))) (by simp)

/-- The annuli of the first graph are annuli of the second. -/
theorem SameHalves.param_annulus_isRight (h : SameHalves R R')
    (z : Fin R.annuli × Circle × I) : (h.param (.inr z)).isRight := by
  rcases hz : h.param (.inr z) with ⟨b, t, s⟩ | z'
  · exfalso
    have e := h.strandMap_param (.inr z)
    rw [hz, ← h.symm.strandMap_param (.inl (b, t, s))] at e
    have := R.strandMap_injective e
    have hl := h.symm.param_band_isLeft b t s
    rw [this] at hl
    simp at hl
  · rfl

/-- A flag in a band of the first graph is a flag of the second. -/
theorem SameHalves.band_flag_mem (h : SameHalves R R') (hJ : HasJunction R) (b : Fin R.bands)
    (t s : C(I, I)) (ht : Monotone t) (hs : Monotone s) :
    ((fun u => R.toFun (.inl (b, t u, s u))), false) ∈ R'.flags := by
  obtain ⟨ι, hι, P, hP, hPh, hPc⟩ := hJ
  have hb : ∀ p : I × I, ∃ z, h.param (.inl (b, p.1, p.2)) = .inl z := fun p =>
    Sum.isLeft_iff.1 (h.param_band_isLeft b p.1 p.2)
  choose g hg using hb
  have hgc : Continuous g := IsEmbedding.inl.continuous_iff.2
    (Continuous.congr (h.param.continuous.comp
      (continuous_inl.comp (continuous_const.prodMk continuous_id))) hg)
  have hpt : ∀ p : I × I, R'.toFun (.inl (g p)) = R.toFun (.inl (b, p.1, p.2)) := fun p => by
    have := h.strandMap_param (.inl (b, p.1, p.2))
    rw [hg] at this
    exact this
  have hidx : ∀ p, (g p).1 = (g (0, 0)).1 := fun p =>
    PreconnectedSpace.constant (α := I × I) inferInstance (f := fun p => (g p).1)
      (continuous_fst.comp hgc)
  let pr : ℝ × I → I × I := fun p => (projIcc 0 1 zero_le_one p.1, p.2)
  have hpr : Continuous pr := (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  let κ := {i : ι // ∃ (t s : C(I, I)), Monotone t ∧ Monotone s ∧
    P i = fun u => R.toFun (.inl (b, t u, s u))}
  choose tc sc htc hsc hPi using fun i : κ => i.2
  have mono : ∀ p q : I × I, p ≤ q → (g p).2 ≤ (g q).2 := by
    intro p q hpq
    have := le_of_signed_paths
      (g := fun p => (R.toFun (.inl (b, (pr p).1, (pr p).2))).2 - 1 / 2)
      (((R.toFun.continuous.comp (continuous_inl.comp (continuous_const.prodMk
        ((continuous_fst.comp hpr).prodMk (continuous_snd.comp hpr))))).snd).sub continuous_const)
      (T := fun p => (g (pr p)).2) (a := 0) (b := 1)
      (fun i : κ => (⟨fun u => ((tc i u : ℝ), sc i u), by fun_prop⟩ : C(I, ℝ × I)))
      (fun i u v huv => ⟨htc i huv, hsc i huv⟩)
      (fun i u _ => by
        show (R.toFun (.inl (b, projIcc 0 1 zero_le_one (tc i u : ℝ), sc i u))).2 - 1 / 2 = 0
        rw [projIcc_val, ← congrFun (hPi i) u, hPh, sub_self])
      (fun z hz h0 => ?_) (fun γ hγ _ hside => ?_)
      (p := ((p.1 : ℝ), p.2)) (q := ((q.1 : ℝ), q.2)) p.1.2 q.1.2 ⟨hpq.1, hpq.2⟩
    · simpa [pr] using this
    · obtain ⟨-, i, u, hu⟩ := hPc _ false
        (R.const_mem_flags_false (.inl (b, (pr z).1, (pr z).2))) (by
          show (R.toFun (.inl (b, (pr z).1, (pr z).2))).2 = 1 / 2
          linarith [h0])
      rcases R.mem_flags_false.1 (hP i) with ⟨b₁, t₁, s₁, ht₁, hs₁, he⟩ | ⟨a₁, θ₁, s₁, -, -, he⟩
      · have he' := R.strandMap_injective (a₁ := .inl (b₁, t₁ u, s₁ u))
          (a₂ := .inl (b, (pr z).1, (pr z).2)) ((congrFun he u).symm.trans hu)
        simp only [Sum.inl.injEq, Prod.mk.injEq] at he'
        obtain ⟨rfl, h1, h2⟩ := he'
        refine ⟨⟨i, t₁, s₁, ht₁, hs₁, he⟩, u, ?_⟩
        have h3 := R.strandMap_injective (a₁ := .inl (b₁, tc ⟨i, t₁, s₁, ht₁, hs₁, he⟩ u,
          sc ⟨i, t₁, s₁, ht₁, hs₁, he⟩ u)) (a₂ := .inl (b₁, t₁ u, s₁ u))
          ((congrFun (hPi ⟨i, t₁, s₁, ht₁, hs₁, he⟩) u).symm.trans (congrFun he u))
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h3
        refine Prod.ext ?_ (h3.2.2.trans h2)
        show (tc _ u : ℝ) = z.1
        rw [h3.2.1, h1]
        exact congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
      · exact absurd (((congrFun he u).symm.trans hu)).symm
          (R.band_ne_annulus b _ _ _)
    · have hflag : ((fun u => R.toFun (.inl (b, (pr (γ u)).1, (pr (γ u)).2))), false) ∈
          R.flags :=
        R.mem_flags_false.2 (Or.inl ⟨b, ⟨fun u => (pr (γ u)).1, (continuous_fst.comp hpr).comp
          γ.continuous⟩, ⟨fun u => (γ u).2, continuous_snd.comp γ.continuous⟩,
          fun u v huv => monotone_projIcc zero_le_one (hγ huv).1, fun u v huv => (hγ huv).2, rfl⟩)
      have hside' : OneSided fun u => R.toFun (.inl (b, (pr (γ u)).1, (pr (γ u)).2)) :=
        hside.imp (fun h u => by linarith [h u]) fun h u => by linarith [h u]
      rcases R'.mem_flags_false.1 ((h (_, false) hside').1 hflag) with
        ⟨b', t', s', ht', hs', he⟩ | ⟨a', θ', s', -, -, he⟩
      · have key : ∀ u, g (pr (γ u)) = (b', t' u, s' u) := fun u => Sum.inl_injective
          (R'.strandMap_injective (a₁ := .inl (g (pr (γ u)))) (a₂ := .inl (b', t' u, s' u))
            ((hpt _).trans (congrFun he u)))
        show (g (pr (γ 0))).2 ≤ (g (pr (γ 1))).2
        rw [key, key]
        exact ⟨ht' zero_le_one, hs' zero_le_one⟩
      · exact absurd ((hpt _).trans (congrFun he 0)) (R'.band_ne_annulus _ _ _ _)
  refine R'.mem_flags_false.2 (Or.inl ⟨(g (0, 0)).1,
    ⟨fun u => (g (t u, s u)).2.1, by fun_prop⟩, ⟨fun u => (g (t u, s u)).2.2, by fun_prop⟩,
    fun u v huv => (mono (t u, s u) (t v, s v) ⟨ht huv, hs huv⟩).1,
    fun u v huv => (mono (t u, s u) (t v, s v) ⟨ht huv, hs huv⟩).2, funext fun u => ?_⟩)
  show _ = R'.toFun (.inl ((g (0, 0)).1, (g (t u, s u)).2.1, (g (t u, s u)).2.2))
  rw [← hidx (t u, s u)]
  exact (hpt (t u, s u)).symm

/-- A flag in an annulus of the first graph is a flag of the second. -/
theorem SameHalves.annulus_flag_mem (h : SameHalves R R') (hJ : HasJunction R)
    (a : Fin R.annuli) (θ : C(I, ℝ)) (s : C(I, I)) (hθ : Monotone θ) (hs : Monotone s) :
    ((fun u => R.toFun (.inr (.inl (a, Circle.exp (θ u), s u)))), false) ∈ R'.flags := by
  obtain ⟨ι, hι, P, hP, hPh, hPc⟩ := hJ
  have hb : ∀ p : ℝ × I, ∃ z, h.param (.inr (a, Circle.exp p.1, p.2)) = .inr z := fun p =>
    Sum.isRight_iff.1 (h.param_annulus_isRight (a, Circle.exp p.1, p.2))
  choose g hg using hb
  have hgc : Continuous g := IsEmbedding.inr.continuous_iff.2
    (Continuous.congr (h.param.continuous.comp (continuous_inr.comp (continuous_const.prodMk
      (((Circle.exp).continuous.comp continuous_fst).prodMk continuous_snd)))) hg)
  have hpt : ∀ p : ℝ × I, R'.toFun (.inr (.inl (g p))) =
      R.toFun (.inr (.inl (a, Circle.exp p.1, p.2))) := fun p => by
    have := h.strandMap_param (.inr (a, Circle.exp p.1, p.2))
    rw [hg] at this
    exact this
  have hidx : ∀ p, (g p).1 = (g (0, 0)).1 := fun p =>
    PreconnectedSpace.constant (α := ℝ × I) inferInstance (f := fun p => (g p).1)
      (continuous_fst.comp hgc)
  let winding : C(ℝ × ℝ, Circle) := ⟨fun p => (g (p.1, projIcc 0 1 zero_le_one p.2)).2.1,
    (continuous_fst.comp (continuous_snd.comp hgc)).comp
      (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀, Circle.exp e₀ = winding (0, 0) := ⟨_, Circle.exp_arg _⟩
  obtain ⟨Θ, ⟨-, hΘ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts winding (0, 0) e₀ he₀
  let T : ℝ × I → ℝ × I := fun p => (Θ (p.1, (p.2 : ℝ)), (g p).2.2)
  have hT : ∀ p : ℝ × I, Circle.exp (Θ (p.1, (p.2 : ℝ))) = (g p).2.1 := fun p => by
    have := congrFun hΘ (p.1, (p.2 : ℝ))
    simpa [winding] using this
  have hTc : Continuous T := (Θ.continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).prodMk
      (continuous_snd.comp (continuous_snd.comp hgc))
  let κ₀ := {i : ι // ∃ (θ : C(I, ℝ)) (s : C(I, I)), Monotone θ ∧ Monotone s ∧
    P i = fun u => R.toFun (.inr (.inl (a, Circle.exp (θ u), s u)))}
  choose θc sc hθc hsc hPi using fun i : κ₀ => i.2
  have mono : ∀ p q : ℝ × I, p ≤ q → T p ≤ T q := by
    intro p q hpq
    let L : κ₀ → ℤ := fun i => ⌈(p.1 - θc i 1) / (2 * Real.pi)⌉
    let M : κ₀ → ℤ := fun i => ⌊(q.1 - θc i 0) / (2 * Real.pi)⌋
    refine le_of_signed_paths
      (g := fun z => (R.toFun (.inr (.inl (a, Circle.exp z.1, z.2)))).2 - 1 / 2)
      (((R.toFun.continuous.comp (continuous_inr.comp (continuous_inl.comp
        (continuous_const.prodMk (((Circle.exp).continuous.comp continuous_fst).prodMk
          continuous_snd))))).snd).sub continuous_const)
      (a := p.1) (b := q.1)
      (fun i : (i : κ₀) × {m : ℤ // m ∈ Finset.Icc (L i) (M i)} =>
        (⟨fun u => (θc i.1 u + (i.2.1 : ℝ) * (2 * Real.pi), sc i.1 u), by fun_prop⟩ :
          C(I, ℝ × I)))
      (fun i u v huv => ⟨by simpa using hθc i.1 huv, hsc i.1 huv⟩)
      (fun i u _ => ?_) (fun z hz h0 => ?_) (fun γ hγ _ hside => ?_)
      ⟨le_rfl, hpq.1⟩ ⟨hpq.1, le_rfl⟩ hpq
    · show (R.toFun (.inr (.inl (a, Circle.exp (θc i.1 u + (i.2.1 : ℝ) * (2 * Real.pi)),
        sc i.1 u)))).2 - 1 / 2 = 0
      rw [Circle.exp_eq_exp.2 ⟨i.2.1, rfl⟩, ← congrFun (hPi i.1) u, hPh, sub_self]
    · obtain ⟨-, i, u, hu⟩ := hPc _ false
        (R.const_mem_flags_false (.inr (a, Circle.exp z.1, z.2))) (by
          show (R.toFun (.inr (.inl (a, Circle.exp z.1, z.2)))).2 = 1 / 2
          linarith [h0])
      rcases R.mem_flags_false.1 (hP i) with ⟨b₁, t₁, s₁, -, -, he⟩ | ⟨a₁, θ₁, s₁, hθ₁, hs₁, he⟩
      · exact absurd ((congrFun he u).symm.trans hu) (R.band_ne_annulus b₁ _ _ _)
      · have he' := R.strandMap_injective (a₁ := .inr (a₁, Circle.exp (θ₁ u), s₁ u))
          (a₂ := .inr (a, Circle.exp z.1, z.2)) ((congrFun he u).symm.trans hu)
        simp only [Sum.inr.injEq, Prod.mk.injEq] at he'
        obtain ⟨rfl, h1, h2⟩ := he'
        let i₀ : κ₀ := ⟨i, θ₁, s₁, hθ₁, hs₁, he⟩
        have h3 := R.strandMap_injective (a₁ := .inr (a₁, Circle.exp (θc i₀ u), sc i₀ u))
          (a₂ := .inr (a₁, Circle.exp (θ₁ u), s₁ u))
          ((congrFun (hPi i₀) u).symm.trans (congrFun he u))
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h3
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h3.2.1.trans h1).symm
        have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
        have hm' : m ∈ Finset.Icc (L i₀) (M i₀) := by
          refine Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
          · rw [div_le_iff₀ hpi]
            linarith [hz.1, hθc i₀ (show u ≤ 1 from le_one')]
          · rw [le_div_iff₀ hpi]
            linarith [hz.2, hθc i₀ (show 0 ≤ u from nonneg')]
        exact ⟨⟨i₀, m, hm'⟩, u, Prod.ext hm.symm (h3.2.2.trans h2)⟩
    · have hflag : ((fun u => R.toFun (.inr (.inl (a, Circle.exp (γ u).1, (γ u).2)))), false) ∈
          R.flags :=
        R.mem_flags_false.2 (Or.inr ⟨a, ⟨fun u => (γ u).1, continuous_fst.comp γ.continuous⟩,
          ⟨fun u => (γ u).2, continuous_snd.comp γ.continuous⟩, fun u v huv => (hγ huv).1,
          fun u v huv => (hγ huv).2, rfl⟩)
      have hside' : OneSided fun u => R.toFun (.inr (.inl (a, Circle.exp (γ u).1, (γ u).2))) :=
        hside.imp (fun h u => by linarith [h u]) fun h u => by linarith [h u]
      rcases R'.mem_flags_false.1 ((h (_, false) hside').1 hflag) with
        ⟨b', t', s', -, -, he⟩ | ⟨a', θ', s', hθ', hs', he⟩
      · exact absurd ((hpt _).trans (congrFun he 0)).symm (R'.band_ne_annulus _ _ _ _)
      · have key : ∀ u, g (γ u) = (a', Circle.exp (θ' u), s' u) := fun u => Sum.inr_injective
          (R'.strandMap_injective (a₁ := .inr (g (γ u)))
            (a₂ := .inr (a', Circle.exp (θ' u), s' u)) ((hpt _).trans (congrFun he u)))
        have hlift : ∀ u, Circle.exp (θ' u) = Circle.exp (T (γ u)).1 := fun u => by
          rw [show (T (γ u)).1 = Θ ((γ u).1, ((γ u).2 : ℝ)) from rfl, hT, key]
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hlift 0)
        have hall : (fun u => θ' u) = fun u => (T (γ u)).1 + (m : ℝ) * (2 * Real.pi) :=
          Circle.isCoveringMap_exp.eq_of_comp_eq θ'.continuous
            (((continuous_fst.comp hTc).comp γ.continuous).add continuous_const)
            (funext fun u => (hlift u).trans (Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩))
            0 hm
        have h0 := congrFun hall 0
        have h1 := congrFun hall 1
        refine ⟨by linarith [hθ' (zero_le_one : (0 : I) ≤ 1)], ?_⟩
        show (g (γ 0)).2.2 ≤ (g (γ 1)).2.2
        rw [key, key]
        exact hs' zero_le_one
  refine R'.mem_flags_false.2 (Or.inr ⟨(g (0, 0)).1,
    ⟨fun u => (T (θ u, s u)).1, by fun_prop⟩, ⟨fun u => (T (θ u, s u)).2, by fun_prop⟩,
    fun u v huv => (mono (θ u, s u) (θ v, s v) ⟨hθ huv, hs huv⟩).1,
    fun u v huv => (mono (θ u, s u) (θ v, s v) ⟨hθ huv, hs huv⟩).2, funext fun u => ?_⟩)
  show _ = R'.toFun (.inr (.inl ((g (0, 0)).1, Circle.exp (Θ (θ u, ((s u : I) : ℝ))),
    (g (θ u, s u)).2.2)))
  rw [hT (θ u, s u), ← hidx (θ u, s u)]
  exact (hpt (θ u, s u)).symm

/-- The flags of a graph that reaches the middle height only in flags are among those of every
graph with the same halves. -/
theorem SameHalves.flags_subset (h : SameHalves R R') (hJ : HasJunction R) :
    R.flags ⊆ R'.flags := by
  rintro ⟨f, β⟩ hf
  cases β with
  | false =>
    rcases R.mem_flags_false.1 hf with ⟨b, t, s, ht, hs, rfl⟩ | ⟨a, θ, s, hθ, hs, rfl⟩
    · exact h.band_flag_mem hJ b t s ht hs
    · exact h.annulus_flag_mem hJ a θ s hθ hs
  | true =>
    refine (h (f, true) ?_).1 hf
    obtain ⟨ι, -, P, -, -, hPc⟩ := hJ
    obtain ⟨c, t, s, -, -, rfl⟩ := R.mem_flags_true.1 hf
    let height : C(I × I, ℝ) := ⟨fun p => (R.toFun (.inr (.inr (c, p.1, p.2)))).2,
      (R.toFun.continuous.comp (continuous_inr.comp (continuous_inr.comp
        (continuous_const.prodMk continuous_id)))).snd⟩
    by_contra hcon
    simp only [OneSided, not_or, not_forall, not_le] at hcon
    obtain ⟨⟨u, hu⟩, v, hv⟩ := hcon
    obtain ⟨p, hp⟩ := intermediate_value_univ (t v, s v) (t u, s u) height.continuous
      (show (1 / 2 : ℝ) ∈ Icc (height (t v, s v)) (height (t u, s u)) from ⟨hv.le, hu.le⟩)
    exact Bool.noConfusion (hPc _ true (R.const_mem_flags_true c p.1 p.2) hp).1

end Transfer

/-- **Two stackings of the same pair of graphs have the same flags.** -/
theorem IsStacking.flags_eq {R₁ : SpecialRibbonGraph N ℓ₀ ℓ₁}
    {R₂ : SpecialRibbonGraph N ℓ₁ ℓ₂} {R R' : SpecialRibbonGraph N ℓ₀ ℓ₂}
    (h : R₁.IsStacking R₂ R) (h' : R₁.IsStacking R₂ R') : R.flags = R'.flags :=
  Subset.antisymm ((h.sameHalves h').flags_subset h.hasJunction)
    ((h'.sameHalves h).flags_subset h'.hasJunction)

/-- Two stackings of the same pair of graphs are isotopic. -/
theorem IsStacking.isotopic {R₁ : SpecialRibbonGraph N ℓ₀ ℓ₁}
    {R₂ : SpecialRibbonGraph N ℓ₁ ℓ₂} {R R' : SpecialRibbonGraph N ℓ₀ ℓ₂}
    (h : R₁.IsStacking R₂ R) (h' : R₁.IsStacking R₂ R') : Isotopic R R' :=
  isotopic_of_flags_eq (h.flags_eq h')

end SpecialRibbonGraph

/-- Two stackings of the same pair of graphs have one class in the skein module, so the class of
the composite does not depend on the stacking chosen. -/
theorem skeinClass_eq_of_isStacking {k : Type*} [Field k] (x : kˣ) {N : ℕ}
    {ℓ₀ ℓ₁ ℓ₂ : FramedPoints} {R₁ : SpecialRibbonGraph N ℓ₀ ℓ₁}
    {R₂ : SpecialRibbonGraph N ℓ₁ ℓ₂} {R R' : SpecialRibbonGraph N ℓ₀ ℓ₂}
    (h : R₁.IsStacking R₂ R) (h' : R₁.IsStacking R₂ R') : skeinClass x R = skeinClass x R' :=
  skeinClass_eq_of_flags_eq x (h.flags_eq h')

end Homfly
