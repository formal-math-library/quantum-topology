/-
Two slides of a tangle to matched ends are isotopic relative to the boundary.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.FixedEnds
import Canon.Lemmas.FurtherTheory.TangleClosure.PlaneFamily

/-!
# Slides of a tangle to matched ends

The ends at the top of a tangle may be slid, in the order of their real parts, over the ends at the
bottom.  Two such slides are isotopic relative to the boundary: the first one backwards followed by
the second is a family of tangles whose top ends run through configurations in one order, and these
form a convex set, so that their motion is undone by moving every end straight to its place.

## Main results

* `FurtherTheory.TangleClosure.isotopicRelBoundary_of_isSlide`: the isotopy.
-/

open Set Metric Topology Filter Function
open scoped ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Knot IsotopyExtension FloerLinks.GrigsbyNi

variable {n c : ℕ}

/-! ### The order of the points of the plane -/

/-- Two points are in one order or the other. -/
theorem precedes_or_precedes {a b : ℂ} (h : a ≠ b) : Precedes a b ∨ Precedes b a := by
  rcases lt_trichotomy a.re b.re with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy a.im b.im with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact absurd (Complex.ext h1 h2) h
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · exact Or.inr (Or.inl h1)

/-- A point does not precede itself. -/
theorem not_precedes_self (a : ℂ) : ¬ Precedes a a := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

/-- The order is transitive. -/
theorem _root_.Knot.Precedes.trans {a b d : ℂ} (h : Precedes a b) (h' : Precedes b d) :
    Precedes a d := by
  rcases h with h | ⟨h, h1⟩ <;> rcases h' with h' | ⟨h', h1'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h.trans_eq h')
  · exact Or.inl (h.trans_lt h')
  · exact Or.inr ⟨h.trans h', h1.trans h1'⟩

/-- Points that move straight keep the order that they have at both ends. -/
theorem _root_.Knot.Precedes.add_smul {a b a' b' : ℂ} (h : Precedes a b) (h' : Precedes a' b')
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Precedes (a + u • (a' - a)) (b + u • (b' - b)) := by
  have h0 := hu.1
  have h1 : 0 ≤ 1 - u := by linarith [hu.2]
  simp only [Precedes, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    Complex.sub_re, Complex.sub_im]
  rcases eq_or_lt_of_le h0 with rfl | h0
  · simpa [Precedes] using h
  rcases eq_or_lt_of_le h1 with h2 | h1
  · obtain rfl : u = 1 := by linarith
    simpa [Precedes] using h'
  rcases h with h | ⟨h, h2⟩ <;> rcases h' with h' | ⟨h', h2'⟩
  · exact Or.inl (by nlinarith)
  · exact Or.inl (by rw [h']; nlinarith)
  · exact Or.inl (by rw [h]; nlinarith)
  · exact Or.inr ⟨by rw [h, h'], by nlinarith⟩

/-- Two numberings of a finite set of points in the same order agree. -/
theorem eq_of_precedes {ι : Type*} [Finite ι] {f g : ι → ℂ} (hf : Injective f)
    (hr : range f = range g) (h : ∀ p q, Precedes (f p) (f q) → Precedes (g p) (g q)) :
    f = g := by
  have h' : ∀ p q, Precedes (g p) (g q) → Precedes (f p) (f q) := fun p q hg => by
    by_contra hc
    have hne : f p ≠ f q := fun he => by
      obtain rfl := hf he
      exact not_precedes_self _ hg
    exact not_precedes_self _ (hg.trans (h q p ((precedes_or_precedes hne).resolve_left hc)))
  have hg : Injective g := fun p q he => by
    by_contra hne
    rcases precedes_or_precedes (hf.ne hne) with h1 | h1
    · exact not_precedes_self _ (he ▸ h p q h1)
    · exact not_precedes_self _ (he ▸ h q p h1)
  have : IsTrans ι fun p q => Precedes (f p) (f q) := ⟨fun _ _ _ h h' => h.trans h'⟩
  have : Std.Irrefl fun p q => Precedes (f p) (f q) := ⟨fun _ => not_precedes_self _⟩
  have hwf : WellFounded fun p q => Precedes (f p) (f q) := Finite.wellFounded_of_trans_of_irrefl _
  funext p
  induction p using hwf.induction with
  | _ p ih =>
    by_contra hne
    obtain ⟨q, hq⟩ : f p ∈ range g := hr ▸ mem_range_self p
    obtain ⟨r, hr'⟩ : g p ∈ range f := hr ▸ mem_range_self p
    rcases precedes_or_precedes hne with h1 | h1
    · have h2 := h' q p (hq ▸ h1)
      exact hne (by rw [← hq, hf ((ih q h2).trans hq)])
    · have h2 : Precedes (f r) (f p) := hr' ▸ h1
      exact hne (by rw [← hr', hg ((ih r h2).symm.trans hr')])

/-! ### The ends of a tangle -/

/-- The ends of the arcs: the first for `false`, the last for `true`. -/
def endPoint (T : BalancedTangle n c) (p : Fin n × Bool) : ℂ × ℝ :=
  T.arc p.1 (bif p.2 then 1 else 0)

/-- The ends lie in the open end discs. -/
theorem endPoint_mem (T : BalancedTangle n c) (p : Fin n × Bool) : endPoint T p ∈ endDiscs := by
  obtain ⟨i, b⟩ := p
  cases b
  exacts [T.arc_zero_mem i, T.arc_one_mem i]

/-- The ends are distinct. -/
theorem endPoint_injective (T : BalancedTangle n c) : Injective (endPoint T) := by
  rintro ⟨i, b⟩ ⟨j, b'⟩ h
  obtain ⟨rfl, hb⟩ := T.arc_injective i j _ (by cases b <;> simp) _ (by cases b' <;> simp) h
  cases b <;> cases b' <;> simp_all

/-- The points of a tangle at the end heights are its ends. -/
theorem mem_carrier_iff_endPoint (T : BalancedTangle n c) {x : ℂ × ℝ} (hx : x.2 = 0 ∨ x.2 = 1) :
    x ∈ T.carrier ↔ ∃ p, endPoint T p = x := by
  have hno : x ∉ openCylinder := fun h => by
    have := h.2
    rcases hx with h0 | h0 <;> simp [h0] at this
  constructor
  · rintro (h | h)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h
      by_cases h0 : t = 0
      · exact ⟨(i, false), by simp [endPoint, h0]⟩
      by_cases h1 : t = 1
      · exact ⟨(i, true), by simp [endPoint, h1]⟩
      exact absurd (T.arc_mem_openCylinder i t
        ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩) hno
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 h
      exact absurd (T.circle_mem_openCylinder j t) hno
  · rintro ⟨⟨i, b⟩, rfl⟩
    exact Or.inl (mem_iUnion_of_mem i (mem_image_of_mem _ (by cases b <;> simp)))

/-- A smooth family of tangles that begins at `T`, fixes the ends at the bottom and keeps the order
of the real parts of the ends at the top. -/
structure IsSlide (T : BalancedTangle n c) (F : ℝ → BalancedTangle n c) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => curve (F p.1) i p.2
  zero : F 0 = T
  bottom : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p, (endPoint T p).2 = 0 → endPoint (F u) p = endPoint T p
  order : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p q, (endPoint T p).2 = 1 → (endPoint T q).2 = 1 →
    ((endPoint (F u) p).1.re ≤ (endPoint (F u) q).1.re ↔
      (endPoint T p).1.re ≤ (endPoint T q).1.re)

namespace IsSlide

variable {T : BalancedTangle n c} {F G : ℝ → BalancedTangle n c}

/-- The ends move continuously. -/
theorem continuous_endPoint (hF : IsSlide T F) (p : Fin n × Bool) :
    Continuous fun u => endPoint (F u) p :=
  (hF.contDiff (.inl p.1)).continuous.comp (continuous_id.prodMk continuous_const)

/-- The ends keep their heights. -/
theorem height (hF : IsSlide T F) (u : ℝ) (p : Fin n × Bool) :
    (endPoint (F u) p).2 = (endPoint T p).2 := by
  rw [← hF.zero]
  exact isPreconnected_univ.constant_of_mapsTo (T := {0, 1}) (toFinite _).isDiscrete
    (continuous_snd.comp (hF.continuous_endPoint p)).continuousOn
    (fun u _ => (endPoint_mem (F u) p).2) (mem_univ u) (mem_univ 0)

/-- The ends at the top keep their order. -/
theorem precedes (hF : IsSlide T F) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {p q : Fin n × Bool}
    (hp : (endPoint T p).2 = 1) (hq : (endPoint T q).2 = 1)
    (h : Precedes (endPoint T p).1 (endPoint T q).1) :
    Precedes (endPoint (F u) p).1 (endPoint (F u) q).1 := by
  rcases h with h | ⟨h, h1⟩
  · exact Or.inl (lt_of_not_ge fun hc => h.not_ge ((hF.order u hu q p hq hp).1 hc))
  have hre : ∀ v ∈ Icc (0 : ℝ) 1, (endPoint (F v) p).1.re = (endPoint (F v) q).1.re :=
    fun v hv => le_antisymm ((hF.order v hv p q hp hq).2 h.le) ((hF.order v hv q p hq hp).2 h.ge)
  refine Or.inr ⟨hre u hu, ?_⟩
  have hc : ∀ p, Continuous fun v => (endPoint (F v) p).1.im := fun p =>
    Complex.continuous_im.comp (continuous_fst.comp (hF.continuous_endPoint p))
  by_contra hle
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hu.1
    ((hc p).sub (hc q)).continuousOn (show (0 : ℝ) ∈ Icc _ _ by
      simp only [Pi.sub_apply, hF.zero]
      exact ⟨by linarith, by linarith⟩)
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu.2⟩
  have he : p = q := endPoint_injective (F v) (Prod.ext (Complex.ext (hre v hv') (by
    simpa [sub_eq_zero] using hv0)) (by rw [hF.height, hF.height, hp, hq]))
  rw [he] at h1
  exact lt_irrefl _ h1

/-- At the end of a slide to matched ends those at the top lie over the ends at the bottom. -/
theorem range_eq (hF : IsSlide T F) (hP : (F 1).HasMatchedEnds) :
    range (fun p : {p // (endPoint T p).2 = 1} => (endPoint (F 1) p).1) =
      {z | (z, (0 : ℝ)) ∈ T.carrier} := by
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  ext z
  have h1 : (z, (0 : ℝ)) ∈ (F 1).carrier ↔ (z, (0 : ℝ)) ∈ T.carrier := by
    rw [mem_carrier_iff_endPoint _ (Or.inl rfl), mem_carrier_iff_endPoint _ (Or.inl rfl)]
    refine exists_congr fun p => ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, hF.bottom 1 h01 p (by rw [← hF.height 1, h])]
    · rw [hF.bottom 1 h01 p (by rw [h]), h]
  rw [mem_ofPred_eq, ← h1, hP z, mem_carrier_iff_endPoint _ (Or.inr rfl)]
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    exact ⟨p, Prod.ext rfl ((hF.height 1 p).trans hp)⟩
  · rintro ⟨p, hp⟩
    exact ⟨⟨p, by rw [← hF.height 1, hp]⟩, congrArg Prod.fst hp⟩

/-- Two slides to matched ends end with the same ends. -/
theorem endPoint_one_eq (hF : IsSlide T F) (hG : IsSlide T G) (hFP : (F 1).HasMatchedEnds)
    (hGP : (G 1).HasMatchedEnds) {p : Fin n × Bool} (hp : (endPoint T p).2 = 1) :
    (endPoint (F 1) p).1 = (endPoint (G 1) p).1 := by
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hinj : Injective fun p : {p // (endPoint T p).2 = 1} => (endPoint (F 1) p).1 :=
    fun p q h => Subtype.ext (endPoint_injective (F 1)
      (Prod.ext h (by rw [hF.height, hF.height, p.2, q.2])))
  refine congrFun (eq_of_precedes hinj ((hF.range_eq hFP).trans (hG.range_eq hGP).symm)
    fun p q h => ?_) ⟨p, hp⟩
  refine hG.precedes h01 p.2 q.2 ?_
  have hne : (endPoint T p).1 ≠ (endPoint T q).1 := fun he => by
    obtain rfl : p = q := Subtype.ext (endPoint_injective T (Prod.ext he (p.2.trans q.2.symm)))
    exact not_precedes_self _ h
  exact (precedes_or_precedes hne).resolve_right fun h' =>
    not_precedes_self _ (h.trans (hF.precedes h01 q.2 p.2 h'))

end IsSlide

/-- **Two slides of a tangle to matched ends are isotopic relative to the boundary.** -/
theorem isotopicRelBoundary_of_isSlide {T T' T'' : BalancedTangle n c}
    {F G : ℝ → BalancedTangle n c} (hF : IsSlide T F) (hG : IsSlide T G)
    (hF1 : (F 1).carrier = T'.carrier) (hG1 : (G 1).carrier = T''.carrier)
    (hP : T'.HasMatchedEnds) (hP' : T''.HasMatchedEnds) : T'.IsotopicRelBoundary T'' := by
  set σ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  -- the first slide backwards and then the second
  set E : ℝ → BalancedTangle n c := fun v =>
    if v ≤ 1 / 2 then F (σ (1 - 2 * v)) else G (σ (2 * v - 1)) with hE
  have hEs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => curve (E p.1) i p.2 := fun i => by
    have h : (fun p : ℝ × ℝ => curve (E p.1) i p.2) = fun p : ℝ × ℝ =>
        curve (F (σ (1 - 2 * p.1))) i p.2 + curve (G (σ (2 * p.1 - 1))) i p.2 - curve T i p.2 := by
      funext p
      rcases le_or_gt p.1 (1 / 2) with h | h
      · simp only [hE, if_pos h, σ, Real.smoothTransition.zero_of_nonpos
          (show 2 * p.1 - 1 ≤ 0 by linarith), hG.zero, add_sub_cancel_right]
      · simp only [hE, if_neg h.not_ge, σ, Real.smoothTransition.zero_of_nonpos
          (show 1 - 2 * p.1 ≤ 0 by linarith), hF.zero, add_sub_cancel_left]
    rw [h]
    refine (((hF.contDiff i).comp ((hσs.comp ?_).prodMk contDiff_snd)).add
      ((hG.contDiff i).comp ((hσs.comp ?_).prodMk contDiff_snd))).sub ?_
    · exact contDiff_const.sub (contDiff_const.mul contDiff_fst)
    · exact (contDiff_const.mul contDiff_fst).sub contDiff_const
    · have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((0 : ℝ), p.2) := contDiff_const.prodMk contDiff_snd
      simpa only [Function.comp_def, hF.zero] using (hF.contDiff i).comp h0
  have hE0 : E 0 = F 1 := by simp [hE, σ]
  have hE1 : E 1 = G 1 := by
    have h : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hE, if_neg h, σ]
    norm_num
  have hEh : ∀ v p, (endPoint (E v) p).2 = (endPoint T p).2 := fun v p => by
    simp only [hE]
    split_ifs
    exacts [hF.height _ p, hG.height _ p]
  have hEb : ∀ v p, (endPoint T p).2 = 0 → endPoint (E v) p = endPoint T p := fun v p hp => by
    simp only [hE]
    split_ifs
    exacts [hF.bottom _ (hσ _) p hp, hG.bottom _ (hσ _) p hp]
  have hEp : ∀ v p q, (endPoint T p).2 = 1 → (endPoint T q).2 = 1 →
      Precedes (endPoint T p).1 (endPoint T q).1 →
        Precedes (endPoint (E v) p).1 (endPoint (E v) q).1 := fun v p q hp hq h => by
    simp only [hE]
    split_ifs
    exacts [hF.precedes (hσ _) hp hq h, hG.precedes (hσ _) hp hq h]
  have hPF : (F 1).HasMatchedEnds := fun z => by rw [hF1]; exact hP z
  have hPG : (G 1).HasMatchedEnds := fun z => by rw [hG1]; exact hP' z
  -- the ends at the top move straight to their places
  set e : {p // (endPoint T p).2 = 1} → ℝ × ℝ → ℂ := fun p w =>
    (endPoint (E w.1) p).1 + w.2 • ((endPoint (E 0) p).1 - (endPoint (E w.1) p).1) with he
  have hends : ∀ p : {p // (endPoint T p).2 = 1}, ContDiff ℝ ∞ fun w : ℝ × ℝ =>
      (endPoint (E w.1) p).1 := fun p =>
    contDiff_fst.comp ((hEs (.inl p.1.1)).comp (contDiff_fst.prodMk contDiff_const))
  obtain ⟨g, χ, hg, hχ, hχg, -, hg0, hfix, hball, htrack, hrest⟩ := exists_plane_isotopy_family e
    (fun p => (hends p).add (contDiff_snd.smul (contDiff_const.sub (hends p))))
    (fun p w hw => by
      have h1 := mem_ball_zero_iff.1 (endPoint_mem (E w.1) p).1
      have h2 := mem_ball_zero_iff.1 (endPoint_mem (E 0) p).1
      have h3 := (convex_ball (0 : ℂ) 1).add_smul_sub_mem (endPoint_mem (E w.1) p).1
        (endPoint_mem (E 0) p).1 hw.2
      exact mem_ball_zero_iff.1 h3)
    (fun p q w hw h => by
      by_contra hne
      have hne' : (endPoint T p).1 ≠ (endPoint T q).1 := fun he =>
        hne (Subtype.ext (endPoint_injective T (Prod.ext he (p.2.trans q.2.symm))))
      rcases precedes_or_precedes hne' with h1 | h1
      · have h2 : Precedes (e p w) (e q w) :=
          (hEp w.1 p q p.2 q.2 h1).add_smul (hEp 0 p q p.2 q.2 h1) hw.2
        exact not_precedes_self _ (h ▸ h2)
      · have h2 : Precedes (e q w) (e p w) :=
          (hEp w.1 q p q.2 p.2 h1).add_smul (hEp 0 q p q.2 p.2 h1) hw.2
        exact not_precedes_self _ (h ▸ h2))
  set Λ : ℝ → ℂ × ℝ → ℂ × ℝ := fun s x => (g (σ s, x.2) x.1, x.2) with hΛ
  set Λ' : ℝ → ℂ × ℝ → ℂ × ℝ := fun s x => (χ (σ s, x.2) x.1, x.2) with hΛ'
  have hrest0 : ∀ s, σ (σ s) = 0 ∨ σ (σ s) = 1 → ∀ x, Λ s x = x := fun s hs x => by
    refine Prod.ext (hrest (σ s) (fun p u => ?_) x.2 x.1) rfl
    have h1 : (endPoint (E (σ (σ s))) p).1 = (endPoint (E 0) p).1 := by
      rcases hs with hs | hs <;> rw [hs]
      rw [hE0, hE1, hF.endPoint_one_eq hG hPF hPG p.2]
    show (endPoint (E (σ (σ s))) p).1 + u • ((endPoint (E 0) p).1 - (endPoint (E (σ (σ s))) p).1) =
      (endPoint (E (σ (σ s))) p).1 +
        (0 : ℝ) • ((endPoint (E 0) p).1 - (endPoint (E (σ (σ s))) p).1)
    rw [h1, sub_self, smul_zero, smul_zero]
  obtain ⟨H, hH, hH1⟩ := exists_isotopy_of_levelled (fun s => E (σ (σ s)))
    (Λ := Λ) (Λ' := Λ')
    (fun i => (hEs i).comp ((hσs.comp (hσs.comp contDiff_fst)).prodMk contDiff_snd))
    ((hg.comp (((hσs.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd))
    (fun s => (hχ.comp ((contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst)).prodMk
      contDiff_snd)
    (fun s x => Prod.ext (hχg _ _) rfl) (fun s x => rfl)
    (fun s x => ⟨fun h => by
      by_contra hc
      rw [show (Λ s x).1 = x.1 from (hfix _ _ (not_lt.1 hc)).1] at h
      exact hc h, fun h => (hball _ _ h).1⟩)
    (fun i t ht s s' => by
      obtain ⟨b, rfl⟩ : ∃ b : Bool, t = bif b then 1 else 0 := by
        rcases ht with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      show Λ s (endPoint (E (σ (σ s))) (i, b)) = Λ s' (endPoint (E (σ (σ s'))) (i, b))
      rcases (endPoint_mem T (i, b)).2 with h0 | h0
      · have h0' : (endPoint T (i, b)).2 = 0 := h0
        rw [hEb _ _ h0, hEb _ _ h0]
        simp only [hΛ, h0', hg0]
      · have h1 : (endPoint T (i, b)).2 = 1 := h0
        have key : ∀ s, Λ s (endPoint (E (σ (σ s))) (i, b)) = endPoint (E 0) (i, b) := fun s => by
          have h2 := htrack (σ s) (hσ s) 1 ⟨(i, b), h1⟩
          simp only [he, zero_smul, add_zero, Real.smoothTransition.one, one_smul,
            add_sub_cancel] at h2
          refine Prod.ext ?_ ?_
          · show g (σ s, (endPoint (E (σ (σ s))) (i, b)).2) _ = _
            rw [hEh, h1]
            exact h2
          · show (endPoint (E (σ (σ s))) (i, b)).2 = _
            rw [hEh, hEh]
        rw [key, key])
  have hσ0 : σ (σ 0) = 0 := by simp [σ]
  have hσ1 : σ (σ 1) = 1 := by simp [σ]
  refine isotopicRelBoundary_of_isAmbientIsotopyRel hH ?_
  rw [← hF1, ← hG1, ← hE0, ← hE1, carrier_eq_iUnion_curve, carrier_eq_iUnion_curve, image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [image_image]
  refine image_congr fun t ht => ?_
  have := hH1 i t ht
  simpa only [hrest0 0 (Or.inl hσ0), hrest0 1 (Or.inr hσ1), hσ0, hσ1] using this

end TangleClosure

end FurtherTheory
