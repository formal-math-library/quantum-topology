/-
The contents of a window through which a ribbon of two strands runs.
-/
import Canon.Lemmas.Kirby.DiskValue.Chain
import Canon.Lemmas.Kirby.DiskValue.Threaded
import Canon.Lemmas.FurtherNotions.KirbyCable.BoxSides
import Canon.Lemmas.FurtherNotions.KirbyCable.CouponContents
import Canon.Lemmas.FurtherNotions.KirbyCable.JoinedSide

/-!
# Windows and ribbons of two strands

In a window stands a coupon, through which some ribbons of the colour of two strands run.  On both
sides of it these ribbons are split into two strands.  The contents of the window consist of their
part outside long boxes along these ribbons and of the ends of the boxes.

## Main definitions

* `Kirby.DiskValue.IsCabledRow`: the vertical strands in the window with ribbons of two strands, and
  with two strands in their place.

## Main results

* `Kirby.DiskValue.exists_cabledWindow`: the contents of the window.
-/

open CategoryTheory Set
open RibbonGraphB hiding strands
open FurtherNotions FurtherNotions.CubeReplace FurtherNotions.KirbyCable FurtherNotions.KirbyPlug
open FurtherNotions.KirbyValue
open ShortProofs.SurgeryHQFT (straightFigure)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace Kirby.DiskValue

/-- A straight coupon with vertical ribbons consists of the coupon and of the ribbons below and above
it. -/
theorem straightFigure_eq {V : Type u} [Category.{v} V] {P : Boundary V} (hP : P.IsCentred)
    (lo hi : ℝ) (u : Arrow V) : straightFigure P P lo hi (1 / 3) (2 / 3) u =
      (∅, {(unitSquare.domRestrict fun q =>
        ((1 / 2 : ℝ), lo + q.1 * (hi - lo), 1 / 3 + q.2 * (2 / 3 - 1 / 3)), u)}) ⊔
      ⨆ top : Bool, P.cylinder.map fun q => (q.1, q.2.1, (q.2.2 + 2 * level top) / 3) := by
  have h1 : ∀ top : Bool, P.cylinder.map (fun q => (q.1, q.2.1, (q.2.2 + 2 * level top) / 3)) =
      verticalFigure {p | p.1 ∈ P.pts ∧ (p.2 - level top * (2 / 3)) / (1 / 3) ∈ Icc (0 : ℝ) 1} :=
    fun top => by
      rw [show (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, (q.2.2 + 2 * level top) / 3)) =
        heightMap fun z => level top * (2 / 3) + 1 / 3 * z from
          funext fun q => Prod.ext rfl (Prod.ext rfl (by simp only [heightMap]; ring)),
        cylinder_eq, verticalFigure_map_affine _ _ (by norm_num)]
      rfl
  refine Prod.ext ?_ ?_
  · rw [straightFigure_fst hP (by norm_num) (by norm_num) (by norm_num)]
    simp only [h1, iSup_bool_eq, Prod.fst_sup, sup_eq_union, empty_union]
    ext z
    constructor
    · rintro ⟨⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, h2⟩
      by_cases h3 : 2 / 3 ≤ t
      · exact Or.inl ⟨(a, t), ⟨ha, by simp only [level, if_true]; constructor <;> linarith [ht.2]⟩,
          x, hx, y, hy, w, rfl⟩
      · have h4 : t ≤ 1 / 3 := not_lt.1 fun h => h2 ⟨h, not_le.1 h3⟩
        exact Or.inr ⟨(a, t), ⟨ha, by
          simp only [level, Bool.false_eq_true, if_false]; constructor <;> linarith [ht.1]⟩,
          x, hx, y, hy, w, rfl⟩
    · rintro (⟨⟨a, t⟩, ⟨ha, h2, h3⟩, x, hx, y, hy, w, rfl⟩ |
        ⟨⟨a, t⟩, ⟨ha, h2, h3⟩, x, hx, y, hy, w, rfl⟩) <;>
      simp only [level, if_true, Bool.false_eq_true, if_false] at h2 h3
      · exact ⟨⟨a, ha, t, ⟨by linarith, by linarith⟩, x, hx, y, hy, w, rfl⟩, fun h => by
          linarith [h.2]⟩
      · exact ⟨⟨a, ha, t, ⟨by linarith, by linarith⟩, x, hx, y, hy, w, rfl⟩, fun h => by
          linarith [h.1]⟩
  · simp [straightFigure, Figure.map, Boundary.cylinder, Prod.snd_iSup]

attribute [local instance] KirbyValue.rightRigidCategory

variable {N : ℕ} {ι κ : Type*} {δ : ℝ} {s : Set κ} {dir : κ → Bool} {y η : κ → ℝ}

/-- **The vertical strands in a window**: in `P` some of them have the colour of two strands, and in
`Q` two strands in opposite directions take their places. -/
structure IsCabledRow (δ : ℝ) (s : Set κ) (dir : κ → Bool) (y η : κ → ℝ)
    (P Q : Boundary (KirbyFeet N)) : Prop where
  width_pos : ∀ k ∈ s, 0 < η k
  range_subset : ∀ k ∈ s, endRange (dir k) (y k) (η k) ⊆ Ioo δ (1 - δ)
  disjoint : s.Pairwise fun k l => Disjoint (endRange (dir k) (y k) (η k))
    (endRange (dir l) (y l) (η l))
  exists_rest : ∃ R : Set ((ℝ × ℝ) × (ℝ × ℝ) × KirbyFeet N × Bool),
    (∀ a ∈ R, a.1.2 ∈ Ioo δ (1 - δ) ∧ ∀ k ∈ s, a.1.2 ∉ endRange (dir k) (y k) (η k)) ∧
    P.pts = R ∪ ⋃ k ∈ s, {((1 / 2, y k), (1, 0), strands 2, dir k)} ∧
    Q.pts = R ∪ ⋃ k ∈ s, {((1 / 2, y k), (1, 0), strands 1, dir k),
      ((1 / 2, y k - outward (dir k) * (η k / 2)), (1, 0), strands 1, !dir k)}

variable {P Q : Boundary (KirbyFeet N)}

/-- The legs on one side of the coupon in the window. -/
theorem IsCabledRow.isSide (h : IsCabledRow δ s dir y η P Q) (hδ : 0 ≤ δ) {α : Type*} {top : Bool}
    {e : α → Bool} {c : α → κ} (hc : Function.Injective c) (hcs : range c = s)
    (he : ∀ x, xor (e x) top = dir (c x)) :
    IsSide top e (fun x => y (c x)) (fun x => η (c x)) P Q := by
  subst hcs
  obtain ⟨R, hR, hP, hQ⟩ := h.exists_rest
  refine ⟨fun x => h.width_pos _ ⟨x, rfl⟩, fun x => ?_, fun x x' hx => ?_, R, fun a ha x => ?_, ?_,
    ?_⟩
  · rw [he]
    exact (h.range_subset _ ⟨x, rfl⟩).trans (Ioo_subset_Ioo hδ (by linarith))
  · simp only [he]
    exact h.disjoint ⟨x, rfl⟩ ⟨x', rfl⟩ (hc.ne hx)
  · rw [he]
    exact (hR a ha).2 _ ⟨x, rfl⟩
  · simp only [he, hP, biUnion_range]
  · simp only [he, hQ, biUnion_range]

/-- The places of the strands keep the margin of the coupon. -/
theorem IsCabledRow.mem (h : IsCabledRow δ s dir y η P Q) : ∀ a ∈ P.pts, a.1.2 ∈ Ioo δ (1 - δ) := by
  obtain ⟨R, hR, hP, -⟩ := h.exists_rest
  intro a ha
  obtain ha | ha := hP.le ha
  · exact (hR a ha).1
  · obtain ⟨k, hk, rfl⟩ := mem_iUnion₂.1 ha
    exact h.range_subset k hk (endStrip_subset (h.width_pos k hk) (mem_endStrip (h.width_pos k hk)).1)

variable [Finite κ] {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {c : κ × Bool → κ} {i : κ → ι} {ε : ι → ℝ} {j : ι}

/-- **The contents of a window** through which ribbons of the colour of two strands run. -/
theorem exists_cabledWindow (hΩ : ContDiff ℝ ∞ (Ω j)) (hinj : InjOn (Ω j) (Icc 0 1))
    (hc : ∀ e, Function.Bijective fun k => c (k, e))
    (hend : ∀ x : κ × Bool, ∀ q ∈ endPart x.2, Ψ x.1 =ᶠ[𝓝 q]
      sideChart Ω (i (c x), xor x.2 (dir (c x))) ∘ endMap x.2 (xor x.2 (dir (c x))) (y (c x))
        (η (c x)) (ε (i (c x))))
    (hmid : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Ψ k q ∈ Ω j '' Icc 0 1 →
      ∃ e, q ∈ endPart e ∧ i (c (k, e)) = j)
    (hε : ε j ∈ Ioc (0 : ℝ) 1) (hP : P.IsCentred) (hQ : Q.IsCentred) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))
    (hPQ : IsCabledRow δ {k | i k = j} dir y η P Q) (f : Q.evalObj ⟶ Q.evalObj)
    {D : Figure (KirbyFeet N)}
    (hD : MeetsIn D (Ω j) (straightFigure P P δ (1 - δ) (1 / 3) (2 / 3) (Arrow.mk f))) :
    ∃ F : Diagram Q Q,
      F.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hQ hQ = f ∧
      F.figure.map (Ω j) = outside (⋃ k, Ψ k '' Icc 0 1) (inside (Ω j '' Icc 0 1) D) ⊔
        ⨆ x ∈ {x | i (c x) = j}, (armEnd N x.2 (dir (c x))).map (Ψ x.1) := by
  have hd : Differentiable ℝ (Ω j) := hΩ.differentiable (by simp)
  let side (x : κ × Bool) : ι × Bool := (i (c x), xor x.2 (dir (c x)))
  -- the sides of the coupon
  have h0 : ∀ top, IsSide (ι := {x // side x = (j, top)}) top (fun x => x.1.2) (fun x => y (c x))
      (fun x => η (c x)) P Q := fun top => by
    refine hPQ.isSide hδ.1.le (c := fun x : {x // side x = (j, top)} => c x.1) ?_ ?_ fun x => ?_
    · rintro ⟨⟨k, e⟩, hx⟩ ⟨⟨k', e'⟩, hx'⟩ h
      have h1 : c (k, e) = c (k', e') := h
      have h2 : xor e (dir (c (k, e))) = xor e' (dir (c (k', e'))) :=
        (congrArg Prod.snd hx).trans (congrArg Prod.snd hx').symm
      rw [h1] at h2
      obtain rfl : e = e' := Bool.xor_left_inj.1 h2
      obtain rfl := (hc e).1 h1
      rfl
    · ext k
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩
        exact congrArg Prod.fst hx
      · intro hk
        obtain ⟨k', hk'⟩ := (hc (xor top (dir k))).2 k
        have hk' : c (k', xor top (dir k)) = k := hk'
        refine ⟨⟨(k', xor top (dir k)), Prod.ext ?_ ?_⟩, hk'⟩
        · exact (congrArg i hk').trans hk
        · simp [side, hk']
    · have h1 : xor x.1.2 (dir (c x.1)) = top := congrArg Prod.snd x.2
      exact (congrArg (xor x.1.2) h1.symm).trans (by simp)
  -- the boxes keep away from the coupon
  have h1 : ∀ top, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      (q.1, q.2.1, (q.2.2 + 2 * level top) / 3) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    rintro top q ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
    cases top <;> refine ⟨⟨h1, h2, ?_⟩, h4, h5, ?_⟩ <;> simp only [level] <;> norm_num <;> linarith
  have h2 : ∀ x : κ × Bool, i (c x) = j → ∀ q ∈ endPart x.2, ∃ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      Ψ x.1 q = Ω j p ∧ p.2.2 ∉ Icc (1 / 3 : ℝ) (2 / 3) := by
    intro x hx q hq
    have h3 := (hend x q hq).eq_of_nhds
    have h4 := h0 (xor x.2 (dir (c x)))
    have h5 : side x = (j, xor x.2 (dir (c x))) := Prod.ext hx rfl
    have h6 := endMap_mem (e := x.2) (up := xor x.2 (dir (c x))) (h4.width_pos ⟨x, h5⟩).le
      (Ioc_subset_Icc_self hε) ((h4.range_subset ⟨x, h5⟩).trans Ioo_subset_Icc_self) hq
    refine ⟨_, h1 (xor x.2 (dir (c x))) _ h6, ?_, ?_⟩
    · rw [hx] at h3
      exact h3
    · have h7 : 0 ≤ outward (!x.2) * (q.2.2 - level x.2) := by
        have h8 := hq.1.1.2.2
        have h9 := hq.1.2.2.2
        cases x.2 <;> simp [outward, level] <;> simpa using by assumption
      rintro ⟨h8, h9⟩
      cases h : xor x.2 (dir (c x)) <;> simp only [h, endMap, outward, level, Bool.not_true,
        Bool.not_false, if_true, Bool.false_eq_true, if_false] at h7 h8 h9 <;> linarith
  -- the contents
  choose L hL hL' using fun top => (h0 top).exists_isJoined
  obtain ⟨F, hF, hFf⟩ := exists_splitBox
    (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hQ hP hP hQ
    (IsJoined.symm (hL false)) (hL true) (lo := δ) (hi := 1 - δ) (s₀ := 1 / 9) (t₀ := 2 / 9)
    (s := 1 / 3) (t := 2 / 3) (s₁ := 7 / 9) (t₁ := 8 / 9) hδ.1 (by linarith [hδ.2])
    (by linarith [hδ.1]) hPQ.mem hPQ.mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) f
  have hS : ∀ g : ι × Bool → Figure (KirbyFeet N),
      ⨆ s ∈ {s : ι × Bool | s.1 = j}, g s = ⨆ top, g (j, top) := fun g =>
    le_antisymm (iSup₂_le fun s hs => by
      obtain ⟨j', top⟩ := s
      obtain rfl : j' = j := hs
      exact le_iSup (fun top => g (j', top)) top) (iSup_le fun top =>
        le_iSup₂_of_le (f := fun s (_ : s ∈ {s : ι × Bool | s.1 = j}) => g s) (j, top) rfl le_rfl)
  have h3 : ∀ top, Differentiable ℝ fun q : ℝ × ℝ × ℝ =>
      (q.1, q.2.1, (q.2.2 + 2 * level top) / 3) := by fun_prop
  have h4 : ∀ (top) (G : Figure (KirbyFeet N)), G.map (sideChart Ω (j, top)) =
      (G.map fun q => (q.1, q.2.1, (q.2.2 + 2 * level top) / 3)).map (Ω j) := fun top G =>
    (Figure.map_map (h3 top) hd G).symm
  refine ⟨F, hF, (eq_outside_inside (σ := ι × Bool) (S := {s | s.1 = j}) (Θ := sideChart Ω)
    (up := Prod.snd) (side := side) (y := fun x => y (c x)) (η := fun x => η (c x))
    (ε := fun s => ε s.1) (P := fun _ => P) (Q := fun _ => Q) (L := fun s => L s.2)
    (K := Ω j '' Icc 0 1) (D := D)
    (rest := (∅, {(unitSquare.domRestrict (Ω j ∘ slot δ), Arrow.mk f)})) ?_ ?_ ?_
    (fun x _ => hend x) ?_ ?_ (fun _ _ => hP) (fun _ _ => hQ) ?_ ?_ (fun z hz => hz.elim) ?_ ?_
    ?_).trans ?_⟩
  · rintro ⟨_, top⟩ rfl
    exact hd.comp (h3 top)
  · rintro ⟨_, top⟩ rfl q hq q' hq' h
    simpa [Prod.ext_iff] using hinj (h1 top q hq) (h1 top q' hq') h
  · rintro ⟨_, top⟩ rfl ⟨j', top'⟩ hj hne
    obtain rfl : j' = _ := hj
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
    have e' : (q'.2.2 + 2 * level top') / 3 = (q.2.2 + 2 * level top) / 3 :=
      congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hinj (h1 top' q' hq') (h1 top q hq) e)
    have h5 : (0 ≤ q.2.2 ∧ q.2.2 ≤ 1) ∧ 0 ≤ q'.2.2 ∧ q'.2.2 ≤ 1 :=
      ⟨⟨hq.1.2.2, hq.2.2.2⟩, hq'.1.2.2, hq'.2.2.2⟩
    cases top <;> cases top' <;> first | exact hne rfl |
      (simp only [level, if_true, Bool.false_eq_true, if_false] at e'; linarith)
  · rintro ⟨_, top⟩ rfl
    exact hε
  · ext p
    constructor
    · rintro ⟨hp, hp'⟩
      obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨e, he, hk⟩ := hmid k q hq hp'
      exact mem_iUnion₂.2 ⟨(k, e), hk, q, he, rfl⟩
    · intro hp
      obtain ⟨x, hx, q, hq, rfl⟩ := mem_iUnion₂.1 hp
      obtain ⟨p, hp, h5, -⟩ := h2 x hx q hq
      exact ⟨mem_iUnion.2 ⟨x.1, q, hq.1, rfl⟩, p, hp, h5.symm⟩
  · rintro ⟨_, top⟩ rfl
    exact h0 top
  · rintro ⟨_, top⟩ rfl x
    exact (hL' top x).trans ⟨fun ⟨x', e⟩ => ⟨_, x'.2, e⟩, fun ⟨x', hx', e⟩ => ⟨⟨x', hx'⟩, e⟩⟩
  · rintro _ rfl
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨q, hq⟩, rfl⟩ hk
    obtain ⟨k, q', hq', hk⟩ := mem_iUnion.1 hk
    have h5 := slot_mem hδ hq
    obtain ⟨e, he, hke⟩ := hmid k q' hq' ⟨_, h5, hk.symm⟩
    obtain ⟨p, hp, h6, h7⟩ := h2 (k, e) hke q' he
    rw [hinj hp h5 (h6.symm.trans hk)] at h7
    exact h7 ⟨by simp only [slot]; linarith [hq.2.1], by simp only [slot]; linarith [hq.2.2]⟩
  · rw [inside_eq_of_meetsIn hD, straightFigure_eq hP, Figure.map_sup, Figure.map_iSup, hS]
    simp only [h4]
    exact congrArg (· ⊔ _) (Prod.ext (image_empty _) image_singleton)
  · rw [hFf, splitBoxFigure_eq (IsJoined.symm (hL false)) (hL true), Figure.map_sup, Figure.map_sup,
      hS, iSup_bool_eq, sup_assoc, h4, h4]
    refine congrArg₂ _ (Prod.ext (image_empty _) image_singleton) ?_
    rw [sup_comm]
    simp only [level, if_true, Bool.false_eq_true, if_false, mul_zero, add_zero, mul_one]
  · refine congrArg _ (biSup_congr fun x _ => ?_)
    simp [side]

end Kirby.DiskValue

end
