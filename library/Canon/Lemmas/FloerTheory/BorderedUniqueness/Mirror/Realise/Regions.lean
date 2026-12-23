/-
The regions of the curves in the glued squares of a code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Curves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Faces
import Mathlib.Analysis.Complex.Convex

/-!
# Regions of a code in its glued squares

Off the curves of a set of ends lie the points of the big squares off those axes that carry one of
its ends.  The regions of all curves are the faces, the marked ones being one region, and the
complement of one family of curves is connected when the code says so.

## Main definitions

* `FloerTheory.BorderedUniqueness.Realise.curveSet`: the halves of arcs at a set of ends.
* `FloerTheory.BorderedUniqueness.Realise.regionSet`: the region of a corner.

## Main results

* `FloerTheory.BorderedUniqueness.Realise.region_eq`: it is the region of the curves.
* `FloerTheory.BorderedUniqueness.Realise.isConnected_compl_curveSet`: complements of families.
-/

noncomputable section

open Set Function Equiv Equiv.Perm BorderedFloer HeegaardFloer Complex

namespace FloerTheory.BorderedUniqueness.Realise

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  (he : Involutive edge) (σ : Perm (Fin m × ZMod 4))

/-- The halves of arcs at a set of ends. -/
def curveSet (D : Set (Fin m × ZMod 4)) : Set (codeSquares he σ).Space :=
  ⋃ d ∈ D, arcSet he σ d

variable {he σ}

theorem curveSet_mono {D E : Set (Fin m × ZMod 4)} (h : D ⊆ E) :
    curveSet he σ D ⊆ curveSet he σ E :=
  biUnion_subset_biUnion_left h

/-- The curves lie on the axes of the ends. -/
theorem mem_curveSet_iff {D : Set (Fin m × ZMod 4)} (hD : ∀ d ∈ D, edge d ∈ D)
    (h2 : ∀ d ∈ D, (d.1, d.2 + 2) ∈ D) {d : Fin m × ZMod 4} {z : ℂ} (hz : z ∈ bigSquare) :
    bigPt (facePerm edge he) σ d z ∈ curveSet he σ D ↔
      (z.im = 0 ∧ d ∈ D) ∨ (z.re = 0 ∧ (d.1, d.2 + 1) ∈ D) := by
  constructor
  · intro hx
    obtain ⟨e, heD, v, hv, hev⟩ := mem_iUnion₂.1 hx
    let f : Fin m × ZMod 4 → ℂ → Prop := fun d z =>
      (z.im = 0 ∧ d ∈ D) ∨ (z.re = 0 ∧ (d.1, d.2 + 1) ∈ D)
    have hedge : ∀ d, edge d ∈ D ↔ d ∈ D := fun d => ⟨fun h => he d ▸ hD _ h, hD d⟩
    have htwo : ∀ d : Fin m × ZMod 4, (d.1, d.2 + 2) ∈ D ↔ d ∈ D := fun d => ⟨fun h => by
      have := h2 _ h
      rwa [add_assoc, show (2 : ZMod 4) + 2 = 0 from rfl, add_zero] at this, h2 d⟩
    have key := bigPt_congr f (fun d u hu => ?_) (fun d u hu => ?_) (fun d u hu => ?_)
      (show (v : ℂ) ∈ bigSquare from ⟨by simpa using hv, by simp⟩) hz hev
    · exact Eq.mp key (Or.inl ⟨by simp, heD⟩)
    · simp only [f, add_assoc, show (1 : ZMod 4) + 1 = 2 from rfl, htwo d]
      refine propext ⟨?_, ?_⟩
      · rintro (⟨h1, h⟩ | ⟨-, h⟩)
        · exact Or.inr ⟨by simpa using h1, h⟩
        · exact Or.inl ⟨by simp, h⟩
      · rintro (⟨-, h⟩ | ⟨h1, h⟩)
        · exact Or.inr ⟨by simp, h⟩
        · exact Or.inl ⟨by simpa using h1, h⟩
    · refine propext ?_
      simp only [f, facePerm_apply, faceNext, sub_add_cancel, Prod.mk.eta, hedge d]
      simp
    · refine propext ?_
      have : u ≠ 0 := by linarith [hu.1]
      simp [f, this]
  · rintro (⟨h0, hd⟩ | ⟨h0, hd⟩)
    · refine mem_iUnion₂.2 ⟨d, hd, z.re, hz.1, ?_⟩
      show bigPt _ _ d _ = _
      congr 1
      exact Complex.ext (by simp) (by simp [h0])
    · refine mem_iUnion₂.2 ⟨_, hd, z.im, hz.2, ?_⟩
      show bigPt _ _ _ _ = _
      rw [← bigPt_axis _ hz.2]
      congr 1
      exact Complex.ext (by simp [h0]) (by simp)

/-- The curves of all ends are the axes. -/
theorem mem_curveSet_univ {d : Fin m × ZMod 4} {z : ℂ} (hz : z ∈ bigSquare) :
    bigPt (facePerm edge he) σ d z ∈ curveSet he σ univ ↔ z.re = 0 ∨ z.im = 0 := by
  rw [mem_curveSet_iff (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) hz]
  simp [or_comm]

/-- A set of points given in the big squares that the gluing respects is open when it is there. -/
theorem isOpen_of_bigPt {U : Set (codeSquares he σ).Space}
    (h : ∀ d, IsOpen {z : bigSquare | bigPt (facePerm edge he) σ d z ∈ U}) : IsOpen U :=
  isQuotientMap_bigPt.isOpen_preimage.1 (isOpen_sigma_iff.2 h)

theorem convex_bigSquare : Convex ℝ bigSquare :=
  ((convex_halfSpace_re_ge 0).inter (convex_halfSpace_re_le 2)).inter
    ((convex_halfSpace_im_ge 0).inter (convex_halfSpace_im_le 2))

/-- Avoiding what is excluded, said twice. -/
theorem axes_avoided_iff {a b c x y s : Prop} :
    ¬(c ∧ ¬s) ∧ ¬((¬y ∧ a) ∨ (¬x ∧ b)) ↔ (a → y) ∧ (b → x) ∧ (c → s) := by
  tauto

variable (he) (ρ : Perm (Fin m × ZMod 4))

/-- The region of a corner. -/
def regionSet (P : Finset (Fin m × ZMod 4)) (d : Fin m × ZMod 4) :
    Set (codeSquares he (facePerm edge he * ρ)).Space :=
  ⋃ e ∈ {e | faceKey edge P e = faceKey edge P d},
    bigPt (facePerm edge he) (facePerm edge he * ρ) e ''
      {z | z ∈ bigSquare ∧ 0 < z.re ∧ 0 < z.im}

variable {he ρ} {r : ℕ} (h : IsRealisableCode p₀ edge low up P)
  (hρ : IsSlit (facePerm edge he) ρ P r)

include h hρ

/-- The middles of joined faces are one point. -/
theorem bigPt_middle {d e : Fin m × ZMod 4} (hde : faceKey edge P d = faceKey edge P e) :
    bigPt (facePerm edge he) (facePerm edge he * ρ) d (2 + 2 * I) =
      bigPt (facePerm edge he) (facePerm edge he * ρ) e (2 + 2 * I) := by
  refine (sameCycle_congr (fun d => bigPt (facePerm edge he) (facePerm edge he * ρ) d (2 + 2 * I))
    (fun d => ?_) ((faceKey_eq_iff h hρ d e).1 hde)).symm
  simpa using (bigPt_far (ν := facePerm edge he) (σ := facePerm edge he * ρ) d (v := 2)
    (by norm_num)).symm

theorem mem_regionSet_iff {d e : Fin m × ZMod 4} {z : ℂ} (hz : z ∈ bigSquare) :
    bigPt (facePerm edge he) (facePerm edge he * ρ) e z ∈ regionSet he ρ P d ↔
      faceKey edge P e = faceKey edge P d ∧ 0 < z.re ∧ 0 < z.im := by
  refine ⟨fun hx => ?_, fun hx => mem_iUnion₂.2 ⟨e, hx.1, z, ⟨hz, hx.2⟩, rfl⟩⟩
  obtain ⟨e', he', w, ⟨hw, hw0⟩, hew⟩ := mem_iUnion₂.1 hx
  let f : Fin m × ZMod 4 → ℂ → Prop := fun e z =>
    faceKey edge P e = faceKey edge P d ∧ 0 < z.re ∧ 0 < z.im
  have key := bigPt_congr f (fun a u hu => ?_) (fun a u hu => ?_) (fun a u hu => ?_) hw hz hew
  · exact Eq.mp key ⟨he', hw0⟩
  · simp [f]
  · simp [f, (faceKey_step h hρ a).1]
  · have e := (faceKey_step h hρ a).2
    rw [Perm.mul_apply] at e
    simp [f, e, lt_of_lt_of_le one_pos hu.1]

theorem isOpen_regionSet (d : Fin m × ZMod 4) : IsOpen (regionSet he ρ P d) := by
  refine isOpen_of_bigPt fun e => ?_
  have : {z : bigSquare | bigPt (facePerm edge he) (facePerm edge he * ρ) e z ∈ regionSet he ρ P d} =
      {z : bigSquare | faceKey edge P e = faceKey edge P d ∧ 0 < (z : ℂ).re ∧ 0 < (z : ℂ).im} :=
    Set.ext fun z => mem_regionSet_iff h hρ z.2
  rw [this]
  exact isOpen_const.inter
    ((isOpen_lt continuous_const (continuous_re.comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const (continuous_im.comp continuous_subtype_val)))

theorem isPreconnected_regionSet (d : Fin m × ZMod 4) :
    IsPreconnected (regionSet he ρ P d) := by
  have hm : (2 + 2 * I : ℂ) ∈ {z | z ∈ bigSquare ∧ 0 < z.re ∧ 0 < z.im} := by simp [bigSquare]
  refine isPreconnected_of_forall (bigPt _ _ d (2 + 2 * I)) fun x hx => ?_
  obtain ⟨e, he', hxe⟩ := mem_iUnion₂.1 hx
  refine ⟨_, fun y hy => mem_iUnion₂.2 ⟨e, he', hy⟩, ?_, hxe, ?_⟩
  · exact bigPt_middle h hρ (he'.symm) ▸ mem_image_of_mem _ hm
  · exact (convex_bigSquare.inter ((convex_halfSpace_re_gt 0).inter
      (convex_halfSpace_im_gt 0))).isPreconnected.image _ (continuous_bigPt _).continuousOn

/-- Every point off the curves is in the region of a corner. -/
theorem exists_regionSet {x : (codeSquares he (facePerm edge he * ρ)).Space}
    (hx : x ∉ curveSet he (facePerm edge he * ρ) univ) : ∃ d, x ∈ regionSet he ρ P d := by
  obtain ⟨d, z, hz, rfl⟩ := exists_bigPt x
  rw [mem_curveSet_univ hz, not_or] at hx
  exact ⟨d, (mem_regionSet_iff h hρ hz).2
    ⟨rfl, hz.1.1.lt_of_ne' hx.1, hz.2.1.lt_of_ne' hx.2⟩⟩

/-- **The region of a corner is a region of the curves.** -/
theorem region_eq {d : Fin m × ZMod 4} {x : (codeSquares he (facePerm edge he * ρ)).Space}
    (hx : x ∈ regionSet he ρ P d) :
    region univ (curveSet he (facePerm edge he * ρ) univ) x = regionSet he ρ P d := by
  have hsub : ∀ e, regionSet he ρ P e ⊆ univ \ curveSet he (facePerm edge he * ρ) univ := by
    intro e y hy
    obtain ⟨a, z, hz, rfl⟩ := exists_bigPt y
    rw [mem_regionSet_iff h hρ hz] at hy
    refine ⟨trivial, fun hc => ?_⟩
    rw [mem_curveSet_univ hz] at hc
    rcases hc with hc | hc <;> linarith [hy.2.1, hy.2.2]
  refine subset_antisymm ?_ ((isPreconnected_regionSet h hρ d).subset_connectedComponentIn hx
    (hsub d))
  set C := region univ (curveSet he (facePerm edge he * ρ) univ) x
  set V := ⋃ e ∈ {e | faceKey edge P e ≠ faceKey edge P d}, regionSet he ρ P e
  refine IsPreconnected.subset_left_of_subset_union (u := regionSet he ρ P d) (v := V)
    (isOpen_regionSet h hρ d) (isOpen_biUnion fun e _ => isOpen_regionSet h hρ e) ?_ ?_
    ⟨x, mem_connectedComponentIn (hsub d hx), hx⟩ isPreconnected_connectedComponentIn
  · refine disjoint_left.2 fun y hy hyV => ?_
    obtain ⟨a, z, hz, rfl⟩ := exists_bigPt y
    obtain ⟨e, hne, hye⟩ := mem_iUnion₂.1 hyV
    rw [mem_regionSet_iff h hρ hz] at hy hye
    exact hne (hye.1.symm.trans hy.1)
  · intro y hy
    obtain ⟨e, hye⟩ := exists_regionSet h hρ (connectedComponentIn_subset _ _ hy).2
    by_cases heq : faceKey edge P e = faceKey edge P d
    · left
      obtain ⟨a, z, hz, rfl⟩ := exists_bigPt y
      rw [mem_regionSet_iff h hρ hz] at hye ⊢
      exact ⟨hye.1.trans heq, hye.2⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨e, heq, hye⟩)

/-- **The complement of one family of curves and of the extra point is connected**, when the code
says so. -/
theorem isConnected_compl_curveSet (A : Set (Fin m × ZMod 4)) (hA : ∀ d ∈ A, edge d ∈ A)
    (h2 : ∀ d ∈ A, (d.1, d.2 + 2) ∈ A)
    (hall : ∀ R : Fin m × ZMod 4 → Prop, (∀ d ∈ P, R d) → (∀ d, R (faceNext edge d) ↔ R d) →
      (∀ d, d ∉ A → (R (edge d) ↔ R d)) → ∀ d, R d) :
    IsConnected ({bigPt (facePerm edge he) (facePerm edge he * ρ) (p₀, 0) 0} ∪
      curveSet he (facePerm edge he * ρ) A)ᶜ := by
  classical
  set σ := facePerm edge he * ρ
  set X := ({bigPt (facePerm edge he) σ (p₀, 0) 0} ∪ curveSet he σ A)ᶜ
  let K : Fin m × ZMod 4 → Set ℂ := fun d => bigSquare ∩ ((if d ∈ A then {z | 0 < z.im} else univ) ∩
    ((if (d.1, d.2 + 1) ∈ A then {z | 0 < z.re} else univ) ∩
      if d.1 = p₀ then {z | 0 < z.re + z.im} else univ))
  have hK : ∀ d z, z ∈ bigSquare → (bigPt (facePerm edge he) σ d z ∈ X ↔ z ∈ K d) := by
    intro d z hz
    have h0 : bigPt (facePerm edge he) σ d z = bigPt (facePerm edge he) σ (p₀, 0) 0 ↔
        d.1 = p₀ ∧ z = 0 := by
      let f : Fin m × ZMod 4 → ℂ → Prop := fun d z => d.1 = p₀ ∧ z = 0
      constructor
      · intro e
        have key := bigPt_congr f (fun a u hu => by simp [f]) (fun a u hu => by simp [f, Complex.ext_iff])
          (fun a u hu => by simp [f, Complex.ext_iff]) hz (by simp [bigSquare]) e
        exact key.mpr ⟨rfl, rfl⟩
      · rintro ⟨hd, rfl⟩
        have hcross : ∀ j : ℕ, bigPt (facePerm edge he) σ (p₀, (j : ZMod 4)) 0 =
            bigPt (facePerm edge he) σ (p₀, 0) 0 := fun j => by
          induction j with
          | zero => simp
          | succ j ih =>
            rw [← ih]
            simpa using (bigPt_axis (ν := facePerm edge he) (σ := σ) (p₀, (j : ZMod 4)) (v := 0)
              (by norm_num)).symm
        obtain ⟨p, j⟩ := d
        obtain rfl : p = p₀ := hd
        simpa using hcross j.val
    have hre : z.re = 0 ↔ ¬0 < z.re := ⟨fun e => e ▸ lt_irrefl _, fun e => le_antisymm (not_lt.1 e) hz.1.1⟩
    have him : z.im = 0 ↔ ¬0 < z.im := ⟨fun e => e ▸ lt_irrefl _, fun e => le_antisymm (not_lt.1 e) hz.2.1⟩
    have hsum : z = 0 ↔ ¬0 < z.re + z.im := by
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have := hz.1.1
      have := hz.2.1
      exact Complex.ext (by simp only [zero_re]; linarith [not_lt.1 e])
        (by simp only [zero_im]; linarith [not_lt.1 e])
    rw [show bigPt (facePerm edge he) σ d z ∈ X ↔ ¬(d.1 = p₀ ∧ z = 0) ∧
        ¬((z.im = 0 ∧ d ∈ A) ∨ (z.re = 0 ∧ (d.1, d.2 + 1) ∈ A)) by
      rw [← h0, ← mem_curveSet_iff hA h2 hz]
      exact not_or, hre, him, hsum]
    have hite : ∀ (a : Prop) [Decidable a] (s : Set ℂ),
        z ∈ (if a then s else univ) ↔ (a → z ∈ s) := fun a _ s => by
      by_cases ha : a <;> simp [ha]
    simp only [K, mem_inter_iff, hz, true_and, hite, mem_ofPred_eq]
    exact axes_avoided_iff
  have hKc : ∀ d, IsPreconnected (bigPt (facePerm edge he) σ d '' K d) := fun d => by
    refine (Convex.isPreconnected ?_).image _ (continuous_bigPt _).continuousOn
    refine convex_bigSquare.inter (Convex.inter ?_ (Convex.inter ?_ ?_))
    · split_ifs
      exacts [convex_halfSpace_im_gt 0, convex_univ]
    · split_ifs
      exacts [convex_halfSpace_re_gt 0, convex_univ]
    · split_ifs
      exacts [convex_halfSpace_gt ⟨fun a b => by simp; ring, fun c a => by simp; ring⟩ 0,
        convex_univ]
  have hsub : ∀ d, bigPt (facePerm edge he) σ d '' K d ⊆ X := by
    rintro d _ ⟨z, hz, rfl⟩
    exact (hK d z hz.1).2 hz
  have hm : ∀ d, (2 + 2 * I : ℂ) ∈ K d := fun d => by
    simp only [K, mem_inter_iff]
    refine ⟨by simp [bigSquare], ?_, ?_, ?_⟩ <;> split_ifs <;> simp
  set o := bigPt (facePerm edge he) σ (p₀, 0) (2 + 2 * I)
  have ho : o ∈ X := hsub _ (mem_image_of_mem _ (hm _))
  let R : Fin m × ZMod 4 → Prop := fun d =>
    bigPt (facePerm edge he) σ d '' K d ⊆ connectedComponentIn X o
  have hjoin : ∀ d e, ∀ y ∈ bigPt (facePerm edge he) σ d '' K d,
      y ∈ bigPt (facePerm edge he) σ e '' K e → R d → R e := by
    intro d e y hd hye hR
    show _ ⊆ connectedComponentIn X o
    rw [connectedComponentIn_eq (hR hd)]
    exact (hKc e).subset_connectedComponentIn hye (hsub e)
  have hface : ∀ d e, faceKey edge P d = faceKey edge P e → R d → R e := fun d e hde =>
    hjoin d e _ (mem_image_of_mem _ (hm d)) ⟨_, hm e, (bigPt_middle h hρ hde).symm⟩
  have hall' : ∀ d, R d := by
    refine hall R (fun d hd => hface (p₀, 0) d (by simp [faceKey, hd, h.base_mem]) ?_)
      (fun d => ⟨hface _ _ (faceKey_step h hρ d).1, hface _ _ (faceKey_step h hρ d).1.symm⟩)
      (fun d hd => ?_)
    · exact (hKc _).subset_connectedComponentIn (mem_image_of_mem _ (hm _)) (hsub _)
    · -- both ends of an arc off the family see its middle
      have hmid : ∀ e, e ∉ A → (2 : ℂ) ∈ K e := fun e he' => by
        simp only [K, mem_inter_iff, if_neg he']
        refine ⟨by simp [bigSquare], trivial, ?_, ?_⟩ <;> split_ifs <;> simp
      have heq : bigPt (facePerm edge he) σ (edge d) 2 = bigPt (facePerm edge he) σ d 2 := by
        have e1 := bigPt_near (ν := facePerm edge he) (σ := σ) d (v := 0) (by norm_num)
        have e2 := bigPt_axis (ν := facePerm edge he) (σ := σ) (facePerm edge he d) (v := 2)
          (by norm_num)
        simp only [facePerm_apply, faceNext, sub_add_cancel, Prod.mk.eta] at e1 e2
        simp only [ofReal_zero, zero_mul, add_zero, zero_add, ofReal_ofNat] at e1 e2
        rw [e1, e2]
      have hed : edge d ∉ A := fun hh => hd (he d ▸ hA _ hh)
      exact ⟨hjoin _ _ _ (mem_image_of_mem _ (hmid _ hed)) ⟨2, hmid d hd, heq.symm⟩,
        hjoin _ _ _ (mem_image_of_mem _ (hmid _ hd)) ⟨2, hmid _ hed, heq⟩⟩
  refine ⟨⟨o, ho⟩, ?_⟩
  have hX : X = connectedComponentIn X o := subset_antisymm (fun y hy => by
    obtain ⟨d, z, hz, rfl⟩ := exists_bigPt y
    exact hall' d (mem_image_of_mem _ ((hK d z hz).1 hy))) (connectedComponentIn_subset _ _)
  exact hX ▸ isPreconnected_connectedComponentIn

end FloerTheory.BorderedUniqueness.Realise

end
