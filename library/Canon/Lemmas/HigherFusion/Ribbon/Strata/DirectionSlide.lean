import Canon.Lemmas.HigherFusion.Ribbon.Strata.LastMap

/-!
# The slide of the last direction

The last stratum of a bundle over the simplex slides to one that does not depend on the last
coordinate of the cube: at time `κ` it does at the last coordinate `u` what it did at `(1 - κ) * u`.
At time one all its link maps factor through the link map to the stratum before.

## Main definitions

* `HigherFusion.Region.TopStratum.slide`: the slide.

## Main results

* `HigherFusion.Region.TopStratum.slide_one`: its end is the stratum given by the link map to the
  stratum before.
-/

open Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube line IsSmooth isSmooth_fst isSmooth_snd)

variable {P Q : ParameterSpace} {n : ℕ}

/-- The point of the cube whose last coordinate has shrunk. -/
def shrinkCube (κ : P.Point → ℝ) (s : (P.prod (cube (n + 1))).Point) :
    (P.prod (cube (n + 1))).Point :=
  (s.1, fun k => if k = Fin.last n then (1 - κ s.1) * s.2 k else s.2 k)

/-- The shrunk point depends smoothly on the point. -/
theorem isSmooth_shrinkCube {κ : P.Point → ℝ} (hκ : IsSmooth (Q := line) κ) :
    IsSmooth (P := P.prod (cube (n + 1))) (Q := P.prod (cube (n + 1))) (shrinkCube κ) := by
  have h : ContDiff ℝ ∞ fun v : P.Vec × (Fin (n + 1) → ℝ) => κ (P.retract v.1) :=
    hκ.comp (isSmooth_fst (Q := cube (n + 1)))
  have h' (k : Fin (n + 1)) : ContDiff ℝ ∞ fun v : P.Vec × (Fin (n + 1) → ℝ) => v.2 k :=
    (contDiff_apply ℝ ℝ k).comp contDiff_snd
  have h'' (k : Fin (n + 1)) : ContDiff ℝ ∞ fun v : P.Vec × (Fin (n + 1) → ℝ) =>
      if k = Fin.last n then (1 - κ (P.retract v.1)) * v.2 k else v.2 k := by
    split_ifs
    exacts [(contDiff_const.sub h).mul (h' k), h' k]
  exact (isSmooth_fst (Q := cube (n + 1))).prodMk (contDiff_pi.2 h'')

/-- The shrunk points stay on the faces. -/
theorem shrinkCube_mem {κ : P.Point → ℝ} (hκ : ∀ s, κ s ∈ Icc 0 1) {i : ℕ}
    {s : (P.prod (cube (n + 1))).Point} (hs : s.2 ∈ face i (n + 1)) :
    (shrinkCube κ s).2 ∈ face i (n + 1) := by
  refine ⟨fun k => ?_, fun h => ?_⟩
  · dsimp only [shrinkCube]
    split_ifs
    · exact ⟨mul_nonneg (sub_nonneg.2 (hκ _).2) (hs.1 k).1,
        mul_le_one₀ (sub_le_self _ (hκ _).1) (hs.1 k).1 (hs.1 k).2⟩
    · exact hs.1 k
  · simp [shrinkCube, hs.2 h]

/-- The coordinates over the lower strata do not shrink. -/
theorem lower_shrinkCube (κ : P.Point → ℝ) {i : ℕ} (h : i ≤ n) (s : (P.prod (cube (n + 1))).Point) :
    lower (h.trans n.le_succ) (shrinkCube κ s).2 = lower (h.trans n.le_succ) s.2 :=
  funext fun k => if_neg fun e => absurd (congrArg Fin.val e) (k.2.trans_le h).ne

namespace TopStratum

variable {b : SimplexBundle P n} (d : TopStratum b) (κ : P.Point → ℝ)

/-- The resolution of the last stratum after the slide. -/
def slideSet : Set (P.prod (cube (n + 1))).Space :=
  {x | (x.1, x.2.1) ∈ d.fibre.space ∧ x.2.2 ∈ face (n + 1) (n + 1) ∧
    ((∃ k, x.2.2 k = 0) → (x.1, shrinkCube κ x.2) ∈ d.U)}

/-- The link maps of the last stratum after the slide. -/
def slideLink (i : Fin (n + 1)) : (P.prod (cube (n + 1))).Space → Fin 3 → ℝ :=
  (d.slideSet κ ∩ {x | x.2.2 ∈ face i (n + 1)}).indicator fun x => d.link i (x.1, shrinkCube κ x.2)

/-- Their homotopies of frames. -/
def slideFrame (i : Fin (n + 1)) :
    (P.prod (cube (n + 1))).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  (d.slideSet κ ∩ {x | x.2.2 ∈ face i (n + 1)}).indicator fun x =>
    d.frame i (x.1, shrinkCube κ x.2)

/-- The resolution over a face after the slide. -/
theorem mem_slideSet {i : Fin (n + 1)} {x : (P.prod (cube (n + 1))).Space}
    (hi : x.2.2 ∈ face i (n + 1)) : x ∈ d.slideSet κ ↔ (x.1, shrinkCube κ x.2) ∈ d.U :=
  ⟨fun hx => hx.2.2 ⟨i, hi.2 i.2⟩, fun hx => ⟨(d.subset _ hx).1,
    ⟨hi.1, fun h => absurd h (lt_irrefl _)⟩, fun _ => hx⟩⟩

variable {κ}

/-- The link maps after the slide are framed maps. -/
theorem isFramedMap_slideLink (hκ : IsSmooth (Q := line) κ) (h : ∀ s, κ s ∈ Icc 0 1)
    (i : Fin (n + 1)) : IsFramedMap (resolved d.fibre {x | x.2.2 ∈ face i (n + 1)})
      ((resolved (b.fibre i) (b.U i)).pull (Prod.map id (lower i.2.le)))
      (d.slideSet κ ∩ {x | x.2.2 ∈ face i (n + 1)}) (d.slideLink κ i) (d.slideFrame κ i) := by
  have e (x : (P.prod (cube (n + 1))).Space) :
      (x.1, Prod.map id (lower i.2.le) (shrinkCube κ x.2)) ∈ (resolved (b.fibre i) (b.U i)).space ↔
        (x.1, Prod.map id (lower i.2.le) x.2) ∈ (resolved (b.fibre i) (b.U i)).space :=
    iff_of_eq (congrArg (fun u => (x.1, x.2.1, u) ∈ (resolved (b.fibre i) (b.U i)).space)
      (lower_shrinkCube κ (Nat.lt_succ_iff.1 i.2) x.2))
  have H := Map.isFramedMap_pull ⟨_, _, _, d.isFramedMap i⟩ (isSmooth_shrinkCube hκ)
  exact H.restrictParam (S := {s | s.2 ∈ face i (n + 1)}) ((isClosed_face _ _).preimage
    continuous_snd) (fun x => ⟨fun hx => ⟨hx.2, (d.mem_slideSet κ hx.2).1 hx.1,
      shrinkCube_mem h hx.2⟩, fun hx => ⟨(d.mem_slideSet κ hx.1).2 hx.2.1, hx.1⟩⟩)
    (fun x => ⟨fun hx => ⟨hx.2, hx.1, shrinkCube_mem h hx.2⟩, fun hx => ⟨hx.2.1, hx.1⟩⟩)
    (fun x hx => (e x).2 hx) (fun x hx _ => (e x).1 hx) rfl rfl rfl rfl

/-- The link maps on the faces after the slide. -/
theorem slideLink_of_mem {i : Fin (n + 1)} {x : (P.prod (cube (n + 1))).Space}
    (hx : x ∈ d.slideSet κ) (hi : x.2.2 ∈ face i (n + 1)) :
    d.slideLink κ i x = d.link i (x.1, shrinkCube κ x.2) ∧
      d.slideFrame κ i x = d.frame i (x.1, shrinkCube κ x.2) :=
  have h : x ∈ d.slideSet κ ∩ {x | x.2.2 ∈ face i (n + 1)} := ⟨hx, hi⟩
  ⟨indicator_of_mem h fun x => d.link i (x.1, shrinkCube κ x.2),
    indicator_of_mem h fun x => d.frame i (x.1, shrinkCube κ x.2)⟩

/-- **The slide of the last direction.** -/
def slide (hκ : IsSmooth (Q := line) κ) (h : ∀ s, κ s ∈ Icc 0 1) : TopStratum b where
  fibre := d.fibre
  U := d.slideSet κ
  link := d.slideLink κ
  frame := d.slideFrame κ
  subset x hx := ⟨hx.1, hx.2.1.1⟩
  generic x hx hu := ⟨hx, ⟨fun k => Ioc_subset_Icc_self (hu k), fun h => absurd h (lt_irrefl _)⟩,
    fun ⟨k, hk⟩ => absurd hk (hu k).1.ne'⟩
  isFramedMap := d.isFramedMap_slideLink hκ h
  trans i j hij x hx hi hj := by
    have H := d.trans i j hij _ ((d.mem_slideSet κ hi).1 hx) (shrinkCube_mem h hi)
      (shrinkCube_mem h hj)
    have e (y) : toLower j.2.le (x.1, shrinkCube κ x.2) y = toLower j.2.le x y :=
      Prod.ext rfl (Prod.ext rfl (lower_shrinkCube κ (Nat.lt_succ_iff.1 j.2) x.2))
    rw [e] at H
    rw [(d.slideLink_of_mem hx hi).1, (d.slideLink_of_mem hx hi).2, (d.slideLink_of_mem hx hj).1,
      (d.slideLink_of_mem hx hj).2]
    exact H

/-- Last strata with the same fibre, the same resolution and the same link maps and frames on it are
equal. -/
theorem ext_of_mem {d e : TopStratum b} (hD : d.fibre = e.fibre) (hU : d.U = e.U)
    (h : ∀ i : Fin (n + 1), ∀ x ∈ d.U, x.2.2 ∈ face i (n + 1) →
      d.link i x = e.link i x ∧ d.frame i x = e.frame i x) : d = e := by
  have H : ∀ i x, d.link i x = e.link i x ∧ d.frame i x = e.frame i x := fun i x => by
    by_cases hx : x ∈ d.U ∩ {x | x.2.2 ∈ face i (n + 1)}
    · exact h i x hx.1 hx.2
    · have h₁ := (d.isFramedMap i).eq_zero x hx
      have h₂ := (e.isFramedMap i).eq_zero x (hU ▸ hx)
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  exact TopStratum.ext hD hU (funext fun i => funext fun x => (H i x).1)
    (funext fun i => funext fun x => (H i x).2)

/-- At time zero nothing has moved. -/
theorem slide_zero (hκ : IsSmooth (Q := line) κ) (h : ∀ s, κ s ∈ Icc 0 1) (h₀ : ∀ s, κ s = 0) :
    d.slide hκ h = d := by
  have e (s : (P.prod (cube (n + 1))).Point) : shrinkCube κ s = s :=
    Prod.ext rfl (funext fun k => by simp [shrinkCube, h₀])
  have hU : (d.slide hκ h).U = d.U := Set.ext fun x => by
    simp only [slide, slideSet, e]
    refine ⟨fun hx => ?_, fun hx => ⟨(d.subset x hx).1, ⟨(d.subset x hx).2,
      fun h => absurd h (lt_irrefl _)⟩, fun _ => hx⟩⟩
    by_cases hx' : ∃ k, x.2.2 k = 0
    · exact hx.2.2 hx'
    · exact d.generic x hx.1 fun k =>
        ⟨(hx.2.1.1 k).1.lt_of_ne' fun h => hx' ⟨k, h⟩, (hx.2.1.1 k).2⟩
  refine ext_of_mem rfl hU fun i x hx hi => ?_
  have := d.slideLink_of_mem hx hi
  rw [e] at this
  exact this

/-- **At time one the last stratum is the one given by the link map to the stratum before.** -/
theorem slide_one (hκ : IsSmooth (Q := line) κ) (h : ∀ s, κ s ∈ Icc 0 1) (h₁ : ∀ s, κ s = 1) :
    d.slide hκ h = ofMap d.lastMap := by
  have e (s : (P.prod (cube (n + 1))).Point) :
      shrinkCube κ s = onFace (s.1, lower n.le_succ s.2) := by
    refine Prod.ext rfl (funext <| Fin.lastCases ?_ fun k => ?_)
    · simp [shrinkCube, onFace, h₁]
    · simp [shrinkCube, onFace, lower]
  have hf {x : (P.prod (cube (n + 1))).Space} {i : ℕ} (hx : x.2.2 ∈ face i (n + 1)) :
      (onFace (x.2.1, lower n.le_succ x.2.2)).2 ∈ face n (n + 1) :=
    onFace_mem.2 ⟨fun k => hx.1 _, fun h => absurd h (lt_irrefl _)⟩
  have hU : (d.slide hκ h).U = (ofMap d.lastMap).U := Set.ext fun x => by
    simp only [slide, slideSet, e]
    exact and_congr_right fun _ => and_congr_right fun hx =>
      forall_congr' fun _ => (and_iff_left (hf hx)).symm
  refine ext_of_mem rfl hU fun i x hx hi => ?_
  have h₁ := d.slideLink_of_mem hx hi
  have h₂ := mapLink_of_mem d.lastMap (hU.le hx) hi
  have h₃ := mapFrame_of_mem d.lastMap (hU.le hx) hi
  have h₄ := d.trans i (Fin.last n) (Fin.le_last i) _ ((d.mem_slideSet κ hi).1 hx)
    (shrinkCube_mem h hi)
  rw [e] at h₁ h₄
  have h₅ := h₄ (hf hi)
  have h₆ (y) : toLower (Fin.last n).2.le (x.1, onFace (x.2.1, lower n.le_succ x.2.2)) y =
      toLower n.le_succ x y := Prod.ext rfl (Prod.ext rfl (lower_onFace _))
  rw [h₆] at h₅
  exact ⟨h₁.1.trans (h₅.1.symm.trans h₂.symm),
    funext fun t => (congrFun h₁.2 t).trans ((h₅.2 t).symm.trans (h₃ t).symm)⟩

end TopStratum

end HigherFusion.Region

end
