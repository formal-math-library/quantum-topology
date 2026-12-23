import Canon.Lemmas.Links3.PolyhedralGluing.Passes
import Canon.Published3.PolyhedralGluing.Parallelity

/-!
# Strips and gaps between parallel discs

* `Published3.PolyhedralGluing.Surface.IsStrip.symm`: a strip has two ends.
* `Published3.PolyhedralGluing.Surface.IsStrip.eq`: one end determines the other.
* `Published3.PolyhedralGluing.Surface.IsStrip.reverseGap_glue`: the strip in the glued face.
* `Published3.PolyhedralGluing.Surface.IsParallel.of_isStep`: the gaps of a region between parallel
  discs.
* `Published3.PolyhedralGluing.Surface.IsParallel.ne`: they lie between points of the surface.
-/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D] {G : PolyhedralGluing D} {count : D → ℕ} {f : D → D}

omit [Finite D] in
/-- A gap seen from another side and back. -/
theorem reverseGap_reverseGap (hf : ∀ d, f (f d) = d) (hc : ∀ d, count (f d) = count d)
    (x : Place count) : reverseGap f hc (reverseGap f hc x) = x := by
  refine Place.ext_val (hf _) ?_
  have := x.2.2
  simp only [reverseGap, Fin.val_cast, Fin.val_rev, hc]
  omega

/-- The crossing after another one on a side. -/
theorem eq_of_nextPlace_place {p q : Crossing count} (h : G.nextPlace count p.place = q.place) :
    p.1 = q.1 ∧ p.2.1 + 1 = q.2.1 := by
  by_cases h1 : p.2.1 + 1 < count p.1
  · rw [nextPlace_of_lt (x := p.place) G h1] at h
    exact ⟨(congrArg Sigma.fst h :),
      Nat.succ_injective (congrArg (fun z : Place count => z.2.1) h :)⟩
  · rw [nextPlace_of_eq (x := p.place) G (le_antisymm p.2.2 (not_lt.1 h1))] at h
    exact absurd h.symm (q.place_ne _)

/-- The gap between two crossings that follow each other on a side, seen from the side that is
obtained by reversing it, lies between the same crossings in the opposite order. -/
theorem nextPlace_reverseGap (hc : ∀ d, count (f d) = count d) {p q : Crossing count}
    (h : G.nextPlace count p.place = q.place) :
    reverseGap f hc p.place = (q.reverse f hc).place ∧
      G.nextPlace count (reverseGap f hc p.place) = (p.reverse f hc).place := by
  have hp := p.2.2
  obtain ⟨h1, h2⟩ := eq_of_nextPlace_place h
  have h3 : count q.1 = count p.1 := congrArg count h1.symm
  constructor
  · refine Place.ext_val (congrArg f h1) ?_
    simp only [Crossing.place, Crossing.reverse, reverseGap, Fin.val_succ, Fin.val_cast,
      Fin.val_rev]
    omega
  · rw [nextPlace_of_lt G (by
      simp only [Crossing.place, reverseGap, Fin.val_succ, Fin.val_cast, Fin.val_rev, hc]
      omega)]
    refine Place.ext_val rfl ?_
    simp only [Crossing.place, Crossing.reverse, reverseGap, Fin.val_succ, Fin.val_cast,
      Fin.val_rev]
    omega

namespace Surface

variable {S : G.Surface} {x y z : Place S.count}

/-- A strip has two ends. -/
theorem IsStrip.symm (h : S.IsStrip x y) : S.IsStrip y x := by
  obtain ⟨p, q, hpq, hx, hq, hy, hp⟩ := h
  refine ⟨S.arc q, S.arc p, ?_, hy, hp, ?_, ?_⟩
  · rw [S.arc_arc]
    exact hpq.symm
  · rw [S.arc_arc, hx]
  · rw [S.arc_arc, hq]

/-- One end of a strip determines the other. -/
theorem IsStrip.eq (h : S.IsStrip x y) (h' : S.IsStrip x z) : y = z := by
  obtain ⟨p, q, -, rfl, hq, rfl, -⟩ := h
  obtain ⟨p', q', -, hx, hq', rfl, -⟩ := h'
  rw [Crossing.place_injective (hq.symm.trans hq')]

/-- The two ends of a strip are different gaps. -/
theorem IsStrip.ne (h : S.IsStrip x y) : y ≠ x := by
  obtain ⟨p, q, hpq, rfl, -, rfl, -⟩ := h
  exact fun h => hpq (by rw [← Crossing.place_injective h, S.arc_arc])

/-- The ends of a strip lie on the sides of one face. -/
theorem IsStrip.sameCycle (h : S.IsStrip x y) : G.next.SameCycle x.1 y.1 := by
  obtain ⟨p, q, -, rfl, hq, rfl, -⟩ := h
  change G.next.SameCycle p.1 (S.arc q).1
  exact (eq_of_nextPlace_place hq).1 ▸ S.sameCycle_arc q

/-- In the glued face there is the same strip. -/
theorem IsStrip.reverseGap_glue (h : S.IsStrip x y) (hx : G.glue x.1 ≠ x.1) :
    S.IsStrip (reverseGap G.glue S.count_glue x) (reverseGap G.glue S.count_glue y) := by
  obtain ⟨p, q, hpq, rfl, hq, rfl, hp⟩ := h
  have hp' := S.arc_glue p hx
  have hq' := S.arc_glue q ((eq_of_nextPlace_place hq).1 ▸ hx)
  obtain ⟨h1, h2⟩ := nextPlace_reverseGap S.count_glue hq
  obtain ⟨h3, h4⟩ := nextPlace_reverseGap S.count_glue hp
  refine ⟨q.reverse G.glue S.count_glue, p.reverse G.glue S.count_glue, fun h => hpq ?_, h1, h2,
    hp' ▸ h3, hq' ▸ h4⟩
  have h5 : (S.arc p).reverse G.glue S.count_glue = q.reverse G.glue S.count_glue := by
    rw [← hp', ← h, S.arc_arc]
  have h6 := h3.trans ((congrArg Crossing.place h5).trans h1.symm)
  have h7 := congrArg (reverseGap G.glue S.count_glue) h6
  rw [reverseGap_reverseGap G.glue_glue, reverseGap_reverseGap G.glue_glue] at h7
  rw [← Crossing.place_injective h7, S.arc_arc]

/-- One can go back from a gap of a region. -/
theorem IsStep.symm (h : S.IsStep x y) : S.IsStep y x := by
  obtain rfl | h := h
  · exact .inl (reverseGap_reverseGap G.flip_flip S.count_flip x).symm
  · exact .inr h.symm

/-- With one gap all gaps of a region lie at a region between parallel discs. -/
theorem IsParallel.of_isStep (h : S.IsParallel x) (hxy : S.IsStep x y) : S.IsParallel y :=
  fun z hz => h z (.head hxy hz)

/-- The gaps at regions between parallel discs lie between points of the surface, so that they
belong to the parallelity bundle. -/
theorem IsParallel.ne (h : S.IsParallel x) : x.2.1 ≠ 0 ∧ x.2.1 ≠ S.count x.1 := by
  obtain ⟨z, p, q, -, rfl, hq, -⟩ := h x .refl
  refine ⟨Nat.succ_ne_zero _, fun h1 => ?_⟩
  rw [PolyhedralGluing.nextPlace, dif_neg (by omega)] at hq
  exact Nat.succ_ne_zero _ (congrArg (fun y : Place S.count => y.2.1) hq).symm

end Surface

end Published3.PolyhedralGluing
