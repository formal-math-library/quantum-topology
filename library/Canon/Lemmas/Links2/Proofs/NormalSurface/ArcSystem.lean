/-
Disjoint arcs in the regions of a cell complex and the official crossingless matchings.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Noncrossing
import Canon.Skein.Spider.TemperleyLieb

/-!
# Disjoint arcs in polygons

The arc systems `NormalSurfaces.Knottedness.PatternedComplex.IsArcSystem` of the proofs join the
points on the rims of the regions of a cell complex by disjoint arcs, none of which returns to its
side.  Numbered along the rim of a region, the points are joined by an official crossingless
matching `Spider.CrossinglessMatching`.  So an arc system is the same as a crossingless matching for
each region without pairs on one side.

## Main results

* `Published2.Links.NormalSurface.isArcSystem_iff_crossinglessMatching`
-/

open Equiv NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex

namespace Published2.Links.NormalSurface

variable {C : PatternedComplex} {count : Fin C.size → ℕ} {a : Perm (Point count)}

/-- Arcs are disjoint in the sense of the cyclic order exactly when no two of them interleave in the
positions along the rim. -/
theorem between_iff_not_interleave (h₁ : ∀ p, a (a p) = p) (h₂ : ∀ p, C.SameRegion p.1 (a p).1)
    (d : Fin C.size) :
    (∀ p q, C.SameRegion d p.1 → C.SameRegion d q.1 →
      Between p.place (a p).place q.place → Between p.place (a p).place (a q).place) ↔
    ∀ p q, C.SameRegion d p.1 → C.SameRegion d q.1 →
      ¬ (rimPos d p < rimPos d q ∧ rimPos d q < rimPos d (a p) ∧
        rimPos d (a p) < rimPos d (a q)) := by
  have key (p q : Point count) (hp : C.SameRegion d p.1) (hq : C.SameRegion d q.1)
      (h : rimPos d p = rimPos d q) : p = q := eq_of_rimPos_eq hp hq h
  constructor
  · intro h p q hp hq hpq
    have hp' := hp.trans (h₂ p)
    have hq' := hq.trans (h₂ q)
    have := h p q hp hq
    rw [between_place_iff hp hp' hq, between_place_iff hp hp' hq'] at this
    omega
  · intro h p q hp hq
    have hp' := hp.trans (h₂ p)
    have hq' := hq.trans (h₂ q)
    rw [between_place_iff hp hp' hq, between_place_iff hp hp' hq']
    intro hpq
    have f1 : rimPos d (a p) ≠ rimPos d (a q) := fun e => by
      obtain rfl := a.injective (key _ _ hp' hq' e)
      omega
    have f2 : rimPos d p ≠ rimPos d (a q) := fun e => by
      obtain rfl : a p = q := by rw [key _ _ hp hq' e, h₁]
      omega
    have n1 := h p q hp hq
    have n2 := h q (a p) hq hp'
    have n3 := h (a q) p hq' hp
    have n4 := h (a p) (a q) hp' hq'
    simp only [h₁] at n1 n2 n3 n4
    omega

/-- **Arc systems are crossingless matchings in all regions**: a permutation `a` of the points is an
arc system exactly when it moves each point to another side and, for each region, it is an official
crossingless matching `m` of the points `f 0`, `f 1`, … in their order along the rim. -/
theorem isArcSystem_iff_crossinglessMatching :
    IsArcSystem a ↔ (∀ p, (a p).1 ≠ p.1) ∧ ∀ d, ∃ (n : ℕ) (f : Fin n → Point count)
      (m : Spider.CrossinglessMatching n), StrictMono (fun i => rimPos d (f i)) ∧
        (∀ p, p ∈ Set.range f ↔ C.SameRegion d p.1) ∧ ∀ i, a (f i) = f (m.partner i) := by
  classical
  constructor
  · refine fun h => ⟨h.dart_ne, fun d => ?_⟩
    let s : Finset (Point count) := Finset.univ.filter fun p => C.SameRegion d p.1
    have hs (p : Point count) : p ∈ s ↔ C.SameRegion d p.1 := by simp [s]
    let e := (s.image (rimPos d)).orderIsoOfFin rfl
    have he (i) : ∃ p ∈ s, rimPos d p = e i := Finset.mem_image.1 (e i).2
    choose f hfs hf using he
    have hr (p : Point count) : p ∈ Set.range f ↔ C.SameRegion d p.1 := by
      refine ⟨fun ⟨i, hi⟩ => hi ▸ (hs _).1 (hfs i), fun hp => ?_⟩
      let x : s.image (rimPos d) := ⟨rimPos d p, Finset.mem_image_of_mem _ ((hs p).2 hp)⟩
      refine ⟨e.symm x, eq_of_rimPos_eq ((hs _).1 (hfs _)) hp ?_⟩
      rw [hf, e.apply_symm_apply]
    have hmono : StrictMono fun i => rimPos d (f i) := fun i j hij => by
      simp only [hf]
      exact e.strictMono hij
    have hinj : Function.Injective f := fun i j hij => hmono.injective (congrArg (rimPos d) hij)
    have hm (i) : ∃ j, f j = a (f i) :=
      (hr _).2 (((hr _).1 ⟨i, rfl⟩).trans (h.sameRegion (f i)))
    choose m hm using hm
    refine ⟨_, f, ⟨m, fun i => hinj (by rw [hm, hm, h.arc_arc]), fun i hi => h.dart_ne (f i)
      (by rw [← hm, hi]), fun i j hij => ?_⟩, hmono, hr, fun i => (hm i).symm⟩
    refine (between_iff_not_interleave h.arc_arc h.sameRegion d).1 (fun p q _ _ => h.between p q)
      (f i) (f j) ((hr _).1 ⟨i, rfl⟩) ((hr _).1 ⟨j, rfl⟩) ?_
    rw [← hm, ← hm]
    exact ⟨hmono hij.1, hmono hij.2.1, hmono hij.2.2⟩
  · rintro ⟨hne, h⟩
    have h₁ (p : Point count) : a (a p) = p := by
      obtain ⟨n, f, m, -, hr, hm⟩ := h p.1
      obtain ⟨i, rfl⟩ := (hr p).2 (Perm.SameCycle.refl _ _)
      rw [hm, hm, m.involutive]
    have h₂ (p : Point count) : C.SameRegion p.1 (a p).1 := by
      obtain ⟨n, f, m, -, hr, hm⟩ := h p.1
      obtain ⟨i, hi⟩ := (hr p).2 (Perm.SameCycle.refl _ _)
      exact (hr _).1 ⟨m.partner i, by rw [← hm, hi]⟩
    refine ⟨h₁, h₂, fun p q hpq => ?_, hne⟩
    have hq : C.SameRegion p.1 q.1 := by
      obtain ⟨k, -, hk, -⟩ := hpq
      have := sameRegion_iterate_succPlace p.place k
      rwa [hk] at this
    refine (between_iff_not_interleave h₁ h₂ p.1).2 (fun p' q' hp' hq' => ?_) p q
      (Perm.SameCycle.refl _ _) hq hpq
    obtain ⟨n, f, m, hmono, hr, hm⟩ := h p.1
    obtain ⟨i, rfl⟩ := (hr p').2 hp'
    obtain ⟨j, rfl⟩ := (hr q').2 hq'
    have := m.noncrossing i j
    rw [hm, hm]
    exact fun e => this ⟨hmono.lt_iff_lt.1 e.1, hmono.lt_iff_lt.1 e.2.1, hmono.lt_iff_lt.1 e.2.2⟩

end Published2.Links.NormalSurface
