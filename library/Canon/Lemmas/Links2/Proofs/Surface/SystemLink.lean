/-
Linked systems of curves and the simple moves of cut systems.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Vertices
import Canon.Bridge.Proofs.Surface.EulerChar
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Vanishing

/-!
# Links between systems of curves are simple moves

`Canon.IsSystemLink V x y` says of two systems of smooth disjoint curves, which do not separate the
subset `V` of a surface, that an isotopy carries one to the other or that one curve is replaced by
one crossing it once.  The official `Surface.CutSystem.IsSimpleMove` is a relation between cut
systems, sets of isotopy classes.  On a closed connected oriented surface `V` the two say the same:
a link of the first kind keeps the cut system, one of the second kind is a simple move, and every
simple move comes from a link.  The proofs also use the complement `V` of some curves of a cut
system; there a link becomes one of these when the removed curves are added to both systems.

## Main results

* `Published2.Links.Surface.eq_or_isSimpleMove_of_isSystemLink`: linked systems have one cut system
  or cut systems which differ by a simple move.
* `Published2.Links.Surface.eq_or_isSimpleMove_of_isSystemLink_compl`: the same for systems that are
  linked in the complement of some curves.
* `Published2.Links.Surface.isSimpleMove_iff_isSystemLink`: two cut systems differ by a simple move
  exactly when they are different and have linked systems of curves.
-/

open Set Surface
open scoped Manifold ContDiff

namespace Published2.Links.Surface

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ} {x y : Fin n → Canon.SimpleClosedCurve (𝓡 2) F}

omit [T2Space F] in
/-- The systems of curves of a whole surface are its cut systems of smooth curves. -/
theorem isSystemIn_univ_iff [Nonempty F] : Canon.IsSystemIn univ x ↔ Canon.IsCutSystem x :=
  ⟨FloerAnalysis.MinusParity.isCutSystem_of_isSystemIn, fun h =>
    ⟨fun _ => subset_univ _, h.1, compl_eq_univ_sdiff _ ▸ h.2.isPreconnected⟩⟩

variable [CompactSpace F] [ConnectedSpace F] {s t : CutSystem F n}

/-- If a closed oriented surface has a cut system, then as many disjoint smooth curves which do not
separate it are maximal. -/
theorem exists_cutVertex (o : Canon.ManifoldOrientation (𝓡 2) F) (s : CutSystem F n)
    (hx : Canon.IsCutSystem x) : ∃ v : Canon.CutVertex n F, v.curve = x :=
  ⟨⟨x, hx, hx.not_isPreconnected_compl_sdiff (S := { carrier := F, orientation := o })
    (by simpa using s.isOfType.hasEulerChar)⟩, rfl⟩

/-- Linked systems of curves of a closed oriented surface have the same classes, or their cut
systems differ by a simple move. -/
theorem eq_or_isSimpleMove_of_isSystemLink (o : Canon.ManifoldOrientation (𝓡 2) F)
    (h : Canon.IsSystemLink univ x y) (hs : s.curves = Set.range fun i => (x i).curveClass)
    (ht : t.curves = Set.range fun i => (y i).curveClass) : s = t ∨ s.IsSimpleMove t := by
  obtain ⟨hx, hy, h⟩ := h
  obtain ⟨v, rfl⟩ := exists_cutVertex o s (isSystemIn_univ_iff.1 hx)
  obtain ⟨w, rfl⟩ := exists_cutVertex o s (isSystemIn_univ_iff.1 hy)
  obtain rfl : v.toCutSystem o = s := CutSystem.ext hs.symm
  obtain rfl : w.toCutSystem o = t := CutSystem.ext ht.symm
  refine h.imp ?_ ?_
  · rintro ⟨f, hf, hfx⟩
    exact v.toCutSystem_eq_of_isIsotopyStep o ⟨f, 1, hf.isCompactlyIsotopicToId, hfx⟩
  · rintro ⟨i, hi, hi1, hne⟩
    exact Canon.CutVertex.adj_of_isSimpleStepAt o ⟨⟨hi, hi1⟩, hne⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] in
/-- A system of curves of the complement of disjoint curves makes with these a system of curves of
the surface. -/
theorem isSystemIn_append {k : ℕ} {a : Fin k → Canon.SimpleClosedCurve (𝓡 2) F}
    (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hx : Canon.IsSystemIn (⋃ i, (a i).range)ᶜ x) : Canon.IsSystemIn univ (Fin.append a x) where
  subset _ := subset_univ _
  disjoint i j hij := by
    have h (i j) : Disjoint (a i).range (x j).range :=
      (disjoint_compl_right.mono_left (subset_iUnion (fun i => (a i).range) i)).mono_right
        (hx.subset j)
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => simpa using ha fun e => hij (congrArg _ e)
      | right j => simpa using h i j
    | right i =>
      induction j using Fin.addCases with
      | left j => simpa using (h j i).symm
      | right j => simpa using hx.disjoint fun e => hij (congrArg _ e)
  isPreconnected := by
    have h : (⋃ i, (Fin.append a x i).range) = (⋃ i, (a i).range) ∪ ⋃ i, (x i).range := by
      ext p
      simp only [mem_iUnion, mem_union]
      exact ⟨fun ⟨i, hi⟩ => by
        induction i using Fin.addCases with
        | left i => exact .inl ⟨i, by simpa using hi⟩
        | right i => exact .inr ⟨i, by simpa using hi⟩,
        fun h => h.elim (fun ⟨i, hi⟩ => ⟨i.castAdd _, by simpa using hi⟩)
          fun ⟨i, hi⟩ => ⟨i.natAdd _, by simpa using hi⟩⟩
    rw [h, ← Set.sdiff_sdiff, ← compl_eq_univ_sdiff]
    exact hx.isPreconnected

/-- **Links in the complement of some curves.**  Let the systems of curves `x` and `y` be linked in
the complement of disjoint curves `a`, in a closed oriented surface.  With the curves `a` put in
front they have the same cut system, or cut systems which differ by a simple move. -/
theorem eq_or_isSimpleMove_of_isSystemLink_compl (o : Canon.ManifoldOrientation (𝓡 2) F) {k : ℕ}
    {a : Fin k → Canon.SimpleClosedCurve (𝓡 2) F}
    (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (h : Canon.IsSystemLink (⋃ i, (a i).range)ᶜ x y) {s t : CutSystem F (k + n)}
    (hs : s.curves = Set.range fun i => (Fin.append a x i).curveClass)
    (ht : t.curves = Set.range fun i => (Fin.append a y i).curveClass) :
    s = t ∨ s.IsSimpleMove t := by
  obtain ⟨hx, hy, h⟩ := h
  refine eq_or_isSimpleMove_of_isSystemLink o
    ⟨isSystemIn_append ha hx, isSystemIn_append ha hy, h.imp ?_ ?_⟩ hs ht
  · rintro ⟨g, hg, hxy⟩
    refine ⟨g, hg.mono (subset_univ _), fun i => ?_⟩
    induction i using Fin.addCases with
    | left i =>
      have e : g '' (a i).range = (a i).range :=
        (image_congr fun p hp => hg.apply_of_notMem fun h => h (mem_iUnion_of_mem i hp)).trans
          (image_id _)
      simpa using e
    | right i => simpa using hxy i
  · rintro ⟨i, h1, h2, h3⟩
    refine ⟨i.natAdd k, by simpa using h1, by simpa using h2, fun j hj => ?_⟩
    induction j using Fin.addCases with
    | left j => simp
    | right j => simpa using h3 j fun e => hj (congrArg _ e)

/-- **Simple moves agree.**  Two cut systems of a closed oriented surface differ by a simple move in
the official sense if and only if they are different and have systems of curves which are linked in
the whole surface, in the sense of the proofs. -/
theorem isSimpleMove_iff_isSystemLink (o : Canon.ManifoldOrientation (𝓡 2) F) :
    s.IsSimpleMove t ↔ s ≠ t ∧ ∃ x y : Fin n → Canon.SimpleClosedCurve (𝓡 2) F,
      Canon.IsSystemLink univ x y ∧ s.curves = Set.range (fun i => (x i).curveClass) ∧
        t.curves = Set.range fun i => (y i).curveClass := by
  constructor
  · intro h
    obtain ⟨c, -, hc, -⟩ := s.exists_smooth
    obtain ⟨v₀, -⟩ := exists_cutVertex o s hc
    obtain ⟨v, w, ⟨i, hi, hne⟩, rfl, rfl⟩ := v₀.exists_isSimpleStep_of_adj o h
    exact ⟨fun e => CutSystem.not_isSimpleMove_self _ (e ▸ h), v.curve, w.curve,
      ⟨isSystemIn_univ_iff.2 v.isCutSystem, isSystemIn_univ_iff.2 w.isCutSystem,
        .inr ⟨i, hi.1, hi.2, hne⟩⟩, rfl, rfl⟩
  · rintro ⟨hne, x, y, h, hs, ht⟩
    exact (eq_or_isSimpleMove_of_isSystemLink o h hs ht).resolve_left hne

end Published2.Links.Surface
