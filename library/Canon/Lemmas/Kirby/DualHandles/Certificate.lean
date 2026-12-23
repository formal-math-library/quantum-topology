/-
Knots with diffeomorphic 0-traces from polygons at the two ends of a chain.
-/
import Canon.Lemmas.Kirby.DualHandles.Companions
import Canon.Lemmas.Kirby.DualHandles.NormalMeridian

/-!
# Certificates of diffeomorphic 0-traces

The two ends of a chain are given by integer polygons in end position: one square around the
dotted circle at one end, two parallel squares at the other.

## Main results

* `Kirby.DualHandles.exists_diffeomorphic_zeroTraces_of_isMeridians`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.DualHandles

variable {n : ℕ}

/-- **Knots with diffeomorphic 0-traces from two end positions.**  Related links round polygons in
end position, with the square `a` in the first and the parallel squares `f 0`, `f 1` in the
second.  When `f 0` and `f 1` do not link in the first, its component `f 0` and the component `a`
of the second have orientation-preservingly diffeomorphic 0-traces. -/
theorem exists_diffeomorphic_zeroTraces_of_isMeridians
    {u u' : Fin (n + 1) → List IntPoint}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} {a : Fin n} {f : Fin 2 ↪ Fin n}
    {k : ℕ} {k' : Fin 2 → ℕ} {s s' : Bool} (hu : IsMeridians u [(a, k, s)])
    (hu' : IsMeridians u' [(f 0, k' 0, s'), (f 1, k' 1, s')]) (ha : ∀ j, f j ≠ a)
    (hP : (realLink u).Embedded) (hP' : (realLink u').Embedded)
    (hL : Knot.IsRoundedBy (realLink u) L) (hL' : Knot.IsRoundedBy (realLink u') L')
    (h : IsRingRelated L L') (hlk : L.linkingNumber (f 0).succ (f 1).succ = 0) :
    ∃ (W W' : Type) (_ : TopologicalSpace W) (_ : TopologicalSpace W')
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : ChartedSpace (EuclideanHalfSpace 4) W')
      (_ : IsManifold (𝓡∂ 4) ∞ W) (_ : IsManifold (𝓡∂ 4) ∞ W')
      (o : Manifold.Orientation (𝓡∂ 4) W) (o' : Manifold.Orientation (𝓡∂ 4) W'),
      IsSmoothZeroTrace (L.component (f 0).succ).toSphere W o ∧
        IsSmoothZeroTrace (L'.component a.succ).toSphere W' o' ∧ o.Diffeomorphic o' := by
  obtain ⟨L₁, hiso, hdot, hmer, hfar⟩ := hu.exists_dotted hP hL
  obtain ⟨L₁', hiso', hdot', hmer', hfar'⟩ := hu'.exists_dotted hP' hL'
  have hk : k' 0 ≤ 2 ∧ k' 1 ≤ 2 ∧ k' 0 ≠ k' 1 := by
    refine ⟨(hu'.meridian _ (List.mem_cons_self ..)).1,
      (hu'.meridian _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1, ?_⟩
    simpa using hu'.nodup_level
  have hd : ∀ j, k' j ≤ 2 := Fin.forall_fin_two.2 ⟨hk.1, hk.2.1⟩
  obtain ⟨W, W', i₁, i₂, i₃, i₄, i₅, i₆, o, o', ho, ho', hdiff⟩ :=
    exists_diffeomorphic_zeroTraces_of_meridians (h.of_isotopicB hiso.symm hiso') hdot hdot'
      (a := a) (f := f) (y' := fun j => (meridLevel (crossing (k' j)) : ℂ))
      (hmer _ (List.mem_singleton_self _))
      (Fin.forall_fin_two.2 ⟨hmer' _ (List.mem_cons_self ..),
        hmer' _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩)
      (fun e => meridLevel_crossing_ne hk.1 hk.2.1 hk.2.2 (Complex.ofReal_injective e))
      (by
        obtain ⟨a1, a2⟩ := crossing_mem (hd 0)
        obtain ⟨b1, b2⟩ := crossing_mem (hd 1)
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;>
          linarith [(meridLevel_mem a1 a2).1, (meridLevel_mem a1 a2).2, (meridLevel_mem b1 b2).1,
            (meridLevel_mem b1 b2).2])
      (fun j => hfar _ (by simpa using ha j))
      (hfar' _ (by simpa using And.intro (ha 0).symm (ha 1).symm))
      ((hiso.linkingNumber_eq _ _).symm.trans hlk)
  exact ⟨W, W', i₁, i₂, i₃, i₄, i₅, i₆, o, o',
    ho.of_isotopicB (hiso.component _).symm.toSphere,
    ho'.of_isotopicB (hiso'.component _).symm.toSphere, hdiff⟩

end Kirby.DualHandles

end
