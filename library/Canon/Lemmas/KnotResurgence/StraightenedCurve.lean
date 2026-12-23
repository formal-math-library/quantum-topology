/-
The simple curve of a loop slides to the curve through the middles of the sides.
-/
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Lemmas.KnotResurgence.JoinedChords
import Canon.Lemmas.Topology.CyclicConcat

/-!
# Sliding a simple curve to the middles of the sides

A simple curve of a loop crosses the sides of the truncation triangles where it likes.  Moving the
crossing points to the middles of the sides keeps consecutive chords joined, so it is a free
homotopy on the cusp tori to the curve that realises the loop.

## Main result

* `SpineCalculus.Peripheral.exists_isRealization_homotopicWith`: the slide.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.CuspLoop Set
open scoped unitInterval

namespace SpineCalculus.Peripheral

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The crossing fraction moved from the middle towards `a`. -/
def slide (t : I) (a : Set.Ioo (0 : ℝ) 1) : Set.Ioo (0 : ℝ) 1 :=
  ⟨(1 - (t : ℝ)) * (1 / 2) + t * a, (convex_Ioo (0 : ℝ) 1) (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
    a.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)⟩

/-- A simple curve of a loop is, as a loop, freely homotopic on the cusp tori to the curve through
the middles of the sides. -/
theorem exists_isRealization_homotopicWith {L : T.CuspLoop} {x : M} {γ : Path x x}
    (h : L.IsSimpleRealization γ) {c : C(Circle, M)}
    (hc : ∀ s : I, c (Circle.exp (2 * Real.pi * s)) = γ s) :
    ∃ (y : M) (δ : Path y y) (d : C(Circle, M)), L.IsRealization δ ∧
      (∀ s : I, d (Circle.exp (2 * Real.pi * s)) = δ s) ∧
        d.HomotopicWith c fun l => ∀ θ, ∃ h, l θ ∈ T.cuspTorus h := by
  obtain ⟨hinj, a, b, hab⟩ := h
  have hγ : ∀ i s, γ (time i s) = _ := fun i s =>
    (Path.extend_apply γ (time i s).2).symm.trans (hab i s)
  let C : L.SimpleCurve := ⟨x, γ, a, b, hinj, hγ⟩
  let f : Fin (L.n + 1) → C(I × I, M) := fun i =>
    ⟨fun p => T.homeo (Quot.mk _ ⟨(L.step i).1, ⟨chordPoint (L.step i).2 (slide p.1 (a i))
      (slide p.1 (b i)) p.2, chordPoint_mem _ _ _ _ _⟩⟩), by
      refine T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
        (Continuous.subtype_mk (continuous_pi fun e => ?_) _)))
      simp only [chordPoint, slide, Function.comp_apply]
      generalize (L.step i).2.symm e = j
      fin_cases j <;> simp <;> fun_prop⟩
  obtain ⟨H, hH⟩ := ComparisonTheorems.exists_cyclicConcat f fun i u => by
    refine congrArg T.homeo (mk_chordPoint_one L i ?_)
    have he : (a (i + 1) : ℝ) = if _ then (b i : ℝ) else 1 - b i := C.entry_succ i
    simp only [slide]
    rw [he]
    split_ifs <;> ring
  have hcov : ∀ θ, ∃ (i : Fin (L.n + 1)) (s : I), Circle.exp (2 * Real.pi * time i s) = θ :=
    fun θ => by
      obtain ⟨t, -, rfl⟩ := Published3.exists_exp_eq θ
      exact (exists_time_eq L t).imp fun i ⟨s, h⟩ => ⟨s, h ▸ rfl⟩
  have hs0 : ∀ c, slide 0 c = CuspLoop.half := fun c =>
    Subtype.ext (by simp [slide, CuspLoop.half])
  have hs1 : ∀ c, slide 1 c = c := fun c => Subtype.ext (by simp [slide])
  refine ⟨H (0, 1), ⟨⟨fun s => H (0, Circle.exp (2 * Real.pi * s)), by fun_prop⟩, by simp, by simp⟩,
    ⟨fun θ => H (0, θ), by fun_prop⟩, fun i s => ?_, fun _ => rfl,
    ⟨⟨⟨H, fun _ => rfl, fun θ => ?_⟩, fun u θ => ?_⟩⟩⟩
  · refine ((Path.extend_apply _ (time i s).2).trans (hH i 0 s)).trans ?_
    simp only [f, ContinuousMap.coe_mk, hs0, chordPoint_half]
  · obtain ⟨i, s, rfl⟩ := hcov θ
    refine (hH i 1 s).trans ?_
    rw [hc, hγ]
    simp only [f, ContinuousMap.coe_mk, hs1]
  · obtain ⟨i, s, rfl⟩ := hcov θ
    exact ⟨_, (L.step i).1, ⟨chordPoint (L.step i).2 (slide u (a i)) (slide u (b i)) s,
      chordPoint_mem _ _ _ _ _⟩, (L.step i).2 0, L.ideal_step i, rfl,
      (chordPoint_apply _ _ _ s _).1.2 rfl, (hH i u s).symm⟩

end SpineCalculus.Peripheral

end
