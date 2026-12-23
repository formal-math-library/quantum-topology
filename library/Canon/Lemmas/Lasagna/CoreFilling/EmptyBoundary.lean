/-
Fillings by parallel cores without a link in the boundary.
-/
import Canon.Lasagna.Cable

/-!
# Core fillings of the empty link

* `Lasagna.eq_of_carrier_cable_eq`: the points of a cable determine the numbers of copies.
* `Lasagna.isCoreFilling_iff_of_empty`: a filling of a 2-handlebody without a link in the boundary
  and with a cable as input link is one by parallel cores when it consists of rays over the strands
  of this cable and of parallel copies of the cores of the handles.
-/

open scoped Manifold ContDiff
open Metric

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The points of a cable are the points of its strands. -/
theorem mem_carrier_cable {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    p ∈ (cable T k).carrier ↔ ∃ (a : Strand k) (t : ℝ), p = T a.1 (t, a.point) := by
  constructor
  · rintro ⟨v, ⟨a, t, c, -, rfl⟩, rfl⟩
    exact ⟨a, _, rfl⟩
  · rintro ⟨a, t, rfl⟩
    refine ⟨_, ⟨a, a.direction * t, 1, one_pos, rfl⟩, ?_⟩
    show strandCurve T a (a.direction * t) = _
    rcases a.direction_eq with h | h <;> simp [strandCurve, h]

/-- A cable contained in another one has at most as many copies. -/
theorem le_of_carrier_cable_subset {k' : (Fin m → ℕ) × (Fin m → ℕ)}
    (h : (cable T k).carrier ⊆ (cable T k').carrier) : k ≤ k' := by
  have key (a : Strand k) : ∃ b : Strand k', a.1 = b.1 ∧ a.point = b.point := by
    obtain ⟨b, t, hb⟩ := mem_carrier_cable.1 (h (mem_carrier_cable.2 ⟨a, 0, rfl⟩))
    exact ⟨b, (T.injective hb).1, (T.injective hb).2.1⟩
  refine ⟨fun i => not_lt.1 fun hi => ?_, fun i => not_lt.1 fun hi => ?_⟩
  · obtain ⟨⟨i', b⟩, rfl, hb⟩ := key ⟨i, Sum.inl ⟨k'.1 i, hi⟩⟩
    rcases b with b | b <;> simp only [Strand.point, Sum.elim_inl, Sum.elim_inr] at hb
    · exact b.isLt.ne' (Strand.copyRadius_injective (Complex.ofReal_injective hb))
    · have := congrArg Complex.re hb
      simp only [Complex.ofReal_re, Complex.neg_re] at this
      linarith [Strand.copyRadius_pos (k'.1 i), Strand.copyRadius_pos b]
  · obtain ⟨⟨i', b⟩, rfl, hb⟩ := key ⟨i, Sum.inr ⟨k'.2 i, hi⟩⟩
    rcases b with b | b <;> simp only [Strand.point, Sum.elim_inl, Sum.elim_inr] at hb
    · have := congrArg Complex.re hb
      simp only [Complex.ofReal_re, Complex.neg_re] at this
      linarith [Strand.copyRadius_pos (k'.2 i), Strand.copyRadius_pos b]
    · exact b.isLt.ne' (Strand.copyRadius_injective (Complex.ofReal_injective (neg_injective hb)))

/-- The points of a cable determine the numbers of copies. -/
theorem eq_of_carrier_cable_eq {k' : (Fin m → ℕ) × (Fin m → ℕ)}
    (h : (cable T k).carrier = (cable T k').carrier) : k = k' :=
  le_antisymm (le_of_carrier_cable_subset h.le) (le_of_carrier_cable_subset h.ge)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- **Core fillings of the empty link.**  A filling of `W` without a link in the boundary and with a
cable as input link is one by parallel copies of the cores exactly when its surface consists of the
rays over the strands of the cable and of a disc in the handle for every strand. -/
theorem isCoreFilling_iff_of_empty
    {F : Filling o (OrientedFramedLink.empty I W) fun _ : Fin 1 => cable T k} :
    IsCoreFilling g η T F ↔ IsHandleMaps o T g η ∧ ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p)) ∧
      ∃ z : Strand k → ℂ → ℂ, IsCoreProfile k z ∧
        F.surface.carrier =
          {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ Set.Icc r 1,
              x = g (ρ • (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4)))} ∪
            {x | ∃ a : Strand k, ∃ w ∈ closedBall (0 : ℂ) 1, x = η a.1 (w, z a w)} := by
  have hcone (r : ℝ) : {x | ∃ p ∈ (cable T k).carrier, ∃ ρ ∈ Set.Icc r 1,
      x = g (ρ • (p : EuclideanSpace ℝ (Fin 4)))} = {x | ∃ (a : Strand k) (t : ℝ),
        ∃ ρ ∈ Set.Icc r 1, x = g (ρ • (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4)))} := by
    ext x
    exact ⟨fun ⟨p, hp, h⟩ => by
      obtain ⟨a, t, rfl⟩ := mem_carrier_cable.1 hp
      exact ⟨a, t, h⟩, fun ⟨a, t, h⟩ => ⟨_, mem_carrier_cable.2 ⟨a, t, rfl⟩, h⟩⟩
  refine and_congr_right fun _ => exists_congr fun r => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  rw [← hcone r]
  constructor
  · rintro ⟨k', C, z, ⟨ht, -, -, hC, -⟩, hz, hF⟩
    have hC0 : C.tangents = ∅ := Set.image_eq_empty.1 hC.1
    obtain rfl : k = k' := eq_of_carrier_cable_eq
      (congrArg (Bundle.TotalSpace.proj '' ·) (ht.trans (by rw [hC0, Set.union_empty])))
    exact ⟨z, hz, hF⟩
  · rintro ⟨z, hz, hF⟩
    exact ⟨k, OrientedFramedLink.empty _ _, z, ⟨(Set.union_empty _).symm, (Set.union_empty _).symm,
      by simp [OrientedFramedLink.carrier, OrientedFramedLink.empty],
      ⟨Set.image_empty _, Set.image_empty _⟩, fun _ _ =>
        (Set.image_empty _).trans_subset (Set.empty_subset _)⟩, hz, hF⟩

end Lasagna
