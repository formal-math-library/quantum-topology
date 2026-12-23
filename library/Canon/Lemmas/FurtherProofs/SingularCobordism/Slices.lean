/-
Connections over a cobordism restricted to the slices of its ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndSlices
import Canon.Lemmas.FurtherProofs.SingularCobordism.EndReading
import Canon.Lemmas.FurtherProofs.SingularForms.Gauge

/-!
# Slices of connections over a cobordism

The ends of the orbifold of a cobordism are cylinders over the orbifolds of two links.  On the ends
a singular connection over the cobordism gives a path of singular connections of the link, and over
the orbifold this is the path of its slices.

## Main results

* `FurtherProofs.Orbifold.IsSphere.mem_configurationSpace`: singular connections which are
  connections over the orbifold.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReadAt.readPath_map`: one-forms on the ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReadAt.slice_eq_toForm`: the slices.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton
open FurtherProofs.InstantonKnot (component readForm readPath readValue)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- **Singular connections which are connections over the orbifold.** -/
theorem IsSphere.mem_configurationSpace [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
    [CompactSpace (Cover I X)] {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]}
    {G R : Gram} {A₀ B : Form} {r : X → ℍ[ℝ]} {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : IsSphere V G A₀ R F r) (ha : F.IsConnection a)
    (e : ∀ x, r x ∈ V → a x = readForm R r (B - A₀) x) :
    B ∈ configurationSpace V G A₀ ∧ toForm V R r F (B - A₀) = a := by
  have h1 : IsOrbifoldSmooth V G A₀ (0, ofForm V R r a) := by
    have h1 := h.add_ofForm_mem ha
    rwa [configurationSpace, mem_ofPred_eq, add_sub_cancel_left] at h1
  have h2 (i : Fin 3) (q : ℍ[ℝ]) (hq : q ∈ V) : (B - A₀) i q = ofForm V R r a i q := by
    rw [h.ofForm_congr (a' := toForm V R r F (B - A₀)) fun x hx =>
      (e x hx).trans (toForm_apply _ hx).symm, h.ofForm_toForm _ _ hq]
  have h3 : B ∈ configurationSpace V G A₀ :=
    h.isOrbifoldSmooth_of_isSmooth (f := fun x => WithLp.toLp 2 (0, a x))
      (MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, ha.1⟩) contDiffOn_const
      (fun i => (h1.2.1 i).congr fun q hq => h2 i _ hq) (fun q hq => ⟨rfl, fun i =>
        (congrArg QuaternionAlgebra.re (h2 i q hq)).trans ((h1.2.2.1 q hq).2 i)⟩)
      fun x hx => congrArg (fun v => WithLp.toLp 2 ((0 : ℍ[ℝ]), v)) (e x hx)
  exact ⟨h3, h.eq_of_isConnection (h.isConnection_toForm h3) ha fun x hx =>
    (toForm_apply _ hx).trans (e x hx).symm⟩

namespace QuaternionBundle.Ends.IsReadAt

variable {T : MetricFrame I X 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum (𝓡 3)}
  {ς : κ → ℝ} {W : F.Ends N ς} {k : κ} {V : ℝ → Set ℍ[ℝ]} {R : Gram4} {A₀ A : PairPath}
  {r : X → ℝ × ℍ[ℝ]} {V' : Set ℍ[ℝ]} {G' R' : Gram} {M : Form} {r' : (N k).Slice → ℍ[ℝ]} {c : ℝ}
  {p : ℝ × (N k).Slice} {a : X → FormSpace}

/-- **The points of an end** are given by their times. -/
theorem exists_map_eq (hk : W.IsReadAt k V R r V' R' r' c) (hr : Function.Injective r)
    (h' : V' ⊆ range r') {t : ℝ} (ht : 0 < ς k * t) {x : X} (hx : (r x).2 ∈ V (r x).1)
    (e : (r x).1 = t + c) : ∃ y, r' y = (r x).2 ∧ (W.endAt k).map (t, y) = x := by
  rw [e, hk.slice_eq t ht] at hx
  obtain ⟨y, hy⟩ := h' hx
  exact ⟨y, hy, hr ((hk.map_eq (t, y) ht).trans (Prod.ext e.symm hy))⟩

/-- A slice only depends on the connection at one time. -/
theorem slice_congr (hk : W.IsReadAt k V R r V' R' r' c) (hp : 0 < ς k * p.1) {a' : X → FormSpace}
    (e : ∀ x, (r x).1 = (r ((W.endAt k).map p)).1 → a x = a' x) :
    (W.toEnd k).slice a p.1 = (W.toEnd k).slice a' p.1 := funext fun y => PiLp.ext fun i =>
  congrArg (fun v : FormSpace => v i.succ) (e ((W.endAt k).map (p.1, y)) (by
    rw [hk.map_eq p hp, hk.map_eq (p.1, y) hp]))

section Values

variable (hk : W.IsReadAt k V R r V' R' r' c) (hp : 0 < ς k * p.1) (hx : r' p.2 ∈ V')
include hk hp hx

/-- **One-forms on an end.** -/
theorem readPath_map (u : PairPath) : readPath R r u ((W.endAt k).map p) =
    WithLp.toLp 2 (Fin.cons ((u (p.1 + c)).1 (r' p.2)) (readForm R' r' (u (p.1 + c)).2 p.2)) := by
  refine PiLp.ext fun μ => ?_
  simp only [readPath, hk.map_eq p hp, hk.frame_eq p.1 hp hx]
  refine Fin.cases ?_ (fun i => ?_) μ <;>
    simp [productGram, component, readForm, Fin.sum_univ_succ]

/-- Electric parts of self-dual two-forms on an end. -/
theorem readValue_map (u : PairPath) : readValue R r u ((W.endAt k).map p) =
    WithLp.toLp 2 (Fin.cons ((u (p.1 + c)).1 (r' p.2)) (readForm R' r' (u (p.1 + c)).2 p.2)) := by
  refine PiLp.ext fun μ => ?_
  simp only [readValue, hk.map_eq p hp, hk.frame_eq p.1 hp hx]
  refine Fin.cases ?_ (fun i => ?_) μ <;> simp [productGram, readForm]

end Values

/-- **Slices of singular connections** are singular connections of the slice. -/
theorem slice_eq_toForm [I.Boundaryless] [CompactSpace (Cover (𝓡 3) (N k).Slice)]
    (hk : W.IsReadAt k V R r V' R' r' c) (h' : IsSphere V' G' M R' (N k).bundle r')
    (hm : ∀ t, 0 < ς k * t → ∀ x ∈ V', ∀ i, (A₀ (t + c)).2 i x = M i x) (ha : F.IsConnection a)
    (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x) {t : ℝ} (ht : 0 < ς k * t) :
    (A (t + c)).2 ∈ configurationSpace V' G' M ∧
      toForm V' R' r' (N k).bundle ((A (t + c)).2 - M) = (W.toEnd k).slice a t := by
  refine h'.mem_configurationSpace ((W.toEnd k).isConnection_slice ha ht) fun y hy =>
    PiLp.ext fun i => ?_
  have h1 := hA ((W.endAt k).map (t, y)) (by
    rw [hk.map_eq (t, y) ht]
    exact (hk.slice_eq t ht).symm ▸ hy)
  refine (congrArg (fun v : FormSpace => v i.succ)
    (h1.trans (hk.readPath_map (p := (t, y)) ht hy _))).trans ?_
  simp [readForm, hm t ht _ hy]

end QuaternionBundle.Ends.IsReadAt

end FurtherProofs.Orbifold
