/-
Tangles and spanning disks carried by an isotopy of the box.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.StatementNotions.EvenEnds
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.DiagramChain
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.IsotopyExtension
import Canon.Lemmas.Tangle.MapImage

/-!
# Tangles carried by an isotopy of the box

An isotopy with compact support in the open box of a tangle carries the tangle to a tangle with the
same end points, and disks that are transversal to it to such disks.

## Main definitions

* `Kirby.Carries Θ T T'`: the isotopy `Θ` of the box carries `T` to `T'`.

## Main results

* `Kirby.exists_carries`: every isotopy of the box carries a tangle to some tangle.
* `Kirby.Carries.trans`, `Kirby.Carries.areSpanningDisks`, `Kirby.Carries.mem_jets_iff`.
-/

open Set Function TangleB StatementNotions Manifold
open scoped ContDiff

namespace Kirby

variable {a c m : ℕ} {T T₁ T₂ : TangleB a c} {Θ Θ₁ Θ₂ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The isotopy `Θ`, which has compact support in the open box of the tangle `T`, carries `T` to the
tangle `T₁` in the same box. -/
structure Carries (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T T₁ : TangleB a c) : Prop where
  isSupportedFamily : IsSupportedFamily (openBox T.width T.height) Θ
  width_eq : T₁.width = T.width
  height_eq : T₁.height = T.height
  arc_eq : ∀ i, T₁.arc i = Θ 1 ∘ T.arc i
  circle_eq : ∀ j, T₁.circle j = Θ 1 ∘ T.circle j

theorem isOpen_openBox (w h : ℝ) : IsOpen (openBox w h) :=
  interior_closedBox w h ▸ isOpen_interior

/-- The points of a tangle between its two ends lie in the open box. -/
theorem mem_openBox_of_mem_jets {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets)
    (hz : j.1.2.2 ∈ Ioo 0 T.height) : j.1 ∈ openBox T.width T.height := by
  refine (T.mem_openBox_or_mem_endLines
    (T.carrier_eq_image_jets ▸ mem_image_of_mem _ hj)).resolve_right fun h => ?_
  rcases h.2.2.2 with h0 | h0
  exacts [hz.1.ne' h0, hz.2.ne h0]

/-- The last stage of an isotopy of the box carries every tangle in it. -/
theorem isCarriedBy_of_isSupportedFamily (hΘ : IsSupportedFamily (openBox T.width T.height) Θ) :
    T.IsCarriedBy (Θ 1) where
  contDiff := hΘ.contDiff 1
  injOn := (hΘ.bijective 1).1.injOn
  fderiv_ne_zero q hq h0 := by
    have h1 := (hΘ.bijective_fderiv 1 q.1).1 (h0.trans (map_zero _).symm)
    rcases hq with ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩
    exacts [smul_ne_zero hk.ne' (T.arc_deriv_ne_zero i t ht) h1,
      smul_ne_zero hk.ne' (T.circle_deriv_ne_zero j t) h1]
  mem_openBox p _ hp := hΘ.mapsTo 1 hp
  arc_zero i := hΘ.eq_of_notMem 1 fun h => notMem_endLines_of_mem_openBox h (T.arc_zero_mem i)
  arc_one i := hΘ.eq_of_notMem 1 fun h => notMem_endLines_of_mem_openBox h (T.arc_one_mem i)

/-- An isotopy of the box carries every tangle in it to a tangle. -/
theorem exists_carries (hΘ : IsSupportedFamily (openBox T.width T.height) Θ) :
    ∃ T₁, Carries Θ T T₁ :=
  ⟨(isCarriedBy_of_isSupportedFamily hΘ).image, hΘ, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

namespace Carries

theorem refl (T : TangleB a c) : Carries (fun _ p => p) T T :=
  ⟨.refl _, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- Isotopies of the box that carry a tangle further compose. -/
theorem trans (h₁ : Carries Θ₁ T T₁) (h₂ : Carries Θ₂ T₁ T₂) :
    Carries (fun t p => Θ₂ t (Θ₁ t p)) T T₂ where
  isSupportedFamily := by
    have h := h₂.isSupportedFamily
    rw [h₁.width_eq, h₁.height_eq] at h
    exact h.comp h₁.isSupportedFamily
  width_eq := h₂.width_eq.trans h₁.width_eq
  height_eq := h₂.height_eq.trans h₁.height_eq
  arc_eq i := by rw [h₂.arc_eq, h₁.arc_eq]; rfl
  circle_eq j := by rw [h₂.circle_eq, h₁.circle_eq]; rfl

/-- Spanning disks are carried along. -/
theorem areSpanningDisks (h : Carries Θ T T₁) {Δ : Fin m → ℂ → ℝ × ℝ × ℝ}
    (hΔ : AreSpanningDisks T Δ) : AreSpanningDisks T₁ fun i => Θ 1 ∘ Δ i :=
  hΔ.map (h.isSupportedFamily.contDiff 1) (h.isSupportedFamily.bijective 1).1
    (fun p => (h.isSupportedFamily.bijective_fderiv 1 p).1)
    (by rw [h.width_eq, h.height_eq]; exact h.isSupportedFamily.mapsTo 1) h.arc_eq h.circle_eq

/-- The points of the image, with their velocities. -/
theorem mem_jets_iff (h : Carries Θ T T₁) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ T₁.jets ↔ ∃ q ∈ T.jets, j = (Θ 1 q.1, fderiv ℝ (Θ 1) q.1 q.2) := by
  have hd : ∀ {γ : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ γ → ∀ t,
      deriv (Θ 1 ∘ γ) t = fderiv ℝ (Θ 1) (γ t) (deriv γ t) := fun hγ t =>
    (((h.isSupportedFamily.contDiff 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable (by simp) t).hasDerivAt).deriv
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩, by rw [h.arc_eq, hd (T.arc_contDiff i)]; rfl⟩
    · exact ⟨_, Or.inr ⟨k, t, rfl⟩, by rw [h.circle_eq, hd (T.circle_contDiff k)]; rfl⟩
  · rintro ⟨q, ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, by rw [h.arc_eq, hd (T.arc_contDiff i)]; rfl⟩
    · exact Or.inr ⟨k, t, by rw [h.circle_eq, hd (T.circle_contDiff k)]; rfl⟩

end Carries

/-- The points of a tangle with their velocities form a compact set. -/
theorem isCompact_jets (T : TangleB a c) : IsCompact T.jets := by
  have h : T.jets = ⋃ κ, (fun t => (T.comp κ t, deriv (T.comp κ) t)) '' Icc 0 1 := by
    ext j
    simp only [T.mem_jets_iff_comp, mem_iUnion, mem_image, eq_comm]
  rw [h]
  exact isCompact_iUnion fun κ => isCompact_Icc.image ((T.comp_contDiff κ).continuous.prodMk
    ((T.comp_contDiff κ).continuous_deriv (by simp)))

end Kirby
