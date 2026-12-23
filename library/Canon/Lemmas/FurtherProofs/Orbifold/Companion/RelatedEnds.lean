/-
Bundles over a four-orbifold with ends which are the same near a closed set, up to isomorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CarriedChange
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.ConformalChange
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Transitive
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.IsomorphicEnds

/-!
# Classes of bundles which are the same near a closed set

Two bundles over a four-orbifold with ends are related if one of them is isomorphic to a bundle
which is the same as the other one near a closed set.  This is an equivalence relation: if a bundle
is changed off the closed set, then the same change is possible for each isomorphic bundle.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreRelated`: related bundles.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.exists_isBundleMap_refl`: changes are
  carried along isomorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreRelated.symm`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreRelated.trans`: related bundles form classes.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] {T T' T'' T₁' : MetricFrame I M 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {F₁' : QuaternionBundle T₁'} {C : Set M}

/-- **Changes of a bundle** off a closed set are carried along isomorphisms, which remain the same
on this set. -/
theorem IsRelative.exists_isBundleMap_refl (h : F₁'.IsRelative F' C) (hC : IsClosed C)
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace}
    (hU : F'.IsBundleMap F (.refl M) U (fun _ => 1) b) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (U₁ : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (b₁ : M → FormSpace), F₁.IsRelative F C ∧
        F₁'.IsBundleMap F₁ (.refl M) U₁ (fun _ => 1) b₁ ∧ EqOn U₁ U C := by
  classical
  have hT := hU.isIdentification_frame fun _ _ => rfl
  obtain ⟨T₁, F₁, U₁, B₁, b₁, L, -, hLC, h1, h2, -, -, hU₁⟩ := hU.exists_isRelative rfl
    hT.isPositive (c := fun _ => 1) (fun _ => one_pos) (fun _ => by simp) isOpen_empty
      (fun _ h => h.elim) hC h
  replace h1 : F₁.IsRelative F C := h1.mono fun x hx ⟨y, hy, hyx⟩ =>
    disjoint_left.1 hLC hy ((show y = x from hyx) ▸ hx)
  have hT₁ : T₁'.IsIdentification T₁ (.refl M) := by
    simpa using (h.isIdentification_frame.trans hT).trans h1.isIdentification_frame.symm
  obtain ⟨U₂, b₂, h3, hU₂⟩ := hT₁.exists_isBundleMap h2.map_mul h2.isCovered
  have h4 (x : M) (hx : lift x ∈ (regular : Set (Cover I M))) : U₂ x = U x :=
    (hU₂ x (mem_univ x) hx).trans (hU₁ x hx)
  obtain ⟨K, hK, -, hKC, hF⟩ := h.exists_isIdentification
  obtain ⟨K₁, hK₁, -, hKC₁, hF₁⟩ := h1.exists_isIdentification
  suffices h5 : ∃ b₃, F₁'.IsBundleMap F₁ (.refl M) (C.piecewise U U₂) (fun _ => 1) b₃ by
    obtain ⟨b₃, hb₃⟩ := h5
    exact ⟨T₁, F₁, _, b₃, h1, hb₃, fun x hx => piecewise_eq_of_mem C U U₂ hx⟩
  refine exists_isBundleMap_of_forall_regular (fun x p q => ?_) fun x _ => ?_
  · by_cases hx : x ∈ C
    · rw [piecewise_eq_of_mem C U U₂ hx, hU.map_mul]
    · rw [piecewise_eq_of_notMem C U U₂ hx, h3.map_mul]
  · by_cases hx : x ∈ C
    · refine ⟨_, _, _, _, ((isBundleMap_of_isIdentification hF).trans hU).trans_isIdentification
        hF₁.symm, ⟨⟨disjoint_right.1 hKC hx, mem_univ x⟩, disjoint_right.1 hKC₁ hx⟩, ?_, ?_,
          fun y _ => ⟨mem_univ y, rfl, fun hy => ?_⟩⟩
      · simp
      · rw [piecewise_eq_of_mem C U U₂ hx]
        rfl
      · by_cases hyC : y ∈ C
        · rw [piecewise_eq_of_mem C U U₂ hyC]
          rfl
        · rw [piecewise_eq_of_notMem C U U₂ hyC, h4 y hy]
          rfl
    · refine ⟨_, _, _, _, h3, mem_univ x, rfl, piecewise_eq_of_notMem C U U₂ hx,
        fun y _ => ⟨mem_univ y, rfl, fun hy => ?_⟩⟩
      by_cases hyC : y ∈ C
      · rw [piecewise_eq_of_mem C U U₂ hyC, h4 y hy]
      · rw [piecewise_eq_of_notMem C U U₂ hyC]

namespace Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {W' : F'.Ends N ε} {W'' : F''.Ends N ε}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- **Changes of a bundle** with ends are possible for each isomorphic bundle. -/
theorem AreIsomorphic.exists_isRelative (h : W'.AreIsomorphic W G) (h' : F₁'.IsRelative F' C)
    (hC : IsClosed C) (hW' : ∀ x, 0 < W'.time x → x ∈ C) (hW : ∀ x, 0 < W.time x → x ∈ C) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (h₁ : F₁.IsRelative F C),
      (h'.ends W' hW').AreIsomorphic (h₁.ends W hW) G := by
  obtain ⟨U, b, hU, R, hR⟩ := h
  obtain ⟨T₁, F₁, U₁, b₁, h₁, hU₁, h1⟩ := h'.exists_isBundleMap_refl hC hU
  refine ⟨T₁, F₁, h₁, U₁, b₁, hU₁, max R 0, fun k t ht => ?_⟩
  obtain ⟨h2, h3⟩ := hR k t ((le_max_left _ _).trans_lt ht)
  refine ⟨h2, ?_⟩
  have ht0 : 0 < ε k * t := (le_max_right _ _).trans_lt ht
  have h4 (y : (N k).Slice) : U₁ ((W'.endAt k).map (t, y)) = U ((W'.endAt k).map (t, y)) :=
    h1 (hW' _ ((W'.time_map k (p := (t, y)) ht0).symm ▸ ht0))
  exact (funext h4 : (fun y => U₁ ((W'.endAt k).map (t, y))) = _) ▸ h3

/-- Some bundle which is the same near `C` as that with the ends `W` is isomorphic to that with the
ends `W'`. -/
def AreRelated (W' : F'.Ends N ε) (W : F.Ends N ε)
    (G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) (C : Set M) : Prop :=
  ∃ (hW : ∀ x, 0 < W.time x → x ∈ C) (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁)
    (h : F₁.IsRelative F C), (h.ends W hW).AreIsomorphic W' G

omit [T2Space M] in
/-- Each bundle is related to itself. -/
theorem areRelated_refl (hW : ∀ x, 0 < W.time x → x ∈ C) : W.AreRelated W G C :=
  ⟨hW, T, F, .refl F C, areIsomorphic_refl⟩

/-- **Related bundles** are related in both directions. -/
theorem AreRelated.symm (h : W'.AreRelated W G C) (hC : IsClosed C)
    (hW' : ∀ x, 0 < W'.time x → x ∈ C) : W.AreRelated W' G C := by
  obtain ⟨hW, T₁, F₁, h₁, h⟩ := h
  obtain ⟨T₂, F₂, h₂, h3⟩ := h.exists_isRelative h₁.symm hC hW hW'
  exact ⟨hW', T₂, F₂, h₂, h3.symm⟩

/-- **Related bundles** of related bundles. -/
theorem AreRelated.trans (h : W''.AreRelated W' G C) (h' : W'.AreRelated W G C)
    (hC : IsClosed C) : W''.AreRelated W G C := by
  obtain ⟨hW', T₂, F₂, h₂, h⟩ := h
  obtain ⟨hW, T₁, F₁, h₁, h'⟩ := h'
  obtain ⟨T₃, F₃, h₃, h4⟩ := h'.symm.exists_isRelative h₂ hC hW' hW
  exact ⟨hW, T₃, F₃, h₃.trans h₁ subset_rfl, h4.symm.trans h⟩

end Ends

end FurtherProofs.Orbifold.QuaternionBundle
