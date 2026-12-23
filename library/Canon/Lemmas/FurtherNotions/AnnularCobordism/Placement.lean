/-
Dotted surfaces placed into a fixed surrounding surface.
-/
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Placing dotted surfaces into a surrounding surface

The relations of Bar-Natan are local: if a map of dotted surfaces places the slab `M × (0, 1)` by
an open embedding into another slab and does not change the surface outside the image, then it
respects the relations and so gives a linear map of morphisms.  Stacking on top of a fixed surface
or below it, and the inclusion of an open set into a larger one, are of this kind.

## Main definitions

* `FurtherNotions.AnnularCobordism.cls`: the class of a dotted surface.
* `FurtherNotions.AnnularCobordism.lift`: linear maps out of the morphisms.
* `FurtherNotions.AnnularCobordism.IsPlacement`: such a map of dotted surfaces.

## Main results

* `FurtherNotions.AnnularCobordism.IsPlacement.linearCombination_eq_zero`: it respects the relations.
-/

open Set TopologicalSpace Function
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

variable {M M' : Opens ℂ} {C D : Curve M} {C' D' : Curve M'} (k : Type*) [CommRing k]

/-- The class of a dotted surface. -/
def cls (W : DottedSurface C D) : Mor k C D := Submodule.Quotient.mk (.single W 1)

variable {k}

/-- A linear combination of dotted surfaces that is a relation vanishes. -/
theorem linearCombination_cls_eq_zero {x : DottedSurface C D →₀ k} (h : Relation k x) :
    Finsupp.linearCombination k (cls k) x = 0 := by
  have e : ∀ x : DottedSurface C D →₀ k, Finsupp.linearCombination k (cls k) x =
      (Submodule.mkQ (Submodule.span k {x | Relation k (C := C) (D := D) x})) x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single W a =>
      rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one, map_smul]
      rfl
  rw [e, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span h

/-- Linear maps out of the morphisms agree if they agree on the dotted surfaces. -/
theorem mor_ext {X : Type*} [AddCommGroup X] [Module k X] {f g : Mor k C D →ₗ[k] X}
    (h : ∀ W, f (cls k W) = g (cls k W)) : f = g := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun W => LinearMap.ext_ring ?_)
  exact h W

/-- The linear map out of the morphisms with given values on the dotted surfaces. -/
def lift {X : Type*} [AddCommGroup X] [Module k X] (f : DottedSurface C D → X)
    (hf : ∀ x, Relation k x → Finsupp.linearCombination k f x = 0) : Mor k C D →ₗ[k] X :=
  Submodule.liftQ _ (Finsupp.linearCombination k f) (Submodule.span_le.2 hf)

/-- The linear map takes the class of a dotted surface to the given value. -/
@[simp]
theorem lift_cls {X : Type*} [AddCommGroup X] [Module k X] (f : DottedSurface C D → X)
    (hf : ∀ x, Relation k x → Finsupp.linearCombination k f x = 0) (W : DottedSurface C D) :
    lift f hf (cls k W) = f W := by
  show Finsupp.linearCombination k f (.single W 1) = f W
  rw [Finsupp.linearCombination_single, one_smul]

/-- The slab over an open set is open. -/
theorem isOpen_slab (M : Opens ℂ) : IsOpen (slab M) := M.isOpen.prod isOpen_Ioo

/-- The dots of a surface lie in the open slab. -/
theorem DottedSurface.dots_subset_slab (W : DottedSurface C D) : W.dots ⊆ slab M := fun p hp => by
  obtain ⟨K, -, hKM, hK⟩ := W.exists_isCompact
  exact ⟨hKM (hK (W.dots_subset hp).1).1, (W.dots_subset hp).2.2⟩

/-- Two surfaces between the same curves agree outside the open slab. -/
theorem DottedSurface.mem_of_notMem_slab {W W' : DottedSurface C D} {q : ℂ × ℝ} (hq : q ∉ slab M)
    (h : q ∈ W.carrier) : q ∈ W'.carrier := by
  obtain ⟨z, t⟩ := q
  obtain ⟨ε, hε, h1⟩ := W.exists_collar
  obtain ⟨ε', hε', h2⟩ := W'.exists_collar
  obtain ⟨K, -, hKM, hK⟩ := W.exists_isCompact
  rcases lt_or_ge 0 t with h3 | h3
  · rcases lt_or_ge t 1 with h4 | h4
    · exact absurd ⟨hKM (hK h).1, h3, h4⟩ hq
    · exact ((h2 z t).2 (by linarith)).2 (((h1 z t).2 (by linarith)).1 h)
  · exact ((h2 z t).1 (by linarith)).2 (((h1 z t).1 (by linarith)).1 h)

/-- Points of the open slab that are joined in the surface are joined in its part in the slab. -/
theorem DottedSurface.joinedIn_slab (W : DottedSurface C D) {p q : ℂ × ℝ}
    (h : JoinedIn W.carrier p q) (hp : p ∈ slab M) (hq : q ∈ slab M) :
    JoinedIn (W.carrier ∩ slab M) p q := by
  obtain ⟨K, -, hKM, hK⟩ := W.exists_isCompact
  obtain ⟨ε, hε, hcol⟩ := W.exists_collar
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧
      δ < ε ∧ δ ≤ 1 / 2 ∧ δ ≤ p.2 ∧ p.2 ≤ 1 - δ ∧ δ ≤ q.2 ∧ q.2 ≤ 1 - δ := by
    have h1 := hp.2.1; have h2 := hp.2.2; have h3 := hq.2.1; have h4 := hq.2.2
    have h5 := min_le_left (min (ε / 2) (1 / 2)) (min (min p.2 (1 - p.2)) (min q.2 (1 - q.2)))
    have h6 := min_le_right (min (ε / 2) (1 / 2)) (min (min p.2 (1 - p.2)) (min q.2 (1 - q.2)))
    refine ⟨min (min (ε / 2) (1 / 2)) (min (min p.2 (1 - p.2)) (min q.2 (1 - q.2))), ?_, ?_⟩
    · refine lt_min (lt_min (by linarith) (by norm_num)) (lt_min (lt_min h1 ?_) (lt_min h3 ?_)) <;>
        linarith
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · linarith [h5.trans (min_le_left _ _)]
      · exact h5.trans (min_le_right _ _)
      · exact (h6.trans (min_le_left _ _)).trans (min_le_left _ _)
      · linarith [(h6.trans (min_le_left _ _)).trans (min_le_right p.2 (1 - p.2))]
      · exact (h6.trans (min_le_right _ _)).trans (min_le_left _ _)
      · linarith [(h6.trans (min_le_right _ _)).trans (min_le_right q.2 (1 - q.2))]
  obtain ⟨hδε, hδ1, hp1, hp2, hq1, hq2⟩ := hδ
  let r : ℂ × ℝ → ℂ × ℝ := fun x => (x.1, max δ (min x.2 (1 - δ)))
  have hr : Continuous r := by fun_prop
  have hfix : ∀ x : ℂ × ℝ, δ ≤ x.2 → x.2 ≤ 1 - δ → r x = x := fun x h1 h2 =>
    Prod.ext rfl (by simp only [r, min_eq_left h2, max_eq_right h1])
  have hmaps : MapsTo r W.carrier (W.carrier ∩ slab M) := by
    rintro ⟨z, t⟩ hx
    refine ⟨?_, hKM (hK hx).1, lt_of_lt_of_le hδ0 (le_max_left _ _), ?_⟩
    · rcases lt_or_ge t δ with h1 | h1
      · have : r (z, t) = (z, δ) := Prod.ext rfl
          (by simp only [r]; exact max_eq_left ((min_le_left _ _).trans h1.le))
        rw [this, (hcol z δ).1 hδε]
        exact ((hcol z t).1 (h1.trans hδε)).1 hx
      · rcases lt_or_ge (1 - δ) t with h2 | h2
        · have : r (z, t) = (z, 1 - δ) := Prod.ext rfl
            (by simp only [r, min_eq_right h2.le]; exact max_eq_right (by linarith))
          rw [this, (hcol z (1 - δ)).2 (by linarith)]
          exact ((hcol z t).2 (by linarith)).1 hx
        · rwa [hfix (z, t) h1 h2]
    · exact max_lt (by linarith) ((min_le_right _ _).trans_lt (by linarith))
  have := (h.map_continuousOn (f := r) hr.continuousOn).mono hmaps.image_subset
  rwa [hfix p hp1 hp2, hfix q hq1 hq2] at this

/-- The map `F` of dotted surfaces places the slab over `M` by the open embedding `φ` into the slab
over `M'`, and the surfaces `F W` agree outside its image. -/
structure IsPlacement (φ : ℂ × ℝ → ℂ × ℝ) (F : DottedSurface C D → DottedSurface C' D') : Prop where
  contDiffOn : ContDiffOn ℝ ∞ φ (slab M)
  injOn : InjOn φ (slab M)
  bijective_fderiv : ∀ q ∈ slab M, Bijective (fderiv ℝ φ q)
  mapsTo : MapsTo φ (slab M) (slab M')
  mem_iff : ∀ W, ∀ q ∈ slab M, φ q ∈ (F W).carrier ↔ q ∈ W.carrier
  mem_dots_iff : ∀ W, ∀ q ∈ slab M, φ q ∈ (F W).dots ↔ q ∈ W.dots
  mem_of_notMem : ∀ W W', ∀ q ∉ φ '' slab M, q ∈ (F W).carrier → q ∈ (F W').carrier
  mem_dots_of_notMem : ∀ W W', ∀ q ∉ φ '' slab M, q ∈ (F W).dots → q ∈ (F W').dots

namespace IsPlacement

variable {φ : ℂ × ℝ → ℂ × ℝ} {F : DottedSurface C D → DottedSurface C' D'}

/-- A placement maps windows to windows. -/
theorem isWindow_comp (h : IsPlacement φ F) {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow (slab M) e) :
    IsWindow (slab M') (φ ∘ e) where
  contDiff := contDiffOn_univ.1 (h.contDiffOn.comp he.contDiff.contDiffOn
    fun q _ => he.range_subset (mem_range_self q))
  injective q q' hq := he.injective (h.injOn (he.range_subset (mem_range_self q))
    (he.range_subset (mem_range_self q')) hq)
  bijective_fderiv q := by
    have hq : e q ∈ slab M := he.range_subset (mem_range_self q)
    rw [fderiv_comp q ((h.contDiffOn.contDiffAt ((isOpen_slab M).mem_nhds hq)).differentiableAt
      (by simp)) (he.contDiff.differentiable (by simp) q)]
    exact (h.bijective_fderiv _ hq).comp (he.bijective_fderiv q)
  range_subset := by
    rintro _ ⟨q, rfl⟩
    exact h.mapsTo (he.range_subset (mem_range_self q))

/-- A surface that looks in a window like a model does so after the placement. -/
theorem looksLike (h : IsPlacement φ F) {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow (slab M) e)
    {A P : Set (ℂ × ℝ)} {W : DottedSurface C D} (hW : W.LooksLike e A P) :
    (F W).LooksLike (φ ∘ e) A P := by
  constructor
  · rw [← hW.1]
    ext q
    exact h.mem_iff W _ (he.range_subset (mem_range_self q))
  · rw [← hW.2]
    ext q
    exact h.mem_dots_iff W _ (he.range_subset (mem_range_self q))

/-- Surfaces that agree outside a window do so after the placement. -/
theorem agreeOff (h : IsPlacement φ F) {e : ℂ × ℝ → ℂ × ℝ}
    {W W' : DottedSurface C D} (hW : W.AgreeOff e W') :
    (F W).AgreeOff (φ ∘ e) (F W') := by
  have key : ∀ {A B : DottedSurface C D → Set (ℂ × ℝ)} {A' : DottedSurface C' D' → Set (ℂ × ℝ)},
      (∀ W, ∀ q ∈ slab M, φ q ∈ A' (F W) ↔ q ∈ A W) →
      (∀ W W', ∀ q ∉ φ '' slab M, q ∈ A' (F W) → q ∈ A' (F W')) →
      ∀ W W' : DottedSurface C D, A W \ range e ⊆ A W' \ range e →
        A' (F W) \ range (φ ∘ e) ⊆ A' (F W') \ range (φ ∘ e) := by
    rintro A - A' h1 h2 W W' hWW q ⟨hq, hqe⟩
    refine ⟨?_, hqe⟩
    by_cases hqs : q ∈ φ '' slab M
    · obtain ⟨y, hy, rfl⟩ := hqs
      refine (h1 W' y hy).2 (hWW ⟨(h1 W y hy).1 hq, ?_⟩).1
      rintro ⟨x, rfl⟩
      exact hqe ⟨x, rfl⟩
    · exact h2 W W' q hqs hq
  exact ⟨(key (B := carrier) h.mem_iff h.mem_of_notMem _ _ hW.1.subset).antisymm
      (key (B := carrier) h.mem_iff h.mem_of_notMem _ _ hW.1.symm.subset),
    (key (B := carrier) h.mem_dots_iff h.mem_dots_of_notMem _ _ hW.2.subset).antisymm
      (key (B := carrier) h.mem_dots_iff h.mem_dots_of_notMem _ _ hW.2.symm.subset)⟩

/-- Points that are joined in a surface are joined after the placement. -/
theorem joinedIn (h : IsPlacement φ F) {W : DottedSurface C D} {p q : ℂ × ℝ}
    (hpq : JoinedIn W.carrier p q) (hp : p ∈ slab M) (hq : q ∈ slab M) :
    JoinedIn (F W).carrier (φ p) (φ q) := by
  refine ((W.joinedIn_slab hpq hp hq).map_continuousOn
    (h.contDiffOn.continuousOn.mono inter_subset_right)).mono ?_
  rintro _ ⟨x, ⟨hxW, hx⟩, rfl⟩
  exact (h.mem_iff W x hx).2 hxW

/-- **A placement respects the relations.** -/
theorem linearCombination_eq_zero (h : IsPlacement φ F) {x : DottedSurface C D →₀ k}
    (hx : Relation k x) : Finsupp.linearCombination k (fun W => cls k (F W)) x = 0 := by
  have key : ∀ {y : DottedSurface C' D' →₀ k}, Relation k y →
      Finsupp.linearCombination k (cls k) y = 0 := fun hy => linearCombination_cls_eq_zero hy
  have e1 : ∀ W : DottedSurface C D, Finsupp.linearCombination k (fun W => cls k (F W))
      (.single W 1) = Finsupp.linearCombination k (cls k) (.single (F W) 1) := fun W => by
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
  cases hx with
  | isotopy W W' Θ hΘ hW hP =>
    rw [map_sub, e1, e1, ← map_sub]
    obtain ⟨R, hR, hRφ⟩ := hΘ.exists_conj (isOpen_slab M) h.contDiffOn h.injOn h.bijective_fderiv
    have him : ∀ {A B : Set (ℂ × ℝ)} {A' B' : Set (ℂ × ℝ)}, Θ 1 '' A = B →
        (∀ q ∈ slab M, φ q ∈ A' ↔ q ∈ A) → (∀ q ∈ slab M, φ q ∈ B' ↔ q ∈ B) →
        (∀ q ∉ φ '' slab M, q ∈ A' ↔ q ∈ B') → R 1 '' A' = B' := by
      intro A B A' B' hAB hA hB hout
      have hiff : ∀ q, q ∈ A' ↔ R 1 q ∈ B' := by
        intro q
        by_cases hq : q ∈ φ '' slab M
        · obtain ⟨y, hy, rfl⟩ := hq
          rw [hRφ 1 y hy, hA y hy, hB _ (hΘ.mapsTo 1 hy), ← hAB,
            (hΘ.bijective 1).1.mem_set_image]
        · rw [hR.eq_of_notMem 1 hq, hout q hq]
      ext q
      obtain ⟨y, rfl⟩ := (hR.bijective 1).2 q
      rw [(hR.bijective 1).1.mem_set_image, hiff]
    exact key (.isotopy _ _ R (hR.mono (image_subset_iff.2 h.mapsTo))
      (him hW (h.mem_iff W) (h.mem_iff W') fun q hq =>
        ⟨h.mem_of_notMem _ _ q hq, h.mem_of_notMem _ _ q hq⟩)
      (him hP (h.mem_dots_iff W) (h.mem_dots_iff W') fun q hq =>
        ⟨h.mem_dots_of_notMem _ _ q hq, h.mem_dots_of_notMem _ _ q hq⟩))
  | dot W W' P p q hWW hpq hp hq hW hW' =>
    rw [map_sub, e1, e1, ← map_sub]
    have hpm : p ∈ slab M := W.dots_subset_slab (hW ▸ mem_insert _ _)
    have hqm : q ∈ slab M := W'.dots_subset_slab (hW' ▸ mem_insert _ _)
    refine key (.dot _ _ ((F W).dots \ {φ p}) (φ p) (φ q) ?_ (h.joinedIn hpq hpm hqm)
      (fun hm => hm.2 rfl) (fun hm => ?_) ?_ ?_)
    · ext x
      by_cases hx : x ∈ φ '' slab M
      · obtain ⟨y, hy, rfl⟩ := hx
        rw [h.mem_iff W y hy, h.mem_iff W' y hy, hWW]
      · exact ⟨h.mem_of_notMem _ _ x hx, h.mem_of_notMem _ _ x hx⟩
    · have h1 := (h.mem_dots_iff W q hqm).1 hm.1
      rw [hW] at h1
      rcases h1 with rfl | h1
      · exact hm.2 rfl
      · exact hq h1
    · rw [insert_sdiff_singleton, insert_eq_of_mem]
      exact (h.mem_dots_iff W p hpm).2 (hW ▸ mem_insert _ _)
    · ext x
      by_cases hx : x ∈ φ '' slab M
      · obtain ⟨y, hy, rfl⟩ := hx
        rw [h.mem_dots_iff W' y hy, hW', mem_insert_iff, mem_insert_iff, mem_sdiff,
          h.mem_dots_iff W y hy, hW, mem_insert_iff, mem_singleton_iff, h.injOn.eq_iff hy hqm,
          h.injOn.eq_iff hy hpm]
        constructor
        · rintro (rfl | h1)
          · exact Or.inl rfl
          · exact Or.inr ⟨Or.inr h1, fun h2 => hp (h2 ▸ h1)⟩
        · rintro (rfl | ⟨h1 | h1, h2⟩)
          · exact Or.inl rfl
          · exact absurd h1 h2
          · exact Or.inr h1
      · have hxp : x ≠ φ p := fun h => hx (h ▸ mem_image_of_mem φ hpm)
        have hxq : x ≠ φ q := fun h => hx (h ▸ mem_image_of_mem φ hqm)
        simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff, hxp, hxq, false_or,
          not_false_eq_true, and_true]
        exact ⟨h.mem_dots_of_notMem _ _ x hx, h.mem_dots_of_notMem _ _ x hx⟩
  | twoDots W p q hp hq hne hpq =>
    rw [e1]
    have hpm := W.dots_subset_slab hp
    have hqm := W.dots_subset_slab hq
    exact key (.twoDots _ (φ p) (φ q) ((h.mem_dots_iff W p hpm).2 hp)
      ((h.mem_dots_iff W q hqm).2 hq) (fun he => hne (h.injOn hpm hqm he))
      (h.joinedIn hpq hpm hqm))
  | neck W W₁ W₂ e he p q hp hq hW hW₁ hW₂ h₁ h₂ =>
    rw [map_sub, map_sub, e1, e1, e1, ← map_sub, ← map_sub]
    exact key (.neck _ _ _ (φ ∘ e) (h.isWindow_comp he) p q hp hq (h.looksLike he hW)
      (h.looksLike he hW₁) (h.looksLike he hW₂) (h.agreeOff h₁) (h.agreeOff h₂))
  | sphere W e he hW =>
    rw [e1]
    exact key (.sphere _ (φ ∘ e) (h.isWindow_comp he) (h.looksLike he hW))
  | dottedSphere W W' e he p hW hW' hWW =>
    rw [map_sub, e1, e1, ← map_sub]
    exact key (.dottedSphere _ _ (φ ∘ e) (h.isWindow_comp he) p (h.looksLike he hW)
      (h.looksLike he hW') (h.agreeOff hWW))

/-- The linear map of morphisms given by a placement. -/
def map (h : IsPlacement φ F) : Mor k C D →ₗ[k] Mor k C' D' :=
  lift (fun W => cls k (F W)) fun _ hx => h.linearCombination_eq_zero hx

/-- The linear map of a placement takes the class of a dotted surface to the class of the placed
surface. -/
@[simp]
theorem map_cls (h : IsPlacement φ F) (W : DottedSurface C D) :
    h.map (cls k W) = cls k (F W) := lift_cls _ _ W

end IsPlacement

end FurtherNotions.AnnularCobordism
