/-
Windows in complexes over `F₂[U]` on a graded basis.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.BasisMaps
import Canon.Lemmas.KnotFloer.SurgeryFormula.DeltaExtension

/-!
# Windows in plus complexes

Let a set `W` of basis elements and its complement both be kept by `U`, let one of them span a
subcomplex and let the complement be acyclic.  Then the complex on `W` has the same relatively
graded homology, and so do the kernels of the powers of `U`.

## Main results

* `SurgeryFormula.plusWindow_of_quotient`: the complement spans a subcomplex.
* `SurgeryFormula.plusWindow_of_subcomplex`: the window spans a subcomplex.
-/

noncomputable section

open Finsupp HeegaardFloer
open scoped Polynomial

namespace KnotFloer.SurgeryFormula

variable {B : Type*} {U δ : Module.End (ZMod 2) (B →₀ ZMod 2)} {gr : B → ℤ} {W : Set B}

/-- The part of a combination on a set of basis elements. -/
abbrev windowRestrict (W : Set B) : (B →₀ ZMod 2) →ₗ[ZMod 2] (W →₀ ZMod 2) :=
  lsubtypeDomain W

/-- A combination of elements of a set, in the whole basis. -/
abbrev windowExtend (W : Set B) : (W →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2) :=
  lmapDomain (ZMod 2) (ZMod 2) Subtype.val

/-- An endomorphism read on a set of basis elements. -/
def windowEnd (f : Module.End (ZMod 2) (B →₀ ZMod 2)) (W : Set B) :
    Module.End (ZMod 2) (W →₀ ZMod 2) :=
  windowRestrict W ∘ₗ f ∘ₗ windowExtend W

/-- No term of `f` leads from an element of `W` to one outside. -/
def IsClosedUnder (f : Module.End (ZMod 2) (B →₀ ZMod 2)) (W : Set B) : Prop :=
  ∀ x ∈ W, ∀ y ∉ W, f (single x 1) y = 0

/-- Extension followed by restriction. -/
theorem windowRestrict_extend (u : W →₀ ZMod 2) : windowRestrict W (windowExtend W u) = u :=
  Finsupp.ext fun x => mapDomain_apply Subtype.val_injective u x

/-- An extended combination vanishes outside the set. -/
theorem windowExtend_apply_of_notMem (u : W →₀ ZMod 2) {x : B} (hx : x ∉ W) :
    windowExtend W u x = 0 :=
  mapDomain_of_notMem_range u x (by rintro ⟨y, rfl⟩; exact hx y.2)

/-- A combination supported in a set is the extension of its part there. -/
theorem windowExtend_restrict {v : B →₀ ZMod 2} (hv : ∀ x ∉ W, v x = 0) :
    windowExtend W (windowRestrict W v) = v := by
  ext x
  by_cases hx : x ∈ W
  · exact mapDomain_apply Subtype.val_injective (windowRestrict W v) ⟨x, hx⟩
  · rw [windowExtend_apply_of_notMem _ hx, hv x hx]

/-- What remains of a combination outside the set. -/
theorem sub_windowExtend_apply_of_mem (v : B →₀ ZMod 2) {x : B} (hx : x ∈ W) :
    (v - windowExtend W (windowRestrict W v)) x = 0 := by
  rw [Finsupp.sub_apply, sub_eq_zero]
  exact (mapDomain_apply Subtype.val_injective (windowRestrict W v) ⟨x, hx⟩).symm

/-- A map keeps combinations of a set that it is closed under. -/
theorem IsClosedUnder.apply_eq_zero {f : Module.End (ZMod 2) (B →₀ ZMod 2)}
    (h : IsClosedUnder f W) {v : B →₀ ZMod 2} (hv : ∀ x ∉ W, v x = 0) {y : B} (hy : y ∉ W) :
    f v y = 0 := by
  have hle : supported (ZMod 2) (ZMod 2) W ≤ (supported (ZMod 2) (ZMod 2) W).comap f := by
    conv_lhs => rw [supported_eq_span_single]
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, mem_supported']
    exact h x hx
  exact (mem_supported' (ZMod 2) _).1 (hle ((mem_supported' (ZMod 2) _).2 hv)) y hy

/-- The window of a map under which the complement is closed commutes with restriction. -/
theorem windowRestrict_comm {f : Module.End (ZMod 2) (B →₀ ZMod 2)} (h : IsClosedUnder f Wᶜ)
    (v : B →₀ ZMod 2) : windowRestrict W (f v) = windowEnd f W (windowRestrict W v) := by
  refine sub_eq_zero.1 ?_
  change windowRestrict W (f v) -
    windowRestrict W (f (windowExtend W (windowRestrict W v))) = 0
  rw [← map_sub, ← map_sub]
  exact Finsupp.ext fun x => h.apply_eq_zero
    (fun y hy => sub_windowExtend_apply_of_mem v (not_not.1 hy)) (not_not.2 x.2)

/-- The window of a map under which the set is closed commutes with extension. -/
theorem windowExtend_comm {f : Module.End (ZMod 2) (B →₀ ZMod 2)} (h : IsClosedUnder f W)
    (u : W →₀ ZMod 2) : windowExtend W (windowEnd f W u) = f (windowExtend W u) :=
  windowExtend_restrict fun _ hy => h.apply_eq_zero (fun _ hx => windowExtend_apply_of_notMem u hx) hy

/-- The window of a homogeneous map is homogeneous. -/
theorem isHomogeneous_windowEnd {c : ℤ} {f : Module.End (ZMod 2) (B →₀ ZMod 2)}
    (hf : IsHomogeneous gr gr c f) :
    IsHomogeneous (fun x : W => gr x) (fun x : W => gr x) c (windowEnd f W) := by
  intro p q hq
  refine hf p.1 q.1 ?_
  rw [mem_support_iff] at hq ⊢
  simpa [windowEnd, lsubtypeDomain] using hq

/-- Restriction keeps degrees. -/
theorem isHomogeneous_windowRestrict :
    IsHomogeneous gr (fun x : W => gr x) 0 (windowRestrict W) := by
  intro p q hq
  rw [mem_support_iff] at hq
  have h : (single p (1 : ZMod 2)) q.1 ≠ 0 := by simpa [lsubtypeDomain] using hq
  change gr q.1 = gr p + 0
  rw [(single_apply_ne_zero.1 h).1, add_zero]

/-- Extension keeps degrees. -/
theorem isHomogeneous_windowExtend :
    IsHomogeneous (fun x : W => gr x) gr 0 (windowExtend W) := by
  intro p q hq
  rw [mem_support_iff] at hq
  have h : (single p.1 (1 : ZMod 2)) q ≠ 0 := by simpa using hq
  rw [(single_apply_ne_zero.1 h).1, add_zero]

/-- The complex on `W` is a plus complex when the complement is closed under both maps. -/
theorem IsPlusComplex.window_of_quotient (P : IsPlusComplex U δ gr) (hU : IsClosedUnder U Wᶜ)
    (hδ : IsClosedUnder δ Wᶜ) :
    IsPlusComplex (windowEnd U W) (windowEnd δ W) fun x : W => gr x where
  commute := LinearMap.ext fun u => by
    rw [Module.End.mul_apply, Module.End.mul_apply, ← windowRestrict_extend u,
      ← windowRestrict_comm hδ, ← windowRestrict_comm hU, ← windowRestrict_comm hU,
      ← windowRestrict_comm hδ, ← Module.End.mul_apply, P.commute.eq, Module.End.mul_apply]
  sq_zero u := by
    rw [← windowRestrict_extend u, ← windowRestrict_comm hδ, ← windowRestrict_comm hδ, P.sq_zero,
      map_zero]
  surjective u := by
    obtain ⟨v, hv⟩ := P.surjective (windowExtend W u)
    exact ⟨windowRestrict W v, by rw [← windowRestrict_comm hU, hv, windowRestrict_extend]⟩
  differential_homogeneous := isHomogeneous_windowEnd P.differential_homogeneous
  U_homogeneous := isHomogeneous_windowEnd P.U_homogeneous

/-- The complex on `W` is a plus complex when `W` is closed under both maps and the complement
under `U`. -/
theorem IsPlusComplex.window_of_subcomplex (P : IsPlusComplex U δ gr) (hU : IsClosedUnder U Wᶜ)
    (hU' : IsClosedUnder U W) (hδ : IsClosedUnder δ W) :
    IsPlusComplex (windowEnd U W) (windowEnd δ W) fun x : W => gr x where
  commute := LinearMap.ext fun u => by
    apply mapDomain_injective Subtype.val_injective
    change windowExtend W (windowEnd U W (windowEnd δ W u)) =
      windowExtend W (windowEnd δ W (windowEnd U W u))
    rw [windowExtend_comm hU', windowExtend_comm hδ, windowExtend_comm hδ, windowExtend_comm hU',
      ← Module.End.mul_apply, P.commute.eq, Module.End.mul_apply]
  sq_zero u := by
    apply mapDomain_injective Subtype.val_injective
    change windowExtend W (windowEnd δ W (windowEnd δ W u)) = windowExtend W 0
    rw [windowExtend_comm hδ, windowExtend_comm hδ, P.sq_zero, map_zero]
  surjective u := by
    obtain ⟨v, hv⟩ := P.surjective (windowExtend W u)
    exact ⟨windowRestrict W v, by rw [← windowRestrict_comm hU, hv, windowRestrict_extend]⟩
  differential_homogeneous := isHomogeneous_windowEnd P.differential_homogeneous
  U_homogeneous := isHomogeneous_windowEnd P.U_homogeneous

/-- The complex and its window have the same relatively graded homology, as have the kernels of
the powers of `U`, and the window is a plus complex. -/
structure HasPlusWindow (P : IsPlusComplex U δ gr) (W : Set B) : Prop where
  /-- The window is a plus complex. -/
  isPlusComplex : IsPlusComplex (windowEnd U W) (windowEnd δ W) fun x : W => gr x
  /-- The homologies agree, degree by degree. -/
  equiv : ∃ φ : polynomialHomology U δ ≃ₗ[(ZMod 2)[X]]
    polynomialHomology (windowEnd U W) (windowEnd δ W), ∀ k a, a ∈ homologyPiece U δ gr k ↔
      φ a ∈ homologyPiece (windowEnd U W) (windowEnd δ W) (fun x : W => gr x) k
  /-- The homologies of the kernels agree. -/
  equiv_delta : ∀ n, HasRelativelyGradedEquiv (R := ZMod 2) (deltaPiece P.commute gr n)
    (deltaPiece isPlusComplex.commute (fun x : W => gr x) n)

/-- **Truncation to a quotient.**  The complement is closed under `δ` and acyclic. -/
theorem plusWindow_of_quotient (P : IsPlusComplex U δ gr) (hU : IsClosedUnder U Wᶜ)
    (hδ : IsClosedUnder δ Wᶜ)
    (hac : ∀ z, (∀ x ∈ W, z x = 0) → (∀ x ∉ W, δ z x = 0) →
      ∃ t, (∀ x ∈ W, t x = 0) ∧ ∀ x ∉ W, δ t x = z x) : HasPlusWindow P W := by
  have hboundary : ∀ z, (∀ x ∈ W, z x = 0) → δ z = 0 →
      ∃ t, (∀ x ∈ W, t x = 0) ∧ δ t = z := fun z hz hdz => by
    obtain ⟨t, ht, ht'⟩ := hac z hz fun x _ => by rw [hdz, coe_zero, Pi.zero_apply]
    refine ⟨t, ht, Finsupp.ext fun x => ?_⟩
    by_cases hx : x ∈ W
    · rw [hδ.apply_eq_zero (fun y hy => ht y (not_not.1 hy)) (not_not.2 hx), hz x hx]
    · exact ht' x hx
  have hinj : ∀ v, δ v = 0 → windowRestrict W v ∈ LinearMap.range (windowEnd δ W) →
      v ∈ LinearMap.range δ := by
    rintro v hv ⟨u, hu⟩
    have h0 : windowRestrict W (v - δ (windowExtend W u)) = 0 := by
      rw [map_sub, windowRestrict_comm hδ, windowRestrict_extend, hu, sub_self]
    obtain ⟨t, -, ht⟩ := hboundary (v - δ (windowExtend W u))
      (fun x hx => DFunLike.congr_fun h0 ⟨x, hx⟩)
      (by rw [map_sub, hv, P.sq_zero, sub_zero])
    exact ⟨t + windowExtend W u, by rw [map_add, ht, sub_add_cancel]⟩
  have hsurj : ∀ w, windowEnd δ W w = 0 →
      ∃ v, δ v = 0 ∧ windowRestrict W v - w ∈ LinearMap.range (windowEnd δ W) := by
    intro w hw
    have h0 : windowRestrict W (δ (windowExtend W w)) = 0 := by
      rw [windowRestrict_comm hδ, windowRestrict_extend, hw]
    obtain ⟨t, ht, ht'⟩ := hboundary (δ (windowExtend W w))
      (fun x hx => DFunLike.congr_fun h0 ⟨x, hx⟩) (P.sq_zero _)
    have ht0 : windowRestrict W t = 0 := Finsupp.ext fun x => ht x x.2
    refine ⟨windowExtend W w - t, by rw [map_sub, ht', sub_self], 0, ?_⟩
    rw [map_zero, map_sub, ht0, sub_zero, windowRestrict_extend, sub_self]
  exact ⟨P.window_of_quotient hU hδ,
    let ⟨φ, hφ⟩ := exists_gradedEquiv_of_quasiIso P.commute (P.window_of_quotient hU hδ).commute
      P.differential_homogeneous (P.window_of_quotient hU hδ).differential_homogeneous
      (windowRestrict W) (windowRestrict_comm hδ) (windowRestrict_comm hU)
      isHomogeneous_windowRestrict hinj hsurj
    ⟨φ, by simpa only [add_zero] using hφ⟩,
    fun n => hasRelativelyGradedEquiv_delta_of_quasiIso P (P.window_of_quotient hU hδ)
      (windowRestrict W) (windowRestrict_comm hδ) (windowRestrict_comm hU)
      isHomogeneous_windowRestrict hinj hsurj n⟩

/-- **Truncation to a subcomplex.**  The window is closed under `δ` and its quotient is
acyclic. -/
theorem plusWindow_of_subcomplex (P : IsPlusComplex U δ gr) (hU : IsClosedUnder U Wᶜ)
    (hU' : IsClosedUnder U W) (hδ : IsClosedUnder δ W)
    (hac : ∀ z, (∀ x ∈ W, z x = 0) → (∀ x ∉ W, δ z x = 0) →
      ∃ t, (∀ x ∈ W, t x = 0) ∧ ∀ x ∉ W, δ t x = z x) : HasPlusWindow P W := by
  have hmove : ∀ v, (∀ x ∉ W, δ v x = 0) → ∃ t, ∀ x ∉ W, (v - δ t) x = 0 := by
    intro v hv
    set r := windowExtend W (windowRestrict W v)
    have hr : ∀ x ∉ W, δ r x = 0 := fun x hx =>
      hδ.apply_eq_zero (fun y hy => windowExtend_apply_of_notMem _ hy) hx
    obtain ⟨t, -, ht⟩ := hac (v - r) (fun x hx => sub_windowExtend_apply_of_mem v hx)
      fun x hx => by rw [map_sub, Finsupp.sub_apply, hv x hx, hr x hx, sub_self]
    refine ⟨t, fun x hx => ?_⟩
    rw [Finsupp.sub_apply, ht x hx, Finsupp.sub_apply, windowExtend_apply_of_notMem _ hx,
      sub_zero, sub_self]
  have hinj : ∀ v, windowEnd δ W v = 0 → windowExtend W v ∈ LinearMap.range δ →
      v ∈ LinearMap.range (windowEnd δ W) := by
    rintro v - ⟨w, hw⟩
    obtain ⟨t, ht⟩ := hmove w fun x hx => by rw [hw, windowExtend_apply_of_notMem _ hx]
    refine ⟨windowRestrict W (w - δ t), mapDomain_injective Subtype.val_injective ?_⟩
    change windowExtend W (windowEnd δ W (windowRestrict W (w - δ t))) = windowExtend W v
    rw [windowExtend_comm hδ, windowExtend_restrict ht, map_sub, P.sq_zero, sub_zero, hw]
  have hsurj : ∀ z, δ z = 0 →
      ∃ v, windowEnd δ W v = 0 ∧ windowExtend W v - z ∈ LinearMap.range δ := by
    intro z hz
    obtain ⟨t, ht⟩ := hmove z fun x _ => by rw [hz, coe_zero, Pi.zero_apply]
    refine ⟨windowRestrict W (z - δ t), mapDomain_injective Subtype.val_injective ?_, -t, ?_⟩
    · change windowExtend W (windowEnd δ W (windowRestrict W (z - δ t))) = windowExtend W 0
      rw [windowExtend_comm hδ, windowExtend_restrict ht, map_sub, P.sq_zero, hz, sub_zero,
        map_zero]
    · rw [windowExtend_restrict ht, map_neg]
      abel
  have PW := P.window_of_subcomplex hU hU' hδ
  obtain ⟨φ, hφ⟩ := exists_gradedEquiv_of_quasiIso PW.commute P.commute PW.differential_homogeneous
    P.differential_homogeneous (windowExtend W) (windowExtend_comm hδ) (windowExtend_comm hU')
    isHomogeneous_windowExtend hinj hsurj
  exact ⟨PW, ⟨φ.symm, fun k a => by rw [hφ k (φ.symm a), φ.apply_symm_apply, add_zero]⟩,
    fun n => hasRelativelyGradedEquiv_symm (hasRelativelyGradedEquiv_delta_of_quasiIso PW P
      (windowExtend W) (windowExtend_comm hδ) (windowExtend_comm hU') isHomogeneous_windowExtend
      hinj hsurj n)⟩

end KnotFloer.SurgeryFormula
