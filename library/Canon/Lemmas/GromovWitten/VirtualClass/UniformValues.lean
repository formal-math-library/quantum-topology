/-
The values of stable maps that are not regular are bounded in number.
-/
import Canon.Lemmas.GromovWitten.BranchMap.SpecialPoints
import Canon.Lemmas.GromovWitten.VirtualClass.FibreBranch

/-!
# Common regular values

A value of a holomorphic map of degree `d` from a compact surface to the sphere is taken at `d`
points exactly when it is taken at finitely many points and the map is not ramified there.  So the
values of a stable map that are not regular are values at critical points, nodes and marked points
and values on contracted components.  Their number is bounded in terms of the genus, the degree and
the number of marked points.  So along an ultrafilter of stable maps there are three points with
neighbourhoods that consist of regular values.

## Main results

* `GromovWitten.FixedMaps.ncard_preimage_eq_iff`: fibres with `d` points.
* `GromovWitten.FixedMaps.StableMap.ncard_not_isRegularValue_le`: the bound.
* `GromovWitten.FixedMaps.StableMap.exists_nhds_isRegularValue`: the three points.
-/

open Filter Function Set OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold Topology

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- A Möbius transformation sends a given point to `∞`. -/
theorem exists_gl_smul_eq_infty (p : OnePoint ℂ) : ∃ A : GL (Fin 2) ℂ, A • p = ∞ := by
  induction p using OnePoint.rec with
  | infty => exact ⟨1, one_smul _ _⟩
  | coe a =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -a] (by simp), ?_⟩
    rw [smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]

section Surface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {f : Y → OnePoint ℂ}

/-- At a pole a map to the sphere is not ramified exactly when the pole is simple. -/
theorem mapRamification_eq_zero_iff {y : Y} (hf : ContinuousAt f y) (hy : f y = ∞)
    (h : RiemannSurface.order (fun z => coordinate (f z)) y < 0) : mapRamification f y = 0 ↔
      RiemannSurface.order (fun z => coordinate (f z)) y = -1 := by
  refine ⟨fun h0 => ?_, mapRamification_eq_zero hf hy⟩
  have hchart : ∀ q : OnePoint ℂ, q ≠ (0 : ℂ) → chartAt ℂ (f y) q = (coordinate q)⁻¹ := by
    intro q hq
    rw [hy]
    change chartZero (sphereInv q) = _
    induction q using OnePoint.rec with
    | infty => simp
    | coe z => rw [sphereInv_coe_of_ne fun hz => hq (congrArg _ hz), chartZero_coe, coordinate_coe]
  have h0' : f y ≠ (0 : ℂ) := hy.trans_ne (infty_ne_coe 0)
  have hc := (chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)
  rw [ContinuousAt, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)] at hc
  have h1 : RiemannSurface.order (fun z => chartAt ℂ (f y) (f z) - chartAt ℂ (f y) (f y)) y =
      -RiemannSurface.order (fun z => coordinate (f z)) y := by
    rw [RiemannSurface.order, meromorphicOrderAt_congr (f₂ := ((fun z => coordinate (f z)) ∘
      (chartAt ℂ y).symm)⁻¹) (nhdsWithin_le_nhds ?_), meromorphicOrderAt_inv]
    · rfl
    · filter_upwards [hc (hf.preimage_mem_nhds (isOpen_ne.mem_nhds h0'))] with w hw
      rw [comp_apply, hchart _ hw, hchart _ h0', hy, coordinate_infty, inv_zero, sub_zero]
      rfl
  rw [mapRamification, ramification, h1] at h0
  generalize RiemannSurface.order (fun z => coordinate (f z)) y = k at h h0 ⊢
  cases k with
  | top => simp at h
  | coe k =>
    have hk : k < 0 := by exact_mod_cast h
    have h2 : (-k - 1).toNat = 0 := h0
    obtain rfl : k = -1 := by omega
    rfl

variable [CompactSpace Y]

/-- **The fibres with `d` points** of a map of degree `d` are the finite fibres without critical
points. -/
theorem ncard_preimage_eq_iff (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {d : ℕ}
    (hd : {q | (f ⁻¹' {q}).ncard ≠ d}.Finite) {p : OnePoint ℂ} (hp : (f ⁻¹' {p}).Finite) :
    (f ⁻¹' {p}).ncard = d ↔ ∀ x, f x = p → mapRamification f x = 0 := by
  obtain ⟨A, hA⟩ := exists_gl_smul_eq_infty p
  let m : RiemannSurface.Biholomorph (OnePoint ℂ) (OnePoint ℂ) :=
    ⟨MulAction.toPerm A, mdifferentiable_smul A, mdifferentiable_smul A⁻¹⟩
  have hf' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x => A • f x := (mdifferentiable_smul A).comp hf
  have hram : ∀ x, mapRamification (fun x => A • f x) x = mapRamification f x := fun x =>
    mapRamification_comp_left m (Eventually.of_forall hf)
  have hpre : ∀ q, (fun x => A • f x) ⁻¹' {A • q} = f ⁻¹' {q} := fun q =>
    ext fun _ => smul_left_cancel_iff A
  have hd' : {q | ((fun x => A • f x) ⁻¹' {q}).ncard ≠ d}.Finite :=
    (hd.image (A • ·)).subset fun q hq => ⟨A⁻¹ • q, by
      rwa [mem_ofPred_eq, ← hpre, smul_inv_smul], smul_inv_smul A q⟩
  have hfin : ((fun x => A • f x) ⁻¹' {∞}).Finite := by rwa [← hA, hpre]
  have hx : ∀ x, f x = p ↔ A • f x = ∞ := fun x => by rw [← hA, smul_left_cancel_iff]
  rw [← hpre, hA]
  constructor
  · intro h x hxp
    rw [← hram]
    refine mapRamification_eq_zero (hf' x).continuousAt ((hx x).1 hxp)
      (order_coordinate_eq_neg_one hf' (fun h0 => ?_) hd' h ((hx x).1 hxp))
    exact ncard_ne_zero_of_mem (s := (fun x => A • f x) ⁻¹' {∞}) ((hx x).1 hxp) hfin (h.trans h0)
  · intro h
    have h1 := sum_order_coordinate hf' hd' hfin
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) fun x hxi => ?_, Finset.sum_const,
      ← ncard_eq_toFinset_card _ hfin] at h1
    · simpa using h1
    · have hxi := hfin.mem_toFinset.1 hxi
      rw [(mapRamification_eq_zero_iff (hf' x).continuousAt hxi
        (order_coordinate_neg hf' hfin hxi)).1 (by rw [hram]; exact h x ((hx x).2 hxi))]
      rfl

end Surface

/-- Sets with at most `N` points leave neighbourhoods of three points free along an ultrafilter. -/
theorem exists_nhds_disjoint {α : Type*} (u : Ultrafilter α) {B : α → Set (OnePoint ℂ)} {N : ℕ}
    (hB : ∀ a, (B a).Finite ∧ (B a).ncard ≤ N) :
    ∃ (q : Fin 3 → OnePoint ℂ) (V : Fin 3 → Set (OnePoint ℂ)), Injective q ∧
      (∀ i, V i ∈ 𝓝 (q i)) ∧ ∀ᶠ a in u, ∀ i, Disjoint (V i) (B a) := by
  classical
  let p : Fin (N + 3) → OnePoint ℂ := fun k => ((k : ℕ) : ℂ)
  have hp : Injective p := fun k l h => by
    have := OnePoint.coe_injective h
    exact Fin.ext (by exact_mod_cast this)
  obtain ⟨W, hW, hWd⟩ := (finite_range p).t2_separation
  have key : ∀ a, ∃ k : Fin 3 ↪ Fin (N + 3), ∀ i, Disjoint (W (p (k i))) (B a) := by
    intro a
    obtain ⟨hf, hN⟩ := hB a
    -- the neighbourhoods that meet the set
    let S : Finset (Fin (N + 3)) := Finset.univ.filter fun k => ¬ Disjoint (W (p k)) (B a)
    have h1 : S.card ≤ N := by
      rw [ncard_eq_toFinset_card _ hf] at hN
      refine le_trans (Finset.card_le_card_of_forall_subsingleton (fun k b => b ∈ W (p k))
        (fun k hk => ?_) fun b _ k hk l hl => ?_) hN
      · obtain ⟨b, hb, hb'⟩ := not_disjoint_iff.1 (Finset.mem_filter.1 hk).2
        exact ⟨b, hf.mem_toFinset.2 hb', hb⟩
      · by_contra hkl
        exact disjoint_left.1 (hWd (mem_range_self k) (mem_range_self l) (hp.ne hkl)) hk.2 hl.2
    have h2 : 3 ≤ Sᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    refine ⟨(Sᶜ.orderEmbOfCardLe h2).toEmbedding, fun i => ?_⟩
    simpa [S] using Sᶜ.orderEmbOfCardLe_mem h2 i
  obtain ⟨k, hk⟩ : ∃ k : Fin 3 ↪ Fin (N + 3), ∀ᶠ a in u, ∀ i, Disjoint (W (p (k i))) (B a) := by
    by_contra! h
    obtain ⟨a, ha⟩ := (eventually_all.2 h).exists
    obtain ⟨k, hk⟩ := key a
    exact (ha k).elim fun i hi => hi (hk i)
  exact ⟨p ∘ k, W ∘ p ∘ k, hp.comp k.injective, fun i => (hW _).2.mem_nhds (hW _).1, hk⟩

namespace StableMap

variable {g n d : ℕ}

namespace IsFibreMap

variable {C : StableNodalCurve g (n + 3 * d)} {q : Fin 3 → OnePoint ℂ} {φ : C.carrier → OnePoint ℂ}
  (h : IsFibreMap C q φ)
include h

/-- **A value off the branch divisor** is taken at `d` points, and none of them is special. -/
theorem ncard_preimage_of_notMem {i : Fin 3} (hq : q i = ∞) {u : Fin (n + 3 * d) → ℂ}
    (hu : ∀ j, u j = 0 ↔ φ (C.mark j) ≠ ∞) {b : ℂ}
    (hb : b ∉ branchDivisor C (fun _ => Polynomial.X) u fun x => coordinate (φ x)) :
    (φ ⁻¹' {(b : OnePoint ℂ)}).ncard = d ∧
      ∀ x, φ x = b → x ∉ C.branchSet ∧ x ∉ range C.mark := by
  have := C.compactSpace
  have hP := h.hasMarkPoles hq hu
  have hne : ∀ x, φ x = b → φ x ≠ ∞ := fun x hx => hx.trans_ne (coe_ne_infty b)
  have hbx : ∀ x, φ x = b → coordinate (φ x) = b := fun x hx => by rw [hx, coordinate_coe]
  have key : ∀ x, φ x = b →
      RiemannSurface.order (fun y => coordinate (φ y) - coordinate (φ x)) x ≠ ⊤ ∧
        branchWeight C u (fun x => coordinate (φ x)) x = 0 := fun x hx => by
    have h1 : b ∉ componentBranch C u (fun x => coordinate (φ x)) x := fun h' =>
      hb <| Multiset.mem_of_le (HasMarkPoles.componentBranch_le (ConnectedComponents.mk x)) <|
        hP.componentBranch_eq (HasMarkPoles.mem_component_componentPoint x) ▸ h'
    have h2 : RiemannSurface.order (fun y => coordinate (φ y) - coordinate (φ x)) x ≠ ⊤ :=
      fun h' => h1 (hbx x hx ▸ HasMarkPoles.mem_componentBranch_of_eq_top h')
    refine ⟨h2, by_contra fun h3 => h1 ?_⟩
    exact Multiset.mem_of_le (hP.replicate_le_componentBranch h2 mem_connectedComponent)
      (Multiset.mem_replicate.2 ⟨h3, (hbx x hx).symm⟩)
  have hw : ∀ x, φ x = b → x ∉ finiteSpecial C u := fun x hx hs => by
    simpa [branchWeight, hs] using (key x hx).2
  have hP' : ∀ x, φ x = b → x ∉ HasMarkPoles.poles C u := fun x hx hm => by
    obtain ⟨j, hj, rfl⟩ := HasMarkPoles.mem_poles.1 hm
    exact hj ((hu j).2 (hne _ hx))
  have hfin : (φ ⁻¹' {(b : OnePoint ℂ)}).Finite := by
    refine (finite_order_ne_zero (G := fun y => coordinate (φ y) - b) (fun y _ =>
      (order_coordinate h.mdifferentiable y).1.sub (MeromorphicAt.const _ _))
      (isClosed_singleton.preimage h.mdifferentiable.continuous) fun x hx => ?_).subset
      fun x hx => ⟨hx, ?_⟩
    · have h1 := (key x hx).1
      rwa [hbx x hx] at h1
    · have h1 := one_le_order_sub hP.mdifferentiableAt_of_notMem (hP' x hx)
      rw [hbx x hx] at h1
      exact (zero_lt_one.trans_le h1).ne'
  refine ⟨(ncard_preimage_eq_iff h.mdifferentiable h.finite_ncard_ne hfin).2 fun x hx => ?_,
    fun x hx => ⟨fun hs => hw x hx (Or.inl hs), ?_⟩⟩
  · rw [mapRamification_eq (h.mdifferentiable x).continuousAt (hne x hx)]
    exact (Nat.add_eq_zero_iff.1 (key x hx).2).1
  · rintro ⟨j, rfl⟩
    exact hw _ hx (Or.inr ⟨j, (hu j).2 (hne _ hx), rfl⟩)

end IsFibreMap

/-- **The number of values that are not regular** is bounded. -/
theorem ncard_not_isRegularValue_le (f : StableMap g n d) (hd : 0 < d) :
    {q | ¬ f.IsRegularValue q}.ncard + 2 ≤ 2 * g + 2 * (n + 3 * d) := by
  classical
  have hinf : {q | f.IsRegularValue q}.Infinite := fun h => infinite_univ
    ((h.union f.finite_not_isRegularValue).subset fun q _ => em _)
  set E := hinf.natEmbedding
  have hq : Injective fun i : Fin 3 => (E i : OnePoint ℂ) :=
    Subtype.val_injective.comp (E.injective.comp Fin.val_injective)
  obtain ⟨C, hC⟩ := f.exists_isFibreCurve hd hq fun i => (E i).2
  obtain ⟨e, he, hm, h⟩ := hC.exists_isFibreMap
  obtain ⟨A, hA⟩ := exists_gl_smul_eq_infty (E 0 : OnePoint ℂ)
  have hh := h.gl_smul A
  set u : Fin (n + 3 * d) → ℂ := fun j => if A • f.toFun (e.toEquiv (C.mark j)) = ∞ then 1 else 0
    with hu
  have hu' : ∀ j, u j = 0 ↔ A • f.toFun (e.toEquiv (C.mark j)) ≠ ∞ := fun j => by simp [hu]
  set B := branchDivisor C (fun _ => Polynomial.X) u fun x => coordinate (A • f.toFun (e.toEquiv x))
  have h1 : B.card + 2 = 2 * g + (n + 3 * d) + ∑ _j : Fin (n + 3 * d), 1 :=
    (hh.hasMarkPoles (i := 0) hA hu').card_branchDivisor fun j _ => Polynomial.natDegree_X
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  have h2 : ∀ p, ¬ f.IsRegularValue p → (coordinate (A • p) : OnePoint ℂ) = A • p := fun p hp =>
    coe_coordinate fun h' => hp (smul_left_cancel A (h'.trans hA.symm) ▸ (E 0).2)
  have h3 : {q | ¬ f.IsRegularValue q}.ncard ≤ B.toFinset.card := by
    rw [← ncard_coe_finset]
    refine ncard_le_ncard_of_injOn (fun p => coordinate (A • p)) (fun p hp => ?_)
      (fun p hp p' hp' hpp => smul_left_cancel A ?_) B.toFinset.finite_toSet
    · rw [Finset.mem_coe, Multiset.mem_toFinset]
      by_contra hb
      obtain ⟨h4, h5⟩ := hh.ncard_preimage_of_notMem (i := 0) hA hu' hb
      rw [h2 p hp] at h4 h5
      refine hp ⟨?_, disjoint_left.2 fun y hy hs => ?_⟩
      · refine Eq.trans ?_ h4
        rw [← ncard_image_of_injective _ e.toEquiv.symm.injective, Equiv.image_symm_eq_preimage]
        exact congrArg ncard (ext fun x => (smul_left_cancel_iff A).symm)
      · obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
        obtain ⟨h6, h7⟩ := h5 x (congrArg (A • ·) hy)
        rcases hs with hs | ⟨i, hi⟩
        · obtain ⟨z, hz, hxz⟩ := (f.curve.mem_branchSet_iff_exists_pair).1 hs
          obtain ⟨w, hw, rfl⟩ := he.ge hz
          obtain ⟨x', hx', hxx⟩ := Sym2.mem_map.1 hxz
          exact h6 (mem_branchSet_iff.2 ⟨w, hw, e.toEquiv.injective hxx ▸ hx'⟩)
        · exact h7 ⟨_, e.toEquiv.injective ((hm i).trans hi)⟩
    · rw [← h2 p hp, ← h2 p' hp']
      exact congrArg _ hpp
  have h4 := B.toFinset_card_le
  omega

/-- **Common regular values**: along an ultrafilter of stable maps the points near three points of
the sphere are regular values. -/
theorem exists_nhds_isRegularValue (hd : 0 < d) {α : Type*} (u : Ultrafilter α)
    (f : α → StableMap g n d) :
    ∃ (q : Fin 3 → OnePoint ℂ) (V : Fin 3 → Set (OnePoint ℂ)), Injective q ∧
      (∀ i, V i ∈ 𝓝 (q i)) ∧ ∀ᶠ a in u, ∀ i, ∀ p ∈ V i, (f a).IsRegularValue p := by
  obtain ⟨q, V, hq, hV, hu⟩ := exists_nhds_disjoint u (B := fun a => {p | ¬ (f a).IsRegularValue p})
    (N := 2 * g + 2 * (n + 3 * d)) fun a => ⟨(f a).finite_not_isRegularValue,
      le_trans (Nat.le_add_right _ 2) ((f a).ncard_not_isRegularValue_le hd)⟩
  refine ⟨q, V, hq, hV, hu.mono fun a ha i p hp => ?_⟩
  exact not_not.1 (disjoint_left.1 (ha i) hp)

end StableMap

end GromovWitten.FixedMaps
