/-
Homology of disjoint unions, and systems that are compared by units.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.HandleTorus

/-!
# Disjoint unions and comparisons by units

The homology of a disjoint union with coefficients in a system of rank one is spanned by that of the
pieces.  Two systems on a space that are compared by units at the points have the same homology.  So
a system that is pulled back along a null-homotopic map behaves like a constant one, and a map that
is homotopic to an isomorphism on homology is one.

## Main results

* `HandleCalculus.Gompf.iSup_range_pushHomology_pieceMap`: disjoint unions.
* `HandleCalculus.Gompf.pushHomology_bijective_of_homotopic`: homotopic maps.
* `HandleCalculus.Gompf.iSup_range_pushHomology_of_nullhomotopic`: maps that span the homology.
-/

open Canon Canon.EdgeTwist Set Function Topology Finsupp Filter

noncomputable section

namespace HandleCalculus.Gompf

section Sigma

variable {ι : Type} {F : ι → Type} [∀ s, TopologicalSpace (F s)] {R : Type} [CommRing R] {k : ℕ}

/-- The inclusion of a piece of a disjoint union. -/
def pieceMap (s : ι) : C(F s, Σ s, F s) := ⟨Sigma.mk s, continuous_sigmaMk⟩

/-- A chain of a disjoint union is a sum of chains of the pieces. -/
theorem exists_eq_sum_pieceMap (c : TwistedChains (Σ s, F s) R k) :
    ∃ (T : Finset ι) (d : ∀ s, TwistedChains (F s) R k),
      c = ∑ s ∈ T, pushTwisted R (pieceMap s) k (d s) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨∅, 0, by simp⟩
  | add a b ha hb =>
    obtain ⟨T, d, rfl⟩ := ha
    obtain ⟨T', d', rfl⟩ := hb
    refine ⟨T ∪ T', fun s => (if s ∈ T then d s else 0) + if s ∈ T' then d' s else 0, ?_⟩
    simp only [map_add, Finset.sum_add_distrib, apply_ite (pushTwisted R (pieceMap _) k), map_zero]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem]
    simp
  | single σ a =>
    obtain ⟨s, τ, hτ⟩ : ∃ s, ∃ τ : SingularSimplex (F s) k, (pieceMap s).comp τ = σ := by
      obtain ⟨s, g, hg, h⟩ := σ.continuous.exists_lift_sigma
      exact ⟨s, ⟨g, hg⟩, ContinuousMap.ext fun t => (congrFun h t).symm⟩
    refine ⟨{s}, Pi.single s (single τ a), ?_⟩
    rw [Finset.sum_singleton, Pi.single_eq_same, pushTwisted_single, hτ]

/-- The pieces of a chain of a disjoint union are determined by the chain. -/
theorem eq_zero_of_sum_pieceMap_eq_zero {T : Finset ι} {d : ∀ s, TwistedChains (F s) R k}
    (h : ∑ s ∈ T, pushTwisted R (pieceMap s) k (d s) = 0) {s : ι} (hs : s ∈ T) : d s = 0 := by
  have hi : Injective fun σ : SingularSimplex (F s) k => (pieceMap s).comp σ := fun σ τ hστ =>
    ContinuousMap.ext fun t => sigma_mk_injective (DFunLike.congr_fun hστ t)
  refine Finsupp.ext fun σ => ?_
  have h1 := DFunLike.congr_fun h ((pieceMap s).comp σ)
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem s hs fun s' _ hs' => ?_] at h1
  · exact (Finsupp.mapDomain_apply hi (d s) σ).symm.trans h1
  · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨τ, hτ⟩
    exact hs' (congrArg Sigma.fst (DFunLike.congr_fun hτ (simplexVertex 0)))

/-- **The homology of a disjoint union** is spanned by that of the pieces. -/
theorem iSup_range_pushHomology_pieceMap (ζ : EdgeTwist (Σ s, F s) R) (k : ℕ) :
    ⨆ s, LinearMap.range (ζ.pushHomology (pieceMap s) k) = ⊤ := by
  classical
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨⟨c, hc⟩, rfl⟩ := relClass_surjective x
  obtain ⟨T, d, rfl⟩ := exists_eq_sum_pieceMap c
  have hd : ∀ s ∈ T, d s ∈ relCycles (ζ.comap (pieceMap s)).boundary (twistedWithin R univ)
      (fun _ => ⊥) k := fun s hs => by
    obtain _ | k := k
    · exact twistedWithin_univ (R := R).ge trivial
    · refine ⟨twistedWithin_univ (R := R).ge trivial, (Submodule.mem_bot R).2 <|
        eq_zero_of_sum_pieceMap_eq_zero (d := fun s => (ζ.comap (pieceMap s)).boundary k (d s))
          (Eq.trans ?_ ((Submodule.mem_bot R).1 hc.2)) hs⟩
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => ζ.boundary_pushTwisted (pieceMap s) (d s)
  have hm : ∀ s : T, pushTwisted R (pieceMap s.1) k (d s) ∈ relCycles ζ.boundary
      (twistedWithin R univ) (fun _ => ⊥) k := fun s =>
      mapsTo_relCycles (pushTwisted R (pieceMap s.1))
        (fun _ _ hc => pushTwisted_mem_within _ (mapsTo_univ _ _) hc)
        (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _)
        (fun _ => ζ.boundary_pushTwisted _) (hd s s.2)
  have h : (⟨_, hc⟩ : relCycles ζ.boundary (twistedWithin R univ) (fun _ => ⊥) k) =
      ∑ s : T, ⟨_, hm s⟩ := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (Finset.sum_coe_sort T fun s => pushTwisted R (pieceMap s) k (d s)).symm
  rw [h, map_sum]
  exact sum_mem fun s _ => Submodule.mem_iSup_of_mem s.1 ⟨relClass _ _ _ k ⟨d s, hd s s.2⟩, rfl⟩

end Sigma

/-- Maps that span the homology of a space span its image. -/
theorem range_pushHomology_le_iSup {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {R : Type}
    [CommRing R] {k : ℕ} (θ : EdgeTwist Z R) (g : C(Y, Z)) {ι : Type*} {A : ι → Type}
    [∀ j, TopologicalSpace (A j)] {c : ∀ j, C(A j, Y)}
    (h : ⨆ j, LinearMap.range ((θ.comap g).pushHomology (c j) k) = ⊤) :
    LinearMap.range (θ.pushHomology g k) ≤
      ⨆ j, LinearMap.range (θ.pushHomology (g.comp (c j)) k) := by
  rw [← Submodule.map_top, ← h, Submodule.map_iSup]
  refine iSup_mono fun i => ?_
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact ⟨z, θ.pushHomology_comp g (c i) z⟩

section Potential

variable {A X Y : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y] {R : Type}
  [CommRing R] {k : ℕ}

/-- The comparison of two systems on a space by units. -/
def unitMap {θ θ' : EdgeTwist X R} (u : X → Rˣ)
    (hu : ∀ e, θ.val e * u (e (simplexVertex 1)) = u (e (simplexVertex 0)) * θ'.val e) :
    SystemMap θ θ' (RingHom.id R) := ⟨ContinuousMap.id X, u, hu⟩

/-- Inverse units give the inverse comparison. -/
theorem homology_unitMap_unitMap {θ θ' : EdgeTwist X R} {u v : X → Rˣ}
    (hu : ∀ e, θ.val e * u (e (simplexVertex 1)) = u (e (simplexVertex 0)) * θ'.val e)
    (hv : ∀ e, θ'.val e * v (e (simplexVertex 1)) = v (e (simplexVertex 0)) * θ.val e)
    (h : ∀ x, v x * u x = 1) (x : θ'.Homology univ k) :
    (unitMap u hu).homology k ((unitMap v hv).homology k x) = x := by
  obtain ⟨z, rfl⟩ := relClass_surjective x
  refine congrArg (relClass _ _ _ k) (Subtype.ext ?_)
  change (unitMap u hu).chainMap k ((unitMap v hv).chainMap k z.1) = z.1
  induction z.1 using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [SystemMap.chainMap_single, SystemMap.chainMap_single]
    refine congrArg (single σ) ((mul_assoc _ _ _).trans ?_)
    exact (congrArg (a * ·) (congrArg Units.val (h (σ (simplexVertex 0))))).trans (mul_one a)

/-- The inverse units. -/
theorem mul_inv_unit {θ θ' : EdgeTwist X R} {u : X → Rˣ}
    (hu : ∀ e, θ.val e * u (e (simplexVertex 1)) = u (e (simplexVertex 0)) * θ'.val e)
    (e : SingularSimplex X 1) :
    θ'.val e * (u (e (simplexVertex 1)))⁻¹ = (u (e (simplexVertex 0)))⁻¹ * θ.val e := by
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, hu, inv_mul_cancel_left]

/-- Systems that are compared by units have the same homology. -/
theorem homology_unitMap_bijective {θ θ' : EdgeTwist X R} {u : X → Rˣ}
    (hu : ∀ e, θ.val e * u (e (simplexVertex 1)) = u (e (simplexVertex 0)) * θ'.val e) (k : ℕ) :
    Bijective ((unitMap u hu).homology k) :=
  bijective_iff_has_inverse.2 ⟨(unitMap (fun x => (u x)⁻¹) (mul_inv_unit hu)).homology k,
    homology_unitMap_unitMap _ hu fun x => mul_inv_cancel (u x),
    homology_unitMap_unitMap hu _ fun x => inv_mul_cancel (u x)⟩

/-- If two systems are compared by units, then maps whose images span the homology for one of them
do so for the other. -/
theorem iSup_range_pushHomology_congr {θ θ' : EdgeTwist X R} {u : X → Rˣ}
    (hu : ∀ e, θ.val e * u (e (simplexVertex 1)) = u (e (simplexVertex 0)) * θ'.val e)
    {ι : Type*} {A : ι → Type} [∀ j, TopologicalSpace (A j)] {c : ∀ j, C(A j, X)}
    (h : ⨆ j, LinearMap.range (θ.pushHomology (c j) k) = ⊤) :
    ⨆ j, LinearMap.range (θ'.pushHomology (c j) k) = ⊤ := by
  rw [eq_top_iff, ← LinearMap.range_eq_top.2 (homology_unitMap_bijective hu k).2,
    ← Submodule.map_top, ← h, Submodule.map_iSup]
  refine iSup_mono fun j => ?_
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  refine ⟨(unitMap (θ := θ.comap (c j)) (θ' := θ'.comap (c j)) (fun x => u (c j x)) fun e =>
    hu ((c j).comp e)).homology k z, ?_⟩
  obtain ⟨z, rfl⟩ := relClass_surjective z
  refine congrArg (relClass _ _ _ k) (Subtype.ext ?_)
  change pushTwisted R (c j) k (SystemMap.chainMap _ k z.1) =
    SystemMap.chainMap _ k (pushTwisted R (c j) k z.1)
  induction z.1 using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [SystemMap.chainMap_single, pushTwisted_single, pushTwisted_single,
      SystemMap.chainMap_single]
    rfl

/-- **Homotopic maps** are isomorphisms on homology at the same time. -/
theorem pushHomology_bijective_of_homotopic (η : EdgeTwist Y R) {f g : C(X, Y)} (h : f.Homotopic g)
    (hf : Bijective (η.pushHomology f k)) : Bijective (η.pushHomology g k) := by
  obtain ⟨K, rfl, rfl⟩ : ∃ K : C(unitInterval × X, Y), K.curry 0 = f ∧ K.curry 1 = g := by
    obtain ⟨K⟩ := h
    exact ⟨K.toContinuousMap, ContinuousMap.ext K.apply_zero, ContinuousMap.ext K.apply_one⟩
  refine (Bijective.of_comp_iff _ (homology_unitMap_bijective (θ := η.comap (K.curry 0))
    (θ' := η.comap (K.curry 1)) (u := fun x => η.val (trackSimplex K x))
    (η.val_mul_track K) k)).1 ?_
  exact (congrArg Bijective (funext (η.pushHomology_trackMap K))).mpr hf

/-- A system that is pulled back along a null-homotopic map is constant up to units, so maps whose
images span the homology with constant coefficients span that of the system. -/
theorem iSup_range_pushHomology_of_nullhomotopic (η : EdgeTwist Y R) {g : C(X, Y)}
    (hg : g.Nullhomotopic) {ι : Type*} {A : ι → Type} [∀ j, TopologicalSpace (A j)]
    {c : ∀ j, C(A j, X)}
    (h : ⨆ j, LinearMap.range ((EdgeTwist.trivial X R).pushHomology (c j) k) = ⊤) :
    ⨆ j, LinearMap.range ((η.comap g).pushHomology (c j) k) = ⊤ := by
  obtain ⟨y, hy⟩ := hg
  obtain ⟨K⟩ := hy.symm
  refine iSup_range_pushHomology_congr (u := fun x => η.val (trackSimplex K.toContinuousMap x))
    (fun e => ?_) h
  have h1 := η.val_mul_track K.toContinuousMap e
  rw [show K.toContinuousMap.curry 0 = ContinuousMap.const X y from ContinuousMap.ext K.apply_zero,
    show K.toContinuousMap.curry 1 = g from ContinuousMap.ext K.apply_one] at h1
  exact (congrArg (· * _) (η.val_const y).symm).trans h1

end Potential

end HandleCalculus.Gompf
