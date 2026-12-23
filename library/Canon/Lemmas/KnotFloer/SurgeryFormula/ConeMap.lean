/-
Maps between the surgery cones of two knot complexes.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.FlipChange
import Canon.Lemmas.KnotFloer.SurgeryFormula.RegionMaps

/-!
# Maps of surgery cones

Chain maps of all copies of `A⁺` and `B⁺` that commute with the vertical maps, and with the
horizontal maps up to given homotopies, give a chain map of surgery cones.  If such maps go both
ways and their composites on every copy are homotopic to the identities, the cones have isomorphic
homology: the composite differs from the identity, up to a homotopy, by an endomorphism that
carries the source into the target and kills the target, so it squares to zero.

## Main results

* `SurgeryFormula.nonempty_coneHomology_equiv_of_maps`: the homology modules agree.
* `SurgeryFormula.hasRelativelyGradedEquiv_of_maps`: with consecutive labels the pieces agree.
-/

noncomputable section

open Finsupp HeegaardFloer
open scoped Polynomial

namespace KnotFloer.SurgeryFormula

variable {G G' : Type*}

section Lift

variable {C : KnotComplex G} {s : ℤ → ℤ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  (fA : ∀ n, (aComplex C (s n)).Chain →ₗ[ZMod 2] V)
  (fB : ℤ → (bComplex C).Chain →ₗ[ZMod 2] V)

/-- The map out of a cone with given maps on the copies. -/
def coneLift : (ConeBasis C s →₀ ZMod 2) →ₗ[ZMod 2] V :=
  linearCombination (ZMod 2) <| Sum.elim
    (fun p : Σ n : ℤ, regionBasis C.alexander (aRegion (s n)) => fA p.1 (single p.2 1))
    fun p : ℤ × regionBasis C.alexander bRegion => fB p.1 (single p.2 1)

/-- Its value on a copy of `A⁺`. -/
theorem coneLift_inclA (n : ℤ) (v : (aComplex C (s n)).Chain) :
    coneLift fA fB (coneInclA C s n v) = fA n v := by
  suffices h : coneLift fA fB ∘ₗ coneInclA C s n = fA n from LinearMap.congr_fun h v
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp [coneLift, coneInclA]

/-- Its value on a copy of `B⁺`. -/
theorem coneLift_inclB (n : ℤ) (v : (bComplex C).Chain) :
    coneLift fA fB (coneInclB C s n v) = fB n v := by
  suffices h : coneLift fA fB ∘ₗ coneInclB C s n = fB n from LinearMap.congr_fun h v
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp [coneLift, coneInclB]

end Lift

/-- Maps of all copies from the cones of `C` to those of `C'`. -/
structure CopyMaps (C : KnotComplex G) (e : FlipEquivalence C) (C' : KnotComplex G')
    (e' : FlipEquivalence C') (s : ℤ → ℤ) where
  /-- The maps of the copies of `A⁺`. -/
  onA : ∀ n, (aComplex C (s n)).Chain →ₗ[ZMod 2] (aComplex C' (s n)).Chain
  /-- The map of the copies of `B⁺`. -/
  onB : (bComplex C).Chain →ₗ[ZMod 2] (bComplex C').Chain
  /-- The homotopies for the horizontal maps. -/
  corr : ∀ n, (aComplex C (s n)).Chain →ₗ[ZMod 2] (bComplex C').Chain
  /-- On `A⁺` they are chain maps. -/
  isRegionMap_onA : ∀ n, IsRegionMap (aComplex C (s n)) (aComplex C' (s n)) 0 (onA n)
  /-- On `B⁺` it is a chain map. -/
  isRegionMap_onB : IsRegionMap (bComplex C) (bComplex C') 0 onB
  /-- They commute with the vertical maps. -/
  vertical : ∀ n v, (verticalMap C' (s n)).1 (onA n v) = onB ((verticalMap C (s n)).1 v)
  /-- They commute with the horizontal maps up to the homotopies. -/
  horizontal : ∀ n, IsRegionHomotopy (aComplex C (s n)) (bComplex C') (-(2 * s n))
    ((horizontalMap C' (s n) e').1 ∘ₗ onA n) (onB ∘ₗ (horizontalMap C (s n) e).1) (corr n)

namespace CopyMaps

variable {C : KnotComplex G} {e : FlipEquivalence C} {C' : KnotComplex G'}
  {e' : FlipEquivalence C'} {s : ℤ → ℤ} (M : CopyMaps C e C' e' s) (step : ℤ)

/-- The map of cones. -/
def coneMap : (ConeBasis C s →₀ ZMod 2) →ₗ[ZMod 2] (ConeBasis C' s →₀ ZMod 2) :=
  coneLift (fun n => coneInclA C' s n ∘ₗ M.onA n + coneInclB C' s (n + step) ∘ₗ M.corr n)
    fun n => coneInclB C' s n ∘ₗ M.onB

/-- The map of cones on a copy of `A⁺`. -/
theorem coneMap_inclA (n : ℤ) (v : (aComplex C (s n)).Chain) :
    M.coneMap step (coneInclA C s n v) =
      coneInclA C' s n (M.onA n v) + coneInclB C' s (n + step) (M.corr n v) := by
  rw [coneMap, coneLift_inclA]
  rfl

/-- The map of cones on a copy of `B⁺`. -/
theorem coneMap_inclB (n : ℤ) (v : (bComplex C).Chain) :
    M.coneMap step (coneInclB C s n v) = coneInclB C' s n (M.onB v) := by
  rw [coneMap, coneLift_inclB]
  rfl

/-- It commutes with the differentials. -/
theorem coneMap_differential (v : ConeBasis C s →₀ ZMod 2) :
    M.coneMap step (coneDifferential C e s step v) =
      coneDifferential C' e' s step (M.coneMap step v) := by
  refine LinearMap.congr_fun (f := M.coneMap step ∘ₗ coneDifferential C e s step)
    (g := coneDifferential C' e' s step ∘ₗ M.coneMap step)
    (cone_hom_ext C s (fun n v => ?_) fun n v => ?_) v
  · simp only [LinearMap.comp_apply, coneDifferential_inclA, map_add, coneMap_inclA,
      coneMap_inclB, coneDifferential_inclB, (M.isRegionMap_onA n).map_d, M.vertical]
    have key := congrArg (coneInclB C' s (n + step)) ((M.horizontal n).eq v)
    simp only [LinearMap.comp_apply, map_add] at key
    set p := coneInclB C' s (n + step) ((horizontalMap C' (s n) e').1 (M.onA n v))
    set q := coneInclB C' s (n + step) (M.onB ((horizontalMap C (s n) e).1 v))
    set a := coneInclB C' s (n + step) (M.corr n ((aComplex C (s n)).differential v))
    set b := coneInclB C' s (n + step) ((bComplex C').differential (M.corr n v))
    linear_combination (norm := module) key + ZModModule.add_self a - ZModModule.add_self p
  · simp only [LinearMap.comp_apply, coneDifferential_inclB, coneMap_inclB,
      M.isRegionMap_onB.map_d]

/-- It commutes with `U`. -/
theorem coneMap_U (v : ConeBasis C s →₀ ZMod 2) :
    M.coneMap step (coneU C s v) = coneU C' s (M.coneMap step v) := by
  refine LinearMap.congr_fun (f := M.coneMap step ∘ₗ coneU C s) (g := coneU C' s ∘ₗ M.coneMap step)
    (cone_hom_ext C s (fun n v => ?_) fun n v => ?_) v
  · simp only [LinearMap.comp_apply, coneU_inclA, coneMap_inclA, map_add, coneU_inclB,
      (M.isRegionMap_onA n).map_U, (M.horizontal n).map_U]
  · simp only [LinearMap.comp_apply, coneU_inclB, coneMap_inclB, M.isRegionMap_onB.map_U]

/-- With consecutive labels it keeps the grading. -/
theorem isHomogeneous_coneMap :
    IsHomogeneous (coneGrading C s 1) (coneGrading C' s 1) 0 (M.coneMap 1) := by
  classical
  rintro (⟨n, p⟩ | ⟨n, p⟩) r hr
  · rw [show single (Sum.inl ⟨n, p⟩ : ConeBasis C s) (1 : ZMod 2) =
      coneInclA C s n (single p 1) by simp [coneInclA], coneMap_inclA] at hr
    rcases Finset.mem_union.1 (support_add hr) with h | h
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support h)
      have h1 := (M.isRegionMap_onA n).hom p q hq
      simp only [coneGrading, Sum.elim_inl] at h1 ⊢
      omega
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support h)
      have h1 := (M.horizontal n).hom p q hq
      simp only [coneGrading, Sum.elim_inl, Sum.elim_inr, coneShift_succ] at h1 ⊢
      omega
  · rw [show single (Sum.inr (n, p) : ConeBasis C s) (1 : ZMod 2) =
      coneInclB C s n (single p 1) by simp [coneInclB], coneMap_inclB] at hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support hr)
    have h1 := M.isRegionMap_onB.hom p q hq
    simp only [coneGrading, Sum.elim_inr] at h1 ⊢
    omega

/-- Maps that are inverse to each other up to homotopy on every copy compose to a map that
differs from the identity, up to a homotopy, by one of square zero. -/
theorem exists_homotopy_squareZero (M' : CopyMaps C' e' C e s)
    (hA : ∀ n, IsRegionHomotopic (aComplex C (s n)) (aComplex C (s n)) 0
      (M'.onA n ∘ₗ M.onA n) LinearMap.id)
    (hB : IsRegionHomotopic (bComplex C) (bComplex C) 0 (M'.onB ∘ₗ M.onB) LinearMap.id) :
    ∃ H : Module.End (ZMod 2) (ConeBasis C s →₀ ZMod 2),
      (M'.coneMap step ∘ₗ M.coneMap step + LinearMap.id + coneDifferential C e s step ∘ₗ H +
          H ∘ₗ coneDifferential C e s step) ∘ₗ
        (M'.coneMap step ∘ₗ M.coneMap step + LinearMap.id + coneDifferential C e s step ∘ₗ H +
          H ∘ₗ coneDifferential C e s step) = 0 := by
  choose HA hHA using hA
  obtain ⟨HB, hHB⟩ := hB
  refine ⟨coneLift (fun n => coneInclA C s n ∘ₗ HA n) fun n => coneInclB C s n ∘ₗ HB, ?_⟩
  set H := coneLift (fun n => coneInclA C s n ∘ₗ HA n) fun n => coneInclB C s n ∘ₗ HB with hH
  set N := M'.coneMap step ∘ₗ M.coneMap step + LinearMap.id + coneDifferential C e s step ∘ₗ H +
    H ∘ₗ coneDifferential C e s step with hN
  have hHa : ∀ n v, H (coneInclA C s n v) = coneInclA C s n (HA n v) := fun n v => by
    rw [hH, coneLift_inclA]
    rfl
  have hHb : ∀ n v, H (coneInclB C s n v) = coneInclB C s n (HB v) := fun n v => by
    rw [hH, coneLift_inclB]
    rfl
  have hNb : ∀ n v, N (coneInclB C s n v) = 0 := fun n v => by
    have key := congrArg (coneInclB C s n) (hHB.eq v)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at key
    simp only [hN, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, coneMap_inclB,
      hHb, coneDifferential_inclB]
    linear_combination (norm := module) key + ZModModule.add_self
      (coneInclB C s n (HB ((bComplex C).differential v)) +
        coneInclB C s n ((bComplex C).differential (HB v)))
  have hNa : ∀ n v, ∃ a b, N (coneInclA C s n v) =
      coneInclB C s n a + coneInclB C s (n + step) b := fun n v => by
    refine ⟨(verticalMap C (s n)).1 (HA n v) + HB ((verticalMap C (s n)).1 v),
      M'.corr n (M.onA n v) + M'.onB (M.corr n v) + (horizontalMap C (s n) e).1 (HA n v) +
        HB ((horizontalMap C (s n) e).1 v), ?_⟩
    have key := congrArg (coneInclA C s n) ((hHA n).eq v)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at key
    simp only [hN, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, coneMap_inclA,
      map_add, coneMap_inclB, hHa, hHb, coneDifferential_inclA]
    linear_combination (norm := module) key + ZModModule.add_self
      (coneInclA C s n (HA n ((aComplex C (s n)).differential v)) +
        coneInclA C s n ((aComplex C (s n)).differential (HA n v)))
  refine cone_hom_ext C s (fun n v => ?_) fun n v => ?_
  · obtain ⟨a, b, hab⟩ := hNa n v
    rw [LinearMap.comp_apply, hab, map_add, hNb, hNb, add_zero, LinearMap.zero_apply]
  · rw [LinearMap.comp_apply, hNb, map_zero, LinearMap.zero_apply]

end CopyMaps

/-- A chain map with a map back whose two composites differ from the identities, up to homotopy,
by maps of square zero is bijective on homology. -/
theorem bijective_homology_of_squareZero {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] {d H : Module.End (ZMod 2) V}
    {d' H' : Module.End (ZMod 2) W} {Φ : V →ₗ[ZMod 2] W} {Ψ : W →ₗ[ZMod 2] V}
    (hΦ : ∀ v, Φ (d v) = d' (Φ v)) (hΨ : ∀ w, Ψ (d' w) = d (Ψ w))
    (hd : ∀ v, d (d v) = 0) (hd' : ∀ w, d' (d' w) = 0)
    (hN : (Ψ ∘ₗ Φ + LinearMap.id + d ∘ₗ H + H ∘ₗ d) ∘ₗ
      (Ψ ∘ₗ Φ + LinearMap.id + d ∘ₗ H + H ∘ₗ d) = 0)
    (hN' : (Φ ∘ₗ Ψ + LinearMap.id + d' ∘ₗ H' + H' ∘ₗ d') ∘ₗ
      (Φ ∘ₗ Ψ + LinearMap.id + d' ∘ₗ H' + H' ∘ₗ d') = 0) :
    (∀ v, d v = 0 → Φ v ∈ LinearMap.range d' → v ∈ LinearMap.range d) ∧
      ∀ w, d' w = 0 → ∃ v, d v = 0 ∧ Φ v - w ∈ LinearMap.range d' := by
  set N := Ψ ∘ₗ Φ + LinearMap.id + d ∘ₗ H + H ∘ₗ d with hNdef
  set N' := Φ ∘ₗ Ψ + LinearMap.id + d' ∘ₗ H' + H' ∘ₗ d' with hNdef'
  have hNd : ∀ v, N (d v) = d (N v) := fun v => by
    simp only [hNdef, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add, hΦ,
      hΨ, hd, map_zero, add_zero]
  have hNd' : ∀ w, N' (d' w) = d' (N' w) := fun w => by
    simp only [hNdef', LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add, hΦ,
      hΨ, hd', map_zero, add_zero]
  refine ⟨fun v hv ⟨w, hw⟩ => ?_, fun w hw => ?_⟩
  · have h1 : v = N v + d (Ψ w + H v) := by
      simp only [hNdef, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hv, map_zero,
        add_zero, map_add, ← hΨ, hw]
      linear_combination (norm := module) -ZModModule.add_self (Ψ (Φ v) + d (H v))
    have h2 : N v = d (N (Ψ w + H v)) := by
      conv_lhs => rw [h1]
      rw [map_add, ← LinearMap.comp_apply N N, hN, LinearMap.zero_apply, zero_add, hNd]
    exact ⟨N (Ψ w + H v) + (Ψ w + H v), by rw [map_add, ← h2, ← h1]⟩
  · have hw' : d' (w + N' w) = 0 := by rw [map_add, hw, ← hNd', hw, map_zero, add_zero]
    refine ⟨Ψ (w + N' w), by rw [← hΨ, hw', map_zero], H' (w + N' w), ?_⟩
    have e : N' (w + N' w) = N' w := by
      rw [map_add, ← LinearMap.comp_apply N' N', hN', LinearMap.zero_apply, add_zero]
    nth_rw 1 [hNdef'] at e
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hw', map_zero,
      add_zero] at e
    rw [ZModModule.sub_eq_add]
    linear_combination (norm := module) e - ZModModule.add_self (Φ (Ψ (w + N' w)) + w)

section Equiv

variable {C : KnotComplex G} {e : FlipEquivalence C} {C' : KnotComplex G'}
  {e' : FlipEquivalence C'} {s : ℤ → ℤ} (M : CopyMaps C e C' e' s) (M' : CopyMaps C' e' C e s)
  (hA : ∀ n, IsRegionHomotopic (aComplex C (s n)) (aComplex C (s n)) 0
    (M'.onA n ∘ₗ M.onA n) LinearMap.id)
  (hB : IsRegionHomotopic (bComplex C) (bComplex C) 0 (M'.onB ∘ₗ M.onB) LinearMap.id)
  (hA' : ∀ n, IsRegionHomotopic (aComplex C' (s n)) (aComplex C' (s n)) 0
    (M.onA n ∘ₗ M'.onA n) LinearMap.id)
  (hB' : IsRegionHomotopic (bComplex C') (bComplex C') 0 (M.onB ∘ₗ M'.onB) LinearMap.id)

include hA hB hA' hB'

/-- Copy maps inverse up to homotopy give an isomorphism of the homology of cones. -/
theorem nonempty_coneHomology_equiv_of_maps (step : ℤ) :
    Nonempty (coneHomology C e s step ≃ₗ[(ZMod 2)[X]] coneHomology C' e' s step) := by
  obtain ⟨H, hH⟩ := M.exists_homotopy_squareZero step M' hA hB
  obtain ⟨H', hH'⟩ := M'.exists_homotopy_squareZero step M hA' hB'
  obtain ⟨hinj, hsurj⟩ := bijective_homology_of_squareZero (M.coneMap_differential step)
    (M'.coneMap_differential step) (coneDifferential_coneDifferential C e s step)
    (coneDifferential_coneDifferential C' e' s step) hH hH'
  obtain ⟨Ψ, -⟩ := exists_linearEquiv_of_quasiIso
    (commute_coneU_coneDifferential C e s step) (commute_coneU_coneDifferential C' e' s step)
    (M.coneMap step) (M.coneMap_differential step) (M.coneMap_U step) hinj hsurj
  exact ⟨Ψ⟩

/-- With consecutive labels the isomorphism keeps the relative grading. -/
theorem hasRelativelyGradedEquiv_of_maps :
    HasRelativelyGradedEquiv (R := ZMod 2) (coneHomologyDegree C e s 1)
      (coneHomologyDegree C' e' s 1) := by
  obtain ⟨H, hH⟩ := M.exists_homotopy_squareZero 1 M' hA hB
  obtain ⟨H', hH'⟩ := M'.exists_homotopy_squareZero 1 M hA' hB'
  obtain ⟨hinj, hsurj⟩ := bijective_homology_of_squareZero (M.coneMap_differential 1)
    (M'.coneMap_differential 1) (coneDifferential_coneDifferential C e s 1)
    (coneDifferential_coneDifferential C' e' s 1) hH hH'
  exact hasRelativelyGradedEquiv_of_quasiIso
    (commute_coneU_coneDifferential C e s 1) (commute_coneU_coneDifferential C' e' s 1)
    (isHomogeneous_coneDifferential_flip e s) (isHomogeneous_coneDifferential_flip e' s)
    (M.coneMap 1) (M.coneMap_differential 1) (M.coneMap_U 1) M.isHomogeneous_coneMap hinj hsurj

end Equiv

end KnotFloer.SurgeryFormula

end
