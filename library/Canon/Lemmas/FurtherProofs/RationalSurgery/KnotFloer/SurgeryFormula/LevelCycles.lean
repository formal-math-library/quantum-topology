/-
Cycles of bounded level on which the two maps of a label see the sphere.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Truncated
import Canon.Lemmas.KnotFloer.SurgeryFormula.RegionMaps
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.ClassFar

/-!
# Cycles seen by the two maps of a label

`U ^ r` from `B⁺` to itself factors through `vₛ` when `r` is at least every `A - s`, and `U ^ r`
from `C{j ≥ 0}` to itself through `U ^ s` on `A⁺ₛ` when it is at least every `s - A`.  So, if the
towers have the classes of the sphere, `A⁺ₛ` has a cycle killed by `U ^ (r + 1)` that `vₛ`, or
`hₛ`, sends to no boundary, of degree `0`, or `2 s`.  A class map of a label that is bijective
onto the hook moves it to the levels below `r + 1` of the label, and a map bijective on hat
homology to those of another complex.

## Main results

* `KnotFloer.SurgeryFormula.exists_cycle_verticalMap`, `exists_cycle_horizontalMap`: the cycles
  of `A⁺ₛ`.
* `KnotFloer.SurgeryFormula.exists_cycle_first`, `exists_cycle_second`: those of a label.
* `KnotFloer.SurgeryFormula.exists_cycle_of_isHatBijective`: pulled back by a map.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {G : Type*} (C : KnotComplex G)

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- Powers of `U` compose. -/
theorem infinityShift_comp_infinityShift (a b : ℤ) :
    infinityShift G a ∘ₗ infinityShift G b = infinityShift G (a + b) :=
  lhom_ext_one fun p => by simp [infinityShift, sub_sub, add_comm a b]

/-- The powers of the variable of a region closed upwards are shifts. -/
theorem pow_regionShift {S : Set (ℤ × ℤ)} (hS : IsUpperSet S) (r : ℕ) :
    regionShift C 1 S S ^ r = regionShift C r S S := by
  induction r with
  | zero =>
    rw [pow_zero, regionShift,
      show infinityShift G ((0 : ℕ) : ℤ) = LinearMap.id from
        lhom_ext_one fun p => by simp [infinityShift], block_id]
    rfl
  | succ r ih =>
    rw [pow_succ', ih, Module.End.mul_eq_comp, block_comp (regionShift_closed (sub_one_mem hS) _),
      infinityShift_comp_infinityShift, Nat.cast_succ, add_comm (1 : ℤ)]

/-- A shift that lets nothing from outside a region into another is a graded chain map. -/
theorem isGradedChainMap_regionShift {S T : Set (ℤ × ℤ)} (hS : IsUpperSet S) (hT : IsUpperSet T)
    {r : ℤ} (h : ∀ q ∉ regionBasis C.alexander S, ∀ p ∈ regionBasis C.alexander T,
      infinityShift G r (single q 1) p = 0) :
    IsGradedChainMap (KnotFloer.region C S hS.ordConnected) (KnotFloer.region C T
        hT.ordConnected) (-(2 * r))
      (regionShift C r S T) := by
  refine C.isGradedChainMap_projection (u := infinityShift G r) hS hT h (fun v => ?_) (fun v => ?_)
    fun p q hq => ?_
  · exact LinearMap.congr_fun (C.infinityShift_comp_infinityDifferential r) v
  · exact LinearMap.congr_fun (((infinityShift_comp_infinityShift r 1).trans
      (by rw [add_comm])).trans
      (infinityShift_comp_infinityShift 1 r).symm) v
  · simp only [infinityShift, lmapDomain_apply, mapDomain_single] at hq
    rw [Finset.mem_singleton.1 (support_single_subset hq)]
    simp only [infinityGrading]
    ring

/-- A map that commutes with `U` commutes with its powers. -/
private theorem map_pow {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W]
    [Module (ZMod 2) W] {U : Module.End (ZMod 2) V} {U' : Module.End (ZMod 2) W}
    {f : V →ₗ[ZMod 2] W} (h : ∀ v, f (U v) = U' (f v)) (n : ℕ) (v : V) :
    f ((U ^ n) v) = (U' ^ n) (f v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]

variable {C}

/-- The power `r` of `U` brings the `r`-th cycle of a sphere back to the class. -/
private theorem pow_seq {B : Type*} {T : Tower B} {c : B →₀ ZMod 2} {sq : ℕ → B →₀ ZMod 2}
    (h₀ : sq 0 = c) (hU : ∀ k, T.U (sq (k + 1)) = sq k) (r : ℕ) : (T.U ^ r) (sq r) = c := by
  induction r with
  | zero => exact h₀
  | succ r ih => rw [pow_succ, Module.End.mul_apply, hU, ih]

/-- **The cycle seen by `vₛ`.** -/
theorem exists_cycle_verticalMap {cl : (bComplex C).Chain} (hcl : (columnTower C).IsSphereClass cl)
    {s : ℤ} {r : ℕ} (hr : ∀ v, C.alexander v - s ≤ r) :
    ∃ u : (aComplex C s).Chain, (aComplex C s).differential u = 0 ∧
      ((aComplex C s).U ^ (r + 1)) u = 0 ∧
      u ∈ supported (ZMod 2) (ZMod 2) {p | (aComplex C s).grading p = 0} ∧
      ∀ w, (bComplex C).differential w ≠ (verticalMap C s).1 u := by
  obtain ⟨sq, h₀, hU, hd, hdeg⟩ := hcl.exists_seq
  have hclosed : ∀ q ∉ regionBasis C.alexander bRegion, ∀ p ∈ regionBasis C.alexander (aRegion s),
      infinityShift G r (single q 1) p = 0 := by
    intro q hq p hp
    by_contra hne
    simp only [infinityShift, lmapDomain_apply, mapDomain_single] at hne
    obtain rfl := (single_apply_ne_zero.1 hne).1
    have := hr q.1
    simp only [regionBasis, aRegion, bRegion, Set.mem_ofPred_eq] at hp hq
    omega
  set P := regionShift C r bRegion (aRegion s)
  have hP : IsGradedChainMap (bComplex C) (aComplex C s) (-(2 * r)) P :=
    isGradedChainMap_regionShift C isUpperSet_bRegion (isUpperSet_aRegion s) hclosed
  have hc : (verticalMap C s).1 ∘ₗ P = (bComplex C).U ^ r := by
    refine Eq.trans ?_ (pow_regionShift C isUpperSet_bRegion r).symm
    rw [verticalMap_eq_regionShift, block_comp (regionShift_closed (fun i j h => ?_) _),
      infinityShift_comp_infinityShift, zero_add]
    simp only [sub_zero, aRegion, bRegion, Set.mem_ofPred_eq] at h ⊢
    omega
  refine ⟨P (sq r), ?_, ?_, ?_, fun w => ?_⟩
  · rw [← LinearMap.comp_apply, ← hP.1, LinearMap.comp_apply]
    exact (congrArg P (hd r)).trans (map_zero _)
  · have hp : P (((bComplex C).U ^ (r + 1)) (sq r)) = ((aComplex C s).U ^ (r + 1)) (P (sq r)) :=
      map_pow (U := (bComplex C).U) (U' := (aComplex C s).U)
        (fun v => LinearMap.congr_fun hP.2.1 v) _ _
    rw [← hp, pow_succ', Module.End.mul_apply]
    have hq : ((bComplex C).U ^ r) (sq r) = cl := pow_seq h₀ hU r
    rw [hq]
    exact (congrArg P hcl.U_eq).trans (map_zero _)
  · have := apply_mem_supported hP.2.2 (hdeg r)
    rwa [show (2 : ℤ) * r + -(2 * r) = 0 by ring] at this
  · rw [show (verticalMap C s).1 (P (sq r)) = cl from
      (LinearMap.congr_fun hc (sq r)).trans (pow_seq h₀ hU r)]
    exact hcl.ne_boundary w

/-- **The cycle seen by `hₛ`.** -/
theorem exists_cycle_horizontalMap (hC : HasFlipEquivalence C) {cl : (bComplex C).Chain}
    (hcl : (columnTower C).IsSphereClass cl) {cl' : (bComplex' C).Chain}
    (hcl' : (rowTower C).IsSphereClass cl') {s : ℤ} {r : ℕ}
    (hr : ∀ v, s - C.alexander v ≤ r) :
    ∃ u : (aComplex C s).Chain, (aComplex C s).differential u = 0 ∧
      ((aComplex C s).U ^ (r + 1)) u = 0 ∧
      u ∈ supported (ZMod 2) (ZMod 2) {p | (aComplex C s).grading p = 2 * s} ∧
      ∀ w, (bComplex C).differential w ≠ (horizontalMap C s hC).1 u := by
  obtain ⟨sq, h₀, hU, hd, hdeg⟩ := hcl'.exists_seq
  have hclosed : ∀ q ∉ regionBasis C.alexander bRegion', ∀ p ∈ regionBasis C.alexander (aRegion s),
      infinityShift G ((r : ℤ) - s) (single q 1) p = 0 := by
    intro q hq p hp
    by_contra hne
    simp only [infinityShift, lmapDomain_apply, mapDomain_single] at hne
    obtain rfl := (single_apply_ne_zero.1 hne).1
    have := hr q.1
    simp only [regionBasis, aRegion, bRegion', Set.mem_ofPred_eq] at hp hq
    omega
  set P := regionShift C ((r : ℤ) - s) bRegion' (aRegion s)
  have hP : IsGradedChainMap (bComplex' C) (aComplex C s) (-(2 * ((r : ℤ) - s))) P :=
    isGradedChainMap_regionShift C isUpperSet_bRegion' (isUpperSet_aRegion s) hclosed
  have hc : regionShift C s (aRegion s) bRegion' ∘ₗ P = (bComplex' C).U ^ r := by
    refine Eq.trans ?_ (pow_regionShift C isUpperSet_bRegion' r).symm
    rw [block_comp (regionShift_closed (fun i j h => ?_) _), infinityShift_comp_infinityShift,
      add_sub_cancel]
    simp only [aRegion, bRegion', Set.mem_ofPred_eq] at h ⊢
    omega
  refine ⟨P (sq r), ?_, ?_, ?_, fun w hw => ?_⟩
  · rw [← LinearMap.comp_apply, ← hP.1, LinearMap.comp_apply]
    exact (congrArg P (hd r)).trans (map_zero _)
  · have hp : P (((bComplex' C).U ^ (r + 1)) (sq r)) = ((aComplex C s).U ^ (r + 1)) (P (sq r)) :=
      map_pow (U := (bComplex' C).U) (U' := (aComplex C s).U)
        (fun v => LinearMap.congr_fun hP.2.1 v) _ _
    rw [← hp, pow_succ', Module.End.mul_apply]
    have hq : ((bComplex' C).U ^ r) (sq r) = cl' := pow_seq h₀ hU r
    rw [hq]
    exact (congrArg P hcl'.U_eq).trans (map_zero _)
  · have := apply_mem_supported hP.2.2 (hdeg r)
    rwa [show (2 : ℤ) * r + -(2 * ((r : ℤ) - s)) = 2 * s by ring] at this
  · obtain ⟨he, e', he', -, h⟩ := (flipEquivalence C hC).2.1
    obtain ⟨v, -, hv⟩ := Tower.isSphereClass_eq hcl' hcl (towerMap_of_isGradedChainMap he)
      ⟨LinearMap.congr_fun he'.1, LinearMap.congr_fun he'.2.1, he'.2.2⟩ h
    have hu : (horizontalMap C s hC).1 (P (sq r)) = (flipEquivalence C hC).1 cl' :=
      congrArg (flipEquivalence C hC).1
        ((LinearMap.congr_fun hc (sq r)).trans (pow_seq h₀ hU r))
    refine hcl.ne_boundary (w + v) ?_
    rw [map_add, ← hv, show (columnTower C).d w = (flipEquivalence C hC).1 cl' from hw.trans hu,
      ← add_assoc, ZModModule.add_self, zero_add]

section Label

variable {X G₀ : Type*} [Finite X] [Finite G₀] {e₀ : G₀ ≃ G} {s : ℤ}
  {f : (X →₀ FU) →ₗ[FU] (G →₀ FU)} {δ : (X →₀ FU) →ₗ[FU] (X →₀ FU)}
  {c : X → X → ℤ → ZMod 2} {c₀ : G₀ → G₀ → ℤ → ZMod 2}
  (hneg : ∀ x y j, j < 0 → c x y j = 0) (hneg₀ : ∀ x y j, j < 0 → c₀ x y j = 0)
  (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
  (hf : HasLevelLE f C.alexander s) (hhook : Function.Bijective (hookPart f C.alexander s))
  (hδ : ∀ x y (j : ℕ), c x y j = (δ (single x 1) y).coeff (single 0 j))
  (hfd : f ∘ₗ δ = C.differential ∘ₗ f) {gr : X → ℤ} {e : ℤ}
  (hdeg : ∀ x v, ∀ μ ∈ (f (single x 1) v).support, C.maslov v - 2 * (μ 0 : ℤ) = gr x + e)

include hneg hneg₀ hc₀ hf hhook hδ hfd hdeg

/-- A cycle of `A⁺ₛ` killed by `U ^ n` comes from the levels below `n` of the label, and counts
into the copy that are, in the model, a map from `A⁺ₛ` send it where that map does. -/
private theorem exists_cycle_of_region {F : X → G₀ → ℤ → ZMod 2}
    (hF : ∀ x y j, j < 0 → F x y j = 0) {T : (aComplex C s).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    (hT : ∀ w, copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (levelMap F plusLevels w) =
      T (regionMap f C.alexander (aRegion s) w)) {n : ℕ} {a : ℤ}
    {u : (aComplex C s).Chain} (hu : (aComplex C s).differential u = 0)
    (hun : ((aComplex C s).U ^ n) u = 0)
    (hua : u ∈ supported (ZMod 2) (ZMod 2) {p | (aComplex C s).grading p = a})
    (hne : ∀ w, (bComplex C).differential w ≠ T u) :
    ∃ z : X × Set.Ico (0 : ℤ) n →₀ ZMod 2,
      z ∈ supported (ZMod 2) (ZMod 2) {p | levelDegree gr p = a - e} ∧
      levelDifferential c (Set.Ico (0 : ℤ) n) z = 0 ∧
      ∀ w, levelDifferential c₀ (Set.Ico (0 : ℤ) n) w ≠ levelMap F (Set.Ico (0 : ℤ) n) z := by
  set Φ := regionMap f C.alexander (aRegion s)
  have hΦ : Function.Bijective Φ := bijective_regionMap_aRegion hf hhook
  have hU : ∀ v, Φ (lowerLevel (ZMod 2) X Flavour.plus.levels v) = (aComplex C s).U (Φ v) :=
    fun v => LinearMap.congr_fun (regionMap_comp_lowerLevel (isUpperSet_aRegion s).ordConnected
      mem_aRegion_diagonal hf) v
  obtain ⟨z, hz⟩ := (pow_eq_zero_iff_levelIncl (LinearEquiv.ofBijective Φ hΦ) hU n u).1 hun
  have hz : Φ (levelIncl X n z) = u := hz
  have hinj : Function.Injective (levelIncl X n) := mapDomain_injective (levelPlace_injective n)
  refine ⟨z, fun p hp => ?_, hinj (hΦ.1 ?_), fun w hw => ?_⟩
  · have hh : IsHomogeneous (levelDegree gr) (aComplex C s).grading e Φ :=
      isHomogeneous_regionMap hdeg
    have h := SurgeryFormula.filter_apply hh (a - e) (levelIncl X n z)
    rw [sub_add_cancel, hz, (filter_eq_self_iff (fun q => (aComplex C s).grading q = a) u).2
      fun q hq => hua (mem_support_iff.2 hq)] at h
    have h' := (filter_eq_self_iff (fun q => levelDegree gr q = a - e) _).1
      (hΦ.1 (h.symm.trans hz.symm)) (levelPlace X n p)
      fun h₀ => mem_support_iff.1 hp ((mapDomain_apply (levelPlace_injective n) z p).symm.trans h₀)
    exact h'
  · exact (congrArg Φ (levelIncl_levelMap hneg n z)).trans
      (((regionMap_levelDifferential hneg hf hδ hfd _).trans ((congrArg _ hz).trans hu)).trans
        ((congrArg Φ (map_zero _)).trans (map_zero _)).symm)
  · refine hne (copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (levelIncl G₀ n w)) ?_
    refine (copyModel_levelDifferential e₀ hneg₀ hc₀ _).symm.trans
      (Eq.trans ?_ ((hT (levelIncl X n z)).trans (congrArg T hz)))
    exact congrArg _ ((levelIncl_levelMap hneg₀ n w).symm.trans
      ((congrArg (levelIncl G₀ n) hw).trans (levelIncl_levelMap hF n z)))

/-- **The cycle seen by the first map of a label**, the coefficients at `w`. -/
theorem exists_cycle_first {cl : (bComplex C).Chain} (hcl : (columnTower C).IsSphereClass cl)
    {fv : X → G₀ → ℤ → ZMod 2} (hfv : ∀ x y j, fv x y j = coeffCounts f e₀ (fun _ => 0) x y j)
    {n : ℕ} (hn : 0 < n) (hs : ∀ v, C.alexander v - s < n) :
    ∃ (a : ℤ) (z : X × Set.Ico (0 : ℤ) n →₀ ZMod 2),
      z ∈ supported (ZMod 2) (ZMod 2) {p | levelDegree gr p = a} ∧
      levelDifferential c (Set.Ico (0 : ℤ) n) z = 0 ∧
      ∀ w, levelDifferential c₀ (Set.Ico (0 : ℤ) n) w ≠ levelMap fv (Set.Ico (0 : ℤ) n) z := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  obtain ⟨u, hu, hun, hua, hne⟩ := exists_cycle_verticalMap hcl (s := s) (r := r)
    fun v => by have := hs v; push_cast at this; omega
  refine ⟨0 - e, exists_cycle_of_region hneg hneg₀ hc₀ hf hhook hδ hfd hdeg
    (fun x y j hj => (hfv x y j).trans (coeffCounts_neg f e₀ x y j hj))
    (fun w => ?_) hu hun hua hne⟩
  rw [show fv = coeffCounts f e₀ fun _ => 0 from funext₃ hfv]
  exact (verticalMap_regionMap_eq e₀ w).symm

/-- **The cycle seen by the second map of a label**, in the model the flip after the coefficients
at `z`. -/
theorem exists_cycle_second {hC : HasFlipEquivalence C} {cl : (bComplex C).Chain}
    (hcl : (columnTower C).IsSphereClass cl) {cl' : (bComplex' C).Chain}
    (hcl' : (rowTower C).IsSphereClass cl') {fh : X → G₀ → ℤ → ZMod 2}
    (hnegh : ∀ x y j, j < 0 → fh x y j = 0)
    (hfh : ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
        (mem_bRegion'_iff C.alexander)
          (levelMap (coeffCounts f e₀ fun v => C.alexander v - s) plusLevels u)) +
        copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (levelMap fh plusLevels u) = 0)
    {n : ℕ} (hn : 0 < n) (hs : ∀ v, s - C.alexander v < n) :
    ∃ (a : ℤ) (z : X × Set.Ico (0 : ℤ) n →₀ ZMod 2),
      z ∈ supported (ZMod 2) (ZMod 2) {p | levelDegree gr p = a} ∧
      levelDifferential c (Set.Ico (0 : ℤ) n) z = 0 ∧
      ∀ w, levelDifferential c₀ (Set.Ico (0 : ℤ) n) w ≠ levelMap fh (Set.Ico (0 : ℤ) n) z := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  obtain ⟨u, hu, hun, hua, hne⟩ := exists_cycle_horizontalMap hC hcl hcl' (s := s) (r := r)
    fun v => by have := hs v; push_cast at this; omega
  refine ⟨2 * s - e, exists_cycle_of_region hneg hneg₀ hc₀ hf hhook hδ hfd hdeg
    (T := (horizontalMap C s hC).1) hnegh (fun w => ?_) hu hun hua hne⟩
  rw [show (horizontalMap C s hC).1 (regionMap f C.alexander (aRegion s) w) =
    (flipEquivalence C hC).1 (projection (infinityShift G s) _ _
      (regionMap f C.alexander (aRegion s) w)) from rfl,
    shift_regionMap_eq hf e₀, ← ZModModule.neg_eq_self (copyModel _ _ _ _)]
  exact (eq_neg_of_add_eq_zero_left (hfh w)).symm

end Label

section Pullback

variable {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z] {b : X → X → ℤ → ZMod 2}
  {c : Y → Y → ℤ → ZMod 2} {d : Z → Z → ℤ → ZMod 2} {g : X → Y → ℤ → ZMod 2}
  {F : Y → Z → ℤ → ZMod 2} {M : X → ℤ} {M' : Y → ℤ} {σ : ℤ} {L D : Set ℤ} [L.OrdConnected]

omit [Finite X] in
/-- Composites that agree below the level agree on the levels. -/
private theorem levelMap_levelMap_eq {W W' : Type*} [Finite W] [Finite W'] (hL : BddBelow L)
    (hD : ∀ i ∈ L, ∀ j ∈ L, i - j ∈ D) {p : X → W → ℤ → ZMod 2} {q : W → Y → ℤ → ZMod 2}
    {p' : X → W' → ℤ → ZMod 2} {q' : W' → Y → ℤ → ZMod 2}
    (hp : ∀ x y n, n < 0 → p x y n = 0) (hq : ∀ x y n, n < 0 → q x y n = 0)
    (hp' : ∀ x y n, n < 0 → p' x y n = 0) (hq' : ∀ x y n, n < 0 → q' x y n = 0)
    (h : ∀ x y, ∀ n ∈ D, convolve p q x y n = convolve p' q' x y n) (v : X × L →₀ ZMod 2) :
    levelMap q L (levelMap p L v) = levelMap q' L (levelMap p' L v) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, levelMap_comp_of_bddBelow hL hp hq,
    levelMap_comp_of_bddBelow hL hp' hq', levelMap_congr hD h]

omit [Finite Y] [Finite Z] in
/-- Counts that square to zero below the level do so on the levels. -/
private theorem levelMap_sq (hL : BddBelow L) (hD : ∀ i ∈ L, ∀ j ∈ L, i - j ∈ D)
    (hp : ∀ x y n, n < 0 → b x y n = 0) (hpp : ∀ x y, ∀ n ∈ D, convolve b b x y n = 0)
    (v : X × L →₀ ZMod 2) : levelMap b L (levelMap b L v) = 0 := by
  rw [← LinearMap.comp_apply, levelMap_comp_of_bddBelow hL hp hp,
    levelMap_congr (c' := fun _ _ _ => 0) hD hpp]
  refine Eq.trans (LinearMap.congr_fun (g := (0 : _ →ₗ[ZMod 2] _))
    (lhom_ext_one fun x => Finsupp.ext fun y => ?_) v) rfl
  obtain ⟨x, i⟩ := x
  rw [levelMap_single_apply (isSummable_of_bddBelow (fun _ _ _ _ => rfl) hL), mul_zero,
    LinearMap.zero_apply, Finsupp.zero_apply]

omit [Finite Z] [Finite Y] [L.OrdConnected] in
/-- Graded counts lower the degree by one on the levels. -/
private theorem isHomogeneous_levelMap (hp : IsGradedBy b M) (hL : BddBelow L) :
    IsHomogeneous (levelDegree M) (levelDegree M) (-1) (levelMap b L) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ hq
  rw [mem_support_iff, levelMap_single_apply (isSummable_of_bddBelow hp.eq_zero_of_neg hL),
    one_mul] at hq
  have := hp.degree_eq x y _ hq
  simp only [levelDegree]
  omega

/-- **A cycle pulled back.**  If a chain map below a level is bijective on hat homology, a
homogeneous cycle that a chain map sends to no boundary comes from one that their composite sends
to none. -/
theorem exists_cycle_of_isHatBijective (hL : BddBelow L) (hD : ∀ i ∈ L, ∀ j ∈ L, i - j ∈ D)
    (h0 : (0 : ℤ) ∈ D) (hb : IsGradedBy b M) (hc : IsGradedBy c M')
    (hd : ∀ x y n, n < 0 → d x y n = 0) (hg : ∀ x y n, n < 0 → g x y n = 0)
    (hF : ∀ x y n, n < 0 → F x y n = 0) (hgdeg : ∀ x y n, g x y n ≠ 0 → M' y = M x + 2 * n + σ)
    (hbb : ∀ x y, ∀ n ∈ D, convolve b b x y n = 0)
    (hcc : ∀ v, levelMap c L (levelMap c L v) = 0)
    (hbg : ∀ x y, ∀ n ∈ D, convolve b g x y n = convolve g c x y n)
    (hcF : ∀ x y, ∀ n ∈ D, convolve c F x y n = convolve F d x y n)
    (hbij : IsHatBijective b c g) {a : ℤ} {z : Y × L →₀ ZMod 2}
    (hz : z ∈ supported (ZMod 2) (ZMod 2) {p | levelDegree M' p = a})
    (hzd : levelDifferential c L z = 0)
    (hne : ∀ w, levelDifferential d L w ≠ levelMap F L z) :
    ∃ v : X × L →₀ ZMod 2, v ∈ supported (ZMod 2) (ZMod 2) {p | levelDegree M p = a - σ} ∧
      levelDifferential b L v = 0 ∧
      ∀ w, levelDifferential d L w ≠ levelMap F L (levelMap g L v) := by
  classical
  have nb := hb.eq_zero_of_neg
  have nc := hc.eq_zero_of_neg
  have hgc : ∀ v, levelMap c L (levelMap g L v) = levelMap g L (levelMap b L v) := fun v =>
    levelMap_levelMap_eq hL hD hg nc nb hg (fun x y n hn => (hbg x y n hn).symm) v
  obtain ⟨-, hs⟩ := quasiIso_of_hat hL nb nc hg (levelMap_sq hL hD nb hbb) hcc hgc
    (levelMap_hat_comm fun x y => (hbg x y 0 h0).symm) hbij.1 hbij.2
  obtain ⟨v₀, hv₀, t, ht⟩ := hs z hzd
  have homg : IsHomogeneous (levelDegree M) (levelDegree M') σ (levelMap g L) := by
    rintro ⟨x, i⟩ ⟨y, j⟩ hq
    rw [mem_support_iff, levelMap_single_apply (isSummable_of_bddBelow hg hL), one_mul] at hq
    have := hgdeg x y _ hq
    simp only [levelDegree]
    omega
  set v := v₀.filter fun p : X × L => levelDegree M p = a - σ
  set t' := t.filter fun p : Y × L => levelDegree M' p = a + 1
  have hgv : levelMap g L v = z + levelMap c L t' := by
    rw [← SurgeryFormula.filter_apply homg, sub_add_cancel, ← SurgeryFormula.filter_apply
        (isHomogeneous_levelMap hc hL) (a + 1) t,
      show a + 1 + -1 = a by ring, ht, filter_sub,
      (filter_eq_self_iff (fun p : Y × L => levelDegree M' p = a) z).2
        fun p hp => hz (mem_support_iff.2 hp)]
    abel
  refine ⟨v, fun p hp => ?_, ?_, fun w hw => hne (w - levelMap F L t') ?_⟩
  · rw [Finset.mem_coe, support_filter] at hp
    exact (Finset.mem_filter.1 hp).2
  · show levelMap b L v = 0
    rw [← SurgeryFormula.filter_apply (isHomogeneous_levelMap hb hL), show levelMap b L v₀ = 0 from
        hv₀, Finsupp.filter_zero]
  · have hFd : levelMap F L (levelMap c L t') = levelMap d L (levelMap F L t') := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, levelMap_comp_of_bddBelow hL nc hF,
        levelMap_comp_of_bddBelow hL hF hd, levelMap_congr hD hcF]
    rw [hgv, map_add, hFd] at hw
    show levelMap d L _ = _
    rw [map_sub, show levelMap d L w = _ from hw, add_sub_cancel_right]

end Pullback

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
