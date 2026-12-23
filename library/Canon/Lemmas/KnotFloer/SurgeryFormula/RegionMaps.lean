/-
Filtered maps of knot complexes on the quotient complexes of regions.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.Blocks
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeBasics
import Canon.Lemmas.KnotFloer.SurgeryFormula.LevelRegion
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereTower

/-!
# Filtered maps of knot complexes on regions

A map over `F₂[U]` between knot complexes that moves the Maslov grading by a fixed amount and
does not raise the Alexander level induces maps of the quotient complexes of every region closed
upwards, natural in the projections and in the powers of `U`.

## Main results

* `SurgeryFormula.IsFilteredMap.isRegionMap`: a filtered chain map on one region.
* `SurgeryFormula.IsFilteredMap.onRegion_comp_shift`: naturality.
* `SurgeryFormula.IsRegionHomotopic.comp_left`, `comp_right`, `trans`: homotopies compose.
-/

noncomputable section

namespace KnotFloer.SurgeryFormula

open Finsupp FloerAnalysis.Surgery

variable {G G' G'' G₃ : Type*}

/-- The coefficient ring `F₂[U]`. -/
private abbrev R : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- A homogeneous chain map commuting with `U` between complexes on basis elements of two full
complexes. -/
structure IsRegionMap (P : GradedUComplex G) (Q : GradedUComplex G') (c : ℤ)
    (f : P.Chain →ₗ[ZMod 2] Q.Chain) : Prop where
  /-- It commutes with the differentials. -/
  map_d : ∀ v, f (P.differential v) = Q.differential (f v)
  /-- It commutes with the variables. -/
  map_U : ∀ v, f (P.U v) = Q.U (f v)
  /-- It is homogeneous. -/
  hom : IsHomogeneous P.grading Q.grading c f

/-- An equivariant homotopy of degree `c + 1` between two maps of degree `c`. -/
structure IsRegionHomotopy (P : GradedUComplex G) (Q : GradedUComplex G') (c : ℤ)
    (f g H : P.Chain →ₗ[ZMod 2] Q.Chain) : Prop where
  /-- It commutes with the variables. -/
  map_U : ∀ v, H (P.U v) = Q.U (H v)
  /-- It is homogeneous. -/
  hom : IsHomogeneous P.grading Q.grading (c + 1) H
  /-- It is a homotopy. -/
  eq : ∀ v, f v + g v = H (P.differential v) + Q.differential (H v)

/-- Two maps of degree `c` are homotopic. -/
def IsRegionHomotopic (P : GradedUComplex G) (Q : GradedUComplex G') (c : ℤ)
    (f g : P.Chain →ₗ[ZMod 2] Q.Chain) : Prop :=
  ∃ H, IsRegionHomotopy P Q c f g H

/-- A map of one knot complex is a graded chain map exactly when it is a region map. -/
theorem isGradedChainMap_iff {P Q : GradedUComplex G} {c : ℤ} {f : P.Chain →ₗ[ZMod 2] Q.Chain} :
    IsGradedChainMap P Q c f ↔ IsRegionMap P Q c f :=
  ⟨fun h => ⟨LinearMap.congr_fun h.1, LinearMap.congr_fun h.2.1, h.2.2⟩,
    fun h => ⟨LinearMap.ext h.map_d, LinearMap.ext h.map_U, h.hom⟩⟩

/-- Homotopic maps of one knot complex are homotopic region maps, and conversely. -/
theorem isHomotopic_iff {P Q : GradedUComplex G} {c : ℤ} {f g : P.Chain →ₗ[ZMod 2] Q.Chain} :
    IsHomotopic P Q c f g ↔ IsRegionHomotopic P Q c f g :=
  ⟨fun ⟨H, h₁, h₂, h₃⟩ => ⟨H, LinearMap.congr_fun h₁, h₂, LinearMap.congr_fun h₃⟩,
    fun ⟨H, h⟩ => ⟨H, LinearMap.ext h.map_U, h.hom, LinearMap.ext h.eq⟩⟩

section Calculus

variable {P : GradedUComplex G} {Q : GradedUComplex G'} {S : GradedUComplex G''}

/-- The identity is a region map. -/
theorem isRegionMap_id (P : GradedUComplex G) : IsRegionMap P P 0 LinearMap.id :=
  ⟨fun _ => rfl, fun _ => rfl, isHomogeneous_id⟩

/-- Composites of region maps. -/
theorem IsRegionMap.comp {c d e : ℤ} {f : Q.Chain →ₗ[ZMod 2] S.Chain}
    {g : P.Chain →ₗ[ZMod 2] Q.Chain} (hf : IsRegionMap Q S d f) (hg : IsRegionMap P Q c g)
    (h : c + d = e) : IsRegionMap P S e (f ∘ₗ g) :=
  ⟨fun v => by simp [hg.map_d, hf.map_d], fun v => by simp [hg.map_U, hf.map_U],
    IsHomogeneous.comp' hf.hom hg.hom h⟩

/-- A homotopy followed by a region map. -/
theorem IsRegionHomotopy.comp_left {c d e : ℤ} {f g H : P.Chain →ₗ[ZMod 2] Q.Chain}
    {k : Q.Chain →ₗ[ZMod 2] S.Chain} (h : IsRegionHomotopy P Q c f g H)
    (hk : IsRegionMap Q S d k) (he : c + d = e) :
    IsRegionHomotopy P S e (k ∘ₗ f) (k ∘ₗ g) (k ∘ₗ H) :=
  ⟨fun v => by simp [h.map_U, hk.map_U],
    IsHomogeneous.comp' hk.hom h.hom (by omega),
    fun v => by simp [← map_add, h.eq, ← hk.map_d]⟩

/-- A region map followed by a homotopy. -/
theorem IsRegionHomotopy.comp_right {c d e : ℤ} {f g H : Q.Chain →ₗ[ZMod 2] S.Chain}
    {k : P.Chain →ₗ[ZMod 2] Q.Chain} (h : IsRegionHomotopy Q S c f g H)
    (hk : IsRegionMap P Q d k) (he : d + c = e) :
    IsRegionHomotopy P S e (f ∘ₗ k) (g ∘ₗ k) (H ∘ₗ k) :=
  ⟨fun v => by simp [h.map_U, hk.map_U],
    IsHomogeneous.comp' h.hom hk.hom (by omega),
    fun v => by simp [h.eq, ← hk.map_d]⟩

/-- Homotopies compose. -/
theorem IsRegionHomotopy.trans {c : ℤ} {f g k H H' : P.Chain →ₗ[ZMod 2] Q.Chain}
    (h : IsRegionHomotopy P Q c f g H) (h' : IsRegionHomotopy P Q c g k H') :
    IsRegionHomotopy P Q c f k (H + H') :=
  ⟨fun v => by simp [h.map_U, h'.map_U], IsHomogeneous.add' h.hom h'.hom, fun v => by
    calc f v + k v = (f v + g v) + (g v + k v) := by
          rw [add_assoc (f v), ← add_assoc (g v), ZModModule.add_self, zero_add]
      _ = _ := by
          rw [h.eq, h'.eq]
          simp only [LinearMap.add_apply, map_add]
          abel⟩

end Calculus

/-- The map over `F₂[U]` moves the Maslov grading by `c` and does not raise the Alexander
level. -/
def IsFilteredMap (C : KnotComplex G) (C' : KnotComplex G') (c : ℤ)
    (f : (G →₀ R) →ₗ[R] (G' →₀ R)) : Prop :=
  ∀ x y, ∀ m ∈ (f (single x 1) y).support,
    C'.maslov y - 2 * (m 0 : ℤ) = C.maslov x + c ∧ C'.alexander y - (m 0 : ℤ) ≤ C.alexander x

/-- The map of the quotient complexes of a region. -/
abbrev onRegion (C : KnotComplex G) (C' : KnotComplex G') (S : Set (ℤ × ℤ))
    (f : (G →₀ R) →ₗ[R] (G' →₀ R)) :
    (regionBasis C.alexander S →₀ ZMod 2) →ₗ[ZMod 2] (regionBasis C'.alexander S →₀ ZMod 2) :=
  block (infinityMap f) _ _

/-- Multiplication by `U ^ s` from the quotient complex of `S` to that of `T`. -/
abbrev regionShift (C : KnotComplex G) (s : ℤ) (S T : Set (ℤ × ℤ)) :
    (regionBasis C.alexander S →₀ ZMod 2) →ₗ[ZMod 2] (regionBasis C.alexander T →₀ ZMod 2) :=
  block (infinityShift G s) _ _

variable {C : KnotComplex G} {C' : KnotComplex G'} {C'' : KnotComplex G''} {S T : Set (ℤ × ℤ)}
  {c s : ℤ} {f : (G →₀ R) →ₗ[R] (G' →₀ R)}

/-- The vertical map is the block of the identity. -/
theorem verticalMap_eq_regionShift (C : KnotComplex G) (s : ℤ) :
    (verticalMap C s).1 = regionShift C 0 (aRegion s) bRegion := by
  have : infinityShift G 0 = LinearMap.id := lhom_ext_one fun p => by simp [infinityShift]
  rw [regionShift, this]
  rfl

/-- The horizontal map is the flip after the block of `U ^ s`. -/
theorem horizontalMap_eq_regionShift (C : KnotComplex G) (s : ℤ) (e : FlipEquivalence C) :
    (horizontalMap C s e).1 = e.1 ∘ₗ regionShift C s (aRegion s) bRegion' := rfl

/-- An entry of a filtered map of full complexes. -/
theorem IsFilteredMap.mem_support (hf : IsFilteredMap C C' c f) {p : G × ℤ} {q : G' × ℤ}
    (h : q ∈ (infinityMap f (single p 1)).support) :
    (q.2, q.2 + C'.alexander q.1) ≤ (p.2, p.2 + C.alexander p.1) ∧
      infinityGrading C'.maslov q = infinityGrading C.maslov p + c := by
  rw [infinityMap_single] at h
  obtain ⟨m, hm, e⟩ := exists_of_mem_support_toInfinity h
  have := hf _ _ m hm
  simp only [Prod.mk_le_mk, infinityGrading]
  omega

/-- A filtered map lets nothing from outside a region closed upwards into it. -/
theorem IsFilteredMap.closed (hf : IsFilteredMap C C' c f) (hS : IsUpperSet S) :
    ∀ p ∉ regionBasis C.alexander S, ∀ q ∈ regionBasis C'.alexander S,
      infinityMap f (single p 1) q = 0 :=
  fun _ hp _ hq => by_contra fun hne => hp (hS (hf.mem_support (mem_support_iff.2 hne)).1 hq)

/-- The powers of `U` let nothing from outside `S` into `T` when the shift keeps `S` out. -/
theorem regionShift_closed (h : ∀ i j, (i - s, j - s) ∈ T → (i, j) ∈ S) (A : G → ℤ) :
    ∀ p ∉ regionBasis A S, ∀ q ∈ regionBasis A T, infinityShift G s (single p 1) q = 0 := by
  intro p hp q hq
  by_contra hne
  simp only [infinityShift, lmapDomain_apply, mapDomain_single] at hne
  obtain rfl := (Finsupp.single_apply_ne_zero.1 hne).1
  refine hp (h p.2 (p.2 + A p.1) ?_)
  rw [show p.2 + A p.1 - s = p.2 - s + A p.1 by ring]
  exact hq

/-- The differential of a region is a block of the induced map. -/
theorem region_differential_eq_block (C : KnotComplex G) (hS : IsUpperSet S) :
    (region C S hS.ordConnected).differential = block (infinityMap C.differential) _ _ := by
  rw [infinityMap_eq_infinityDifferential]
  rfl

/-- The differential of a knot complex is a filtered map. -/
theorem isFilteredMap_differential (C : KnotComplex G) : IsFilteredMap C C (-1) C.differential :=
  fun x y m hm => ⟨(C.maslov_differential x y m hm).trans (sub_eq_add_neg _ _),
    C.alexander_differential x y m hm⟩

/-- The variable of a region is the block of `U`. -/
theorem region_U_eq_regionShift (C : KnotComplex G) (hS : IsUpperSet S) :
    (region C S hS.ordConnected).U = regionShift C 1 S S := rfl

/-- A region closed upwards is kept out of itself by `U`. -/
theorem sub_one_mem (hS : IsUpperSet S) (i j : ℤ) (h : (i - 1, j - 1) ∈ S) : (i, j) ∈ S :=
  hS (Prod.mk_le_mk.2 ⟨by omega, by omega⟩) h

/-- Naturality in the powers of `U` and, for `s = 0`, in the projections. -/
theorem IsFilteredMap.onRegion_comp_shift (hf : IsFilteredMap C C' c f) (hT : IsUpperSet T)
    (h : ∀ i j, (i - s, j - s) ∈ T → (i, j) ∈ S) :
    onRegion C C' T f ∘ₗ regionShift C s S T = regionShift C' s S T ∘ₗ onRegion C C' S f := by
  rw [block_comp (hf.closed hT), block_comp (regionShift_closed h _),
    infinityShift_comp_infinityMap']

/-- The induced maps of a region commute with `U`. -/
theorem IsFilteredMap.onRegion_U (hf : IsFilteredMap C C' c f) (hS : IsUpperSet S)
    (v : regionBasis C.alexander S →₀ ZMod 2) :
    onRegion C C' S f (regionShift C 1 S S v) = regionShift C' 1 S S (onRegion C C' S f v) :=
  LinearMap.congr_fun (hf.onRegion_comp_shift hS (sub_one_mem hS)) v

/-- A filtered chain map induces a map of the quotient complexes of a region closed upwards. -/
theorem IsFilteredMap.isRegionMap (hf : IsFilteredMap C C' c f)
    (hd : f ∘ₗ C.differential = C'.differential ∘ₗ f) (hS : IsUpperSet S) :
    IsRegionMap (region C S hS.ordConnected) (region C' S hS.ordConnected) c
      (onRegion C C' S f) := by
  refine ⟨fun v => ?_, fun v => ?_, ?_⟩
  · rw [region_differential_eq_block C hS, region_differential_eq_block C' hS]
    refine LinearMap.congr_fun (f := onRegion C C' S f ∘ₗ block (infinityMap C.differential) _ _)
      (g := block (infinityMap C'.differential) _ _ ∘ₗ onRegion C C' S f) ?_ v
    rw [block_comp (hf.closed hS),
      block_comp ((isFilteredMap_differential C').closed hS), ← infinityMap_comp, ← infinityMap_comp,
      hd]
  swap
  · exact fun p q hq => (hf.mem_support (mem_support_of_block hq)).2
  · rw [region_U_eq_regionShift C hS, region_U_eq_regionShift C' hS]
    exact hf.onRegion_U hS v

/-- A homotopy over `F₂[U]` to the identity induces one on a region closed upwards. -/
theorem IsFilteredMap.isRegionHomotopy {g H : (G →₀ R) →ₗ[R] (G →₀ R)}
    (hH : IsFilteredMap C C 1 H) (h : g + LinearMap.id = H ∘ₗ C.differential + C.differential ∘ₗ H)
    (hS : IsUpperSet S) :
    IsRegionHomotopy (region C S hS.ordConnected) (region C S hS.ordConnected) 0
      (onRegion C C S g) LinearMap.id (onRegion C C S H) := by
  refine ⟨fun v => ?_, ?_, fun v => ?_⟩
  swap
  · exact fun p q hq => (hH.mem_support (mem_support_of_block hq)).2.trans
      (by rw [zero_add])
  · rw [region_U_eq_regionShift C hS]
    exact hH.onRegion_U hS v
  · rw [region_differential_eq_block C hS]
    refine LinearMap.congr_fun (f := onRegion C C S g + LinearMap.id) (g := onRegion C C S H ∘ₗ
      block (infinityMap C.differential) _ _ +
        block (infinityMap C.differential) _ _ ∘ₗ onRegion C C S H)
      ?_ v
    rw [block_comp (hH.closed hS),
      block_comp ((isFilteredMap_differential C).closed hS), ← block_id, ← block_add, ← block_add,
      ← infinityMap_id, ← infinityMap_comp, ← infinityMap_comp, ← infinityMap_add, ← infinityMap_add,
      h]

/-- The region maps of a composite. -/
theorem IsFilteredMap.onRegion_comp {g : (G' →₀ R) →ₗ[R] (G'' →₀ R)}
    (hg : IsFilteredMap C' C'' c g) (f : (G →₀ R) →ₗ[R] (G' →₀ R)) (hS : IsUpperSet S) :
    onRegion C' C'' S g ∘ₗ onRegion C C' S f = onRegion C C'' S (g ∘ₗ f) := by
  rw [block_comp (hg.closed hS), ← infinityMap_comp]

/-- `U ^ s` from `A⁺ₛ` to `C{j ≥ 0}` is a region map. -/
theorem isRegionMap_regionShift (C : KnotComplex G) (s : ℤ) :
    IsRegionMap (aComplex C s) (bComplex' C) (-(2 * s)) (regionShift C s (aRegion s) bRegion') :=
  isGradedChainMap_iff.1 (isGradedChainMap_projection_shift C s)

end KnotFloer.SurgeryFormula

end
