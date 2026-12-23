/-
Lemmas only: triangle maps that take the highest class to the highest class.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.ChangedFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeProducts
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopExistence

/-!
# Triangle maps and the highest class

The triangle map of a change of the upper circles may take a top generator to a top generator, up to
a boundary.  Whether it does so depends on the three families of circles only, and not on the data
and the regular paths.

## Main definitions

* `FurtherProofs.FloerNaturality.lowTop`: a top generator on the levels `i < 0`.
* `FurtherProofs.FloerNaturality.HasTopImage`: changes that keep the highest class.

## Main results

* `FurtherProofs.FloerNaturality.HasTopProduct.hasTopImage`: products of top generators.
* `FurtherProofs.FloerNaturality.HasTopImage.sub_mem_range`: all data and paths.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles rightProduct HasFlavour)
open FloerTheory.TriangleEdges (cornerSum)
open FloerAnalysis.FlavourLevels (restrictCoeff ofBlock toBlock_ofBlock)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Algebra

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {U δ : Module.End R M} {U' δ' : Module.End R M'} {φ ψ : M →ₗ[R] M'} {v v' : M}

/-- Homotopic maps take cycles to homologous chains. -/
theorem sub_mem_range_of_areEquivariantlyHomotopic (h : AreEquivariantlyHomotopic U δ U' δ' φ ψ)
    (hv : δ v = 0) : φ v - ψ v ∈ LinearMap.range δ' := by
  obtain ⟨-, -, H, -, e⟩ := h
  have := LinearMap.congr_fun e v
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, hv, map_zero,
    add_zero] at this
  exact ⟨H v, this.symm⟩

/-- Chain maps take homologous chains to homologous ones. -/
theorem sub_mem_range_of_isEquivariantChainMap (h : IsEquivariantChainMap U δ U' δ' φ)
    (hv : v - v' ∈ LinearMap.range δ) : φ v - φ v' ∈ LinearMap.range δ' := by
  obtain ⟨w, hw⟩ := hv
  exact ⟨φ w, by rw [← map_sub, ← hw]; exact (LinearMap.congr_fun h.2 w).symm⟩

variable {G : Type*} [Finite G] {c : G → G → ℤ → R} (hc : HasFlavour .minus c)
  {u : G × ↥(Iic (0 : ℤ)) →₀ R}
include hc

/-- The shift commutes with the differential. -/
theorem shiftDown_levelDifferential : shiftDown R G (levelDifferential c (Iic 0) u) =
    levelDifferential c Flavour.minus.levels (shiftDown R G u) :=
  shiftDown_levelMap (hc.finite (by simp [Flavour.minus])) hc.neg u

/-- The boundaries of the levels `i ≤ 0` are those of the levels `i < 0`, shifted. -/
theorem shiftDown_mem_range_iff : shiftDown R G u ∈
    LinearMap.range (levelDifferential c Flavour.minus.levels) ↔
      u ∈ LinearMap.range (levelDifferential c (Iic 0)) := by
  refine ⟨fun ⟨w, hw⟩ => ⟨(shiftDown R G).symm w, (shiftDown R G).injective ?_⟩, fun ⟨w, hw⟩ =>
    ⟨shiftDown R G w, ?_⟩⟩
  · rw [shiftDown_levelDifferential hc, LinearEquiv.apply_symm_apply, hw]
  · rw [← hw, shiftDown_levelDifferential hc]

end Algebra

variable {N : ℕ} {D : MultiDiagram N} {Δ Δ' : MultiAnalyticData D} {m : Fin D.k}
  {a b i j l : Fin N}

/-- A top generator as a chain of torsion generators on the levels `i < 0`. -/
abbrev lowTop (m : Fin D.k) (θ : D.Generator a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2) :
    torsionGenerators D m a b × Flavour.minus.levels →₀ ZMod 2 :=
  shiftDown (ZMod 2) (torsionGenerators D m a b) (torsionPart m θ)

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

section Pair

variable (hk : D.k = 1) {hab : a ≠ b}
  (h : IsDiscSetting (D.pair a b hab) .minus (torsionGenerators D m a b)) {P P' : D.PathOn}
  (hP : Δ.IsRegularPath 3 a b hab P) {θ θ' : D.Generator a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  (hθ : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) P θ)
include hk h hP hθ

/-- A top generator is a cycle. -/
theorem pathDifferential_lowTop :
    pathDifferential m .minus (torsionGenerators D m a b) P (lowTop m θ) = 0 := by
  have := (D.pair a b hab).finite_generator
  have := shiftDown_levelDifferential (h.hasFlavour_discs (m := m) (by norm_num)
    ENNReal.ofNat_ne_top hk hP) (u := torsionPart m θ)
  rw [levelDifferential_torsionPart hab hθ, map_zero] at this
  exact this.symm

omit hP in
/-- **Continuation maps** take top generators to top generators, up to boundaries. -/
theorem joiningMap_lowTop_sub_mem_range (hP' : Δ.IsRegularPath 3 a b hab P')
    (hθ' : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) P' θ')
    {A : ℝ → D.PathOn} {T : ℝ}
    (hA : IsLowRegularJoining (Δ.pairData a b hab) 3 (torsionGenerators D m a b) A P P' T) :
    joiningMap m .minus (torsionGenerators D m a b) A (lowTop m θ) - lowTop m θ' ∈
      LinearMap.range (pathDifferential m .minus (torsionGenerators D m a b) P') := by
  have := (D.pair a b hab).finite_generator
  have hF := h.hasFlavour_strips (m := m) (by norm_num) ENNReal.ofNat_ne_top hk hA
  have := (shiftDown_mem_range_iff (h.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top hk
    hP')).2 (levelMap_strips_sub_mem_range hk (by norm_num) ENNReal.ofNat_ne_top h hA hθ hθ')
  rwa [map_sub, shiftDown_levelMap (hF.finite (by simp [Flavour.minus])) hF.neg] at this

omit hP hθ in
/-- **Top generators of one regular path** give such of every other one, for all data. -/
theorem exists_isTopGenerator_common (hP : Δ.IsRegularPath 3 a b hab P)
    (hP' : Δ'.IsRegularPath 3 a b hab P')
    (hθ : ∃ θ, IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) P θ) :
    ∃ θ, IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) P' θ := by
  obtain ⟨P₀, hP₀, hP₀'⟩ := exists_isRegularPath_common Δ Δ' hab
  obtain ⟨A, hA⟩ := exists_joining (torsionGenerators D m a b) hP hP₀
  obtain ⟨C, hC⟩ := exists_joining (torsionGenerators D m a b) hP₀' hP'
  exact HasTop.of_joining (D := D.pair a b hab) hk rfl h hC
    (HasTop.of_joining (D := D.pair a b hab) hk rfl h hA hθ)

end Pair

section Image

variable {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}

variable (Δ m) in
/-- Some triangle map of the change from the family `j` to `l` takes a top generator to one, up to a
boundary. -/
def HasTopImage (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) : Prop :=
  ∃ P R t w φ, Δ.IsRegularPath 3 i j hij P ∧ Δ.IsRegularPath 3 i l hil R ∧
    IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P t ∧
    IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) R w ∧
    IsUpperMap (S₁ := torsionGenerators D m i j) (S₃ := torsionGenerators D m i l) Δ m .minus hjl P
      R φ ∧
    φ (lowTop m t) - lowTop m w ∈
      LinearMap.range (pathDifferential m .minus (torsionGenerators D m i l) R)

variable (H : IsProductSetting D m .minus .minus .minus (torsionGenerators D m i j)
  (torsionGenerators D m j l) (torsionGenerators D m i l))

section Product

variable (htors : ∀ x ∈ torsionGenerators D m i j, ∀ y ∈ torsionGenerators D m j l, ∀ v,
    Nonempty (D.TriClass x y v) → v ∈ torsionGenerators D m i l)
include H htors

/-- The product of two top generators is a chain of torsion generators. -/
theorem levelMap_rightProduct_eq {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}
    (hK : Δ.IsRegularFamily 3 J i j l K) {P : D.PathOn}
    {t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    {u : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (ht : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P t)
    (hu : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) u) :
    levelMap (rightProduct m K u) (Iic 0) t = ofBlock _ _ (levelMap (restrictCoeff
      (rightProduct m K u) (torsionGenerators D m i j) (torsionGenerators D m i l)) (Iic 0)
        (torsionPart m t)) := by
  have := (D.pair i l H.ne.2.2).finite_generator
  have hF := hasFlavour_rightProduct hK hu H
  have e := levelMap_ofBlock_of_mem (c := rightProduct m K u) (L := Iic (0 : ℤ))
    (S := torsionGenerators D m i j) (S' := torsionGenerators D m i l) (fun x hx v n hne => by
      obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨ψ, -⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero
        (right_ne_zero_of_mul hne)
      exact htors x hx y.1 (mem_torsionGenerators_of_isTopGenerator hu y hy) v ⟨ψ⟩)
    (fun x hx v hv => hF.finite (by simp [Flavour.minus]) ⟨x, hx⟩ ⟨v, hv⟩) (torsionPart m t)
  rwa [ofBlock_torsionPart H.ne.1 ht] at e

/-- The product on the levels `i < 0`. -/
theorem lowTop_rightProduct {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}
    (hK : Δ.IsRegularFamily 3 J i j l K) {P : D.PathOn}
    {t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    {u : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (ht : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P t)
    (hu : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) u) :
    lowTop m (levelMap (rightProduct m K u) (Iic 0) t) = levelMap (restrictCoeff
      (rightProduct m K u) (torsionGenerators D m i j) (torsionGenerators D m i l))
        Flavour.minus.levels (lowTop m t) := by
  have := (D.pair i l H.ne.2.2).finite_generator
  have hF := hasFlavour_rightProduct hK hu H
  exact (congrArg (shiftDown (ZMod 2) _) ((congrArg _ (levelMap_rightProduct_eq H htors hK ht
    hu)).trans (toBlock_ofBlock _ _))).trans
      (shiftDown_levelMap (hF.finite (by simp [Flavour.minus])) hF.neg _)

/-- **Products of top generators** that are top generators. -/
theorem HasTopProduct.hasTopImage (h : HasTopProduct Δ m hij hjl hil) :
    HasTopImage Δ m hij hjl hil := by
  obtain ⟨P, Q, R, K, t, u, hP, hQ, hR, hK, ht, hu, hw⟩ := h
  have e₁ := trianglePaths_fst (i := i) (l := l) P Q R hjl
  have e₂ := trianglePaths_snd (i := i) (l := l) P Q R hij
  have e₃ := trianglePaths_top (i := i) (l := l) P Q R
  have hφ := isUpperMap_rightProduct (m := m) (f := .minus) (S₁ := torsionGenerators D m i j)
    (S₃ := torsionGenerators D m i l) hij hjl hK (e₂.symm ▸ hu) (e₂.symm ▸ hQ)
  rw [e₁, e₃] at hφ
  refine ⟨P, R, t, _, _, hP, hR, ht, hw, hφ, ?_⟩
  rw [lowTop_rightProduct H htors hK ht (e₂.symm ▸ hu), sub_self]
  exact zero_mem _

end Product

section Data

variable {P P' R R' : D.PathOn}
  {φ φ' : (torsionGenerators D m i j × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2]
    (torsionGenerators D m i l × Flavour.minus.levels →₀ ZMod 2)}
  {t t' : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  {w w' : D.Generator i l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
include H

/-- Whether the highest class is kept does not depend on the paths. -/
theorem IsUpperMap.lowTop_sub_mem_range (hP : Δ.IsRegularPath 3 i j hij P)
    (hR : Δ.IsRegularPath 3 i l hil R) (hφ : IsUpperMap Δ m .minus hjl P R φ)
    (ht : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P t)
    (hw : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) R w)
    (h : φ (lowTop m t) - lowTop m w ∈
      LinearMap.range (pathDifferential m .minus (torsionGenerators D m i l) R))
    (hP' : Δ.IsRegularPath 3 i j hij P') (hR' : Δ.IsRegularPath 3 i l hil R')
    (hφ' : IsUpperMap Δ m .minus hjl P' R' φ')
    (ht' : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P' t')
    (hw' : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) R' w') :
    φ' (lowTop m t') - lowTop m w' ∈
      LinearMap.range (pathDifferential m .minus (torsionGenerators D m i l) R') := by
  obtain ⟨A, hA⟩ := exists_joining (torsionGenerators D m i j) hP hP'
  obtain ⟨C, hC⟩ := exists_joining (torsionGenerators D m i l) hR hR'
  have e₁ := sub_mem_range_of_areEquivariantlyHomotopic
    (hφ.comp_joining H hP hR hP' hR' hφ' hA hC) (pathDifferential_lowTop H.one H.fst hP ht)
  have e₂ := sub_mem_range_of_isEquivariantChainMap (hφ'.areHomotopicAt H hP' hR' hφ').1
    (joiningMap_lowTop_sub_mem_range H.one H.fst ht hP' ht' hA)
  have e₃ := sub_mem_range_of_isEquivariantChainMap
    (H.top.isEquivariantChainMap_joiningMap (m := m) H.one hC).1 h
  have e₄ := joiningMap_lowTop_sub_mem_range H.one H.top hw hR' hw' hC
  have := add_mem (sub_mem (add_mem e₃ e₄) e₁) (neg_mem e₂)
  simp only [LinearMap.comp_apply] at this
  convert this using 1
  abel

omit H in
/-- Maps with a given top generator at the second vertex exist for all regular paths. -/
theorem exists_isUpperMap_of_isTopGenerator {f : Flavour} (S₁ : Set (D.Generator i j))
    (S₃ : Set (D.Generator i l)) {Q : D.PathOn} {θ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ.IsRegularPath 3 j l hjl Q)
    (hR : Δ.IsRegularPath 3 i l hil R)
    (hθ : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) Q θ) :
    ∃ φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2),
      IsUpperMap Δ m f hjl P R φ := by
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  have := isUpperMap_rightProduct (m := m) (f := f) (S₁ := S₁) (S₃ := S₃) hij hjl hK
    (by rwa [trianglePaths_snd _ _ _ hij]) (by rwa [trianglePaths_snd _ _ _ hij])
  rw [trianglePaths_fst _ _ _ hjl, trianglePaths_top] at this
  exact ⟨_, this⟩

/-- **Whether the highest class is kept does not depend on the data.** -/
theorem HasTopImage.sub_mem_range (h : HasTopImage Δ m hij hjl hil)
    (hP : Δ'.IsRegularPath 3 i j hij P) (hR : Δ'.IsRegularPath 3 i l hil R)
    (hφ : IsUpperMap Δ' m .minus hjl P R φ)
    (ht : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P t)
    (hw : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) R w) :
    φ (lowTop m t) - lowTop m w ∈
      LinearMap.range (pathDifferential m .minus (torsionGenerators D m i l) R) := by
  obtain ⟨P₀, R₀, t₀, w₀, φ₀, hP₀, hR₀, ht₀, hw₀, hφ₀, h₀⟩ := h
  obtain ⟨Q₀, θ₀, -, hQ₀, hθ₀, -⟩ := id hφ₀
  obtain ⟨P₁, hP₁, hP₁'⟩ := exists_isRegularPath_common Δ Δ' hij
  obtain ⟨Q₁, hQ₁, hQ₁'⟩ := exists_isRegularPath_common Δ Δ' hjl
  obtain ⟨R₁, hR₁, hR₁'⟩ := exists_isRegularPath_common Δ Δ' hil
  obtain ⟨t₁, ht₁⟩ := exists_isTopGenerator_common H.one H.fst hP₀ hP₁ ⟨t₀, ht₀⟩
  obtain ⟨θ₁, hθ₁⟩ := exists_isTopGenerator_common H.one H.snd hQ₀ hQ₁ ⟨θ₀, hθ₀⟩
  obtain ⟨w₁, hw₁⟩ := exists_isTopGenerator_common H.one H.top hR₀ hR₁ ⟨w₀, hw₀⟩
  obtain ⟨φ₁, hφ₁⟩ := exists_isUpperMap_of_isTopGenerator (f := .minus) (torsionGenerators D m i j)
    (torsionGenerators D m i l) hP₁ hQ₁ hR₁ hθ₁
  obtain ⟨ψ₁, hψ₁⟩ := exists_isUpperMap_of_isTopGenerator (f := .minus) (torsionGenerators D m i j)
    (torsionGenerators D m i l) hP₁' hQ₁' hR₁' hθ₁
  have e₁ := hφ₀.lowTop_sub_mem_range H hP₀ hR₀ ht₀ hw₀ h₀ hP₁ hR₁ hφ₁ ht₁ hw₁
  have e₂ := sub_mem_range_of_areEquivariantlyHomotopic (hφ₁.areHomotopicAt_common H
    (fun Q hQ => exists_isTopGenerator_common H.one H.snd hQ₀ hQ ⟨θ₀, hθ₀⟩) hP₁ hR₁ hP₁' hR₁' hψ₁)
    (pathDifferential_lowTop H.one H.fst hP₁ ht₁)
  refine hψ₁.lowTop_sub_mem_range H hP₁' hR₁' ht₁ hw₁ ?_ hP hR hφ ht hw
  convert sub_mem e₁ e₂ using 1
  abel

/-- **The product of two top generators** is a cycle that differs from a top generator by a
boundary, for all data. -/
theorem HasTopImage.rightProduct_sub_mem_range (h : HasTopImage Δ m hij hjl hil)
    {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn} {u : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hP : Δ'.IsRegularPath 3 i j hij (J i j)) (hQ : Δ'.IsRegularPath 3 j l hjl (J j l))
    (hR : Δ'.IsRegularPath 3 i l hil (J i l)) (hK : Δ'.IsRegularFamily 3 J i j l K)
    (ht : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) (J i j) t)
    (hu : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) u)
    (hw : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) (J i l) w) :
    let v := levelMap (restrictCoeff (rightProduct m K u) (torsionGenerators D m i j)
      (torsionGenerators D m i l)) (Iic 0) (torsionPart m t)
    let δ := levelDifferential (restrictCoeff (discs m (J i l)) (torsionGenerators D m i l)
      (torsionGenerators D m i l)) (Iic 0)
    δ v = 0 ∧ v - torsionPart m w ∈ LinearMap.range δ := by
  intro v δ
  have := (D.pair i l hil).finite_generator
  have hF := hasFlavour_rightProduct hK hu H
  have hd := H.top.hasFlavour_discs (m := m) (by norm_num) ENNReal.ofNat_ne_top H.one hR
  have hφ := isUpperMap_rightProduct (m := m) (f := .minus) (S₁ := torsionGenerators D m i j)
    (S₃ := torsionGenerators D m i l) hij hjl hK hu hQ
  have hv : shiftDown (ZMod 2) _ v = levelMap (restrictCoeff (rightProduct m K u)
      (torsionGenerators D m i j) (torsionGenerators D m i l)) Flavour.minus.levels (lowTop m t) :=
    shiftDown_levelMap (hF.finite (by simp [Flavour.minus])) hF.neg _
  refine ⟨(shiftDown (ZMod 2) _).injective ?_, (shiftDown_mem_range_iff hd).1 ?_⟩
  · rw [shiftDown_levelDifferential hd, hv, map_zero]
    refine (LinearMap.congr_fun (hφ.areHomotopicAt H hP hR hφ).1.2 _).symm.trans ?_
    rw [LinearMap.comp_apply, pathDifferential_lowTop H.one H.fst hP ht, map_zero]
  · rw [map_sub, hv]
    exact h.sub_mem_range H hP hR hφ ht hw

end Data

/-- **The highest class of a face**: the changes of three of the families. -/
theorem HasTopImage.of_face {n : ℕ} {e : Fin n → Fin N} (he : Function.Injective e) (hn : 2 ≤ n)
    {a b c : Fin n} {hab : a ≠ b} {hbc : b ≠ c} {hac : a ≠ c}
    {B : MultiAnalyticData (D.face e he hn)} (h : HasTopImage B m hab hbc hac)
    (H : IsProductSetting (D.face e he hn) m .minus .minus .minus
      (torsionGenerators (D.face e he hn) m a b) (torsionGenerators (D.face e he hn) m b c)
      (torsionGenerators (D.face e he hn) m a c)) (Δ : MultiAnalyticData D) :
    HasTopImage Δ m (he.ne hab) (he.ne hbc) (he.ne hac) := by
  obtain ⟨P₀, R₀, t₀, w₀, φ₀, hP₀, hR₀, ht₀, hw₀, hφ₀, -⟩ := id h
  obtain ⟨Q₀, θ₀, -, hQ₀, hθ₀, -⟩ := hφ₀
  obtain ⟨P, hP⟩ := exists_regularPath Δ (he.ne hab)
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ (he.ne hbc)
  obtain ⟨R, hR⟩ := exists_regularPath Δ (he.ne hac)
  have hP' := (isRegularPath_face he hn hab).2 hP
  have hQ' := (isRegularPath_face he hn hbc).2 hQ
  have hR' := (isRegularPath_face he hn hac).2 hR
  obtain ⟨t, ht⟩ := exists_isTopGenerator_common H.one H.fst hP₀ hP' ⟨t₀, ht₀⟩
  obtain ⟨θ, hθ⟩ := exists_isTopGenerator_common H.one H.snd hQ₀ hQ' ⟨θ₀, hθ₀⟩
  obtain ⟨w, hw⟩ := exists_isTopGenerator_common H.one H.top hR₀ hR' ⟨w₀, hw₀⟩
  obtain ⟨φ, hφ⟩ := exists_isUpperMap_of_isTopGenerator (Δ := Δ) (f := .minus)
    (torsionGenerators D m (e a) (e b)) (torsionGenerators D m (e a) (e c)) hP hQ hR hθ
  exact ⟨P, R, t, w, φ, hP, hR, ht, hw, hφ,
    h.sub_mem_range H hP' hR' (hφ.face (hab := hab) he hn) ht hw⟩

end Image

section Corner

variable {f : Flavour} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {S₁ : Set (D.Generator i j)}
  {S₃ : Set (D.Generator i l)}
  (H : IsProductSetting D m f .minus f S₁ (torsionGenerators D m j l) S₃)
  {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn} (hK : Δ.IsRegularFamily 3 J i j l K)
  {v : torsionGenerators D m j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The coefficients of a chain of torsion generators at the second vertex. -/
theorem restrictCoeff_rightProduct_ofBlock (K : D.FamilyOn)
    (v : torsionGenerators D m j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2) :
    restrictCoeff (rightProduct m K (ofBlock _ _ v)) S₁ S₃ = cornerSum (fun (x : S₁)
      (y : torsionGenerators D m j l) (z : S₃) => triangles m K x.1 y.1 z.1) v :=
  funext₃ fun x z n => cornerSum_ofBlock (c := triangles m K) v x.1 z.1 n

include H hK

/-- They are of the flavour. -/
theorem hasFlavour_rightProduct_ofBlock :
    HasFlavour f (restrictCoeff (rightProduct m K (ofBlock _ _ v)) S₁ S₃) := by
  rw [restrictCoeff_rightProduct_ofBlock]
  exact ((isTriangleCount_triangles H.ne.1 H.ne.2.1 hK).hasProductFlavour H).cornerSum _

/-- **Cycles in the corner** that differ from a top generator by a boundary give the map of a change
of the upper circles. -/
theorem IsUpperMap.areHomotopicAt_of_sub_mem_range (hP : Δ.IsRegularPath 3 i j hij (J i j))
    (hQ : Δ.IsRegularPath 3 j l hjl (J j l)) (hR : Δ.IsRegularPath 3 i l hil (J i l))
    {w : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hw : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) w)
    (hv : levelDifferential (restrictCoeff (discs m (J j l)) (torsionGenerators D m j l)
      (torsionGenerators D m j l)) (Iic 0) v = 0)
    (hvw : v - torsionPart m w ∈ LinearMap.range (levelDifferential (restrictCoeff (discs m (J j l))
      (torsionGenerators D m j l) (torsionGenerators D m j l)) (Iic 0)))
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl (J i j) (J i l) φ) :
    AreHomotopicAt m (J i j) (J i l) (levelMap (restrictCoeff (rightProduct m K (ofBlock _ _ v)) S₁
      S₃) f.levels) φ := by
  obtain ⟨A, hA⟩ := exists_joining S₁ hP hP
  obtain ⟨B, hB⟩ := exists_joining (torsionGenerators D m j l) hQ hQ
  obtain ⟨C, hC⟩ := exists_joining S₃ hR hR
  have hc := isTriangleCount_triangles (m := m) (S₁ := S₁) (S₂ := torsionGenerators D m j l)
    (S₃ := S₃) hij hjl hK
  let δ := levelDifferential (restrictCoeff (discs m (J j l)) (torsionGenerators D m j l)
    (torsionGenerators D m j l)) (Iic 0)
  let β := levelMap (restrictCoeff (strips m B) (torsionGenerators D m j l)
    (torsionGenerators D m j l)) (Iic 0)
  have hβ : β ∘ₗ δ = δ ∘ₗ β := (bijective_levelMap_of_joining (D := D.pair j l hjl) H.one m
    (by norm_num) ENNReal.ofNat_ne_top H.snd hB (Iic (0 : ℤ))).2
  have hw₀ : β (torsionPart m w) - torsionPart m w ∈ LinearMap.range δ :=
    levelMap_strips_sub_mem_range H.one (by norm_num) ENNReal.ofNat_ne_top H.snd hB hw hw
  have hv₀ : β v - torsionPart m w ∈ LinearMap.range δ := by
    obtain ⟨u, hu⟩ := hvw
    have : β v - β (torsionPart m w) ∈ LinearMap.range δ :=
      ⟨β u, by rw [← map_sub, ← hu]; exact (LinearMap.congr_fun hβ u).symm⟩
    simpa using add_mem this hw₀
  have hw₁ := levelDifferential_torsionPart hjl hw
  have e₁ := hc.square_right (by norm_num) ENNReal.ofNat_ne_top hP hP hQ hQ hR hR hc hA hB hC H hv
    hw₁ hv₀
  have e₂ := hc.square_right (by norm_num) ENNReal.ofNat_ne_top hP hP hQ hQ hR hR hc hA hB hC H hw₁
    hw₁ hw₀
  obtain ⟨hC', hC''⟩ := H.top.isEquivariantChainMap_joiningMap (m := m) H.one hC
  have h := isUpperMap_rightProduct (m := m) (f := f) (S₁ := S₁) (S₃ := S₃) hij hjl hK hw hQ
  rw [restrictCoeff_rightProduct hjl hw] at h
  rw [restrictCoeff_rightProduct_ofBlock]
  exact ((e₁.trans e₂.symm).of_comp_left hC' hC'').trans (h.areHomotopicAt H hP hR hφ)

end Corner

end FurtherProofs.FloerNaturality
