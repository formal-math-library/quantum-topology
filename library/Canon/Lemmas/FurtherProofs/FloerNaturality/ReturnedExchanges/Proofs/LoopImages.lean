/-
Triangle maps that take the highest class to its image under a loop.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ReturnedExchanges.Proofs.LeibnizRule
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.LoopContinuation

/-!
# Triangle maps and loops on the highest class

The triangle map of a change of the upper circles may take a top generator to the image of a top
generator under the action of a loop, up to a boundary.  Whether it does so depends on the three
families of circles and the loop only, and not on the data and the regular paths.

## Main definitions

* `FurtherProofs.FloerNaturality.HasLoopImage`: changes that act on the highest class as a loop.

## Main results

* `FurtherProofs.FloerNaturality.HasLoopImage.sub_mem_range`: all data and paths.
* `FurtherProofs.FloerNaturality.HasLoopImage.rightProduct_sub_mem_range`: the product of two top
  generators.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles rightProduct HasFlavour)
open FurtherTheory.RibbonMaps (loopDiscs)
open FloerAnalysis.FlavourLevels (restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ Δ' : MultiAnalyticData D} {m : Fin D.k}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {ι : Type*}
  [Fintype ι] {q : ι → D.Surface}

variable (Δ m) in
/-- Some triangle map of the change from the family `j` to `l` takes a top generator to the image of
one under the points `q`, up to a boundary. -/
def HasLoopImage (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (q : ι → D.Surface) : Prop :=
  ∃ P R t w φ, Δ.IsRegularPath 3 i j hij P ∧ Δ.IsRegularPath 3 i l hil R ∧
    IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P t ∧
    IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) R w ∧
    IsUpperMap (S₁ := torsionGenerators D m i j) (S₃ := torsionGenerators D m i l) Δ m .minus hjl P
      R φ ∧
    φ (lowTop m t) - loopMap m .minus (torsionGenerators D m i l) q R (lowTop m w) ∈
      LinearMap.range (pathDifferential m .minus (torsionGenerators D m i l) R)

section Pair

variable {a b : Fin N} {hab : a ≠ b} (hk : D.k = 1)
  (h : IsDiscSetting (D.pair a b hab) .minus (torsionGenerators D m a b)) {P P' : D.PathOn}
  (hP : Δ.IsRegularPath 3 a b hab P) (hP' : Δ.IsRegularPath 3 a b hab P')
  (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e)
  {θ θ' : D.Generator a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  (hθ : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) P θ)
  (hθ' : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) P' θ')
include hk h hP hP' hq hθ hθ'

/-- Continuation maps keep the image of the highest class under a loop. -/
theorem joiningMap_loopMap_sub_mem_range {A : ℝ → D.PathOn} {T : ℝ}
    (hA : IsLowRegularJoining (Δ.pairData a b hab) 3 (torsionGenerators D m a b) A P P' T) :
    joiningMap m .minus (torsionGenerators D m a b) A
        (loopMap m .minus (torsionGenerators D m a b) q P (lowTop m θ)) -
      loopMap m .minus (torsionGenerators D m a b) q P' (lowTop m θ') ∈
        LinearMap.range (pathDifferential m .minus (torsionGenerators D m a b) P') := by
  have e₁ := sub_mem_range_of_areEquivariantlyHomotopic (h.comp_loopMap hk hP hP' hq hA)
    (pathDifferential_lowTop hk h hP hθ)
  have e₂ := sub_mem_range_of_isEquivariantChainMap (h.isEquivariantChainMap_loopMap hk hP' hq)
    (joiningMap_lowTop_sub_mem_range hk h hθ hP' hθ' hA)
  have := add_mem (neg_mem e₁) e₂
  simp only [LinearMap.comp_apply] at this
  convert this using 1
  abel

end Pair

section Data

variable (H : IsProductSetting D m .minus .minus .minus (torsionGenerators D m i j)
  (torsionGenerators D m j l) (torsionGenerators D m i l)) {P P' R R' : D.PathOn}
  {φ φ' : (torsionGenerators D m i j × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2]
    (torsionGenerators D m i l × Flavour.minus.levels →₀ ZMod 2)}
  {t t' : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  {w w' : D.Generator i l × ↥(Iic (0 : ℤ)) →₀ ZMod 2} (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e)
include H hq

/-- Whether the highest class is taken to its image under a loop does not depend on the paths. -/
theorem IsUpperMap.loopMap_sub_mem_range (hP : Δ.IsRegularPath 3 i j hij P)
    (hR : Δ.IsRegularPath 3 i l hil R) (hφ : IsUpperMap Δ m .minus hjl P R φ)
    (ht : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P t)
    (hw : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) R w)
    (h : φ (lowTop m t) - loopMap m .minus (torsionGenerators D m i l) q R (lowTop m w) ∈
      LinearMap.range (pathDifferential m .minus (torsionGenerators D m i l) R))
    (hP' : Δ.IsRegularPath 3 i j hij P') (hR' : Δ.IsRegularPath 3 i l hil R')
    (hφ' : IsUpperMap Δ m .minus hjl P' R' φ')
    (ht' : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P' t')
    (hw' : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) R' w') :
    φ' (lowTop m t') - loopMap m .minus (torsionGenerators D m i l) q R' (lowTop m w') ∈
      LinearMap.range (pathDifferential m .minus (torsionGenerators D m i l) R') := by
  obtain ⟨A, hA⟩ := exists_joining (torsionGenerators D m i j) hP hP'
  obtain ⟨C, hC⟩ := exists_joining (torsionGenerators D m i l) hR hR'
  have e₁ := sub_mem_range_of_areEquivariantlyHomotopic
    (hφ.comp_joining H hP hR hP' hR' hφ' hA hC) (pathDifferential_lowTop H.one H.fst hP ht)
  have e₂ := sub_mem_range_of_isEquivariantChainMap (hφ'.areHomotopicAt H hP' hR' hφ').1
    (joiningMap_lowTop_sub_mem_range H.one H.fst ht hP' ht' hA)
  have e₃ := sub_mem_range_of_isEquivariantChainMap
    (H.top.isEquivariantChainMap_joiningMap (m := m) H.one hC).1 h
  have e₄ := joiningMap_loopMap_sub_mem_range H.one H.top hR hR' hq hw hw' hC
  have := add_mem (sub_mem (add_mem e₃ e₄) e₁) (neg_mem e₂)
  simp only [LinearMap.comp_apply] at this
  convert this using 1
  abel

/-- **Whether the highest class is taken to its image under a loop** does not depend on the data. -/
theorem HasLoopImage.sub_mem_range (h : HasLoopImage Δ m hij hjl hil q)
    (hP : Δ'.IsRegularPath 3 i j hij P) (hR : Δ'.IsRegularPath 3 i l hil R)
    (hφ : IsUpperMap Δ' m .minus hjl P R φ)
    (ht : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P t)
    (hw : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) R w) :
    φ (lowTop m t) - loopMap m .minus (torsionGenerators D m i l) q R (lowTop m w) ∈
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
  have e₁ := hφ₀.loopMap_sub_mem_range H hq hP₀ hR₀ ht₀ hw₀ h₀ hP₁ hR₁ hφ₁ ht₁ hw₁
  have e₂ := sub_mem_range_of_areEquivariantlyHomotopic (hφ₁.areHomotopicAt_common H
    (fun Q hQ => exists_isTopGenerator_common H.one H.snd hQ₀ hQ ⟨θ₀, hθ₀⟩) hP₁ hR₁ hP₁' hR₁' hψ₁)
    (pathDifferential_lowTop H.one H.fst hP₁ ht₁)
  refine hψ₁.loopMap_sub_mem_range H hq hP₁' hR₁' ht₁ hw₁ ?_ hP hR hφ ht hw
  convert sub_mem e₁ e₂ using 1
  abel

/-- **The product of two top generators** differs from the image of a top generator under a loop by
a boundary, for all data. -/
theorem HasLoopImage.rightProduct_sub_mem_range (h : HasLoopImage Δ m hij hjl hil q)
    {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn} {u : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hP : Δ'.IsRegularPath 3 i j hij (J i j)) (hQ : Δ'.IsRegularPath 3 j l hjl (J j l))
    (hR : Δ'.IsRegularPath 3 i l hil (J i l)) (hK : Δ'.IsRegularFamily 3 J i j l K)
    (ht : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) (J i j) t)
    (hu : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) u)
    (hw : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) (J i l) w) :
    levelMap (restrictCoeff (rightProduct m K u) (torsionGenerators D m i j)
        (torsionGenerators D m i l)) (Iic 0) (torsionPart m t) -
      levelMap (restrictCoeff (loopDiscs (D.curve i) (D.curve l) (D.w m) q (J i l))
        (torsionGenerators D m i l) (torsionGenerators D m i l)) (Iic 0) (torsionPart m w) ∈
      LinearMap.range (levelDifferential (restrictCoeff (discs m (J i l))
        (torsionGenerators D m i l) (torsionGenerators D m i l)) (Iic 0)) := by
  have := (D.pair i l hil).finite_generator
  have hF := hasFlavour_rightProduct hK hu H
  have hL := H.top.hasFlavour_loopDiscs (m := m) (q := q) H.one hR
  have hφ := isUpperMap_rightProduct (m := m) (f := .minus) (S₁ := torsionGenerators D m i j)
    (S₃ := torsionGenerators D m i l) hij hjl hK hu hQ
  refine (shiftDown_mem_range_iff (H.top.hasFlavour_discs (m := m) (by norm_num)
    ENNReal.ofNat_ne_top H.one hR)).1 ?_
  rw [map_sub, shiftDown_levelMap (hF.finite (by simp [Flavour.minus])) hF.neg,
    shiftDown_levelMap (hL.finite (by simp [Flavour.minus])) hL.neg]
  exact h.sub_mem_range H hq hP hR hφ ht hw

end Data

end FurtherProofs.FloerNaturality
