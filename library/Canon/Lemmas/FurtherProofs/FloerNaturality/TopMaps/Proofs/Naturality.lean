/-
Triangle maps with a top generator in a corner: one map up to homotopy, natural for continuation.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.LowTop
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.TopStrips

/-!
# Triangle maps with a top generator in a corner

For equivalent families of circles the triangles with a top generator in the corner of their pair
give chain maps between the complexes of the two pairs with a third family.  Up to homotopy the map
does not depend on the path at that corner, on the top generator and on the family over the
triangle, and it is natural for continuation maps of both complexes.

## Main definitions

* `FurtherProofs.FloerNaturality.pathDifferential`: the complex of a path on a set of generators.
* `FurtherProofs.FloerNaturality.AreHomotopicAt`: homotopic maps of such complexes.
* `FurtherProofs.FloerNaturality.IsUpperMap`, `FurtherProofs.FloerNaturality.IsLowerMap`: the
  triangle maps with a top generator at the second or first vertex.

## Main results

* `FurtherProofs.FloerNaturality.IsUpperMap.comp_joining`,
  `FurtherProofs.FloerNaturality.IsLowerMap.comp_joining`: they are natural for continuation maps.
* `FurtherProofs.FloerNaturality.IsUpperMap.areHomotopicAt`,
  `FurtherProofs.FloerNaturality.IsLowerMap.areHomotopicAt`: any two are homotopic.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs)
open FloerTheory.TriangleEdges (cornerSum)
open FloerAnalysis.FlavourLevels (restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {a b i j l : Fin N}

/-- The differential of a path on the chains of a set of generators. -/
abbrev pathDifferential (m : Fin D.k) (f : Flavour) (S : Set (D.Generator a b)) (P : D.PathOn) :
    Module.End (ZMod 2) (S × f.levels →₀ ZMod 2) :=
  levelDifferential (restrictCoeff (discs m P) S S) f.levels

/-- Homotopic maps between the complexes of two paths on two sets of generators. -/
abbrev AreHomotopicAt (m : Fin D.k) {f : Flavour} {S : Set (D.Generator a b)}
    {S' : Set (D.Generator i j)} (P P' : D.PathOn)
    (φ ψ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)) : Prop :=
  AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S f.levels) (pathDifferential m f S P)
    (lowerLevel (ZMod 2) S' f.levels) (pathDifferential m f S' P') φ ψ

/-- The continuation map of a family of paths. -/
abbrev joiningMap (m : Fin D.k) (f : Flavour) (S : Set (D.Generator a b)) (A : ℝ → D.PathOn) :
    (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S × f.levels →₀ ZMod 2) :=
  levelMap (restrictCoeff (strips m A) S S) f.levels

section Joining

variable {Δ : MultiAnalyticData D} {m : Fin D.k} {f : Flavour} [Fact (1 ≤ (3 : ℝ≥0∞))] {hab : a ≠ b}
  {S : Set (D.Generator a b)} {P P' : D.PathOn}

/-- Two regular paths have a joining. -/
theorem exists_joining (S : Set (D.Generator a b)) (hP : Δ.IsRegularPath 3 a b hab P)
    (hP' : Δ.IsRegularPath 3 a b hab P') :
    ∃ A, IsLowRegularJoining (Δ.pairData a b hab) 3 S A P P' 1 :=
  (exists_isLowRegularJoining (Δ.pairData a b hab) (by norm_num) ENNReal.ofNat_ne_top
    (isLowRegular_of_isRegularPath hP S) (isLowRegular_of_isRegularPath hP' S) hP.path
      hP'.path).imp fun _ h => h.1

/-- The map of a joining is a bijective chain map. -/
theorem IsDiscSetting.isEquivariantChainMap_joiningMap (h : IsDiscSetting (D.pair a b hab) f S)
    (hk : D.k = 1) {A : ℝ → D.PathOn} {T : ℝ}
    (hA : IsLowRegularJoining (Δ.pairData a b hab) 3 S A P P' T) :
    IsEquivariantChainMap (lowerLevel (ZMod 2) S f.levels) (pathDifferential m f S P)
        (lowerLevel (ZMod 2) S f.levels) (pathDifferential m f S P') (joiningMap m f S A) ∧
      Function.Bijective (joiningMap m f S A) := by
  obtain ⟨g, hg, hb, -⟩ := hA.exists_bijective_inducesOnHomology hk m (by norm_num)
    ENNReal.ofNat_ne_top h.closed f h.antichain h.strong
  exact ⟨⟨hg.2.1, hg.1⟩, hb⟩

end Joining

/-- The chain `φ` counts triangles with a top generator at the second vertex, the paths `P` and `R`
being at the two others. -/
def IsUpperMap (Δ : MultiAnalyticData D) [Fact (1 ≤ (3 : ℝ≥0∞))] (m : Fin D.k) (f : Flavour)
    (hjl : j ≠ l) {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)} (P R : D.PathOn)
    (φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)) : Prop :=
  ∃ Q θ c, Δ.IsRegularPath 3 j l hjl Q ∧
    IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) Q θ ∧
    IsTriangleCount Δ 3 m (trianglePaths i l P Q R) S₁ (torsionGenerators D m j l) S₃ c ∧
    φ = levelMap (cornerSum (fun (x : S₁) (y : torsionGenerators D m j l) (v : S₃) => c x y v)
      (torsionPart m θ)) f.levels

/-- The chain `φ` counts triangles with a top generator at the first vertex, the paths `Q` and `R`
being at the two others. -/
def IsLowerMap (Δ : MultiAnalyticData D) [Fact (1 ≤ (3 : ℝ≥0∞))] (m : Fin D.k) (f : Flavour)
    (hij : i ≠ j) {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)} (Q R : D.PathOn)
    (φ : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)) : Prop :=
  ∃ P θ c, Δ.IsRegularPath 3 i j hij P ∧
    IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P θ ∧
    IsTriangleCount Δ 3 m (trianglePaths i l P Q R) (torsionGenerators D m i j) S₂ S₃ c ∧
    φ = levelMap (cornerSum (fun (y : S₂) (x : torsionGenerators D m i j) (v : S₃) => c x y v)
      (torsionPart m θ)) f.levels

variable {Δ : MultiAnalyticData D} {m : Fin D.k} {f : Flavour} [Fact (1 ≤ (3 : ℝ≥0∞))] {hij : i ≠ j}
  {hjl : j ≠ l} {hil : i ≠ l} {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)}
  {S₃ : Set (D.Generator i l)}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A top generator is a cycle of torsion generators. -/
theorem levelDifferential_torsionPart (hab : a ≠ b) {Q : D.PathOn}
    {θ : D.Generator a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) Q θ) :
    levelDifferential (restrictCoeff (discs m Q) (torsionGenerators D m a b)
      (torsionGenerators D m a b)) (Iic 0) (torsionPart m θ) = 0 :=
  have ⟨_, _, _, _, h⟩ := exists_isTopCycle_torsionPart hab hθ
  h.differential_eq_zero

section Upper

variable (H : IsProductSetting D m f .minus f S₁ (torsionGenerators D m j l) S₃)
  {P P' R R' : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
  {φ φ' : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
  (hφ : IsUpperMap Δ m f hjl P R φ)

include H hP hR hφ

/-- **Maps with a top generator at the second vertex are natural** for continuation maps. -/
theorem IsUpperMap.comp_joining (hP' : Δ.IsRegularPath 3 i j hij P')
    (hR' : Δ.IsRegularPath 3 i l hil R') (hφ' : IsUpperMap Δ m f hjl P' R' φ') {A C : ℝ → D.PathOn}
    {T T' : ℝ} (hA : IsLowRegularJoining (Δ.pairData i j hij) 3 S₁ A P P' T)
    (hC : IsLowRegularJoining (Δ.pairData i l hil) 3 S₃ C R R' T') :
    AreHomotopicAt m P R' (joiningMap m f S₃ C ∘ₗ φ) (φ' ∘ₗ joiningMap m f S₁ A) := by
  obtain ⟨Q, θ, c, hQ, hθ, hc, rfl⟩ := hφ
  obtain ⟨Q', θ', c', hQ', hθ', hc', rfl⟩ := hφ'
  obtain ⟨B, hB⟩ := exists_joining (torsionGenerators D m j l) hQ hQ'
  exact hc.square_right (by norm_num) ENNReal.ofNat_ne_top hP hP' hQ hQ' hR hR' hc' hA hB hC H
    (levelDifferential_torsionPart hjl hθ) (levelDifferential_torsionPart hjl hθ')
    (levelMap_strips_sub_mem_range H.one (by norm_num) ENNReal.ofNat_ne_top H.snd hB hθ hθ')

/-- **Any two maps with a top generator at the second vertex** are homotopic. -/
theorem IsUpperMap.areHomotopicAt (hφ' : IsUpperMap Δ m f hjl P R φ') :
    AreHomotopicAt m P R φ φ' := by
  obtain ⟨A, hA⟩ := exists_joining S₁ hP hP
  obtain ⟨C, hC⟩ := exists_joining S₃ hR hR
  obtain ⟨h, hb⟩ := H.fst.isEquivariantChainMap_joiningMap (m := m) H.one hA
  exact ((hφ.comp_joining H hP hR hP hR hφ hA hC).symm.trans
    (hφ.comp_joining H hP hR hP hR hφ' hA hC)).of_comp_right h hb

end Upper

section Lower

variable (H : IsProductSetting D m .minus f f (torsionGenerators D m i j) S₂ S₃)
  {Q Q' R R' : D.PathOn} (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R)
  {φ φ' : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
  (hφ : IsLowerMap Δ m f hij Q R φ)

include H hQ hR hφ

/-- **Maps with a top generator at the first vertex are natural** for continuation maps. -/
theorem IsLowerMap.comp_joining (hQ' : Δ.IsRegularPath 3 j l hjl Q')
    (hR' : Δ.IsRegularPath 3 i l hil R') (hφ' : IsLowerMap Δ m f hij Q' R' φ') {B C : ℝ → D.PathOn}
    {T T' : ℝ} (hB : IsLowRegularJoining (Δ.pairData j l hjl) 3 S₂ B Q Q' T)
    (hC : IsLowRegularJoining (Δ.pairData i l hil) 3 S₃ C R R' T') :
    AreHomotopicAt m Q R' (joiningMap m f S₃ C ∘ₗ φ) (φ' ∘ₗ joiningMap m f S₂ B) := by
  obtain ⟨P, θ, c, hP, hθ, hc, rfl⟩ := hφ
  obtain ⟨P', θ', c', hP', hθ', hc', rfl⟩ := hφ'
  obtain ⟨A, hA⟩ := exists_joining (torsionGenerators D m i j) hP hP'
  exact hc.square_left (by norm_num) ENNReal.ofNat_ne_top hP hP' hQ hQ' hR hR' hc' hA hB hC H
    (levelDifferential_torsionPart hij hθ) (levelDifferential_torsionPart hij hθ')
    (levelMap_strips_sub_mem_range H.one (by norm_num) ENNReal.ofNat_ne_top H.fst hA hθ hθ')

/-- **Any two maps with a top generator at the first vertex** are homotopic. -/
theorem IsLowerMap.areHomotopicAt (hφ' : IsLowerMap Δ m f hij Q R φ') :
    AreHomotopicAt m Q R φ φ' := by
  obtain ⟨B, hB⟩ := exists_joining S₂ hQ hQ
  obtain ⟨C, hC⟩ := exists_joining S₃ hR hR
  obtain ⟨h, hb⟩ := H.snd.isEquivariantChainMap_joiningMap (m := m) H.one hB
  exact ((hφ.comp_joining H hQ hR hQ hR hφ hB hC).symm.trans
    (hφ.comp_joining H hQ hR hQ hR hφ' hB hC)).of_comp_right h hb

end Lower

end FurtherProofs.FloerNaturality
