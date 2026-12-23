/-
The Chern pairing is unchanged by splicing discs.
-/
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.QuadraticIndex

/-!
# Sorting triangles by their Chern values

A disc spliced at a vertex adds its multiplicities to those of a class of triangles and its index
to the index, so it carries translates to translates and moves all numbers `μ - 2 n_z` equally.
The Chern pairing with a triply periodic domain is therefore unchanged, and its values sort the
classes of triangles invariantly under splicing, as the `Spin^c` structures of the cobordism do
(Ozsváth and Szabó, Section 8.1.4).

## Main results

* `FloerTheory.NegativeDefinite.exists_chern_sorting`: the sorting by the values.
-/

open scoped Manifold
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x x' y y' v v' : SymmetricProductSpace S d}
  {P : S → ℤ} {l : ℤ}

/-- A map of classes of triangles that carries translates to translates and adds one number to
every `μ - 2 n_z` keeps the pairing. -/
theorem hasTriangleChernPairing_of_shift
    (T : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v →
      TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' y' v')
    (s : ℤ) (htr : ∀ ψ ψ' R, IsTranslatedBy ψ ψ' R → IsTranslatedBy (T ψ) (T ψ') R)
    (hshift : ∀ ψ F, HasShiftedIndex z ψ F → HasShiftedIndex z (T ψ) (F + s))
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    (hl : HasTriangleChernPairing z ψ P l) : HasTriangleChernPairing z (T ψ) P l := by
  obtain ⟨ψ₁, ψ₂, F₁, F₂, t₁, t₂, f₁, f₂, e⟩ := hl
  exact ⟨T ψ₁, T ψ₂, F₁ + s, F₂ + s, htr _ _ _ t₁, htr _ _ _ t₂, hshift _ _ f₁, hshift _ _ f₂,
    by omega⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A point off the three families is off each circle. -/
theorem notMem_of_mem_offTriple {p : S} (hp : p ∈ offTriple a b c) :
    (∀ k, p ∉ (range ∘ a) k) ∧ (∀ k, p ∉ (range ∘ b) k) ∧ ∀ k, p ∉ (range ∘ c) k := by
  simpa [offTriple, circleSet, not_or, and_assoc] using hp

variable (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
  (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c) (hz : z ∈ offTriple a b c)
include ha hb hc hab hbc hac hz

/-- Splicing at the first vertex keeps the pairing. -/
theorem hasTriangleChernPairing_spliceFirst
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x')
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' y v}
    (hl : HasTriangleChernPairing z ψ P l) :
    HasTriangleChernPairing z (spliceFirst φ ψ) P l := by
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
  obtain ⟨hza, hzb, hzc⟩ := notMem_of_mem_offTriple hz
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hza hzb φ
  refine hasTriangleChernPairing_of_shift (spliceFirst φ) (μ - 2 * n) (fun ψ₁ ψ₂ R h => ?_)
    (fun ψ₁ F hF => ?_) hl
  · obtain ⟨k, hk⟩ := h
    refine ⟨k, fun p hp => ?_⟩
    obtain ⟨hpa, hpb, hpc⟩ := notMem_of_mem_offTriple hp
    obtain ⟨n₁, hn₁⟩ := CLS.exists_hasClassMultiplicity hpa hpb φ
    obtain ⟨m, hm, hm'⟩ := hk p hp
    exact ⟨n₁ + m, isTriangleMultiplicity_spliceFirst hpa hpb hpc hn₁ hm,
      by simpa only [add_assoc] using isTriangleMultiplicity_spliceFirst hpa hpb hpc hn₁ hm'⟩
  · obtain ⟨ν, m, hν, hm, rfl⟩ := hF
    exact ⟨μ + ν, n + m, Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hμ hν,
      isTriangleMultiplicity_spliceFirst hza hzb hzc hn hm, by ring⟩

/-- Splicing at the second vertex keeps the pairing. -/
theorem hasTriangleChernPairing_spliceSecond
    (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) y y')
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y' v}
    (hl : HasTriangleChernPairing z ψ P l) :
    HasTriangleChernPairing z (spliceSecond φ ψ) P l := by
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hb hc hbc φ
  obtain ⟨hza, hzb, hzc⟩ := notMem_of_mem_offTriple hz
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hzb hzc φ
  refine hasTriangleChernPairing_of_shift (spliceSecond φ) (μ - 2 * n) (fun ψ₁ ψ₂ R h => ?_)
    (fun ψ₁ F hF => ?_) hl
  · obtain ⟨k, hk⟩ := h
    refine ⟨k, fun p hp => ?_⟩
    obtain ⟨hpa, hpb, hpc⟩ := notMem_of_mem_offTriple hp
    obtain ⟨n₁, hn₁⟩ := CLS.exists_hasClassMultiplicity hpb hpc φ
    obtain ⟨m, hm, hm'⟩ := hk p hp
    exact ⟨n₁ + m, isTriangleMultiplicity_spliceSecond hpa hpb hpc hn₁ hm,
      by simpa only [add_assoc] using isTriangleMultiplicity_spliceSecond hpa hpb hpc hn₁ hm'⟩
  · obtain ⟨ν, m, hν, hm, rfl⟩ := hF
    exact ⟨μ + ν, n + m, Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hμ hν,
      isTriangleMultiplicity_spliceSecond hza hzb hzc hn hm, by ring⟩

/-- Splicing at the third vertex keeps the pairing. -/
theorem hasTriangleChernPairing_spliceThird
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v'}
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v' v)
    (hl : HasTriangleChernPairing z ψ P l) :
    HasTriangleChernPairing z (spliceThird ψ φ) P l := by
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hc hac φ
  obtain ⟨hza, hzb, hzc⟩ := notMem_of_mem_offTriple hz
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hza hzc φ
  refine hasTriangleChernPairing_of_shift (fun ψ => spliceThird ψ φ) (μ - 2 * n)
    (fun ψ₁ ψ₂ R h => ?_) (fun ψ₁ F hF => ?_) hl
  · obtain ⟨k, hk⟩ := h
    refine ⟨k, fun p hp => ?_⟩
    obtain ⟨hpa, hpb, hpc⟩ := notMem_of_mem_offTriple hp
    obtain ⟨n₁, hn₁⟩ := CLS.exists_hasClassMultiplicity hpa hpc φ
    obtain ⟨m, hm, hm'⟩ := hk p hp
    refine ⟨m + n₁, isTriangleMultiplicity_spliceThird hpa hpb hpc hm hn₁, ?_⟩
    convert isTriangleMultiplicity_spliceThird hpa hpb hpc hm' hn₁ using 1
    ring
  · obtain ⟨ν, m, hν, hm, rfl⟩ := hF
    exact ⟨ν + μ, m + n, Polygon.isTriangleIndex_spliceThird ha hb hc hab hbc hac hν hμ,
      isTriangleMultiplicity_spliceThird hza hzb hzc hm hn, by ring⟩

omit ha hb hc hab hbc hac hz in
/-- **The Chern values of a pointed triple sort the classes of triangles invariantly under
splicing.** -/
theorem exists_chern_sorting (hd : 2 ≤ d) (hT : IsPointedTriple a b c z)
    (hP : IsTriplyPeriodicDomain a b c z P) :
    ∃ κ : ∀ x y v : SymmetricProductSpace S d,
        TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v → ℤ,
      (∀ x y v ψ, HasTriangleChernPairing z ψ P (κ x y v ψ)) ∧
      (∀ x x' y v φ (ψ : TriangleClass _ _ _ x' y v), κ x y v (spliceFirst φ ψ) = κ x' y v ψ) ∧
      (∀ x y y' v φ (ψ : TriangleClass _ _ _ x y' v), κ x y v (spliceSecond φ ψ) = κ x y' v ψ) ∧
      ∀ x y v' v (ψ : TriangleClass _ _ _ x y v') φ,
        κ x y v (spliceThird ψ φ) = κ x y v' ψ := by
  have hcross : ∀ {g g' : Fin d → Circle → S}, IsTransversePair g g' → Crosses g g' :=
    fun h i j s t e h0 => h i j s t e (by simp [crossingSign, h0])
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1
  have hb := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1
  have hc := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1
  have hab := hcross hT.2.2.2.2.1
  have hac := hcross hT.2.2.2.2.2.1
  have hbc := hcross hT.2.2.2.2.2.2.1
  have hz : z ∈ offTriple a b c := by
    rintro ((h | h) | h)
    exacts [hT.2.1.2.2.2 h, hT.2.2.1.2.2.2 h, hT.2.2.2.1.2.2.2 h]
  have hex : ∀ x y v (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) x y v), ∃ k, ∀ l, HasTriangleChernPairing z ψ P l ↔ l = k :=
    fun x y v ψ => by
      obtain ⟨L, -, -, hL⟩ := (hT.hasQuadraticIndex hd (x := x) (y := y) (v := v)).exists_pairing ψ
      exact ⟨L P, hL P hP⟩
  choose κ hκ using hex
  refine ⟨κ, fun x y v ψ => (hκ x y v ψ _).2 rfl, fun x x' y v φ ψ => ?_,
    fun x y y' v φ ψ => ?_, fun x y v' v ψ φ => ?_⟩
  · exact ((hκ _ _ _ _ _).1 (hasTriangleChernPairing_spliceFirst ha hb hc hab hbc hac hz φ
      ((hκ _ _ _ ψ _).2 rfl))).symm
  · exact ((hκ _ _ _ _ _).1 (hasTriangleChernPairing_spliceSecond ha hb hc hab hbc hac hz φ
      ((hκ _ _ _ ψ _).2 rfl))).symm
  · exact ((hκ _ _ _ _ _).1 (hasTriangleChernPairing_spliceThird ha hb hc hab hbc hac hz φ
      ((hκ _ _ _ ψ _).2 rfl))).symm

end FloerTheory.NegativeDefinite

end
