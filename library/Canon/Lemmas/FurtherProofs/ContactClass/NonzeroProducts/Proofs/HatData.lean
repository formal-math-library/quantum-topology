/-
Regular data near data that are regular for curves without the basepoint only.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.Stability
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.TriangleCount
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.NearbyFamilies
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.Basic
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.ModelTriples

/-!
# Data that are regular away from the basepoint

Let three paths and a family over the triangle on an admissible multi-diagram have regular discs and
triangles of low index as far as these avoid the basepoint; nothing is asked of the other ones.
Then there are regular paths and a regular family with the same discs and triangles of the hat
complexes.

## Main definitions

* `FurtherProofs.ContactClass.IsLowHatRegular`: the paths.
* `FurtherProofs.ContactClass.IsHatRegularFamily`: the families.
* `FurtherProofs.ContactClass.toBasedMulti`, `FurtherProofs.ContactClass.toBasedMultiData`: the
  multi-diagram without the count of its circles.

## Main results

* `FurtherProofs.ContactClass.exists_regular_of_isHatRegularFamily`: regular data with their
  counts.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FurtherProofs.FloerNaturality
open scoped Manifold Topology ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.ContactClass

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The discs of the path `P` that avoid the basepoints, have index at most one and are not constant
have index one and are regular. -/
def IsLowHatRegular (D : PointedDiagram)
    (P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (μ : ℤ),
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y φ, (∃ z z', u z ≠ u z') →
    μ = 1 ∧ TR.IsRegularDisc 3 P (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y u

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- The triangles of the family `K` that avoid the basepoints and have index at most zero are
regular. -/
def IsHatRegularFamily (D : MultiDiagram N) (i j l : Fin N) (K : D.FamilyOn) : Prop :=
  ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (ψ : D.TriClass x y v)
    (μ : ℤ), IsWFreeTriangle D.w ψ →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → μ ≤ 0 →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ,
      IsRegularTriangle 3 K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 u

/-- The multi-diagram without the count of its circles. -/
@[reducible] def toBasedMulti (D : MultiDiagram N) : FarFloer.Based.MultiDiagram N where
  two_le := D.two_le
  genus := D.genus
  k := D.k
  d := D.d
  d_pos := D.d_pos
  Surface := D.Surface
  isOfType := D.isOfType
  curve := D.curve
  w := D.w
  curve_isSmoothEmbedding := D.curve_isSmoothEmbedding
  curve_disjoint := D.curve_disjoint
  transverse := D.transverse
  no_triple_point := D.no_triple_point
  w_injective := D.w_injective
  w_notMem := D.w_notMem
  component := D.component

/-- The same data, without the count of circles. -/
@[reducible] def toBasedMultiData (Δ : MultiAnalyticData D) :
    FarFloer.Based.MultiAnalyticData (toBasedMulti D) where
  marked := Δ.marked
  nearDiagonal := Δ.nearDiagonal
  metric := Δ.metric
  exists_isNearlySymmetric := Δ.exists_isNearlySymmetric
  meetsEveryRegion := Δ.meetsEveryRegion
  w_mem := Δ.w_mem
  disjoint_closure := Δ.disjoint_closure

/-- The discs have index at least one. -/
theorem IsLowHatRegular.exists_one_le {hij : i ≠ j} {P : D.PathOn}
    (h : IsLowHatRegular (D.pair i j hij) P) (x y : D.Generator i j) (φ : D.DiscClass x y)
    (hφ : IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ)
    (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 y.1 φ) (hne : ∃ z z', u z ≠ u z') :
    ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ ν := by
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex (D := D.pair i j hij) φ
  rcases le_total 1 μ with h1 | h1
  · exact ⟨μ, h1, hμ⟩
  · exact ⟨μ, (h x y φ μ hφ hμ h1 u hu hne).1.ge, hμ⟩

/-- A path of two families whose low discs without the basepoints are regular is a limit of regular
paths with its differential. -/
theorem IsLowHatRegular.exists_seq (Δ : MultiAnalyticData D) (hij : i ≠ j)
    (hD : D.IsAdmissible) {P : D.PathOn}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (hP' : IsLowHatRegular (D.pair i j hij) P) :
    ∃ P₁ : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      Tendsto P₁ atTop (𝓝 P) ∧ ∀ n, Δ.IsRegularPath 3 i j hij (P₁ n) ∧
        (D.pair i j hij).hatDifferential (P₁ n) = (D.pair i j hij).hatDifferential P := by
  have : (NeckTriangles.nearPaths Δ hij P).IsCountablyGenerated :=
    (Δ.pairData i j hij).isCountablyGenerated_nhdsWithin_isPath hP
  have key := FloerTheory.BorderedUniqueness.eventually_forall_finite_and_ncard_eq
    ((toBasedMultiData Δ).pairData i j hij) (p := 3) (by norm_num) ENNReal.ofNat_ne_top
    (hD.pair hij) hP (w := D.w) (fun m => ((toBasedMulti D).pair i j hij).w_notMem m) Subset.rfl
    fun x y ψ μ hμ hψ hψμ u hu hne => (hP' x y ψ μ hψ hψμ hμ u hu hne).2
  obtain ⟨P₁, hlim, hP₁⟩ := @exists_seq_forall_of_frequently _ _ _ this
    ((frequently_isRegularPath Δ hij hP).and_eventually key)
  refine ⟨P₁, hlim.mono_right nhdsWithin_le_nhds, fun n => ⟨(hP₁ n).1, ?_⟩⟩
  refine congrArg (Finsupp.linearCombination (ZMod 2)) (funext fun x => finsum_congr fun y =>
    congrArg (Finsupp.single y) (finsum_congr fun φ => ?_))
  split_ifs with h
  · exact congrArg Nat.cast ((hP₁ n).2 x y φ (fun m => (h.2.2 m).1) h.1).2
  · rfl

/-- **Regular data with the counts of data that are regular away from the basepoints.** -/
theorem exists_regular_of_isHatRegularFamily (Δ : MultiAnalyticData D) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (hD : D.IsAdmissible) {P Q R : D.PathOn}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (hQ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Q)
    (hR : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric R)
    (hP' : IsLowHatRegular (D.pair i j hij) P) (hQ' : IsLowHatRegular (D.pair j l hjl) Q)
    (hR' : IsLowHatRegular (D.pair i l hil) R) {K : D.FamilyOn} {T : ℝ} (hT : 1 ≤ T)
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric P Q R T K) (hK' : IsHatRegularFamily D i j l K) :
    ∃ (P₁ Q₁ R₁ : D.PathOn) (K₁ : D.FamilyOn), Δ.IsRegularPath 3 i j hij P₁ ∧
      Δ.IsRegularPath 3 j l hjl Q₁ ∧ Δ.IsRegularPath 3 i l hil R₁ ∧
      IsFamilyOver Δ i j l P₁ Q₁ R₁ K₁ ∧
      (D.pair i j hij).hatDifferential P₁ = (D.pair i j hij).hatDifferential P ∧
      (D.pair j l hjl).hatDifferential Q₁ = (D.pair j l hjl).hatDifferential Q ∧
      (D.pair i l hil).hatDifferential R₁ = (D.pair i l hil).hatDifferential R ∧
      triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K₁ =
        triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K := by
  obtain ⟨P₁, hPlim, hP₁⟩ := hP'.exists_seq Δ hij hD hP
  obtain ⟨Q₁, hQlim, hQ₁⟩ := hQ'.exists_seq Δ hjl hD hQ
  obtain ⟨R₁, hRlim, hR₁⟩ := hR'.exists_seq Δ hil hD hR
  obtain ⟨F, hF⟩ := Δ.exists_isNearlySymmetric
  let J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    ![P, Q, R]
  let J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    fun n => ![P₁ n, Q₁ n, R₁ n]
  have hJ₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (J₀ k) := fun k => by fin_cases k <;> assumption
  have hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (J n k) := fun n k => by
    fin_cases k
    exacts [(hP₁ n).1.path, (hQ₁ n).1.path, (hR₁ n).1.path]
  have hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (J₀ k)) := fun k => by
    fin_cases k <;> assumption
  obtain ⟨K₁, hK₁, hKlim⟩ := FloerTheory.BorderedUniqueness.exists_seq_tendsto_triangleFamily
    (hF i j).1 (hF j l).1 hT hJ₀ hK hJ hlim
    fun n => holdsForGenericTriangleFamily_isFamilyOver Δ hij hjl hil (hJ n 0) (hJ n 1) (hJ n 2)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hK₁
  have hcount := FloerTheory.BorderedUniqueness.eventually_ncard_rigidTriangles_eq
    (toBasedMultiData Δ) (p := 3) (w := D.w) hij hjl hil (by norm_num) ENNReal.ofNat_ne_top hD
    (fun m h => (mem_iUnion.1 h).elim fun a => D.w_notMem m a) Subset.rfl hJ₀ hK hP'.exists_one_le
    hQ'.exists_one_le hR'.exists_one_le (Start := fun _ _ => True) (fun _ _ _ _ _ _ _ _ => id)
    (fun _ _ _ _ _ _ _ _ => id) (fun x y v c μ _ hμ hc hcμ u hu => hK' x y v c μ hc hcμ hμ u hu)
    (J := fun n => J (n + n₀)) (fun n => hJ _) (F := fun n => K₁ (n + n₀))
    (fun n => (hn₀ _ le_add_self).1) (hKlim.comp (tendsto_add_atTop_nat n₀))
    ((hlim 1).comp (tendsto_add_atTop_nat n₀)) (Eventually.of_forall fun n x y v c _ hc _ _ => hc)
  obtain ⟨n, hn⟩ := hcount.exists
  refine ⟨P₁ (n + n₀), Q₁ (n + n₀), R₁ (n + n₀), K₁ (n + n₀), (hP₁ _).1, (hQ₁ _).1, (hR₁ _).1,
    (hn₀ _ le_add_self).2, (hP₁ _).2, (hQ₁ _).2, (hR₁ _).2, ?_⟩
  refine congrArg (fun f => (Finsupp.linearCombination (ZMod 2) f).comp
    (finsuppTensorFinsupp' (ZMod 2) _ _).toLinearMap) (funext fun q => finsum_congr fun v => ?_)
  exact congrArg (fun k : ℕ => Finsupp.single v (k : ZMod 2)) (hn q.1 q.2 v trivial)

end FurtherProofs.ContactClass

end
