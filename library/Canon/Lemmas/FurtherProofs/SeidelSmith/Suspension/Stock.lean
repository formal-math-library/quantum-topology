/-
The stock of the structures on a product that cover the complex structure of the second factor.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Shear
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.FormStock

/-!
# Sheared structures as a stock of paths

The structures on a product that cover the complex structure of the base and are given on the
fibres are the smooth paths with values in closed sets of endomorphisms, so they form a Baire space.
Adding shears moves each of them inside this space, so they are a stock of paths.

## Main definitions

* `SeidelSmith.shearedValues J O`: the values of the structures.
* `SeidelSmith.shearSum A Z a`: the structure `A` plus a combination of the shears `Z i`.

## Main results

* `SeidelSmith.isPathStock_sheared`: the structures are a stock of paths.
* `SeidelSmith.baireSpace_sheared`: they are a Baire space.
-/

open Set HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.GLUB (flatPath)
open FloerAnalysis.PathSpace (chartDomain smoothPaths)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

section Linear

variable {d n : ℕ} {T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {L : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)}

/-- The endomorphisms with the vertical part `T` that cover multiplication by `i`. -/
theorem exists_eq_shearedMap_iff : (∃ b, L = shearedMap T b) ↔
    (∀ a, L (joinEquiv d n (a, 0)) = joinEquiv d n (T a, 0)) ∧
      ∀ t, ((joinEquiv d n).symm (L (joinEquiv d n (0, t)))).2 = Complex.I • t := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨fun a => by simp [shearedMap_joinEquiv], fun t => by simp [shearedMap_joinEquiv]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin n → ℂ)).comp
      (((joinEquiv d n).symm :
        (Fin (d + n) → ℂ) →L[ℝ] (Fin d → ℂ) × (Fin n → ℂ)).comp (L.comp
          ((joinEquiv d n : (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] Fin (d + n) → ℂ).comp
            (ContinuousLinearMap.inr ℝ (Fin d → ℂ) (Fin n → ℂ))))),
      ContinuousLinearMap.ext fun v => ?_⟩
    obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective v
    have h3 : joinEquiv d n (a, t) =
        joinEquiv d n (a, 0) + joinEquiv d n (0, t) := by
      rw [← map_add]
      simp
    rw [shearedMap_joinEquiv, h3, map_add, h1, ← (joinEquiv d n).symm.injective.eq_iff,
      map_add]
    refine Prod.ext ?_ ?_
    · simp
    · simp [h2]

/-- They are closed. -/
theorem isClosed_setOf_shearedMap (T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    IsClosed {L : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ) |
      ∃ b, L = shearedMap T b} := by
  simp only [exists_eq_shearedMap_iff, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun a => isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun t => isClosed_eq (by fun_prop) continuous_const)

/-- The trivial combination. -/
theorem add_sum_zero_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : V →L[ℝ] V)
    {m : ℕ} (Z : Fin m → V →L[ℝ] V) : A + ∑ i, (0 : EuclideanSpace ℝ (Fin m)) i • Z i = A := by
  simp

/-- The derivative of a combination. -/
theorem hasDerivAt_add_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : V →L[ℝ] V)
    {m : ℕ} (Z : Fin m → V →L[ℝ] V) (a : EuclideanSpace ℝ (Fin m)) :
    HasDerivAt (fun r : ℝ => A + ∑ i, (r • a) i • Z i) (∑ i, a i • Z i) 0 := by
  have h : ∀ r : ℝ, A + ∑ i, (r • a) i • Z i = A + r • ∑ i, a i • Z i := fun r => by
    simp [Finset.smul_sum, smul_smul]
  simp only [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (∑ i, a i • Z i)).const_add A

/-- A sum of shears is the shear by the sum. -/
theorem sum_smul_shearMap {m : ℕ} (a : Fin m → ℝ)
    (b : Fin m → (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ∑ i, a i • shearMap (b i) = shearMap (∑ i, a i • b i) := by
  simp only [shearMap, ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

/-- Adding a shear. -/
theorem shearedMap_add_shearMap (T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (b c : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)) :
    shearedMap T b + shearMap c = shearedMap T (b + c) := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective v
  rw [add_apply, shearedMap_joinEquiv, shearedMap_joinEquiv, shearMap_joinEquiv, ← map_add]
  simp [add_assoc]

/-- Adding an antilinear shear to a complex structure. -/
theorem shearedMap_add_apply_apply {b c : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : ∀ v, shearedMap T b (shearedMap T b v) = -v)
    (hc : ∀ t, T (c t) + c (Complex.I • t) = 0) (v : Fin (d + n) → ℂ) :
    shearedMap T (b + c) (shearedMap T (b + c) v) = -v := by
  rw [← h v]
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective v
  simp only [shearedMap_joinEquiv, add_apply, map_add]
  congr 2
  linear_combination (exp := 1) hc t

end Linear

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  {J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × B)}

/-- The values of the structures on the product. -/
def shearedValues (J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (O : Set (M × B)) (s : ℝ)
    (p : M × B) : Set ((Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)) :=
  {L | (∀ v, L (L v) = -v) ∧ (∃ b, L = shearedMap (flatPath (J p.2) s p.1) b) ∧
    (p ∉ O → L = shearedMap (flatPath (J p.2) s p.1) 0)}

/-- The values are closed. -/
theorem isClosed_shearedValues (s : ℝ) (p : M × B) :
    IsClosed (shearedValues (n := n) J O s p) := by
  have h1 : IsClosed {L : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ) |
      ∀ v, L (L v) = -v} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_eq (by fun_prop) continuous_const
  have h2 : IsClosed {L : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ) |
      p ∉ O → L = shearedMap (flatPath (J p.2) s p.1) 0} := by
    by_cases hp : p ∈ O
    · simp [hp]
    · simp [hp]
  exact h1.inter ((isClosed_setOf_shearedMap _).inter h2)

/-- Adding shears to a value. -/
theorem add_sum_mem_shearedValues {s : ℝ} {p : M × B}
    {L : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)} (hL : L ∈ shearedValues J O s p)
    {m : ℕ} (a : Fin m → ℝ) {Y : Fin m → (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)}
    (hY : ∀ i, ∃ b : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ), Y i = shearMap b ∧
      ∀ t, flatPath (J p.2) s p.1 (b t) + b (Complex.I • t) = 0)
    (h0 : p ∉ O → ∀ i, Y i = 0) : L + ∑ i, a i • Y i ∈ shearedValues J O s p := by
  choose c hc hc' using hY
  obtain ⟨h1, ⟨b, rfl⟩, h3⟩ := hL
  have h4 : ∑ i, a i • Y i = shearMap (∑ i, a i • c i) := by
    rw [← sum_smul_shearMap, Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (hc i)]
  refine ⟨?_, ⟨b + ∑ i, a i • c i, by rw [h4, shearedMap_add_shearMap]⟩, fun hp => ?_⟩
  · rw [h4, shearedMap_add_shearMap]
    refine shearedMap_add_apply_apply h1 fun t => ?_
    simp only [sum_apply, smul_apply, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, hc',
      smul_zero, Finset.sum_const_zero]
  · rw [← h3 hp]
    exact ContinuousLinearMap.ext fun v => by simp [h0 hp]

variable [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]

/-- The structure `A` plus a combination of the shears `Z i`. -/
def shearSum (A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)) {m : ℕ}
    (Z : Fin m → EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B))
    (a : EuclideanSpace ℝ (Fin m)) :
    EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B) := fun s p =>
  (flatPath A s p + ∑ i, a i • flatPath (Z i) s p :
    (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ))

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B]

/-- The structures on the product are the smooth paths with these values. -/
theorem isSheared_iff {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)} :
    IsSheared J O A ↔ A ∈ smoothPaths (Fin (d + n) → ℂ) (shearedValues J O) := by
  constructor
  · intro hA
    obtain ⟨h1, h2⟩ := isAlmostComplexPath_iff_contDiffOn_coefficients.1 hA.isAlmostComplexPath
    exact ⟨h2, fun s hs p => ⟨h1 s hs p, hA.exists_shear s hs p, hA.eq_product s hs p⟩⟩
  · intro hA
    exact ⟨isAlmostComplexPath_iff_contDiffOn_coefficients.2
      ⟨fun s hs p => (hA.2 s hs p).1, hA.1⟩, fun s hs p => (hA.2 s hs p).2.1,
      fun s hs p => (hA.2 s hs p).2.2⟩

/-- **The structures on the product are a Baire space.** -/
theorem baireSpace_sheared [LindelofSpace (M × B)] :
    BaireSpace {A | IsSheared (n := n) J O A} := by
  rw [Set.ext fun _ => isSheared_iff]
  exact PathSpace.baireSpace_smoothPaths_of_lindelof fun s _ p => isClosed_shearedValues s p

/-- The structures on the product are first countable. -/
theorem firstCountableTopology_sheared [LindelofSpace (M × B)] :
    FirstCountableTopology {A | IsSheared (n := n) J O A} := by
  rw [Set.ext fun _ => isSheared_iff]
  exact firstCountableTopology_smoothPaths

variable {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)} {m : ℕ}
  {Z : Fin m → EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)}

/-- The coefficients of the sums. -/
theorem coefficients_shearSum (a : EuclideanSpace ℝ (Fin m)) (x₀ : M × B)
    {q : ℝ × (Fin (d + n) → ℂ)}
    (hq : q.2 ∈ (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x₀).target) :
    coefficients (shearSum A Z a) x₀ q =
      coefficients A x₀ q + ∑ i, a i • coefficients (Z i) x₀ q := by
  obtain ⟨u, -, hu⟩ := exists_unit_coefficients x₀ hq
  have h : ∀ (a : Fin m → ℝ) (X : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ))
      (Y : Fin m → (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)),
      ↑u * (X + ∑ i, a i • Y i) * ↑u⁻¹ = ↑u * X * ↑u⁻¹ + ∑ i, a i • (↑u * Y i * ↑u⁻¹) :=
      fun a X Y => ContinuousLinearMap.ext fun v => by simp [map_sum]
  simp only [hu]
  exact h _ _ _

/-- The sums are a smooth family. -/
theorem contDiffOn_shearSum
    (hA : ∀ x₀, ContDiffOn ℝ ∞ (coefficients A x₀) (chartDomain (Fin (d + n) → ℂ) x₀))
    (hZ : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (Z i) x₀) (chartDomain (Fin (d + n) → ℂ) x₀))
    (x₀ : M × B) :
    ContDiffOn ℝ ∞ (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × (Fin (d + n) → ℂ)) =>
      coefficients (shearSum A Z b.1) x₀ b.2)
      (univ ×ˢ chartDomain (Fin (d + n) → ℂ) x₀) :=
  (((hA x₀).comp contDiff_snd.contDiffOn fun _ hb => hb.2).add (ContDiffOn.sum fun i _ =>
    (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp
      contDiff_fst).contDiffOn).smul ((hZ i x₀).comp contDiff_snd.contDiffOn
        fun _ hb => hb.2))).congr fun b hb => coefficients_shearSum b.1 x₀ hb.2.2

/-- The sums are structures of the same kind. -/
theorem IsSheared.add_shears (hA : IsSheared J O A) (hZ : ∀ i, IsShear J O (Z i))
    (a : EuclideanSpace ℝ (Fin m)) : IsSheared J O (shearSum A Z a) := by
  obtain ⟨h1, h2⟩ := isSheared_iff.1 hA
  refine isSheared_iff.2 ⟨fun x₀ => ?_, fun s hs p => add_sum_mem_shearedValues (h2 s hs p) a
    (fun i => (hZ i).exists_shear s hs p) fun hp i => (hZ i).eq_zero s hs p hp⟩
  exact ContDiffOn.comp (f := fun q => (a, q))
    (contDiffOn_shearSum h1 (fun i => (hZ i).contDiffOn) x₀) (contDiff_const.prodMk
      contDiff_id).contDiffOn fun q hq => ⟨mem_univ _, hq⟩

/-- A set of tamed paths that is closed under adding smooth fields is a stock of paths. -/
theorem isPathStock_of_shearSum_mem {L₀ L₁ : Set (M × B)}
    {𝒜 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B))} {Y : Type*}
    {Z : Y → EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)}
    (hA : ∀ A ∈ 𝒜, IsTamedPath L₀ L₁ A)
    (hZ : ∀ y x₀, ContDiffOn ℝ ∞ (coefficients (Z y) x₀) (chartDomain (Fin (d + n) → ℂ) x₀))
    (h : ∀ A ∈ 𝒜, ∀ {m : ℕ} (y : Fin m → Y) a, shearSum A (fun i => Z (y i)) a ∈ 𝒜) :
    IsPathStock L₀ L₁ 𝒜 fun y _ => Z y where
  isTamedPath := hA
  exists_family A {m} y := by
    have hsm := contDiffOn_shearSum
      (isAlmostComplexPath_iff_contDiffOn_coefficients.1 (hA A.1 A.2).1).2 fun i => hZ (y i)
    refine ⟨univ, fun a => ⟨shearSum A.1 (fun i => Z (y i)) a, h A.1 A.2 y a⟩, isOpen_univ,
      mem_univ _, Subtype.ext ?_, ?_, hsm, fun s hs x a => ?_⟩
    · funext s x
      exact add_sum_zero_smul _ _
    · exact (continuousOn_univ.1 (continuousOn_smoothFamily isOpen_univ hsm)).subtype_mk
        _ |>.continuousAt
    · exact hasDerivAt_add_sum _ _ a

/-- **The structures on the product are a stock of paths.** -/
theorem isPathStock_sheared {L₀ L₁ : Set (M × B)}
    (hA : ∀ A, IsSheared (n := n) J O A → IsTamedPath L₀ L₁ A) :
    IsPathStock L₀ L₁ {A | IsSheared (n := n) J O A}
      fun Z : {Z // IsShear J O Z} => fun _ => Z.1 :=
  isPathStock_of_shearSum_mem hA (fun Z => Z.2.contDiffOn)
    fun _ hA _ Z a => hA.add_shears (fun i => (Z i).2) a

end SeidelSmith
