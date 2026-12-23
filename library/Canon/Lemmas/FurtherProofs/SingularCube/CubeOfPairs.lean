/-
The cube complex of a cube of resolutions for given functions of connections.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.CarriedModel
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyPerturbation
import Canon.Lemmas.FurtherProofs.SingularCube.SignsOfPairs
import Canon.Lemmas.FurtherProofs.SingularCube.TimeCritical

/-!
# The cube complex for given families of cobordisms

Functions of connections and functions which move the pieces of the cobordisms give a map between
the chain groups of each pair of vertices of a cube of resolutions.  These are the maps of a cube
complex, if the moduli spaces over the families are regular.

## Main definitions

* `FurtherProofs.SingularCube.pairMap`: the map of a pair of vertices.
* `FurtherProofs.SingularCube.AreOfficialMaps`: the maps of the official cube complexes.

## Main results

* `FurtherProofs.SingularCube.isPairFunction`: the functions of a cube give families.
* `FurtherProofs.SingularCube.isFamilyPerturbation`: they are perturbations over the families of
  metrics, if the moduli spaces are regular.
* `FurtherProofs.SingularCube.AreOfficialMaps.isCubeComplex`: the cube complex of official maps.
-/

open Function Set SingularInstanton TranslationFamily
open GaugeAnalysis.CubePages (lt_update)
open scoped ContDiff Quaternion

noncomputable section

namespace FurtherProofs.SingularCube

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)

/-! ### The maps -/

/-- **The map of a pair of vertices**: that of the cobordism along an edge, and otherwise the number
of solutions over the family of cobordisms with moved pieces. -/
def pairMap (f : PairFunctions P.numCrossings) (χ : P.Crossing → ℍ[ℝ] → ℝ)
    (v u : P.Crossing → Fin 2) (h : u < v) :
    FloerChain (X.aux v) (X.field v) →+ FloerChain (X.aux u) (X.field u) :=
  edgeCase v u (cobordismChainMap (X.cobordism v u h.le) (X.complex v u h.le)
      (X.hasNoClosedComponent v u h.le) (X.isRegular v u h.le) ⟨X.base v, X.base_isFraming v⟩
      ⟨X.base u, X.base_isFraming u⟩)
    (chainMap (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
      (pairTerms X v u (f v u)) (carriedConnection χ (X.cobordism v u h.le).model)
      (movedComplex X h) χ (X.base v) (X.base u))

/-- Along an edge it is the map of the cobordism. -/
theorem pairMap_update {f : PairFunctions P.numCrossings} {χ : P.Crossing → ℍ[ℝ] → ℝ}
    {u : P.Crossing → Fin 2} {i : P.Crossing} (hi : u i = 0) :
    pairMap X f χ (update u i 1) u (lt_update hi) =
      cobordismChainMap (X.cobordism (update u i 1) u (le_update_one u i))
        (X.complex (update u i 1) u (le_update_one u i))
        (X.hasNoClosedComponent (update u i 1) u (le_update_one u i))
        (X.isRegular (update u i 1) u (le_update_one u i))
        ⟨X.base (update u i 1), X.base_isFraming (update u i 1)⟩
        ⟨X.base u, X.base_isFraming u⟩ := by
  have hd : differing (update u i 1) u = {i} := by
    ext k
    rcases eq_or_ne k i with rfl | hk <;> simp [differing, *]
  exact if_pos (hd ▸ Finset.card_singleton i)

variable {X} in
/-- The model connection which is carried by the functions `χ` at a translation of sum zero. -/
theorem movedModel_completion {v u : P.Crossing → Fin 2} (h : u < v) (χ : P.Crossing → ℍ[ℝ] → ℝ)
    (τ : parameterSpace (differing v u)) : movedModel X h (completion (differing v u) χ) τ =
      carriedConnection χ (X.cobordism v u h.le).model τ :=
  congrArg (slide · (X.cobordism v u h.le).model) (displacement_completion τ)

/-- **The official maps** `m` between the chain groups count the solutions over families of
cobordisms with moved pieces, whose moduli spaces are regular. -/
def AreOfficialMaps (m : ∀ v u : P.Crossing → Fin 2, u < v →
    FloerChain (X.aux v) (X.field v) →+ FloerChain (X.aux u) (X.field u)) : Prop :=
  ∃ f χ, IsPieceFunctions (pieceBall X) χ ∧
    IsFamilyPerturbation X.aux (fun v u h => X.cobordism v u h.le) (pieceBall X) χ 1 f ∧
      m = pairMap X f χ

/-- **The cube complex** of official maps. -/
theorem AreOfficialMaps.isCubeComplex {X : ResolutionCubeData P o}
    {m : ∀ v u : P.Crossing → Fin 2, u < v →
      FloerChain (X.aux v) (X.field v) →+ FloerChain (X.aux u) (X.field u)}
    (hm : AreOfficialMaps X m) {C : Type} [AddCommGroup C] {d : C →ₗ[ℤ] C} {F : ℤ → Submodule ℤ C}
    (h : IsCubeComplexOf (fun v => floerDifferential (X.aux v) (X.field v)) (fun v u h =>
      ((-1) ^ (∑ i ∈ differing v u, ∑ l ∈ Finset.Iio i, (u l : ℕ)) : ℤ) • m v u h) d F) :
    X.IsCubeComplex d F := by
  obtain ⟨f, χ, hχ, hf, rfl⟩ := hm
  exact ⟨fun v u h => isFamilyStructure X h, _, f, χ, isMetricOrientation_sum, hχ, hf, h⟩

/-! ### The functions of a cube -/

section Functions

variable {X} {T R : ℝ} {F : (P.Crossing → Fin 2) → ℕ → Form → ℝ} {C : (P.Crossing → Fin 2) → ℕ → ℝ}
  {p : (P.Crossing → Fin 2) → (P.Crossing → Fin 2) → (P.Crossing → ℝ) × ℝ → lp (fun _ : ℕ => ℝ) 1}
  (hFC : ∀ s, IsPerturbationSpace (X.ball s).arcLink.complement (X.aux s).metric (X.model s) (F s)
    (C s)) (hp : ∀ s r, IsCollarTerm R s r (p s r)) (hR : T ≤ R)
include hFC hp hR

/-- **The functions of a cube**, made from the perturbations of its vertices and of its pairs of
vertices, give families of cobordisms. -/
theorem isPairFunction {v u : P.Crossing → Fin 2} (hT : 2 ≤ T) (h : u ≤ v) : IsPairFunction X v u
    (familyFunction T (fun s => (X.aux s).perturbation) F C p v u) where
  mem_span τ t := by
    refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (X.aux _).isAdmissible.2.2.2.1))
      (Submodule.subset_span ⟨F _, C _, hFC _, fun k =>
        collarSum T (p (sliceVertex v u τ t)) v (sliceVertex v u τ t) u (τ, t) k /
          C (sliceVertex v u τ t) k, ?_, rfl⟩)
    refine (lp.memℓp (collarSum T (p (sliceVertex v u τ t)) v (sliceVertex v u τ t) u
      (τ, t))).summable_of_one.norm.congr fun k => ?_
    rw [abs_div, abs_of_pos ((hFC _).1 k), mul_div_cancel₀ _ ((hFC _).1 k).ne', Real.norm_eq_abs]
  hasCollarForm s := hasCollarForm (hFC s) hp hT h
  movesWithPieces := movesWithPieces hp h
  eq_left τ t ht := (familyFunction_eq_left hp (one_le_two.trans hT) hR le_rfl h
    (fun _ hi => (mem_differing.1 hi rfl).elim) ht).trans (familyFunction_self hp)
  eq_right τ t ht := (familyFunction_eq_right hp (one_le_two.trans hT) hR h le_rfl
    (fun _ _ _ hj => (mem_differing.1 hj rfl).elim) ht).trans (familyFunction_self hp)

/-- **The perturbations over the families of metrics** of a cube, for functions which are those of
the cobordisms along the edges and for which the moduli spaces are regular. -/
theorem isFamilyPerturbation (hT : 2 ≤ T) {χ : P.Crossing → ℍ[ℝ] → ℝ}
    (he : ∀ v u (h : u < v), (differing v u).card = 1 → ∀ t, ∀ B ∈ sliceConnections
      (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric) X.model v u 0 t,
        pairTerms X v u (familyFunction T (fun s => (X.aux s).perturbation) F C p v u) 0 t B =
          (X.cobordism v u h.le).perturbation t B)
    (hr : ∀ v u (h : u < v), IsRegularModuli (differing v u) (differing_nonempty h)
      (pairSlices X h) (pairMetrics X h)
      (pairTerms X v u (familyFunction T (fun s => (X.aux s).perturbation) F C p v u))
      (movedModel X h (completion (differing v u) χ)) χ (X.aux v) (X.aux u) 1) :
    IsFamilyPerturbation X.aux (fun v u h => X.cobordism v u h.le) (pieceBall X) χ 1
      (familyFunction T (fun s => (X.aux s).perturbation) F C p) :=
  ⟨fun _ _ _ => familyFunction_self hp, fun _ _ h => ⟨movesWithPieces hp h.le, fun s =>
    hasCollarForm (hFC s) hp hT h.le⟩, ⟨R + 1, fun _ _ _ hs hu =>
      splitsAlong hp hT hR hs hu⟩, fun v u h => ⟨he v u h,
        (isRegularModuli_congr (movedModel_completion h χ)).1 (hr v u h)⟩⟩

end Functions

end FurtherProofs.SingularCube
