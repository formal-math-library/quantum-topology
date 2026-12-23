/-
Families of classical observables satisfy descent for Weiss covers.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.CommonSupport
import Canon.Lemmas.FieldTheory.BV.Convenient.Complete
import Canon.Lemmas.FurtherNotions.CompletedDescent.FamilyClass
import Canon.Lemmas.FurtherNotions.CompletedDescent.FamilyFunctionals
import Canon.Lemmas.FurtherNotions.CompletedDescent.Truncated

/-!
# Descent for families of classical observables

The values of a family of classical observables on an open `U`, on every section over a power of
`U`, lie in a given space of bounded functions exactly when those of its coefficients of each
polynomial degree do.  So such families satisfy descent for Weiss covers as observables do, if
bounded linear maps keep them and the differential is bounded.

## Main results

* `BVTheory.mem_familyTerms_iff`: families, coefficient by coefficient.
* `BVTheory.satisfiesSeriesDescent_families`: the descent.
-/

open scoped Manifold ContDiff
open MeasureTheory Set TopologicalSpace

noncomputable section

universe u

/-- The families with values in the pieces of a locally finite complex form one, if their own pieces
grow and the differential keeps them. -/
theorem Cech.IsLocallyFiniteComplex.families {Ω α β : Type*} [Preorder Ω] {P : α → Type*}
    [∀ a, AddCommGroup (P a)] {T : Ω → ℤ → ∀ a, AddSubgroup (P a)} {dep : α → Finset α}
    {d : (∀ a, P a) → ∀ a, P a} (hT : IsLocallyFiniteComplex T dep d)
    {T' : Ω → ℤ → ∀ a, AddSubgroup (β → P a)}
    (hT' : ∀ {W q a} {F : β → P a}, F ∈ T' W q a → ∀ t, F t ∈ T W q a)
    (hmono : ∀ {W W'}, W ≤ W' → ∀ q a, T' W q a ≤ T' W' q a)
    (hd : ∀ W q (x : ∀ a, β → P a), (∀ a, x a ∈ T' W q a) → ∀ a,
      (fun t => d (fun b => x b t) a) ∈ T' W (q + 1) a) :
    IsLocallyFiniteComplex T' dep fun x a t => d (fun b => x b t) a where
  mono := hmono
  bound a := by
    obtain ⟨N, hN⟩ := hT.bound a
    refine ⟨N, fun W q hq => (AddSubgroup.eq_bot_iff_forall _).2 fun F hF => funext fun t => ?_⟩
    have h := hT' hF t
    rwa [hN W q hq, AddSubgroup.mem_bot] at h
  d_mem := hd
  d_add W q x y hx hy := funext fun a => funext fun t =>
    congrFun (hT.d_add W q (fun b => x b t) (fun b => y b t) (fun b => hT' (hx b) t)
      fun b => hT' (hy b) t) a
  d_congr W q x y hx hy a h := funext fun t =>
    hT.d_congr W q (fun b => x b t) (fun b => y b t) (fun b => hT' (hx b) t)
      (fun b => hT' (hy b) t) a fun b hb => congrFun (h b hb) t
  d_d W q x hx := funext fun a => funext fun t =>
    congrFun (hT.d_d W q (fun b => x b t) fun b => hT' (hx b) t) a

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] {β : Type*}
  {K : Submodule ℝ (β → ℝ)}

/-- **Families, coefficient by coefficient.**  A family of Taylor sequences consists of classical
observables with values in a space of bounded functions when its coefficients of each polynomial
degree are such a family of functionals. -/
theorem mem_familyTerms_iff (hK : FamilyClass.IsStable.{u} K) {E : FieldBundle n M} {U : Set M}
    (hU : IsOpen U) {p : ℤ} {O : ∀ k, β → Functional E k} :
    ((∀ t, IsClassicalObservable U p fun k => O k t) ∧
        ∀ a : SectionOver E U, (fun t => observableValue U a fun k => O k t) ∈ K) ↔
      ∀ k, O k ∈ familyTerms E k K U p := by
  refine ⟨fun h k => ?_, fun h => ⟨fun t => isClassicalObservable_of_coeff fun k => (h k).1 t,
    fun a => ?_⟩⟩
  · have hB : ∀ o ∈ range fun t k => O k t, IsClassicalObservable U p o := forall_mem_range.2 h.1
    obtain ⟨C, hCU, hC, hs⟩ := exists_common_support hU hB (hK.isScalarlyBounded h.2) k
    refine ⟨fun t => (h.1 t).coeff k, ⟨C, hCU, hC, fun t => hs _ ⟨t, rfl⟩⟩, fun s hs => ?_⟩
    convert h.2 ⟨k, s, hs.contMDiffOn⟩ using 1
    exact funext fun t => (observableValue_smooth hU (h.1 t) hs).symm
  · obtain ⟨ht, ⟨C, hCU, hC, hCs⟩, hb⟩ := h a.degree
    obtain ⟨s, hs, hrep⟩ := exists_representative hU a (isCompact_univ_pi fun _ => hC)
      (pi_mono fun _ _ => hCU)
    convert hb s hs using 1
    exact funext fun t => hrep _ (ht t).1 (hCs t)

variable {E : FieldBundle n M} {d : Jet E → Jet E}

/-- **Families of classical observables satisfy descent for Weiss covers**, and so do those without
coefficients of degree below `N`, for any bounded linear differential that makes the observables a
complex and does not lower the polynomial degree. -/
theorem satisfiesSeriesDescent_families
    (hd : Cech.IsLocallyFiniteComplex
      (fun (U : Opens M) q k => (observableTerms E k (U : Set M) q).toAddSubgroup)
      (fun k => Finset.range (k + 1)) d)
    (hsmul : ∀ (U : Opens M) (p : ℤ) (r : ℝ) (O : Jet E), IsClassicalObservable (U : Set M) p O →
      d (r • O) = r • d O)
    (hbd : ∀ (U : Opens M) (p : ℤ), IsScalarlyBoundedMap (observableValue (U : Set M))
      (observableValue (U : Set M)) {O | IsClassicalObservable (U : Set M) p O} d)
    (hK : FamilyClass.IsStable.{u} K) (N : ℕ) :
    SatisfiesSeriesDescent (P := fun k => β → Functional E k)
      (fun (U : Opens M) p => {O ∈ {O : ∀ k, β → Functional E k |
          (∀ t, IsClassicalObservable (U : Set M) p fun k => O k t) ∧
            ∀ a : SectionOver E (U : Set M),
              (fun t => observableValue (U : Set M) a fun k => O k t) ∈ K} |
        ∀ k < N, O k = 0})
      fun O k t => d (fun j => O j t) k := by
  have hmem {U : Opens M} {q : ℤ} {O : Jet E} (hO : IsClassicalObservable (U : Set M) q O) :
      IsClassicalObservable (U : Set M) (q + 1) (d O) :=
    isClassicalObservable_of_coeff (hd.d_mem U q O hO.coeff)
  refine satisfiesSeriesDescent_truncated (wt := fun k => k) (dep := fun k => Finset.range (k + 1))
    (T := fun U q k => (familyTerms E k K (U : Set M) q).toAddSubgroup)
    (hd.families (fun hF => hF.1) (fun h _ _ => familyTerms_mono h) fun U q x hx => ?_)
    (fun U q x => mem_familyTerms_iff hK U.isOpen)
    (fun U ι V hV q k => familyTerms_cech_exact hV) fun U q x hx h j hj => funext fun t => ?_
  · -- the differential is bounded
    obtain ⟨hx, hxK⟩ := (mem_familyTerms_iff hK U.isOpen).2 hx
    refine (mem_familyTerms_iff hK U.isOpen).1 ⟨fun t => hmem (hx t), fun a => ?_⟩
    have hconv (q : ℤ) := isConvenientOn_observableValue (E := E) U.isOpen q
    refine hK.map (hconv q) (fun a r o ho o' ho' => ?_) (hbd U q) hx hxK a
    have h1 := (hconv (q + 1)).smul_mem r _ (hmem ho)
    rw [hd.d_add U q _ _ (((hconv q).smul_mem r o ho).coeff) ho'.coeff, hsmul U q r o ho,
      (hconv (q + 1)).map_add a _ h1 _ (hmem ho'), (hconv (q + 1)).map_smul a r _ (hmem ho)]
  · -- it does not lower the degree
    refine (hd.d_congr U q (fun k => x k t) 0 (hx.1 t).coeff (fun _ => zero_mem _) j
      fun i hi => congrFun (h i ((Finset.mem_range_succ_iff.1 hi).trans_lt hj)) t).trans ?_
    exact congrFun (hd.d_zero U) j

end BVTheory
