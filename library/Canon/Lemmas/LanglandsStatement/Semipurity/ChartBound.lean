import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ChartCover
import Canon.Lemmas.LanglandsStatement.Semipurity.DualFields
import Canon.Lemmas.LanglandsStatement.Semipurity.StructureSheafChart
import Mathlib.Data.Finset.Card

/-!
# The upper bound on a coordinate subspace

Let `U` be an affine chart with `n` coordinates, `Y` the zero locus of `m` of them and `v` a
family of `d` vector fields closed under brackets, independent at every point of `U`. A D-module
whose sections on `U` are the union of finite lattices stable under `v`, as for a module
equivariant along orbits of dimension `d`, has no extensions by `O` with supports in `Y` in degrees
`q` with `q + n < 2 m + d`: its compactly supported cohomology on `Y` lives in degrees at most
`2 dim Y - d`.

## Main results

* `Semipurity.exists_adaptedFields`: commuting dual fields with lattices and bases.
* `Semipurity.subsingleton_ext_of_vectorFields`: the bound.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement

open scoped ModuleCat

noncomputable section

namespace Semipurity

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  [IsNoetherianRing Γ(X.left, U)]
  {d : ℕ} {v : Fin d → (differentialOperatorSheaf X).obj.obj (op U)}
  {θ : Fin d → Derivation ℤ Γ(X.left, U) Γ(X.left, U)}

/-- Enough of the chosen coordinates are among those cutting out the subspace. -/
theorem exists_embedding_range {m : ℕ} (e : Fin m ↪ Fin n) (S : Fin d ↪ Fin n) :
    ∃ (r : ℕ) (f : Fin r ↪ Fin d) (g : Fin r → Fin m),
      m + d ≤ n + r ∧ ∀ i, e (g i) = S (f i) := by
  classical
  let A := Finset.univ.filter fun j => S j ∈ Set.range e
  have hA : ∀ i, S (A.equivFin.symm i).1 ∈ Set.range e := fun i =>
    (Finset.mem_filter.1 (A.equivFin.symm i).2).2
  refine ⟨A.card, A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _),
    fun i => (hA i).choose, ?_, fun i => (hA i).choose_spec⟩
  have h := Finset.card_union_add_card_inter (Finset.univ.map e) (Finset.univ.map S)
  have hinter : (Finset.univ.map e) ∩ (Finset.univ.map S) = A.map S := by
    ext l
    simp only [A, Finset.mem_inter, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_range]
    constructor
    · rintro ⟨⟨i, rfl⟩, j, hj⟩
      exact ⟨j, ⟨i, hj.symm⟩, hj⟩
    · rintro ⟨j, ⟨i, hi⟩, rfl⟩
      exact ⟨⟨i, hi⟩, j, rfl⟩
  rw [hinter, Finset.card_map, Finset.card_map, Finset.card_map, Finset.card_univ,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h
  have := Finset.card_le_univ (Finset.univ.map e ∪ Finset.univ.map S)
  rw [Fintype.card_fin] at this
  omega

variable (hv : ∀ a f, v a * functionOperators X U f =
    functionOperators X U f * v a + functionOperators X U (θ a f))
  (hord : ∀ a, v a ∈ (differentialFrameOn X hU c).orderLT 2)
  (hbr : ∀ a b, v a * v b - v b * v a ∈ (combination (functionOperators X U) v).range)
  (S : Fin d ↪ Fin n) (hdet : IsUnit (Matrix.of fun a i => θ a (c.coord (S i))).det)

/-- Stability of lattices passes to combinations of the fields. -/
theorem IsLatticeModule.of_mem_range {R D : Type*} [CommRing R] [Ring D] {ψ : R →+* D}
    {d e : ℕ} {v : Fin d → D} {w : Fin e → D} (hw : ∀ j, w j ∈ (combination ψ v).range)
    {N : Type*} [AddCommGroup N] [Module D N] (hN : IsLatticeModule ψ v N) :
    IsLatticeModule ψ w N := by
  refine ⟨hN.1, fun s => ?_⟩
  obtain ⟨p, mm, hs, hmm⟩ := hN.2 s
  refine ⟨p, mm, hs, fun j a => ?_⟩
  obtain ⟨cw, hcw⟩ := hw j
  rw [← hcw, combination_apply, Finset.sum_smul]
  refine sum_mem fun l _ => ?_
  rw [smul_eq_mul, mul_smul]
  exact smul_mem_range_combination ψ _ (hmm l a)

omit [Smooth X.hom] [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  [IsNoetherianRing Γ(X.left, U)] in
include hU hv hord hbr hdet in
/-- The commuting fields dual to the chosen coordinates, with stable lattices of operators and
bases of operators adapted to every subfamily. -/
theorem exists_adaptedFields :
    ∃ (w : Fin d → (differentialOperatorSheaf X).obj.obj (op U))
      (δ : Fin d → Derivation ℤ Γ(X.left, U) Γ(X.left, U)),
      (∀ i, w i ∈ (combination (functionOperators X U) v).range) ∧
      (∀ i a, w i * functionOperators X U a =
        functionOperators X U a * w i + functionOperators X U (δ i a)) ∧
      (∀ i j, Commute (w i) (w j)) ∧
      (∀ i j, δ j (c.coord (S i)) = if i = j then 1 else 0) ∧
      ∀ {r : ℕ} (f : Fin r ↪ Fin d),
        (∀ s : Finset ((differentialOperatorSheaf X).obj.obj (op U)),
          ∃ (q : ℕ) (T : Fin q → (differentialOperatorSheaf X).obj.obj (op U)),
            (∀ P ∈ s, P ∈ (combination (functionOperators X U) T).range) ∧
            (∀ j a, w (f j) * T a - T a * w (f j) ∈
              (combination (functionOperators X U) T).range) ∧
            ∀ a x, T a * functionOperators X U x ∈
              (combination (functionOperators X U) T).range) ∧
        ∀ [Module Γ(X.left, U) ((differentialOperatorSheaf X).obj.obj (op U))],
          (∀ (a : Γ(X.left, U)) (P : (differentialOperatorSheaf X).obj.obj (op U)),
            a • P = P * functionOperators X U a) →
          ∃ (B : Type) (b : Module.Basis (B × (Fin r →₀ ℕ)) Γ(X.left, U)
              ((differentialOperatorSheaf X).obj.obj (op U))),
            ∀ β α j, b (β, α + Finsupp.single j 1) = b (β, α) * w (f j) := by
  classical
  let Φ : DifferentialFrame Γ(X.left, U) ((differentialOperatorSheaf X).obj.obj (op U)) n :=
    differentialFrameOn X hU c
  have hψ : Φ.coeff = functionOperators X U :=
    RingHom.ext fun a => coe_differentialFrameOn_coeff X hU c a
  obtain ⟨w, δ, hspan, hw, hwc, hdual, hlead⟩ := exists_dualFields Φ (x := fun l => c.coord l)
    (fun l l' => by
      change c.deriv l (c.coord l') = _
      rw [CoordinateSystem.deriv_coord]
      split_ifs <;> simp_all)
    (θ := θ) (v := v) (by rw [hψ]; exact hv) hord (by rw [hψ]; exact hbr) S hdet
  rw [hψ] at hspan hw
  refine ⟨w, δ, hspan, hw, hwc, hdual, fun {r} f => ?_⟩
  let ι : Fin r ↪ Fin n := f.trans S
  let ℓ : Fin r → MvPolynomial (Fin n) Γ(X.left, U) := fun i => MvPolynomial.X (ι i) +
    ∑ l, MvPolynomial.C ((hlead (f i)).choose l) * MvPolynomial.X l
  have hℓ : ∀ i, ∃ b : Fin n → Γ(X.left, U), (∀ i', b (ι i') = 0) ∧
      ℓ i = MvPolynomial.X (ι i) + ∑ l, MvPolynomial.C (b l) * MvPolynomial.X l :=
    fun i => ⟨_, fun i' => (hlead (f i)).choose_spec.1 (f i'), rfl⟩
  have hlead' : ∀ i, w (f i) - Φ.nf (ℓ i) ∈ Φ.orderLT 1 := fun i => (hlead (f i)).choose_spec.2
  have hwc' : ∀ i j, Commute (w (f i)) (w (f j)) := fun i j => hwc _ _
  have hw2 : ∀ i, w (f i) ∈ Φ.orderLT 2 := fun i => by
    obtain ⟨a, ha⟩ := hspan (f i)
    rw [← ha, combination_apply, ← hψ]
    exact sum_mem fun l _ => Φ.coeff_mul_mem_orderLT (hord l) _
  refine ⟨hψ ▸ exists_stable_orderLT Φ hw2, fun {_} hright => ?_⟩
  exact exists_adaptedBasis Φ ι hwc' hℓ hlead' (by rw [hψ]; exact hright)

include hU hv hord hbr hdet in
/-- A D-module with lattices stable under `d` independent vector fields closed under brackets has
no extensions by `O` with supports in a coordinate subspace of codimension `m` below degree
`2 m + d - n`. -/
theorem subsingleton_ext_of_vectorFields
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsChartModule U M)
    (hlat : IsLatticeModule (functionOperators X U) v ((sectionsAt U).obj M))
    {m : ℕ} (e : Fin m ↪ Fin n) {Y : Set X.left} (hY : IsLocallyClosed Y)
    (hYeq : Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))))
    {q : ℕ} (hq : q + n < 2 * m + d) :
    Subsingleton (Ext.{u} ((extendByZero hY).obj M) (structureModule X) q) := by
  classical
  have : IsNoetherianRing ((differentialOperatorSheaf X).obj.obj (op U)) :=
    isNoetherianRing_differentialOperatorsOn U hU c
  have := isNoetherianRing_differentialOperatorsOn U hU c
  obtain ⟨H, ε, hε, -⟩ := exists_coordinateSocle_structureModule X hU c e hY hYeq
  have hYU : Y ⊆ U := hYeq ▸ Set.sdiff_subset
  let E := chartConcentration U hY (structureModule X) m hU hYU H.subsingleton
  by_cases hqm : q < m
  · exact E.subsingleton_lt q hqm M hM
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hqm)
  obtain ⟨e'⟩ := E.nonempty_linearEquiv i M hM
  let L := localExtModule U hY (structureModule X) m
  let ψ := functionOperators X U
  obtain ⟨w, δ, hspan, hw, hwc, hdual, hfields⟩ := exists_adaptedFields hU c hv hord hbr S hdet
  obtain ⟨r, f, g, hr, hfg⟩ := exists_embedding_range e S
  let := Module.compHom ((differentialOperatorSheaf X).obj.obj (op U))
    (ψ.toOpposite fun a b => (Commute.all a b).map ψ)
  have hsc : SMulCommClass Γ(X.left, U) ((differentialOperatorSheaf X).obj.obj (op U))
      ((differentialOperatorSheaf X).obj.obj (op U)) :=
    ⟨fun a P Q => mul_assoc P Q (ψ a)⟩
  have hright : ∀ (a : Γ(X.left, U)) (P : (differentialOperatorSheaf X).obj.obj (op U)),
      a • P = P * ψ a := fun a P => rfl
  obtain ⟨hfin, hbasis⟩ := hfields f
  obtain ⟨B, b, hb⟩ := hbasis hright
  have hlat' : IsLatticeModule ψ (fun i => w (f i)) ((sectionsAt U).obj M) :=
    hlat.of_mem_range fun j => hspan (f j)
  have hL : ∀ j (ℓ : L), ∃ a : ℕ, ψ (c.coord (S (f j)) ^ a) • ℓ = 0 := fun j ℓ => by
    obtain ⟨a, ha⟩ := hε.nilpotent (g j) ℓ
    refine ⟨a, ?_⟩
    rw [← hfg j]
    refine Eq.trans ?_ ha
    exact ((chartExt_smul _ _).trans (congrArg (· • _) (map_homOfLE_rfl _))).symm
  have hi : i < r := by omega
  have := subsingleton_ext_of_isLatticeModule k hright (w := fun i => w (f i))
    (fun j a => hw (f j) a) (fun _ _ => hwc _ _) hfin b hb
    (fun i j => (hdual (f i) (f j)).trans (if_congr f.injective.eq_iff rfl rfl)) hL i
    (M := (sectionsAt U).obj M) hlat' hi
  exact e'.toEquiv.subsingleton

end Semipurity
