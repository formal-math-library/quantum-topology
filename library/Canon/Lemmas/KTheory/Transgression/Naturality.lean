/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.Transgression.PrismCup

/-!
# The transgression along a homomorphism

A homomorphism `σ : U → G` and a map `f : EU → EG` over it give maps `BU → BG` and
`EU ×_U U → EG ×_G G`, which commute with the transgressions: the images under `f` of the paths from
`e` to `u e` and the paths from `f e` to `σ(u) f e` are equivariantly homotopic.

## Main results

* `Supplements.exists_homotopy_of_twisted`: equivariant families of paths from `x` to `u x`.
* `Supplements.map_transgression`: naturality.
-/

open AlgebraicTopology CategoryTheory ContinuousMap Opposite Simplicial TopGSpace unitInterval

noncomputable section

namespace Supplements

universe u

variable {U : Type u} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [LocallyCompactSpace U]

/-- **Equivariant families of paths** in a contractible space, each from a point to its translate by
the parameter, are homotopic through such families. -/
theorem exists_homotopy_of_twisted {X A : TopGSpace U} (hX : IsFreeCellComplex U X)
    [ContractibleSpace A.obj.V] (P : Fin 2 → C(I × (X.obj.V × U), A.obj.V))
    (h₁ : ∀ i x u, P i (1, x, u) = (A.obj.ρ u).hom (P i (0, x, u)))
    (h₂ : ∀ i k t x u, P i (t, (X.obj.ρ k).hom x, k * u * k⁻¹) = (A.obj.ρ k).hom (P i (t, x, u))) :
    ∃ F : C(I × (I × (X.obj.V × U)), A.obj.V),
      (∀ z, F (0, z) = P 0 z) ∧ (∀ z, F (1, z) = P 1 z) ∧
      (∀ s x u, F (s, 1, x, u) = (A.obj.ρ u).hom (F (s, 0, x, u))) ∧
      ∀ s k t x u, F (s, t, (X.obj.ρ k).hom x, k * u * k⁻¹) = (A.obj.ρ k).hom (F (s, t, x, u)) := by
  let T : C(U × A.obj.V, A.obj.V) := ⟨fun p => (A.obj.ρ p.1).hom p.2, A.property⟩
  let J : C((U × TwistedPath T) × (I × U), A.obj.V) :=
    ⟨fun z => (A.obj.ρ z.1.1).hom (z.1.2.1 (z.2.1, z.1.1⁻¹ * z.2.2 * z.1.1)),
      A.property.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).eval
          ((continuous_fst.comp continuous_snd).prodMk
            (((continuous_fst.comp continuous_fst).inv.mul
              (continuous_snd.comp continuous_snd)).mul (continuous_fst.comp continuous_fst)))))⟩
  have hJ : ∀ (k : U) (γ : TwistedPath T) (u : U),
      J.curry (k, γ) (1, u) = T (u, J.curry (k, γ) (0, u)) := fun k γ u => by
    change (A.obj.ρ k).hom (γ.1 (1, k⁻¹ * u * k)) =
      (A.obj.ρ u).hom ((A.obj.ρ k).hom (γ.1 (0, k⁻¹ * u * k)))
    rw [γ.2 (k⁻¹ * u * k)]
    change (A.obj.ρ k).hom ((A.obj.ρ (k⁻¹ * u * k)).hom _) = _
    simp only [smul_smul_apply]
    simp [mul_assoc]
  let act : C(U × TwistedPath T, TwistedPath T) :=
    ⟨fun p => ⟨J.curry p, hJ p.1 p.2⟩, J.curry.continuous.subtype_mk _⟩
  let Z : TopGSpace U :=
    ⟨{  V := TopCat.of (TwistedPath T)
        ρ :=
          { toFun k := TopCat.ofHom (act.curry k)
            map_one' := TopCat.ext fun γ : TwistedPath T =>
              Subtype.ext (ContinuousMap.ext fun q => by
                change (A.obj.ρ 1).hom (γ.1 (q.1, 1⁻¹ * q.2 * 1)) = γ.1 q
                simp)
            map_mul' k l := TopCat.ext fun γ : TwistedPath T =>
              Subtype.ext (ContinuousMap.ext fun q => by
                change (A.obj.ρ (k * l)).hom (γ.1 (q.1, (k * l)⁻¹ * q.2 * (k * l))) =
                  (A.obj.ρ k).hom ((A.obj.ρ l).hom (γ.1 (q.1, l⁻¹ * (k⁻¹ * q.2 * k) * l)))
                rw [smul_smul_apply]
                simp [mul_assoc]) } },
      show Continuous fun p : U × TwistedPath T => act p from act.continuous⟩
  have : ContractibleSpace Z.obj.V := TwistedPath.contractibleSpace T
  let φ : Fin 2 → (X ⟶ Z) := fun i => ObjectProperty.homMk
    ⟨TopCat.ofHom (Y := TopCat.of (TwistedPath T))
      ⟨fun x => ⟨((P i).comp ⟨fun z : X.obj.V × (I × U) => (z.2.1, z.1, z.2.2),
          by fun_prop⟩).curry x, fun u => h₁ i x u⟩,
        ((P i).comp ⟨fun z : X.obj.V × (I × U) => (z.2.1, z.1, z.2.2),
          by fun_prop⟩).curry.continuous.subtype_mk _⟩,
      fun k => TopCat.ext fun x => Subtype.ext (ContinuousMap.ext fun q => by
        change P i (q.1, (X.obj.ρ k).hom x, q.2) =
          (A.obj.ρ k).hom (P i (q.1, x, k⁻¹ * q.2 * k))
        rw [← h₂ i k q.1 x (k⁻¹ * q.2 * k)]
        simp [mul_assoc])⟩
  obtain ⟨H, e₀, e₁, hH⟩ := hX.exists_homotopy (φ 0) (φ 1)
  let F : C(I × X.obj.V, TwistedPath T) := H
  refine ⟨⟨fun z => (F (z.1, z.2.2.1)).1 (z.2.1, z.2.2.2),
    ((continuous_subtype_val.comp (F.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd))))).eval
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))⟩,
    fun z => congrArg (fun γ : TwistedPath T => γ.1 (z.1, z.2.2)) (e₀ z.2.1),
    fun z => congrArg (fun γ : TwistedPath T => γ.1 (z.1, z.2.2)) (e₁ z.2.1),
    fun s x u => (F (s, x)).2 u, fun s k t x u => ?_⟩
  refine (congrArg (fun γ : TwistedPath T => γ.1 (t, k * u * k⁻¹)) (hH k s x)).trans ?_
  change (A.obj.ρ k).hom ((F (s, x)).1 (t, k⁻¹ * (k * u * k⁻¹) * k)) =
    (A.obj.ρ k).hom ((F (s, x)).1 (t, u))
  rw [show k⁻¹ * (k * u * k⁻¹) * k = u by group]

omit [IsTopologicalGroup U] [LocallyCompactSpace U] [Group U] [TopologicalSpace U] in
/-- The map of cohomology of a family of loops, through the map to the free loop space. -/
theorem map_loopsOfPaths {X B : Type u} [TopologicalSpace X] [TopologicalSpace B]
    (h : C(I × X, B)) (hh : ∀ x, h (1, x) = h (0, x)) (n : ℕ)
    (a : singularCohomologyB ℤ B ℤ (n + 1)) :
    singularCohomologyB.map ℤ ℤ n (loopsOfPaths h hh) (freeLoopTransgression B n a) =
      prismCohomology h (ContinuousMap.ext hh) n a := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun τ => ?_))
  change ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • φ.1
      ((TopCat.toSSet.map (TopCat.ofHom (X := TopCat.of (Circle × C(Circle, B)))
        ⟨fun p => p.2 p.1, continuous_snd.eval continuous_fst⟩)).app (op ⦋n + 1⦌)
          (prismSimplex (circleSweep _)
            ((TopCat.toSSet.map (TopCat.ofHom (loopsOfPaths h hh))).app (op ⦋n⦌) τ) i)) =
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • φ.1 (prismSimplex h τ i)
  refine Finset.sum_congr rfl fun i _ => congrArg (fun s => (-1 : ℤ) ^ (i : ℕ) • φ.1 s)
    (SingularSimplex.ext_toMap fun t => ?_)
  exact loopsOfPaths_circleExp h hh (SingularSimplex.toMap τ (prismMap i t).1) (prismMap i t).2

omit [IsTopologicalGroup U] [LocallyCompactSpace U] [Group U] [TopologicalSpace U] in
/-- **Homotopic families of loops** give equal maps of cohomology. -/
theorem prismCohomology_eq_of_homotopy {X B : Type u} [TopologicalSpace X] [TopologicalSpace B]
    (K : C(I × (I × X), B)) (hK : ∀ s x, K (s, 1, x) = K (s, 0, x)) {h₀ h₁ : C(I × X, B)}
    (e₀ : ∀ z, K (0, z) = h₀ z) (e₁ : ∀ z, K (1, z) = h₁ z)
    (hh₀ : homotopySlice h₀ 1 = homotopySlice h₀ 0) (hh₁ : homotopySlice h₁ 1 = homotopySlice h₁ 0)
    (n : ℕ) (a : singularCohomologyB ℤ B ℤ (n + 1)) :
    prismCohomology h₀ hh₀ n a = prismCohomology h₁ hh₁ n a := by
  have k₀ : ∀ x, h₀ (1, x) = h₀ (0, x) := fun x => by rw [← e₀, ← e₀, hK]
  have k₁ : ∀ x, h₁ (1, x) = h₁ (0, x) := fun x => by rw [← e₁, ← e₁, hK]
  let L := loopsOfPaths (⟨fun z => K (z.2.1, z.1, z.2.2), by fun_prop⟩ : C(I × (I × X), B))
    fun x => hK x.1 x.2
  have hL : ∀ (s : I) (h : C(I × X, B)) (hh : ∀ x, h (1, x) = h (0, x)), (∀ z, K (s, z) = h z) →
      ∀ x, L (s, x) = loopsOfPaths h hh x := fun s h hh e x => by
    refine ContinuousMap.ext fun w => ?_
    obtain ⟨⟨t, y⟩, hw⟩ := (isQuotientMap_circleSweep X).surjective (w, x)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hw
    change L (s, y) (Circle.exp (2 * Real.pi * t)) =
      loopsOfPaths h hh y (Circle.exp (2 * Real.pi * t))
    rw [loopsOfPaths_circleExp, loopsOfPaths_circleExp]
    exact e (t, y)
  refine (map_loopsOfPaths h₀ k₀ n a).symm.trans (Eq.trans ?_ (map_loopsOfPaths h₁ k₁ n a))
  exact congrArg (fun m => m (freeLoopTransgression B n a))
    (singularCohomologyB.map_eq_of_homotopic ℤ ℤ n ⟨{ toContinuousMap := L
                                                      map_zero_left := hL 0 h₀ k₀ e₀
                                                      map_one_left := hL 1 h₁ k₁ e₁ }⟩)

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A space with an action of `G` as a space with an action of `U`, along a homomorphism. -/
def restrictAlong (φ : U →* G) (hφ : Continuous φ) (A : TopGSpace G) : TopGSpace U :=
  ⟨{  V := A.obj.V
      ρ := A.obj.ρ.comp φ },
    A.property.comp ((hφ.comp continuous_fst).prodMk continuous_snd)⟩

variable [IsTopologicalGroup G] {EU : TopGSpace U} {EG : TopGSpace G}

/-- The map `EU ×_U U → EG ×_G G`, `[x, u] ↦ [f x, φ u]`, of a homomorphism `φ` and a map `f` over
it. -/
def conjugationMap (φ : U →* G) (hφ : Continuous φ) (f : C(EU.obj.V, EG.obj.V))
    (hf : ∀ u x, f ((EU.obj.ρ u).hom x) = (EG.obj.ρ (φ u)).hom (f x)) :
    C((borelConstruction EU).obj (conjugation U), (borelConstruction EG).obj (conjugation G)) where
  toFun := Quot.map (fun p : EU.obj.V × U => (f p.1, φ p.2)) fun (p q : EU.obj.V × U) ⟨k, hk⟩ =>
    ⟨φ k, by
      obtain rfl : ((EU.obj.ρ k).hom p.1, k * p.2 * k⁻¹) = q := hk
      refine Prod.ext (hf k p.1).symm ?_
      change φ k * φ p.2 * (φ k)⁻¹ = φ (k * p.2 * k⁻¹)
      rw [map_mul, map_mul, map_inv]⟩
  continuous_toFun := (isOpenQuotientMap_diagonalOrbit EU (conjugation U)).isQuotientMap
    |>.continuous_iff.2 (continuous_quot_mk.comp ((f.continuous.comp continuous_fst).prodMk
      (hφ.comp continuous_snd)))

/-- **The transgression is natural** along a homomorphism. -/
theorem map_transgression [LocallyCompactSpace G] (φ : U →* G) (hφ : Continuous φ)
    (f : C(EU.obj.V, EG.obj.V))
    (hf : ∀ u x, f ((EU.obj.ρ u).hom x) = (EG.obj.ρ (φ u)).hom (f x))
    (hEU : IsUniversalFree U EU) (hEG : IsUniversalFree G EG)
    (g : C(Action.orbitSpace.obj EU.obj, Action.orbitSpace.obj EG.obj))
    (hg : ∀ x, g (Action.orbitProjection EU.obj x) = Action.orbitProjection EG.obj (f x)) (n : ℕ)
    (a : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ (n + 1)) :
    singularCohomologyB.map ℤ ℤ n (conjugationMap φ hφ f hf) (transgression EG hEG n a) =
      transgression EU hEU n (singularCohomologyB.map ℤ ℤ (n + 1) g a) := by
  obtain ⟨R⟩ := nonempty_pathToTranslate EU hEU
  obtain ⟨S⟩ := nonempty_pathToTranslate EG hEG
  have : ContractibleSpace (restrictAlong φ hφ EG).obj.V := hEG.2
  obtain ⟨F, hF₀, hF₁, hF, hF'⟩ := exists_homotopy_of_twisted (A := restrictAlong φ hφ EG) hEU.1
    ![f.comp R.path, S.path.comp ⟨fun z => (z.1, f z.2.1, φ z.2.2), by fun_prop⟩]
    (fun i x u => by
      fin_cases i
      · change f (R.path (1, x, u)) = (EG.obj.ρ (φ u)).hom (f (R.path (0, x, u)))
        rw [R.path_one, R.path_zero, hf]
      · change S.path (1, f x, φ u) = (EG.obj.ρ (φ u)).hom (S.path (0, f x, φ u))
        rw [S.path_one, S.path_zero])
    (fun i k t x u => by
      fin_cases i
      · change f (R.path (t, (EU.obj.ρ k).hom x, k * u * k⁻¹)) =
          (EG.obj.ρ (φ k)).hom (f (R.path (t, x, u)))
        rw [R.path_smul, hf]
      · change S.path (t, f ((EU.obj.ρ k).hom x), φ (k * u * k⁻¹)) =
          (EG.obj.ρ (φ k)).hom (S.path (t, f x, φ u))
        rw [hf, map_mul, map_mul, map_inv, S.path_smul])
  let B := (borelConstruction EU).obj (conjugation U)
  let K : I × (I × B) → Action.orbitSpace.obj EG.obj := fun z =>
    Quot.lift (fun p : EU.obj.V × U => Action.orbitProjection EG.obj (F (z.1, z.2.1, p)))
      (fun (p q : EU.obj.V × U) ⟨k, hk⟩ => by
        obtain rfl : ((EU.obj.ρ k).hom p.1, k * p.2 * k⁻¹) = q := hk
        exact Quot.sound ⟨φ k, (hF' z.1 k z.2.1 p.1 p.2).symm⟩) z.2.2
  have hK : Continuous K := by
    refine ((IsOpenQuotientMap.id.prodMap (IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_diagonalOrbit EU (conjugation U)))).isQuotientMap.continuous_iff).2 ?_
    exact (Action.orbitProjection EG.obj).hom.continuous.comp F.continuous
  have hends : ∀ s x, K (s, 1, x) = K (s, 0, x) := fun s x => by
    induction x using Quot.ind with
    | mk p => exact (Quot.sound ⟨φ p.2, (hF s p.1 p.2).symm⟩).symm
  have h₀ : homotopySlice (g.comp R.orbitPath) 1 = homotopySlice (g.comp R.orbitPath) 0 :=
    ContinuousMap.ext fun x => congrArg g (R.orbitPath_one x)
  have h₁ : homotopySlice (S.orbitPath.comp
      ((ContinuousMap.id I).prodMap (conjugationMap φ hφ f hf))) 1 = homotopySlice
        (S.orbitPath.comp ((ContinuousMap.id I).prodMap (conjugationMap φ hφ f hf))) 0 :=
    ContinuousMap.ext fun x => S.orbitPath_one _
  rw [transgression_eq_prismCohomology hEG n S, transgression_eq_prismCohomology hEU n R,
    map_prismCohomology _ S.homotopySlice_orbitPath h₁ n a,
    ← prismCohomology_comp g R.homotopySlice_orbitPath h₀ n a]
  refine (prismCohomology_eq_of_homotopy ⟨K, hK⟩ hends (fun ⟨t, x⟩ => ?_) (fun ⟨t, x⟩ => ?_)
    h₀ h₁ n a).symm
  · induction x using Quot.ind with
    | mk p => exact (congrArg (Action.orbitProjection EG.obj) (hF₀ (t, p))).trans (hg _).symm
  · induction x using Quot.ind with
    | mk p => exact congrArg (Action.orbitProjection EG.obj) (hF₁ (t, p))

end Supplements
