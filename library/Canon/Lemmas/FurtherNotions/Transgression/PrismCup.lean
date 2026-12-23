/-
The integral over the circle is a derivation.
-/
import Canon.AlgebraicTopology.CohomologyRing
import Canon.AlgebraicTopology.EquivariantCohomology.Transgression
import Canon.Lemmas.SingularCohomology.RingMap

/-!
# The transgression is a derivation

A family of loops `H : [0, 1] × X → Y` gives a map of cohomology `H^(n+1)(Y; ℤ) → H^n(X; ℤ)`, the
pull-back along the loops followed by the integral over the circle. A simplex of the prism over a
simplex `σ` has its front face or its back face in an end of the prism, and the other one is a
simplex of the prism over a face of `σ`. So this map is a derivation along the pull-back by the
start of the loops. The transgression of a topological group is of this form.

## Main results

* `AlgebraicTopology.prismCochain_cochainCupAux`: the rule on cochains.
* `AlgebraicTopology.of_prismCohomology_of_mul`: the rule in the cohomology ring.
* `TopGSpace.transgression_eq_prismCohomology`: the transgression as the map of a family of loops.
* `TopGSpace.of_transgression_of_mul`: the transgression is a derivation.
* `TopGSpace.transgression_cup_self`: the transgression of the square of a class of degree two.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The height of a face of a simplex of the prism. -/
theorem prismMap_map_snd {a n : ℕ} (i : Fin (n + 1)) (θ : Fin (a + 1) → Fin (n + 2))
    (t : stdSimplex ℝ (Fin (a + 1))) :
    (prismMap i (stdSimplex.map θ t)).2 =
      coordSum (Finset.univ.filter fun x => i.castSucc < θ x) t := by
  refine (coordSum_map θ _ t).trans (congrArg (coordSum · t) ?_)
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- A face of a simplex of the prism that meets both ends is a simplex of the prism over a face. -/
theorem map_prismSimplex (H : C(unitInterval × X, Y)) {a n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i : Fin (n + 1)) (j : Fin (a + 1))
    (θ : ⦋a + 1⦌ ⟶ ⦋n + 1⦌) (θ' : ⦋a⦌ ⟶ ⦋n⦌)
    (h₁ : ∀ x, i.predAbove (θ.toOrderHom x) = θ'.toOrderHom (j.predAbove x))
    (h₂ : ∀ x, i.castSucc < θ.toOrderHom x ↔ j.castSucc < x) :
    (TopCat.toSSet.obj (TopCat.of Y)).map θ.op (prismSimplex H σ i) =
      prismSimplex H ((TopCat.toSSet.obj (TopCat.of X)).map θ'.op σ) j := by
  refine SingularSimplex.ext_toMap fun t => ?_
  change H ((prismMap i (stdSimplex.map θ.toOrderHom t)).2,
      SingularSimplex.toMap σ (prismMap i (stdSimplex.map θ.toOrderHom t)).1) =
    H ((prismMap j t).2, SingularSimplex.toMap σ (stdSimplex.map θ'.toOrderHom (prismMap j t).1))
  have e₁ : (prismMap i (stdSimplex.map θ.toOrderHom t)).1 =
      stdSimplex.map θ'.toOrderHom (prismMap j t).1 := by
    change stdSimplex.map i.predAbove (stdSimplex.map θ.toOrderHom t) =
      stdSimplex.map θ'.toOrderHom (stdSimplex.map j.predAbove t)
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    exact congrArg (fun f => stdSimplex.map f t) (funext h₁)
  rw [e₁, prismMap_map_snd]
  refine congrArg (fun s => H (coordSum s t, _)) ?_
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h₂]

/-- A face of a simplex of the prism in the end `0` is a face of the simplex at that end. -/
theorem map_prismSimplex_zero (H : C(unitInterval × X, Y)) {a n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i : Fin (n + 1)) (θ : ⦋a⦌ ⟶ ⦋n + 1⦌)
    (θ' : ⦋a⦌ ⟶ ⦋n⦌) (h₁ : ∀ x, i.predAbove (θ.toOrderHom x) = θ'.toOrderHom x)
    (h₂ : ∀ x, θ.toOrderHom x ≤ i.castSucc) :
    (TopCat.toSSet.obj (TopCat.of Y)).map θ.op (prismSimplex H σ i) =
      singularSimplexMap a (homotopySlice H 0)
        ((TopCat.toSSet.obj (TopCat.of X)).map θ'.op σ) := by
  refine SingularSimplex.ext_toMap fun t => ?_
  change H ((prismMap i (stdSimplex.map θ.toOrderHom t)).2,
      SingularSimplex.toMap σ (stdSimplex.map i.predAbove (stdSimplex.map θ.toOrderHom t))) =
    H (0, SingularSimplex.toMap σ (stdSimplex.map θ'.toOrderHom t))
  rw [prismMap_map_snd, stdSimplex.map_comp_apply,
    Finset.filter_false_of_mem fun x _ => (h₂ x).not_gt, coordSum_empty]
  exact congrArg (fun f => H (0, SingularSimplex.toMap σ (stdSimplex.map f t))) (funext h₁)

/-- A face of a simplex of the prism in the end `1` is a face of the simplex at that end. -/
theorem map_prismSimplex_one (H : C(unitInterval × X, Y)) {a n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i : Fin (n + 1)) (θ : ⦋a⦌ ⟶ ⦋n + 1⦌)
    (θ' : ⦋a⦌ ⟶ ⦋n⦌) (h₁ : ∀ x, i.predAbove (θ.toOrderHom x) = θ'.toOrderHom x)
    (h₂ : ∀ x, i.castSucc < θ.toOrderHom x) :
    (TopCat.toSSet.obj (TopCat.of Y)).map θ.op (prismSimplex H σ i) =
      singularSimplexMap a (homotopySlice H 1)
        ((TopCat.toSSet.obj (TopCat.of X)).map θ'.op σ) := by
  refine SingularSimplex.ext_toMap fun t => ?_
  change H ((prismMap i (stdSimplex.map θ.toOrderHom t)).2,
      SingularSimplex.toMap σ (stdSimplex.map i.predAbove (stdSimplex.map θ.toOrderHom t))) =
    H (1, SingularSimplex.toMap σ (stdSimplex.map θ'.toOrderHom t))
  rw [prismMap_map_snd, stdSimplex.map_comp_apply,
    Finset.filter_true_of_mem fun x _ => h₂ x, coordSum_univ]
  exact congrArg (fun f => H (1, SingularSimplex.toMap σ (stdSimplex.map f t))) (funext h₁)

/-- The value of `Fin.predAbove`. -/
theorem val_predAbove {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (i.predAbove j).val = if i.val < j.val then j.val - 1 else j.val := by
  rcases lt_or_ge i.castSucc j with h | h
  · rw [Fin.predAbove_of_castSucc_lt _ _ h, if_pos (show i.val < j.val from h), Fin.val_pred]
  · rw [Fin.predAbove_of_le_castSucc _ _ h, if_neg (show ¬ i.val < j.val from h.not_gt)]
    rfl

/-- **The prism operator is a derivation** for the product of cochains. -/
theorem prismCochain_cochainCupAux (H : C(unitInterval × X, Y)) (p q : ℕ)
    (φ : singularCochain Y ℤ (p + 1)) (ψ : singularCochain Y ℤ (q + 1)) :
    prismCochain H (p + q + 1) (cochainCupAux (LinearMap.mul ℤ ℤ) (p + 1) (q + 1) (p + q + 2) φ ψ) =
      cochainCupAux (LinearMap.mul ℤ ℤ) p (q + 1) (p + q + 1) (prismCochain H p φ)
          (singularCochainMap ℤ ℤ (q + 1) (homotopySlice H 1) ψ) +
        (-1 : ℤ) ^ (p + 1) • cochainCupAux (LinearMap.mul ℤ ℤ) (p + 1) q (p + q + 1)
          (singularCochainMap ℤ ℤ (p + 1) (homotopySlice H 0) φ) (prismCochain H q ψ) := by
  funext σ
  have hcast : (p + 1) + (q + 1) = p + q + 1 + 1 := by omega
  let S := TopCat.toSSet.obj (TopCat.of Y)
  let T := TopCat.toSSet.obj (TopCat.of X)
  change ∑ i : Fin (p + q + 1 + 1), (-1 : ℤ) ^ (i : ℕ) •
      (φ (S.map (frontFace (p + 1) (p + q + 2)).op (prismSimplex H σ i)) *
        ψ (S.map (backFace (q + 1) (p + q + 2)).op (prismSimplex H σ i))) =
    (∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
      φ (prismSimplex H (T.map (frontFace p (p + q + 1)).op σ) i)) *
        ψ (singularSimplexMap (q + 1) (homotopySlice H 1)
          (T.map (backFace (q + 1) (p + q + 1)).op σ)) +
      (-1 : ℤ) ^ (p + 1) • (φ (singularSimplexMap (p + 1) (homotopySlice H 0)
          (T.map (frontFace (p + 1) (p + q + 1)).op σ)) *
        ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) •
          ψ (prismSimplex H (T.map (backFace q (p + q + 1)).op σ) i))
  rw [← Fin.sum_congr' _ hcast, Fin.sum_univ_add, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · rw [map_prismSimplex H σ _ i (frontFace (p + 1) (p + q + 2)) (frontFace p (p + q + 1)),
      map_prismSimplex_one H σ _ (backFace (q + 1) (p + q + 2)) (backFace (q + 1) (p + q + 1)),
      smul_mul_assoc]
    · rfl
    · intro x
      have hx : x.val < q + 1 + 1 := x.isLt
      refine Fin.ext ?_
      rw [val_predAbove, backFace_val, backFace_val, Fin.val_cast, Fin.val_castAdd]
      split_ifs <;> omega
    · intro x
      have hx : x.val < q + 1 + 1 := x.isLt
      rw [Fin.lt_def, backFace_val, Fin.val_castSucc, Fin.val_cast, Fin.val_castAdd]
      omega
    · intro x
      have hx : x.val < p + 1 + 1 := x.isLt
      refine Fin.ext ?_
      rw [val_predAbove, frontFace_val, frontFace_val, val_predAbove, Fin.val_cast, Fin.val_castAdd]
      split_ifs <;> omega
    · intro x
      have hx : x.val < p + 1 + 1 := x.isLt
      rw [Fin.lt_def, Fin.lt_def, frontFace_val, Fin.val_castSucc, Fin.val_castSucc, Fin.val_cast,
        Fin.val_castAdd]
      omega
  · rw [map_prismSimplex H σ _ i (backFace (q + 1) (p + q + 2)) (backFace q (p + q + 1)),
      map_prismSimplex_zero H σ _ (frontFace (p + 1) (p + q + 2)) (frontFace (p + 1) (p + q + 1))]
    · rw [Fin.val_cast, Fin.val_natAdd, pow_add, mul_smul, mul_smul_comm]
    · intro x
      have hx : x.val < p + 1 + 1 := x.isLt
      refine Fin.ext ?_
      rw [val_predAbove, frontFace_val, frontFace_val, Fin.val_cast, Fin.val_natAdd]
      split_ifs <;> omega
    · intro x
      have hx : x.val < p + 1 + 1 := x.isLt
      rw [Fin.le_def, frontFace_val, Fin.val_castSucc, Fin.val_cast, Fin.val_natAdd]
      omega
    · intro x
      have hx : x.val < q + 1 + 1 := x.isLt
      refine Fin.ext ?_
      rw [val_predAbove, backFace_val, backFace_val, val_predAbove, Fin.val_cast, Fin.val_natAdd]
      split_ifs <;> omega
    · intro x
      have hx : x.val < q + 1 + 1 := x.isLt
      rw [Fin.lt_def, Fin.lt_def, backFace_val, Fin.val_castSucc, Fin.val_castSucc, Fin.val_cast,
        Fin.val_natAdd]
      omega

/-- The product of two classes in the cohomology ring, in a degree that is equal to the sum. -/
theorem exists_of_mul_of_eq {p q n : ℕ} (h : p + q = n) (φ : singularCocyclesB ℤ X ℤ p)
    (ψ : singularCocyclesB ℤ X ℤ q) :
    ∃ hc : cochainCupAux (LinearMap.mul ℤ ℤ) p q n φ.1 ψ.1 ∈ singularCocyclesB ℤ X ℤ n,
      DirectSum.of (fun k => singularCohomologyB ℤ X ℤ k) p (Submodule.Quotient.mk φ) *
          DirectSum.of (fun k => singularCohomologyB ℤ X ℤ k) q (Submodule.Quotient.mk ψ) =
        DirectSum.of (fun k => singularCohomologyB ℤ X ℤ k) n (Submodule.Quotient.mk ⟨_, hc⟩) := by
  subst h
  exact ⟨cochainCup_mem_singularCocycles _ φ.2 ψ.2, DirectSum.of_mul_of _ _⟩

/-- **The map of cohomology of a family of loops is a derivation** along the pull-back by the
start of the loops. -/
theorem of_prismCohomology_of_mul {H : C(unitInterval × X, Y)}
    (hH : homotopySlice H 1 = homotopySlice H 0) {p q : ℕ}
    {a : singularCohomologyB ℤ Y ℤ (p + 1)} {b : singularCohomologyB ℤ Y ℤ (q + 1)}
    {c : singularCohomologyB ℤ Y ℤ (p + q + 1 + 1)}
    (hc : DirectSum.of (fun k => singularCohomologyB ℤ Y ℤ k) (p + q + 1 + 1) c =
      DirectSum.of (fun k => singularCohomologyB ℤ Y ℤ k) (p + 1) a *
        DirectSum.of (fun k => singularCohomologyB ℤ Y ℤ k) (q + 1) b) :
    DirectSum.of (fun k => singularCohomologyB ℤ X ℤ k) (p + q + 1)
        (prismCohomology H hH (p + q + 1) c) =
      DirectSum.of (fun k => singularCohomologyB ℤ X ℤ k) p (prismCohomology H hH p a) *
          DirectSum.of (fun k => singularCohomologyB ℤ X ℤ k) (q + 1)
            (singularCohomologyB.map ℤ ℤ (q + 1) (homotopySlice H 0) b) +
        (-1 : ℤ) ^ (p + 1) • (DirectSum.of (fun k => singularCohomologyB ℤ X ℤ k) (p + 1)
            (singularCohomologyB.map ℤ ℤ (p + 1) (homotopySlice H 0) a) *
          DirectSum.of (fun k => singularCohomologyB ℤ X ℤ k) q (prismCohomology H hH q b)) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  obtain ⟨h₀, e₀⟩ := exists_of_mul_of_eq (n := p + q + 1 + 1) (by omega) φ ψ
  obtain rfl := DirectSum.of_injective _ (hc.trans e₀)
  obtain ⟨h₁, e₁⟩ := exists_of_mul_of_eq (n := p + q + 1) (by omega)
    (⟨prismCochain H p φ, prismCochain_mem_singularCocycles hH p φ.2⟩ : singularCocyclesB ℤ X ℤ p)
    (singularCocycleMap ℤ ℤ (q + 1) (homotopySlice H 0) ψ)
  obtain ⟨h₂, e₂⟩ := exists_of_mul_of_eq (n := p + q + 1) (by omega)
    (singularCocycleMap ℤ ℤ (p + 1) (homotopySlice H 0) φ)
    (⟨prismCochain H q ψ, prismCochain_mem_singularCocycles hH q ψ.2⟩ : singularCocyclesB ℤ X ℤ q)
  refine Eq.trans ?_ (congrArg₂ (fun x y => x + (-1 : ℤ) ^ (p + 1) • y) e₁ e₂).symm
  let o := DirectSum.of (fun k => singularCohomologyB ℤ X ℤ k) (p + q + 1)
  let x : singularCohomologyB ℤ X ℤ (p + q + 1) := Submodule.Quotient.mk ⟨_, h₁⟩
  let y : singularCohomologyB ℤ X ℤ (p + q + 1) := Submodule.Quotient.mk ⟨_, h₂⟩
  have key : prismCohomology H hH (p + q + 1) (Submodule.Quotient.mk ⟨_, h₀⟩) =
      x + (-1 : ℤ) ^ (p + 1) • y := by
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    refine (prismCochain_cochainCupAux H p q φ.1 ψ.1).trans ?_
    rw [hH]
    rfl
  exact (congrArg o key).trans ((map_add o x _).trans (congrArg (o x + ·) (map_zsmul o _ y)))

/-- The product of two classes in the cohomology ring. -/
theorem of_cupProductB {p q : ℕ} (a : singularCohomologyB ℤ X ℤ p)
    (b : singularCohomologyB ℤ X ℤ q) :
    DirectSum.of (fun k => singularCohomologyB ℤ X ℤ k) (p + q)
        (cupProductB (LinearMap.mul ℤ ℤ) a b) =
      DirectSum.of (fun k => singularCohomologyB ℤ X ℤ k) p a *
        DirectSum.of (fun k => singularCohomologyB ℤ X ℤ k) q b :=
  (DirectSum.of_mul_of _ _).symm

end AlgebraicTopology

namespace TopGSpace

open AlgebraicTopology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : TopGSpace G}

/-- The ends of the loops of a choice of paths agree. -/
theorem PathToTranslate.homotopySlice_orbitPath (R : PathToTranslate EG) :
    homotopySlice R.orbitPath 1 = homotopySlice R.orbitPath 0 :=
  ContinuousMap.ext R.orbitPath_one

/-- The transgression is the map of cohomology of the family of the loops `[e, g]`, the image in
`BG` of the chosen path from `e` to `g e`. -/
theorem transgression_eq_prismCohomology [LocallyCompactSpace G] (hEG : IsUniversalFree G EG)
    (n : ℕ) (R : PathToTranslate EG)
    (a : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ (n + 1)) :
    transgression EG hEG n a = prismCohomology R.orbitPath R.homotopySlice_orbitPath n a := by
  rw [transgression_eq EG hEG n R]
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
  change ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • φ.1
      ((TopCat.toSSet.map (TopCat.ofHom
        (X := TopCat.of (Circle × C(Circle, Action.orbitSpace.obj EG.obj)))
        ⟨fun p => p.2 p.1, continuous_snd.eval continuous_fst⟩)).app (op ⦋n + 1⦌)
          (prismSimplex (circleSweep _)
            ((TopCat.toSSet.map (TopCat.ofHom R.loop)).app (op ⦋n⦌) σ) i)) =
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • φ.1 (prismSimplex R.orbitPath σ i)
  refine Finset.sum_congr rfl fun i _ => congrArg (fun s => (-1 : ℤ) ^ (i : ℕ) • φ.1 s)
    (SingularSimplex.ext_toMap fun t => ?_)
  exact loopsOfPaths_circleExp R.orbitPath R.orbitPath_one
    (SingularSimplex.toMap σ (prismMap i t).1) (prismMap i t).2

/-- The projection of `EG ×_G G` to `BG`, `[e, g] ↦ [e]`. -/
noncomputable def PathToTranslate.start (R : PathToTranslate EG) :
    C((borelConstruction EG).obj (conjugation G), Action.orbitSpace.obj EG.obj) :=
  homotopySlice R.orbitPath 0

/-- The loop of `[e, g]` starts at `[e]`. -/
theorem PathToTranslate.start_mk (R : PathToTranslate EG) (e : EG.obj.V) (g : G) :
    R.start (Quot.mk _ (e, g)) = Action.orbitProjection EG.obj e :=
  congrArg (Action.orbitProjection EG.obj) (R.path_zero e g)

/-- **The transgression is a derivation** along the projection to `BG`. -/
theorem of_transgression_of_mul [LocallyCompactSpace G] (hEG : IsUniversalFree G EG)
    (R : PathToTranslate EG) {p q : ℕ}
    {a : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ (p + 1)}
    {b : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ (q + 1)}
    {c : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ (p + q + 1 + 1)}
    (hc : DirectSum.of (fun k => singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ k)
        (p + q + 1 + 1) c =
      DirectSum.of (fun k => singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ k) (p + 1) a *
        DirectSum.of (fun k => singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ k)
          (q + 1) b) :
    DirectSum.of (fun k => singularCohomologyB ℤ ((borelConstruction EG).obj (conjugation G)) ℤ k)
        (p + q + 1) (transgression EG hEG (p + q + 1) c) =
      DirectSum.of (fun k => singularCohomologyB ℤ ((borelConstruction EG).obj (conjugation G)) ℤ k)
          p (transgression EG hEG p a) *
        DirectSum.of
          (fun k => singularCohomologyB ℤ ((borelConstruction EG).obj (conjugation G)) ℤ k) (q + 1)
          (singularCohomologyB.map ℤ ℤ (q + 1) R.start b) +
      (-1 : ℤ) ^ (p + 1) •
        (DirectSum.of
            (fun k => singularCohomologyB ℤ ((borelConstruction EG).obj (conjugation G)) ℤ k)
            (p + 1) (singularCohomologyB.map ℤ ℤ (p + 1) R.start a) *
          DirectSum.of
            (fun k => singularCohomologyB ℤ ((borelConstruction EG).obj (conjugation G)) ℤ k) q
            (transgression EG hEG q b)) := by
  rw [transgression_eq_prismCohomology hEG _ R, transgression_eq_prismCohomology hEG _ R,
    transgression_eq_prismCohomology hEG _ R]
  exact of_prismCohomology_of_mul R.homotopySlice_orbitPath hc

/-- The transgression of the square of a class of degree two is twice the product of the class
with its transgression. -/
theorem transgression_cup_self [LocallyCompactSpace G] (hEG : IsUniversalFree G EG)
    (R : PathToTranslate EG) (a : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 2) :
    transgression EG hEG 3 (cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) a a) =
      (2 : ℤ) • (cupProductB (p := 2) (q := 1) (LinearMap.mul ℤ ℤ) (singularCohomologyB.map ℤ ℤ 2 R.start a)
        (transgression EG hEG 1 a) :
          singularCohomologyB ℤ ((borelConstruction EG).obj (conjugation G)) ℤ (2 + 1)) := by
  let o := DirectSum.of fun k => singularCohomologyB ℤ
    ((borelConstruction EG).obj (conjugation G)) ℤ k
  let x := singularCohomologyB.map ℤ ℤ 2 R.start a
  let y := transgression EG hEG 1 a
  have h : o 3 (transgression EG hEG 3 (cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) a a)) =
      o 1 y * o 2 x + (-1 : ℤ) ^ 2 • (o 2 x * o 1 y) :=
    of_transgression_of_mul hEG R (p := 1) (q := 1) (of_cupProductB (p := 2) (q := 2) a a)
  have e : o 2 x * o 1 y = o 1 y * o 2 x := of_mul_of_comm_of_even ℤ even_two x y
  have hW : o 3 (cupProductB (p := 2) (q := 1) (LinearMap.mul ℤ ℤ) x y) = o 2 x * o 1 y :=
    of_cupProductB (p := 2) (q := 1) x y
  refine DirectSum.of_injective _ (h.trans ?_)
  rw [neg_one_sq, one_smul, ← e, ← two_zsmul, ← hW]
  exact (map_zsmul (o 3) (2 : ℤ) _).symm

end TopGSpace
