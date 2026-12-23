/-
The trace quotient of a word as the top row of the cohomology of matrix factorisations.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylLevels
import Canon.Lemmas.Soergel.Rasmussen.DetectionWideEdge

/-!
# Towers of Bott–Samelson functors and the bimodules of words

The tower of Bott–Samelson functors over the polynomials and the Bott–Samelson bimodule of the
same word have the same coordinates. Under this identification the trace quotient of the word is
the quotient of the elements killed by all `θ_i` by the sums `∑ π_i z_i` with
`θ_i z_j = θ_j z_i`, which is the top row of the cohomology of matrix factorisations of the
closed web. Maps of bimodules go along.

* `GlFoam.Vinyl.towerEquiv`: the identification.
* `GlFoam.Vinyl.towerMap`: the map of bimodules of a map of towers.
* `GlFoam.Vinyl.towerTrace`: the map to the trace quotient, with its kernel
  (`towerTrace_eq_zero_iff`).
-/

open MvPolynomial Soergel.BimoduleComplex

namespace GlFoam

namespace Vinyl

variable {m : ℕ}

/-- The coordinates of a thick edge on top of a tower. -/
noncomputable def thickTower (i j : Fin m) {A : Soergel.BimoduleComplex ℚ m} {M : Bimodule m}
    (e : A.carrier ≃+ M) : (Soergel.BimoduleComplex.Bfun i j A).carrier ≃+ thick i j M where
  toFun u := thick.mk i j M (e (Bfun.fst u), e (Bfun.snd u))
  invFun u := Bfun.inl (e.symm (thick.fst u)) + Bfun.inr (e.symm (thick.snd u))
  left_inv u := by
    refine Bfun.ext ?_ ?_ <;> simp
  right_inv u := by
    refine thick.ext ?_ ?_ <;> simp
  map_add' u v := by
    refine thick.ext ?_ ?_ <;> simp

/-- The polynomials as a bimodule of either kind. -/
noncomputable def regularTower (m : ℕ) : (Soergel.regular ℚ m).carrier ≃+ regular m :=
  ofPoly.symm.toAddEquiv.trans toPolynomial.symm

/-- The tower of a word over the polynomials is the bimodule of the word. -/
noncomputable def towerEquiv : (v : List (Fin (m - 1))) →
    (bsOn v (Soergel.regular ℚ m)).carrier ≃+ bottSamelson m (v.map Fin.val)
  | [] => regularTower m
  | i :: v => (thickTower (Soergel.lo m i) (Soergel.hi m i) (towerEquiv v)).trans
      (consEquiv (v.map Fin.val) (by omega)).symm.toAddEquiv

/-- An additive bijection from a tower that turns the multiplications by the variables into those
of the bimodule. -/
def IsTowerEquiv {A : Soergel.BimoduleComplex ℚ m} {M : Bimodule m} (e : A.carrier ≃+ M) : Prop :=
  (∀ p x, e (A.xl p x) = (X (.inl p) : Sides m) • e x) ∧
    ∀ p x, e (A.xr p x) = (X (.inr p) : Sides m) • e x

/-- Adding one thick edge keeps an identification of a tower with a bimodule. -/
theorem IsTowerEquiv.thickTower {i j : Fin m} (hij : i ≠ j) {A : Soergel.BimoduleComplex ℚ m}
    {M : Bimodule m} {e : A.carrier ≃+ M} (he : IsTowerEquiv e) :
    IsTowerEquiv (Vinyl.thickTower i j e) := by
  refine ⟨fun p u => ?_, fun p u => ?_⟩
  · by_cases hi : p = i
    · subst hi
      refine thick.ext ?_ ?_ <;>
        simp [Vinyl.thickTower, Bfun.fst_xl, Bfun.snd_xl, thick.variable_left_self,
          Soergel.BimoduleComplex.eps_left hij, he.1, sumLeft, prodLeft, mul_smul, add_smul] <;>
        abel
    by_cases hj : p = j
    · subst hj
      refine thick.ext ?_ ?_ <;>
        simp [Vinyl.thickTower, Bfun.fst_xl, Bfun.snd_xl, thick.variable_left_other hij,
          Soergel.BimoduleComplex.eps_right hij, he.1, sumLeft, prodLeft, mul_smul, add_smul]
      abel
    refine thick.ext ?_ ?_ <;>
      simp [Vinyl.thickTower, Bfun.fst_xl, Bfun.snd_xl, thick.variable_left_of_ne hi hj,
        Soergel.BimoduleComplex.eps_of_ne hi hj, he.1]
  · refine thick.ext ?_ ?_ <;>
      simp [Vinyl.thickTower, thick.variable_right, Bfun.fst_xr, Bfun.snd_xr, he.2]

/-- An identification of a tower followed by a map of bimodules is again one. -/
theorem IsTowerEquiv.trans {A : Soergel.BimoduleComplex ℚ m} {M M' : Bimodule m}
    {e : A.carrier ≃+ M} (he : IsTowerEquiv e) (f : M ≃ₗ[Sides m] M') :
    IsTowerEquiv (e.trans f.toAddEquiv) :=
  ⟨fun p x => by simp [he.1 p x], fun p x => by simp [he.2 p x]⟩

/-- The regular tower is identified with the regular bimodule. -/
theorem isTowerEquiv_regularTower : IsTowerEquiv (regularTower m) := by
  constructor <;> intro p x <;> obtain ⟨f, rfl⟩ := (ofPoly (k := ℚ) (n := m)).surjective x <;>
    refine toPolynomial.injective ?_
  · rw [regular_xl_ofPoly, toPolynomial_smul]
    simp [regularTower, fold]
  · rw [regular_xr_ofPoly, toPolynomial_smul]
    simp [regularTower, fold]

/-- The tower of a word is identified with the bimodule of the word. -/
theorem isTowerEquiv_towerEquiv (v : List (Fin (m - 1))) : IsTowerEquiv (towerEquiv v) := by
  induction v with
  | nil => exact isTowerEquiv_regularTower
  | cons i v ih =>
    exact (ih.thickTower (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self _)))).trans _

/-- The variables act on the bimodule of a word as on its tower. -/
theorem towerEquiv_xl (v : List (Fin (m - 1))) (p : Fin m)
    (x : (bsOn v (Soergel.regular ℚ m)).carrier) :
    towerEquiv v ((bsOn v (Soergel.regular ℚ m)).xl p x) =
      (X (.inl p) : Sides m) • towerEquiv v x :=
  (isTowerEquiv_towerEquiv v).1 p x

/-- The identification carries the right variables to the right action. -/
theorem towerEquiv_xr (v : List (Fin (m - 1))) (p : Fin m)
    (x : (bsOn v (Soergel.regular ℚ m)).carrier) :
    towerEquiv v ((bsOn v (Soergel.regular ℚ m)).xr p x) =
      (X (.inr p) : Sides m) • towerEquiv v x :=
  (isTowerEquiv_towerEquiv v).2 p x

/-- The map of the bimodules of two words of a map of their towers. -/
noncomputable def towerMap (v v' : List (Fin (m - 1)))
    (f : (bsOn v (Soergel.regular ℚ m)).carrier →ₗ[ℚ] (bsOn v' (Soergel.regular ℚ m)).carrier)
    (hf : IsBimodLinear _ _ f) :
    bottSamelson m (v.map Fin.val) →ₗ[Sides m] bottSamelson m (v'.map Fin.val) :=
  ofVariables
    ((towerEquiv v').toAddMonoidHom.comp (f.toAddMonoidHom.comp (towerEquiv v).symm.toAddMonoidHom))
    fun x u => by
      obtain ⟨u, rfl⟩ := (towerEquiv v).surjective u
      cases x with
      | inl p => simp [← towerEquiv_xl, hf.1]
      | inr p => simp [← towerEquiv_xr, hf.2]

/-- The map of bimodules of a map of towers commutes with the identifications. -/
@[simp]
theorem towerMap_towerEquiv (v v' : List (Fin (m - 1)))
    (f : (bsOn v (Soergel.regular ℚ m)).carrier →ₗ[ℚ] (bsOn v' (Soergel.regular ℚ m)).carrier)
    (hf : IsBimodLinear _ _ f) (x : (bsOn v (Soergel.regular ℚ m)).carrier) :
    towerMap v v' f hf (towerEquiv v x) = towerEquiv v' (f x) := by
  simp [towerMap]

/-! ### The trace quotient -/

/-- The elements of a tower that all `θ_p` kill. -/
noncomputable def towerCycles (v : List (Fin (m - 1))) :
    Submodule ℚ (bsOn v (Soergel.regular ℚ m)).carrier :=
  ⨅ p, LinearMap.ker ((bsOn v (Soergel.regular ℚ m)).theta p)

/-- A cycle of a tower is an element killed by all `θ`. -/
theorem mem_towerCycles {v : List (Fin (m - 1))} {x : (bsOn v (Soergel.regular ℚ m)).carrier} :
    x ∈ towerCycles v ↔ ∀ p, (bsOn v (Soergel.regular ℚ m)).theta p x = 0 := by
  simp [towerCycles]

/-- The cycles of a tower correspond to the invariants of its bimodule. -/
theorem towerEquiv_mem_invariants_iff {v : List (Fin (m - 1))}
    {x : (bsOn v (Soergel.regular ℚ m)).carrier} :
    towerEquiv v x ∈ invariants (bottSamelson m (v.map Fin.val)) ↔ x ∈ towerCycles v := by
  rw [mem_invariants, mem_towerCycles]
  refine forall_congr' fun p => ?_
  rw [Soergel.BimoduleComplex.theta_apply, sub_eq_zero, ← towerEquiv_xl, ← towerEquiv_xr,
    (towerEquiv v).injective.eq_iff]

/-- The maps into the polynomials of a tower and of its bimodule detect the same elements. -/
theorem isUndetected_iff {N : ℕ} {v : List (Fin (m - 1))}
    (x : (bsOn v (Soergel.regular ℚ m)).carrier) :
    (bsOn v (Soergel.regular ℚ m)).IsUndetected N x ↔
      ∀ φ : bottSamelson m (v.map Fin.val) →ₗ[Sides m] regular m,
        topCoefficient N m (φ (towerEquiv v x)) = 0 := by
  constructor
  · intro h φ
    let ψ : (bsOn v (Soergel.regular ℚ m)).carrier →+ (Soergel.regular ℚ m).carrier :=
      ((regularTower m).symm.toAddMonoidHom.comp φ.toAddMonoidHom).comp
        (towerEquiv v).toAddMonoidHom
    exact h ψ.toRatLinearMap
      ⟨fun p y => (regularTower m).injective <| by
          rw [isTowerEquiv_regularTower.1]
          simp [ψ, towerEquiv_xl],
        fun p y => (regularTower m).injective <| by
          rw [isTowerEquiv_regularTower.2]
          simp [ψ, towerEquiv_xr]⟩
  · intro h ψ hψ
    exact (congrArg (topCoefficient N m) (towerMap_towerEquiv v [] ψ hψ x)).symm.trans
      (h (towerMap v [] ψ hψ))

/-- The class in the trace quotient of an element killed by all `θ_p`. -/
noncomputable def towerTrace (N : ℕ) (v : List (Fin (m - 1))) :
    towerCycles v →ₗ[ℚ] traceQuotient N (bottSamelson m (v.map Fin.val)) :=
  AddMonoidHom.toRatLinearMap
    { toFun := fun x =>
        Submodule.Quotient.mk ⟨towerEquiv v x.1, towerEquiv_mem_invariants_iff.2 x.2⟩
      map_zero' := by
        simp only [ZeroMemClass.coe_zero, map_zero]
        exact Submodule.Quotient.mk_zero _
      map_add' := fun x y => by
        rw [← Submodule.Quotient.mk_add]
        congr 1
        exact Subtype.ext (map_add (towerEquiv v) x.1 y.1) }

/-- The map to the trace quotient takes a cycle to the class of the invariant it gives. -/
theorem towerTrace_apply (N : ℕ) (v : List (Fin (m - 1))) (x : towerCycles v) :
    towerTrace N v x =
      Submodule.Quotient.mk ⟨towerEquiv v x.1, towerEquiv_mem_invariants_iff.2 x.2⟩ :=
  rfl

/-- **The trace quotient is the top row**: an element killed by all `θ_p` has class zero exactly
when it is a sum `∑ π_p z_p` with `θ_p z_q = θ_q z_p`. -/
theorem towerTrace_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) {v : List (Fin (m - 1))}
    (x : towerCycles v) :
    towerTrace N v x = 0 ↔
      x.1 ∈ Soergel.rowImage (bsOn v (Soergel.regular ℚ m)).theta
        ((bsOn v (Soergel.regular ℚ m)).arcOp N) := by
  rw [towerTrace_apply, Submodule.Quotient.mk_eq_zero]
  show (∀ φ : bottSamelson m (v.map Fin.val) →ₗ[Sides m] regular m,
    topCoefficient N m (φ (towerEquiv v x.1)) = 0) ↔ _
  rw [← isUndetected_iff]
  exact ⟨fun h => Soergel.isDetected_bsOn_regular N m v _ (mem_towerCycles.1 x.2) h,
    isUndetected_of_mem_rowImage hN⟩

end Vinyl

end GlFoam
