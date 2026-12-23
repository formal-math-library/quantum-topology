/-
The L∞ relations from the square of a coderivation on observables.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Brackets
import Canon.Lemmas.FieldTheory.BV.Insertion.Compose

/-!
# The relations of a family of brackets

The value of the fields at a point and an index is an observable with a single coefficient.  The
coderivation of a family of insertions of degree one, applied to it twice, gives the values at the
point of the square of the coderivation on arrays.  So a coderivation that squares to zero on
observables comes from brackets with the L∞ relations.

## Main definitions

* `FurtherNotions.ClassicalObservables.pointObservable`: the value at a point and an index.

## Main statements

* `FurtherNotions.ClassicalObservables.isClassicalObservable_pointObservable`: it is an observable.
* `FurtherNotions.ClassicalObservables.coderivationSquare_eq_zero_of_forall`: the relations.
-/

open scoped Manifold ContDiff Topology
open Set Filter BVTheory

noncomputable section

universe u

namespace FurtherNotions.ClassicalObservables

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ}

/-- The value at a point and an index of the projection of an array with one argument. -/
def pointValue (x : M) (a : Fin E.size) : Functional E 1 :=
  onSmooth fun s => E.projectKernel s (fun _ => x) fun _ => a

/-- The value of a field at a point and an index, as a sequence of coefficients. -/
def pointObservable (x : M) (a : Fin E.size) : Jet E
  | 1 => pointValue x a
  | _ => 0

/-- The other coefficients vanish. -/
theorem pointObservable_of_ne (x : M) (a : Fin E.size) (hk : k ≠ 1) :
    pointObservable x a k = 0 := by
  rcases k with _ | _ | k <;> first | rfl | exact absurd rfl hk

/-- There is one shuffle with an empty second block. -/
theorem shuffles_right_zero (m : ℕ) : shuffles m 0 = {1} := by
  refine Finset.ext fun π => ?_
  simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun h => ?_, ?_⟩
  · have hm : StrictMono (π.symm : Fin m → Fin m) := h.1
    have h' := (hm.range_inj (g := id) strictMono_id).1 (by simp [π.symm.surjective.range_eq])
    exact Equiv.ext fun a => (π.symm_apply_eq.1 (congrFun h' a)).symm
  · rintro rfl
    exact ⟨fun a b hab => hab, fun i => i.elim0⟩

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **The value at a point is a functional** of the degree opposite to that of the index. -/
theorem pointValue_mem (x : M) (a : Fin E.size) :
    pointValue x a ∈ observableTerms E 1 univ (-E.degree a) := by
  obtain ⟨h1, h2⟩ := isDistribution_of_localised (H := pointValue (E := E) x a)
    (isCompact_singleton (x := fun _ : Fin 1 => x))
    (fun s t hs ht => by
      simp [pointValue, onSmooth_apply _ hs, onSmooth_apply _ ht, onSmooth_apply _ (hs.add ht),
        FieldBundle.projectKernel, mul_add, Finset.sum_add_distrib])
    (fun c s hs => by
      simp [pointValue, onSmooth_apply _ hs, onSmooth_apply _ (hs.const_smul c),
        FieldBundle.projectKernel, Finset.mul_sum, mul_left_comm])
    (fun s hs => onSmooth_of_not _ hs)
    (fun φ hφ h1 s hs => by
      simp [pointValue, onSmooth_apply _ hs, onSmooth_apply _ (hs.mul_fun hφ),
        projectKernel_mul_fun, (h1 _ rfl).self_of_nhds])
    (fun s hs => by
      simp [pointValue, onSmooth_apply _ hs, onSmooth_apply _ hs.projectKernel,
        projectKernel_projectKernel])
    fun j σ hσ => by
      have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t => hσ.comp
        (contMDiff_const.prodMk contMDiff_id)
      simp only [pointValue, onSmooth_apply _ (hσ' _), FieldBundle.projectKernel]
      exact ContDiff.sum fun β _ => contDiff_const.mul (contMDiff_iff_contDiff.1
        ((contMDiff_pi_space.1 hσ β).comp (contMDiff_id.prodMk contMDiff_const)))
  refine ⟨h1, ⟨{x}, subset_univ _, isCompact_singleton, h2.trans fun y hy i _ => congrFun hy i⟩,
    fun π s hs => ?_, fun s hs h0 => ?_⟩
  · obtain rfl : π = 1 := Subsingleton.elim _ _
    refine congrArg _ (funext fun y => funext fun α => ?_)
    simp [reindex, koszulSign_one]
  · rw [pointValue, onSmooth_apply _ hs.1]
    refine Finset.sum_eq_zero fun β _ => ?_
    by_cases h : E.degree a = E.degree (β 0)
    · rw [h0 _ β (by simp [FieldBundle.wordDegree, h]), mul_zero]
    · rw [Fin.prod_univ_one, E.proj_eq_zero _ _ _ h, zero_mul]

/-- **The value at a point is an observable.** -/
theorem isClassicalObservable_pointObservable (x : M) (a : Fin E.size) :
    IsClassicalObservable univ (-E.degree a) (pointObservable x a) :=
  isClassicalObservable_of_coeff fun k => match k with
    | 1 => pointValue_mem x a
    | 0 => Submodule.zero_mem _
    | _ + 2 => Submodule.zero_mem _

variable {e : ℤ} {P : (k : ℕ) → MultiOp E k} (hP : ∀ k, IsInsertion e (P k))
include hP

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] hP in
/-- An operator in all the places, as an array with one argument. -/
theorem applyFirst_zero (B : MultiOp E m) (v : Kernel E m) (x : M) (γ : Fin 1 → Fin E.size) :
    applyFirst (l := 0) B v (fun _ => x) γ = B v x (γ 0) := by
  refine congrFun (congrFun (congrArg B (funext fun z => funext fun α => ?_)) x) (γ 0)
  exact congrArg₂ v (funext fun i => Fin.append_left z _ i) (funext fun i => Fin.append_left α _ i)

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- **The coderivation of the value at a point** is the value of the insertions there. -/
theorem coderivation_pointObservable (x : M) (a : Fin E.size) {w : Kernel E m}
    (hw : IsSmoothKernel w) :
    coderivation e P (pointObservable x a) m w = P m (degreeTwist e w) x a := by
  have hv : IsSmoothKernel (k := m + 0) (degreeTwist e w) := hw.degreeTwist e
  rw [coderivation_apply _ _ hw, Fintype.sum_eq_single ⟨(m, 0), by simp⟩]
  · show ∑ π ∈ shuffles m 0, pointValue x a (applyFirst (P m) (reindex π (degreeTwist e w))) = _
    rw [shuffles_right_zero, Finset.sum_singleton, reindex_one]
    refine (onSmooth_apply _ ((hP m).isSmoothKernel_applyFirst hv)).trans ?_
    conv_rhs => rw [← (hP m).projectField_apply _ (hw.degreeTwist e)]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin E.size)) _ _ fun β => ?_
    rw [Fin.prod_univ_one, applyFirst_zero]
    rfl
  · rintro ⟨⟨k, l⟩, hkl⟩ hne
    have h := Finset.mem_antidiagonal.1 hkl
    have hl : 1 + l ≠ 1 := fun h' => hne (Subtype.ext (Prod.ext
      (show k = m by simp only at h; omega) (show l = 0 by omega)))
    exact Finset.sum_eq_zero fun π _ => congrFun (pointObservable_of_ne x a hl) _

omit hP in
/-- **A coderivation that squares to zero on observables has the L∞ relations.** -/
theorem coderivationSquare_eq_zero_of_forall (hP : ∀ k, IsInsertion 1 (P k))
    (h : ∀ (d : ℤ) (O : Jet E), IsClassicalObservable univ d O →
      coderivation 1 P (coderivation 1 P O) = 0) {s : Kernel E m} (hs : IsSmoothKernel s) :
    coderivationSquare P m s = 0 := by
  funext x a
  have h0 := congrFun (congrFun (h _ _ (isClassicalObservable_pointObservable x a)) m) s
  rw [coderivation_apply _ _ hs] at h0
  have htwo : degreeTwist (1 + 1) s = s := by
    funext y α
    rw [degreeTwist, show (1 + 1) * E.wordDegree α = E.wordDegree α + E.wordDegree α by ring,
      ← neg_one_zpow_mul, neg_one_zpow_mul_self, one_mul]
  have hterm : ∀ (p : Finset.antidiagonal m) (π : Equiv.Perm (Fin (p.1.1 + p.1.2))),
      coderivation 1 P (pointObservable x a) (1 + p.1.2)
        (coderivationArray 1 (P p.1.1) (Finset.mem_antidiagonal.mp p.2) π s) =
      -P (1 + p.1.2) (applyFirst (P p.1.1)
        (reindex π (castKernel (Finset.mem_antidiagonal.mp p.2).symm s))) x a := fun p π => by
    have hv : IsSmoothKernel (reindex π (castKernel (Finset.mem_antidiagonal.mp p.2).symm
        (degreeTwist 1 s))) := ((hs.degreeTwist 1).castKernel _).reindex π
    have hv' : IsSmoothKernel (reindex π (castKernel (Finset.mem_antidiagonal.mp p.2).symm s)) :=
      (hs.castKernel _).reindex π
    rw [coderivationArray,
      coderivation_pointObservable hP x a ((hP _).isSmoothKernel_applyFirst hv),
      (hP _).degreeTwist_applyFirst 1 hv, degreeTwist_reindex, degreeTwist_castKernel,
      degreeTwist_degreeTwist, htwo, (hP _).map_smul _ ((hP _).isSmoothKernel_applyFirst hv')]
    simp
  simp only [hterm, Finset.sum_neg_distrib] at h0
  simpa [coderivationSquare, Finset.sum_apply] using neg_eq_zero.1 h0

end FurtherNotions.ClassicalObservables
