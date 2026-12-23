/-
The algebras of chord diagrams on a circle: the versions of the proofs and the official ones.
-/
import Canon.ChordDiagram.ExpTheta
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.Links2.Proofs.ChordDiagram.Unframed
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The algebras of chord diagrams on a circle

In the proofs the chord diagrams on a circle form the graded algebra
`Canon.FiniteType.CircleChordSum`, the direct sum of the spaces of diagrams with `n` chords, and the
unframed ones the algebra `Canon.FiniteType.UnframedCircleSum`; `Canon.FiniteType.CircleChordSeries`
and `Canon.FiniteType.UnframedCircleSeries` are their completions.  The official algebras are
`ChordDiagram.Space R 1`, `ChordDiagram.ReducedSpace R 1`, `ChordDiagram.Space.Completed R 1` and
`ChordDiagram.Completed R 1`.  Each of the four is the official one, over every commutative ring:
the class of a diagram goes to the class of the same diagram, and products to products.

## Main statements

* `Published2.Links.CircleAlgebra.sumEquiv`, `Published2.Links.CircleAlgebra.unframedSumEquiv`: the
  algebras of finite sums.
* `Published2.Links.CircleAlgebra.seriesEquiv`,
  `Published2.Links.CircleAlgebra.unframedSeriesEquiv`: the algebras of series.
* `Published2.Links.CircleAlgebra.unframedSeriesEquiv_connectSumAt`: the connected sum with a series
  on a circle.
* `Published2.Links.CircleAlgebra.seriesEquiv_thetaSeries`,
  `Published2.Links.CircleAlgebra.seriesEquiv_framingFactor`: the diagram with one chord and the
  exponentials of its multiples.
-/

noncomputable section

open Canon.FiniteType (Skeleton FramedChordSpace ChordSpace CircleChordSum UnframedCircleSum
  CircleChordSeries UnframedCircleSeries)
open ChordDiagram (Space ReducedSpace Completed OnCircles)

namespace Published2.Links.CircleAlgebra

/-- A direct sum of modules `A n` maps bijectively to a module `B` if the summands together span `B`
and there are projections of `B` to the `A n` that vanish on the other summands. -/
theorem bijective_toModule {R B : Type*} [Semiring R] [AddCommMonoid B] [Module R B]
    {A : ℕ → Type*} [∀ n, AddCommMonoid (A n)] [∀ n, Module R (A n)]
    (f : ∀ n, A n →ₗ[R] B) (g : ∀ n, B →ₗ[R] A n) (hg : ∀ n x, g n (f n x) = x)
    (h0 : ∀ m n, m ≠ n → ∀ x, g n (f m x) = 0) (hf : ⨆ n, LinearMap.range (f n) = ⊤) :
    Function.Bijective (DirectSum.toModule R ℕ B f) := by
  constructor
  · have h : ∀ n, g n ∘ₗ DirectSum.toModule R ℕ B f = DirectSum.component R ℕ A n := by
      intro n
      refine DirectSum.linearMap_ext R fun m => LinearMap.ext fun x => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        DirectSum.toModule_lof, DirectSum.component.of]
      split_ifs with hm
      · subst hm
        exact hg m x
      · exact h0 m n hm x
    intro x y hxy
    refine DirectSum.ext_component R fun n => ?_
    rw [← h n, LinearMap.comp_apply, hxy, LinearMap.comp_apply]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hf]
    refine iSup_le fun n => ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨DirectSum.lof R ℕ A n x, DirectSum.toModule_lof R n x⟩

variable (R : Type*) [CommRing R]

/-! ### Finite sums -/

/-- A finite sum of framed chord diagrams on a circle of the proofs, in the official algebra. -/
def sumHom : CircleChordSum R →ₐ[R] Space R 1 :=
  DirectSum.toAlgebra R (FramedChordSpace R Skeleton.circle) (fun n => Space.ofFramed 1 n R)
    Space.ofFramed_circleOne fun {i j} a b => by
      refine Eq.trans ?_ (Space.connectedSum_comm _ _)
      refine Eq.trans ?_ (Space.ofFramed_connectSumAt R (k := 1) 0 (rfl : i + j = i + j) a b)
      exact congrArg _ (FramedChordSpace.connectSumAt_circle a b).symm

/-- The class of a framed diagram goes to the official class of that diagram. -/
theorem sumHom_ofDiagram {n : ℕ} (D : Canon.FiniteType.ChordDiagram Skeleton.circle n) :
    sumHom R (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n
      (FramedChordSpace.ofDiagram R D)) = Space.of R (OnCircles.ofOther D) :=
  (DirectSum.toModule_lof R n _).trans (Space.ofFramed_ofDiagram 1 n R D)

theorem bijective_sumHom : Function.Bijective (sumHom R) := by
  refine bijective_toModule (A := FramedChordSpace R Skeleton.circle)
    (fun n => Space.ofFramed 1 n R) (fun n => Space.toFramed 1 n R)
    (fun n => Space.toFramed_ofFramed 1 n R) (fun m n hm x => ?_) ?_
  · refine LinearMap.congr_fun (f := Space.toFramed 1 n R ∘ₗ Space.ofFramed 1 m R) (g := 0)
      (FramedChordSpace.linearMap_ext fun D => ?_) x
    rw [LinearMap.comp_apply, Space.ofFramed_ofDiagram, Space.toFramed_of, Space.framedOf,
      dif_neg (by rwa [OnCircles.order_ofOther]), LinearMap.zero_apply]
  · rw [← Submodule.ker_mkQ (⨆ n, _), LinearMap.ker_eq_top]
    refine Space.hom_ext fun D => (Submodule.Quotient.mk_eq_zero _).2 ?_
    refine Submodule.mem_iSup_of_mem D.order ?_
    rw [Space.range_ofFramed]
    exact Space.of_mem_degree R D

/-- **The algebra of framed chord diagrams on a circle of the proofs is the official one**, over
every commutative ring. -/
def sumEquiv : CircleChordSum R ≃ₐ[R] Space R 1 :=
  AlgEquiv.ofBijective (sumHom R) (bijective_sumHom R)

/-- The class of a diagram goes to the class of the same diagram. -/
theorem sumEquiv_ofDiagram {n : ℕ} (D : Canon.FiniteType.ChordDiagram Skeleton.circle n) :
    sumEquiv R (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n
      (FramedChordSpace.ofDiagram R D)) = Space.of R (OnCircles.ofOther D) :=
  sumHom_ofDiagram R D

/-- A finite sum of unframed chord diagrams on a circle of the proofs, in the official algebra. -/
def unframedSumHom : UnframedCircleSum R →ₐ[R] ReducedSpace R 1 :=
  DirectSum.toAlgebra R (ChordSpace R Skeleton.circle) (fun n => Space.ofUnframed 1 n R)
    ((Space.ofUnframed_ofFramed 1 0 R _).trans
      ((congrArg _ Space.ofFramed_circleOne).trans (Space.toReduced_one R)))
    fun {i j} a b => by
      refine Eq.trans ?_ (ReducedSpace.connectedSum_comm _ _)
      refine Eq.trans ?_ (Space.ofUnframed_connectSumAt R (k := 1) 0 (rfl : i + j = i + j) a b)
      exact congrArg _ (ChordSpace.connectSumAt_circle a b).symm

theorem bijective_unframedSumHom : Function.Bijective (unframedSumHom R) := by
  refine bijective_toModule (A := ChordSpace R Skeleton.circle)
    (fun n => Space.ofUnframed 1 n R) (fun n => ChordDiagram.toUnframed 1 n R)
    (fun n => ChordDiagram.toUnframed_ofUnframed 1 n R) (fun m n hm x => ?_) ?_
  · refine LinearMap.congr_fun (f := ChordDiagram.toUnframed 1 n R ∘ₗ Space.ofUnframed 1 m R)
      (g := 0) (ChordSpace.linearMap_ext fun D => ?_) x
    rw [LinearMap.comp_apply, Space.ofUnframed_ofDiagram, LinearMap.zero_apply]
    refine (Submodule.liftQ_apply _ _ _).trans ?_
    rw [Finsupp.linearCombination_single, one_smul, Space.framedOf,
      dif_neg (by rwa [OnCircles.order_ofOther]), map_zero]
  · rw [← Submodule.ker_mkQ (⨆ n, _), LinearMap.ker_eq_top]
    refine ReducedSpace.hom_ext fun D => (Submodule.Quotient.mk_eq_zero _).2 ?_
    refine Submodule.mem_iSup_of_mem D.order ?_
    rw [ChordDiagram.range_ofUnframed]
    exact Submodule.subset_span ⟨D, rfl, rfl⟩

/-- **The algebra of unframed chord diagrams on a circle of the proofs is the official one**, over
every commutative ring. -/
def unframedSumEquiv : UnframedCircleSum R ≃ₐ[R] ReducedSpace R 1 :=
  AlgEquiv.ofBijective (unframedSumHom R) (bijective_unframedSumHom R)

/-- The class of an unframed diagram goes to the class of the same diagram. -/
theorem unframedSumEquiv_ofDiagram {n : ℕ} (D : Canon.FiniteType.ChordDiagram Skeleton.circle n) :
    unframedSumEquiv R (DirectSum.lof R ℕ (ChordSpace R Skeleton.circle) n
      (ChordSpace.ofDiagram R D)) = ReducedSpace.of R (OnCircles.ofOther D) :=
  (DirectSum.toModule_lof R n _).trans (Space.ofUnframed_ofDiagram 1 n R D)

/-! ### Series -/

/-- **The algebra of series of framed chord diagrams on a circle of the proofs is the official
one**, over every commutative ring. -/
def seriesEquiv : CircleChordSeries R ≃ₐ[R] Space.Completed R 1 :=
  AlgEquiv.ofLinearEquiv
    { toFun := Space.Completed.ofCircleSeries
      map_add' := fun x y => funext fun n => Subtype.ext <|
        map_add (Space.ofFramed 1 n R ∘ₗ CircleChordSeries.component R n) x y
      map_smul' := fun r x => funext fun n => Subtype.ext <|
        map_smul (Space.ofFramed 1 n R ∘ₗ CircleChordSeries.component R n) r x
      invFun := fun y => CircleChordSeries.mk fun n => Space.degreeEquiv 1 n R (y n)
      left_inv := fun x => CircleChordSeries.ext fun n => by
        rw [CircleChordSeries.component_mk]
        exact Space.toFramed_ofFramed 1 n R _
      right_inv := fun y => funext fun n => Subtype.ext (by
        refine (congrArg (Space.ofFramed 1 n R) (CircleChordSeries.component_mk _ n)).trans ?_
        exact congrArg Subtype.val ((Space.degreeEquiv 1 n R).symm_apply_apply (y n))) }
    Space.Completed.ofCircleSeries_one Space.Completed.ofCircleSeries_mul

/-- The terms of a series are those of its official counterpart. -/
theorem coe_seriesEquiv_apply (z : CircleChordSeries R) (n : ℕ) :
    (seriesEquiv R z n : Space R 1) = Space.ofFramed 1 n R (CircleChordSeries.component R n z) :=
  rfl

/-- **The algebra of series of unframed chord diagrams on a circle of the proofs is the official
one**, over every commutative ring. -/
def unframedSeriesEquiv : UnframedCircleSeries R ≃ₐ[R] Completed R 1 :=
  AlgEquiv.ofLinearEquiv
    { toFun := Completed.ofCircleSeries
      map_add' := fun x y => funext fun n => Subtype.ext <|
        map_add (Space.ofUnframed 1 n R ∘ₗ UnframedCircleSeries.component R n) x y
      map_smul' := fun r x => funext fun n => Subtype.ext <|
        map_smul (Space.ofUnframed 1 n R ∘ₗ UnframedCircleSeries.component R n) r x
      invFun := fun y => UnframedCircleSeries.mk fun n =>
        (ChordDiagram.unframedEquiv 1 n R).symm (y n)
      left_inv := fun x => UnframedCircleSeries.ext fun n => by
        rw [UnframedCircleSeries.component_mk, LinearEquiv.symm_apply_eq]
        rfl
      right_inv := fun y => funext fun n => Subtype.ext (by
        refine (congrArg (Space.ofUnframed 1 n R) (UnframedCircleSeries.component_mk _ n)).trans ?_
        exact congrArg Subtype.val ((ChordDiagram.unframedEquiv 1 n R).apply_symm_apply (y n))) }
    Completed.ofCircleSeries_one Completed.ofCircleSeries_mul

/-- The terms of an unframed series are those of its official counterpart. -/
theorem coe_unframedSeriesEquiv_apply (z : UnframedCircleSeries R) (n : ℕ) :
    (unframedSeriesEquiv R z n : ReducedSpace R 1) =
      Space.ofUnframed 1 n R (UnframedCircleSeries.component R n z) :=
  rfl

variable {R} in
/-- **The connected sum of a series on circles with a series on a circle, at the component `c`, is
the official connected sum along that circle.** -/
theorem unframedSeriesEquiv_connectSumAt {k : ℕ} (c : Fin k) (z : UnframedCircleSeries R)
    (Y : ∀ m, ChordSpace R (Skeleton.circles k) m) :
    ChordDiagram.unframedSeriesEquiv (UnframedCircleSeries.connectSumAt (.inl c) z Y) =
      Completed.connectedSum c (unframedSeriesEquiv R z) (ChordDiagram.unframedSeriesEquiv Y) :=
  Completed.ofUnframedTerms_connectSumAt c z Y

/-! ### The diagram with one chord -/

/-- **The series `Θ` of the proofs is the official series `αΘ` for `α = 1`.** -/
theorem seriesEquiv_thetaSeries :
    Space.Completed.equivGradedCompletion (seriesEquiv ℂ Canon.FiniteType.thetaSeries) =
      _root_.ChordDiagram.thetaSeries ℂ 1 := by
  refine Subtype.ext (PowerSeries.ext fun n => ?_)
  rw [← GradedCompletion.component_apply, Space.Completed.component_equivGradedCompletion]
  refine Eq.trans ?_ (PowerSeries.coeff_monomial n 1 _).symm
  rw [coe_seriesEquiv_apply, Canon.FiniteType.thetaSeries, CircleChordSeries.component_mk]
  split_ifs with hn
  · subst hn
    rw [Pi.single_eq_same, one_smul, Canon.FiniteType.ChordDiagram.theta]
    refine (Space.ofFramed_ofDiagram 1 1 ℂ _).trans (congrArg (Space.of ℂ) ?_)
    refine Subtype.ext (congrArg _root_.ChordDiagram.codes (funext fun c => ?_))
    obtain rfl := Subsingleton.elim c 0
    rfl
  · rw [Pi.single_eq_of_ne hn]
    exact map_zero _

/-- **The framing factor `exp (wΘ / 2)` of the proofs is the official series `exp(αΘ)` for
`α = w / 2`.** -/
theorem seriesEquiv_framingFactor (w : ℤ) :
    Space.Completed.equivGradedCompletion (seriesEquiv ℂ (Canon.FiniteType.framingFactor w)) =
      _root_.ChordDiagram.expTheta ℂ (w / 2) := by
  refine Subtype.ext (PowerSeries.ext fun n => ?_)
  rw [← GradedCompletion.component_apply, Space.Completed.component_equivGradedCompletion]
  have h := GradedCompletion.component_exp_ofHomogeneous_one (𝒜 := Space.degree ℂ 1)
    ⟨(w / 2 : ℂ) • Space.of ℂ _root_.ChordDiagram.theta,
      Submodule.smul_mem _ _ (Space.of_mem_degree ℂ _root_.ChordDiagram.theta)⟩ n
  refine Eq.trans ?_ h.symm
  refine (congrArg (fun x => (x n : Space ℂ 1))
    (Kontsevich.framedIntegral.ofCircleSeries_framingFactor w)).trans ?_
  rw [smul_pow, smul_smul]
  refine congrArg (· • _) ?_
  rw [map_inv₀, map_natCast, div_eq_inv_mul]

end Published2.Links.CircleAlgebra
