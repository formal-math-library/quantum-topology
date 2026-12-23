import Canon.Lemmas.Links2.Proofs.SingularHomology.CyclesAway
import Canon.Lemmas.Links2.SingularHomology.LocalDegree
import Canon.Lemmas.Port.Topology.SingularHomology.EuclideanDegree

/-!
# The local degree of a chain at a point

For an integral chain of `ℝⁿ`, where `n` is positive, whose boundary misses a point `a`, the proofs
take the class of the boundary in the homology of the sphere of directions from `a`, and read it as
an integer through a generator of that homology which is chosen once for each dimension
(`Port.degreeHom`, and `Port.degreeAt` with value zero on the other chains).  The official local
degree (`Published2.SingularHomology.localDegree`) counts the multiple of a positively oriented
simplex around `a`.  The two agree up to a sign that depends on the dimension only: the sign of the
chosen generator.

## Main results

* `exists_degreeHom_eq`: the two homomorphisms on the cycles modulo the chains missing the point.
* `exists_degreeAt_eq`: the same for the function on all chains.
-/

open CategoryTheory Published2.SingularHomology

noncomputable section

namespace Published2.Links.LocalDegree

open Published2.Links.SingularHomology

variable {m : ℕ}

/-- The cycles modulo the chains missing `a` are the official relative cycles. -/
def cyclesEquiv (a : EuclideanSpace ℝ (Fin (m + 1))) : Port.cyclesAwayPoint a ≃+
    relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (m + 1) where
  toFun z := ⟨intEquiv _ _ z.1, port_isCycleAway_iff.1 (Port.isCycleAway_succ.2 z.2)⟩
  invFun z := ⟨(intEquiv _ _).symm z.1, Port.isCycleAway_succ.1 (port_isCycleAway_iff.2 (by
    rw [AddEquiv.apply_symm_apply]; exact z.2))⟩
  left_inv z := Subtype.ext ((intEquiv _ _).symm_apply_apply z.1)
  right_inv z := Subtype.ext ((intEquiv _ _).apply_symm_apply z.1)
  map_add' z w := Subtype.ext (map_add (intEquiv _ _) z.1 w.1)

/-- The affine simplex around `a`, as a map of the standard simplex. -/
def simplex (a : EuclideanSpace ℝ (Fin (m + 1))) :
    Canon.SingularSimplex (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) :=
  ⟨fun t => a + WithLp.toLp 2 fun i => t i.succ - 1 / (((m + 1 : ℕ) : ℝ) + 1),
    continuous_const.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      ((continuous_apply i.succ).comp continuous_subtype_val).sub continuous_const))⟩

/-- The official chain of the simplex. -/
theorem intEquiv_simplex (a : EuclideanSpace ℝ (Fin (m + 1))) :
    intEquiv _ _ (simplex a).toChain = simplexAround a :=
  intEquiv_toChain _

/-- The boundary of the simplex misses its barycentre. -/
theorem isCycleAway_simplex (a : EuclideanSpace ℝ (Fin (m + 1))) :
    Port.IsCycleAway {a} (simplex a).toChain := by
  refine Port.isCycleAway_succ.2 ?_
  show Canon.singularBoundary _ m (simplex a).toChain ∈ Canon.chainsWithin {a}ᶜ m
  rw [Canon.singularBoundary_toChain]
  refine AddSubgroup.sum_mem _ fun k _ => AddSubgroup.zsmul_mem _ (Canon.toChain_mem_chainsOf ?_) _
  rintro _ ⟨t, rfl⟩ h
  set s := stdSimplex.map k.succAbove t
  have hs : ∀ i : Fin (m + 1), s i.succ = 1 / (((m + 1 : ℕ) : ℝ) + 1) := fun i => by
    have h' : a + WithLp.toLp 2 (fun i : Fin (m + 1) => s i.succ - 1 / (((m + 1 : ℕ) : ℝ) + 1)) =
      a := h
    exact sub_eq_zero.1 (congrFun (congrArg WithLp.ofLp (add_eq_left.1 h')) i)
  have h0 : s 0 = 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
    have h1 : ∑ i, s i = 1 := s.2.2
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => hs i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (((m + 1 : ℕ) : ℝ) + 1) * (1 / (((m + 1 : ℕ) : ℝ) + 1)) = 1 :=
      mul_one_div_cancel (by positivity)
    linarith
  have hk : s k = 0 :=
    AlgebraicTopology.stdSimplex_map_apply_eq_zero _ t k fun j => Fin.succAbove_ne k j
  have hpos : (0 : ℝ) < 1 / (((m + 1 : ℕ) : ℝ) + 1) := by positivity
  refine Fin.cases (fun hk => ?_) (fun i hk => ?_) k hk
  · exact hpos.ne' (h0.symm.trans hk)
  · exact hpos.ne' ((hs i).symm.trans hk)

/-- The translation by `v`. -/
def translation (v : EuclideanSpace ℝ (Fin (m + 1))) :
    C(EuclideanSpace ℝ (Fin (m + 1)), EuclideanSpace ℝ (Fin (m + 1))) :=
  ⟨fun x => x + v, continuous_id.add continuous_const⟩

/-- The translation, on the complements of a point and its image. -/
def puncturedTranslation {a b : EuclideanSpace ℝ (Fin (m + 1))}
    (v : EuclideanSpace ℝ (Fin (m + 1))) (hb : a + v = b) :
    C(↥({a}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ↥({b}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
  ⟨fun x => ⟨x + v, fun h => x.2 (add_right_cancel (h.trans hb.symm))⟩,
    (continuous_subtype_val.add continuous_const).subtype_mk _⟩

/-- Translation keeps the direction from a point. -/
theorem directionFrom_comp_puncturedTranslation {a b : EuclideanSpace ℝ (Fin (m + 1))}
    (v : EuclideanSpace ℝ (Fin (m + 1))) (hb : a + v = b) :
    (Port.directionFrom b).comp (puncturedTranslation v hb) = Port.directionFrom a :=
  ContinuousMap.ext fun x => congrArg (Port.unitSphereRetraction _) (Subtype.ext
    (show (x + v : EuclideanSpace ℝ (Fin (m + 1))) - b = x - a by
      rw [← hb, add_sub_add_right_eq_sub]))

/-- The degree of the proofs does not change under translation. -/
theorem degreeAt_translation {a b : EuclideanSpace ℝ (Fin (m + 1))}
    (v : EuclideanSpace ℝ (Fin (m + 1))) (hb : a + v = b)
    {z : Port.singularChains (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)}
    (hz : Port.IsCycleAway {a} z) :
    Port.degreeAt b (Port.pushChain (translation v) (m + 1) z) = Port.degreeAt a z := by
  obtain ⟨y, hy⟩ := Port.exists_pushChain_eq (Port.isCycleAway_succ.1 hz)
  have hyc : y ∈ Port.reducedCycles _ m :=
    Port.mem_reducedCycles_of_pushChain
      (by rw [hy]; exact Port.singularBoundary_mem_reducedCycles z)
  have hz' : Port.IsCycleAway {b} (Port.pushChain (translation v) (m + 1) z) :=
    hz.pushChain (translation v) fun x hx h => hx (add_right_cancel (h.trans hb.symm))
  have hy' : Port.pushChain (Port.subtypeInclusion _) m
      (Port.pushChain (puncturedTranslation v hb) m y) =
      Port.singularBoundary _ m (Port.pushChain (translation v) (m + 1) z) := by
    rw [← Port.pushChain_singularBoundary, ← hy, ← Port.pushChain_comp, ← Port.pushChain_comp]
    rfl
  rw [Port.degreeAt_eq hz' hy' (Port.pushChain_mem_reducedCycles _ hyc), Port.degreeAt_eq hz hy hyc,
    ← directionFrom_comp_puncturedTranslation v hb, Port.reducedMap_comp]
  exact congrArg (fun c => Port.sphereIndex m (Port.reducedMap (Port.directionFrom b) m c))
    (Port.reducedMap_reducedClass (puncturedTranslation v hb) ⟨y, hyc⟩).symm

/-- The simplices around all points have the same degree. -/
theorem degreeAt_simplex (a : EuclideanSpace ℝ (Fin (m + 1))) :
    Port.degreeAt a (simplex a).toChain =
      Port.degreeAt (0 : EuclideanSpace ℝ (Fin (m + 1))) (simplex 0).toChain := by
  have e : Port.pushChain (translation a) (m + 1)
      (simplex (0 : EuclideanSpace ℝ (Fin (m + 1)))).toChain = (simplex a).toChain := by
    refine (Canon.pushChain_toChain _ _).trans
      (congrArg Canon.SingularSimplex.toChain (ContinuousMap.ext fun t => ?_))
    show 0 + _ + a = a + _
    rw [zero_add]
    exact add_comm _ _
  rw [← e]
  exact degreeAt_translation a (zero_add a) (isCycleAway_simplex 0)

/-- The degree of the proofs is the local degree times that of the simplex around the point. -/
theorem degreeAt_eq_mul {a : EuclideanSpace ℝ (Fin (m + 1))} (z : Port.cyclesAwayPoint a) :
    Port.degreeAt a z.1 =
      localDegree a (cyclesEquiv a z) * Port.degreeAt a (simplex a).toChain := by
  have hz : Port.IsCycleAway {a} z.1 := Port.isCycleAway_succ.2 z.2
  have hs := isCycleAway_simplex a
  set d := localDegree a (cyclesEquiv a z) with hd
  have h : Port.IsNullAway {a} (z.1 + -d • (simplex a).toChain) := by
    refine port_isNullAway_iff.2 ?_
    have h := localDegree_eq_iff.1 hd.symm
    rw [map_add, map_zsmul, intEquiv_simplex, neg_zsmul, ← sub_eq_add_neg,
      ← int_smul_eq_zsmul inferInstance]
    exact h
  have h0 := Port.degreeAt_eq_zero_of_isNullAway h
  rw [Port.degreeAt_add hz (hs.zsmul _), Port.degreeAt_zsmul hs] at h0
  linarith

/-- The simplex around a point has degree `1` or `-1`. -/
theorem isUnit_degreeAt_simplex (a : EuclideanSpace ℝ (Fin (m + 1))) :
    IsUnit (Port.degreeAt a (simplex a).toChain) := by
  obtain ⟨g, -, hg, h, -⟩ := Port.exists_degreeAt_eq_one a one_pos
  refine .of_mul_eq_one_right (localDegree a (cyclesEquiv a ⟨g, Port.isCycleAway_succ.1 hg⟩)) ?_
  rw [← degreeAt_eq_mul, h]

/-- **The local degree.**  There is a sign `ε` for each positive dimension, that of the generator
which the proofs choose for the homology of the sphere, such that at every point `a` the degree
homomorphism of the proofs is `ε` times the official local degree at `a`. -/
theorem exists_degreeHom_eq (m : ℕ) : ∃ ε : ℤˣ, ∀ (a : EuclideanSpace ℝ (Fin (m + 1)))
    (z : Port.cyclesAwayPoint a), Port.degreeHom a z = ε * localDegree a (cyclesEquiv a z) := by
  refine ⟨(isUnit_degreeAt_simplex (m := m) 0).unit, fun a z => ?_⟩
  rw [IsUnit.unit_spec, ← degreeAt_simplex a, mul_comm, ← degreeAt_eq_mul, Port.degreeAt,
    dif_pos (Port.isCycleAway_succ.2 z.2)]

/-- **The local degree, for all chains.**  With the same sign, the degree that the proofs give to a
chain at `a` is `ε` times its official local degree if the boundary misses `a`, and zero
otherwise. -/
theorem exists_degreeAt_eq (m : ℕ) : ∃ ε : ℤˣ, ∀ (a : EuclideanSpace ℝ (Fin (m + 1)))
    (z : Port.singularChains (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)),
    (∀ hz : intEquiv _ _ z ∈ relativeCycles ℤ {a}ᶜ (m + 1),
      Port.degreeAt a z = ε * localDegree a ⟨_, hz⟩) ∧
    (intEquiv _ _ z ∉ relativeCycles ℤ {a}ᶜ (m + 1) → Port.degreeAt a z = 0) := by
  obtain ⟨ε, h⟩ := exists_degreeHom_eq m
  refine ⟨ε, fun a z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · have hz' := port_isCycleAway_iff.2 hz
    rw [Port.degreeAt, dif_pos hz', h]
    rfl
  · rw [Port.degreeAt, dif_neg fun hz' => hz (port_isCycleAway_iff.1 hz')]

end Published2.Links.LocalDegree
