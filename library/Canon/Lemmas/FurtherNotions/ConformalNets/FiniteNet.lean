/-
Finite conformal nets: the μ-index and dualizability of the bimodule of four arcs.
-/
import Canon.Lemmas.ConformalNet.Decomposition
import Canon.Lemmas.ConformalNet.Dual.FourArcsAdjunction
import Canon.Lemmas.FurtherNotions.ConformalNets.FourArcIndex
import Canon.Lemmas.VonNeumann.SpatialTensor.Separable
import Canon.Lemmas.VonNeumann.StandardForm.Existence

/-!
# Finite conformal nets

A net is finite when it is a direct sum of finitely many irreducible conformal nets of finite
μ-index. For a semisimple conformal net this agrees with dualizability of the bimodule of four arcs
of the vacuum circle: the algebra of two opposite arcs acts from the left, and the opposite of the
algebra of the other two from the right. An irreducible net is finite exactly when its μ-index is,
and a finite direct sum of finite nets is finite. For tensor products see
`FieldTheoryResults.ConformalNets.isFinite_tensorProduct`.

## Main definitions

* `FurtherNotions.ConformalNets.IsSemisimple`: finite direct sums of irreducible conformal nets.

## Main results

* `FurtherNotions.ConformalNets.IsFourArcBimodule.isFinite_iff`: a semisimple conformal net is finite
  exactly when the bimodule of four arcs is dualizable.
* `FurtherNotions.ConformalNets.isFinite_iff_isSemisimple_and_isDualizable`: the same with the quarters
  of a vacuum circle.
* `FurtherNotions.ConformalNets.isFinite_iff_muIndex_ne_top`: the irreducible case.
* `FurtherNotions.ConformalNets.isFinite_of_isDirectSum`: direct sums.
-/

open Set VonNeumannAlgebra ConformalNet ConformalNet.Net TopologicalSpace

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A : Net}

/-- A net is semisimple when it is a finite direct sum of irreducible conformal nets. -/
def IsSemisimple (A : Net) : Prop :=
  ∃ (n : ℕ) (B : Fin n → Net), (∀ i, (B i).IsConformal ∧ (B i).IsIrreducible) ∧ A.IsDirectSum B

/-- A finite net is semisimple. -/
theorem isSemisimple_of_isFinite (h : A.IsFinite) : IsSemisimple A := by
  obtain ⟨n, B, hB, hs⟩ := h
  exact ⟨n, B, fun i => ⟨(hB i).1, (hB i).2.1⟩, hs⟩

/-- The algebras of a semisimple net have finite-dimensional centres. -/
theorem IsSemisimple.finiteDimensional_centreAlgebra (h : IsSemisimple A) (I : Interval) :
    FiniteDimensional ℂ (centreAlgebra (A.alg I).alg).toStarSubalgebra := by
  obtain ⟨n, B, hB, π, -, hb⟩ := h
  let ι : (centreAlgebra (A.alg I).alg).toStarSubalgebra →⋆ₐ[ℂ] (A.alg I).Elements :=
    StarSubalgebra.inclusion fun z hz => ((mem_centreAlgebra _).1 hz).1
  let T : (centreAlgebra (A.alg I).alg).toStarSubalgebra →ₗ[ℂ]
      ∀ i, ((B i).alg I).space →L[ℂ] ((B i).alg I).space :=
    LinearMap.pi fun i => (((B i).alg I).alg.toStarSubalgebra.subtype.comp
      ((π i I).comp ι)).toAlgHom.toLinearMap
  let L : (Fin n → ℂ) →ₗ[ℂ] ∀ i, ((B i).alg I).space →L[ℂ] ((B i).alg I).space :=
    LinearMap.pi fun i => (LinearMap.proj i).smulRight 1
  have hT : Function.Injective T := fun z w hzw => by
    have h := (hb I).1 (a₁ := ι z) (a₂ := ι w) (funext fun i => Subtype.ext (congrFun hzw i))
    exact Subtype.ext (congrArg Subtype.val h :)
  have hL : ∀ z, T z ∈ LinearMap.range L := fun z => by
    have hs : ∀ i, ∃ c : ℂ, T z i = c • 1 := fun i => by
      refine isFactor_iff_isFactorB.1 ((hB i).2 I) _ (π i I (ι z)).2
        (mem_commutant_iff.2 fun g hg => ?_)
      obtain ⟨x, hx⟩ := (hb I).2 (Pi.single i ⟨g, hg⟩)
      have hx' : π i I x = ⟨g, hg⟩ := (congrFun hx i).trans (Pi.single_eq_same _ _)
      have hc : x * ι z = ι z * x :=
        Subtype.ext (mem_commutant_iff.1 ((mem_centreAlgebra _).1 z.2).2 _ x.2)
      have h := congrArg (π i I) hc
      rw [_root_.map_mul, _root_.map_mul, hx'] at h
      exact congrArg Subtype.val h
    choose c hc using hs
    exact ⟨c, funext fun i => (hc i).symm⟩
  exact FiniteDimensional.of_injective (T.codRestrict (LinearMap.range L) hL)
    fun z w hzw => hT (congrArg Subtype.val hzw)

/-- **A finite direct sum of finite nets is finite.** -/
theorem isFinite_of_isDirectSum {n : ℕ} {B : Fin n → Net} (h : A.IsDirectSum B)
    (hB : ∀ i, (B i).IsFinite) : A.IsFinite := by
  obtain ⟨π, hπ, hb⟩ := h
  choose m D hD ρ hρ hc using hB
  let e := finSigmaFinEquiv (n := m)
  refine ⟨_, fun k => D (e.symm k).1 (e.symm k).2, fun k => hD _ _,
    fun k I => (ρ (e.symm k).1 (e.symm k).2 I).comp (π (e.symm k).1 I), fun k {I J} f x => ?_,
    fun I => ⟨fun x y hxy => (hb I).1 (funext fun i => (hc i I).1 (funext fun j => ?_)),
      fun y => ?_⟩⟩
  · exact (congrArg (ρ _ _ J) (hπ _ f x)).trans (hρ _ _ f _)
  · obtain ⟨l, hl⟩ := e.symm.surjective ⟨i, j⟩
    have h : ∀ k : Σ i, Fin (m i), k = e.symm l →
        ρ k.1 k.2 I (π k.1 I x) = ρ k.1 k.2 I (π k.1 I y) := by
      rintro _ rfl
      exact congrFun hxy l
    exact h ⟨i, j⟩ hl.symm
  · obtain ⟨w, rfl⟩ := (Equiv.piCongrLeft'
      (fun k : Σ i, Fin (m i) => ((D k.1 k.2).alg I).Elements) e).surjective y
    choose z hz using fun i => (hc i I).2 fun j => w ⟨i, j⟩
    obtain ⟨x, hx⟩ := (hb I).2 z
    exact ⟨x, funext fun k => (congrArg (ρ _ _ I) (congrFun hx _)).trans (congrFun (hz _) _)⟩

/-- **An irreducible conformal net is finite exactly when its μ-index is finite.** -/
theorem isFinite_iff_muIndex_ne_top (hA : A.IsConformal) (hirr : A.IsIrreducible)
    [Nontrivial (A.alg upperHalf).space] : A.IsFinite ↔ A.muIndex ≠ ⊤ := by
  refine ⟨fun hf => ?_, fun hμ => ⟨1, fun _ => A, fun _ => ⟨hA, hirr, hμ⟩,
    fun _ I => StarAlgHom.id ℂ _, fun _ _ _ _ _ => rfl,
    fun I => ⟨fun x y h => congrFun h 0, fun y => ⟨y 0, funext fun i => ?_⟩⟩⟩⟩
  · obtain ⟨n, P, hP, -, hone⟩ := hf.exists_centralFamily
    obtain ⟨i, hi⟩ : ∃ i, (P i).proj upperHalf ≠ 0 := by
      by_contra! h
      exact one_ne_zero (α := (A.alg upperHalf).space →L[ℂ] (A.alg upperHalf).space)
        (congrArg Subtype.val ((hone upperHalf).symm.trans (Finset.sum_eq_zero fun i _ => h i)))
    have hu : (P i).proj upperHalf = 1 := by
      obtain ⟨c, hc⟩ := isFactor_iff_isFactorB.1 (hirr upperHalf) _ ((P i).proj upperHalf).2
        ((mem_centreAlgebra _).1 ((P i).proj_mem_centreAlgebra upperHalf)).2
      have h := ((P i).isStarProjection_coe upperHalf).isIdempotentElem.eq
      rw [hc, smul_mul_smul_comm, one_mul] at h
      have h' : c * c = c := smul_left_injective ℂ
        (one_ne_zero (α := (A.alg upperHalf).space →L[ℂ] (A.alg upperHalf).space)) h
      have hc0 : c ≠ 0 := fun h0 => hi (Subtype.ext (by rw [hc, h0, zero_smul]; rfl))
      exact Subtype.ext (by rw [hc, (mul_eq_left₀ hc0).1 h', one_smul]; rfl)
    have hI : ∀ I, (P i).proj I = 1 := fun I => by
      rw [← (P i).map_proj (Interval.affine upperHalf I), hu, A.map_one]
    rw [muIndex_eq_of_bijective (fun I => (P i).projection I) (fun I => ⟨fun x y h => ?_,
      (P i).projection_surjective I⟩) (fun f x => ((P i).summand_map_projection f x).symm) (hP i).1]
    · exact (hP i).1
    · have e : ∀ x, (P i).extend I ((P i).projection I x) = x := fun x =>
        ((P i).extend_projection x).trans (by rw [hI, mul_one])
      exact (e x).symm.trans ((congrArg _ h).trans (e y))
  · rw [Subsingleton.elim i 0]
    rfl

namespace IsFourArcBimodule

variable {C : CircleRep A} {q : FourCuts}
  {X : Bimodule (spatialTensor (A.alg q.first).alg (A.alg q.third).alg)
      (spatialTensor (A.reverse.alg q.second).alg (A.reverse.alg q.fourth).alg)}

/-- On a finite net the bimodule of four arcs is dualizable, its conjugate being an adjoint. -/
theorem isDualizable (hX : IsFourArcBimodule C q X) (hA : A.IsConformal) (hf : A.IsFinite)
    (hC : C.IsVacuum) : X.IsDualizable := by
  obtain ⟨U, hl, hr⟩ := hX.exists_unitary
  have := hA.separable q.first
  have := hA.separable q.third
  have := hA.separable q.second.reverse
  have := hA.separable q.fourth.reverse
  have : SeparableSpace (HilbertTensor (A.alg q.first).space (A.alg q.third).space) :=
    HilbertTensor.separableSpace
  have : SeparableSpace
      (HilbertTensor (A.reverse.alg q.second).space (A.reverse.alg q.fourth).space) :=
    HilbertTensor.separableSpace (H := (A.alg q.second.reverse).space)
      (K := (A.alg q.fourth.reverse).space)
  obtain ⟨S⟩ := nonempty_standardForm (spatialTensor (A.alg q.first).alg (A.alg q.third).alg)
  obtain ⟨T⟩ := nonempty_standardForm
    (spatialTensor (A.reverse.alg q.second).alg (A.reverse.alg q.fourth).alg)
  obtain ⟨j, hj⟩ := exists_conjugation X.space
  exact ⟨_, S, T, hC.nonempty_adjunction_fourArcs hA hf q.ab q.bc q.cd q.da
    q.separated_first_third.left_length q.separated_second_fourth.left_length
    q.separated_first_third.right_length q.separated_second_fourth.right_length S T X U hl hr j hj⟩

/-- **Finite nets by dualizability.** A semisimple conformal net is finite exactly when the bimodule
of four arcs of its vacuum circle is dualizable. -/
theorem isFinite_iff (hX : IsFourArcBimodule C q X) (hA : A.IsConformal) (hs : IsSemisimple A)
    (hC : C.IsVacuum) : A.IsFinite ↔ X.IsDualizable := by
  refine ⟨fun hf => hX.isDualizable hA hf hC, fun hd => ?_⟩
  have := hs.finiteDimensional_centreAlgebra upperHalf
  obtain ⟨n, P, hirr, hP, ho, hone⟩ := hA.exists_centralFamily upperHalf
  refine ⟨n, fun i => (P i).summand, fun i => ⟨(P i).isConformal_summand hA, hirr i,
    hX.muIndex_summand_ne_top hA hC hd (P i) (hirr i) fun h => hP i upperHalf ?_⟩,
    isDirectSum_summand P ho hone⟩
  exact hC.act_injective hA upperHalf upperHalf_length (h.trans (_root_.map_zero _).symm)

end IsFourArcBimodule

/-- **Finite nets by dualizability, on the quarters of a circle.** A conformal net is finite exactly
when it is semisimple and the bimodule of the four quarters of a vacuum circle is dualizable. -/
theorem isFinite_iff_isSemisimple_and_isDualizable (hA : A.IsConformal) :
    A.IsFinite ↔ IsSemisimple A ∧ ∃ (C : CircleRep A) (X : _), C.IsVacuum ∧
      IsFourArcBimodule C FourCuts.quarters X ∧ X.IsDualizable := by
  refine ⟨fun hf => ⟨isSemisimple_of_isFinite hf, ?_⟩, fun ⟨hs, C, X, hC, hX, hd⟩ =>
    (hX.isFinite_iff hA hs hC).2 hd⟩
  have := hA.separable upperHalf
  obtain ⟨S⟩ := nonempty_standardForm (A.alg upperHalf).alg
  obtain ⟨C, hC⟩ := hA.exists_vacuum S
  obtain ⟨X, hX⟩ := exists_isFourArcBimodule hA C FourCuts.quarters
  exact ⟨C, X, hC, hX, hX.isDualizable hA hf hC⟩

end FurtherNotions.ConformalNets
