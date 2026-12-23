/-
The eigenvalue of the lowest weight of an irreducible representation is simple.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Contravariant.Form
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Eigenforms.Lowest
import Canon.Lemmas.SatakeTheory.PinningPart2.LowestWeightLine

/-!
# The lowest weight of an irreducible representation

Let `(h, e, f)` be a principal triple of a connected semisimple group for a torus and a base `b`.
The weights of an irreducible representation `V` take integral values at `h`, their heights.  The
lowest weight for `b` has the least height, and this is a simple eigenvalue of `h` and of `e + f`.

## Main results

* `FurtherTheory.GinzburgKazhdan.rootMultiplicity_charpoly_le_one`: the eigenvalue of `e + f`.
-/

noncomputable section

open CategoryTheory ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module RootPairing RootPairing.Base
  SatakeTheory SatakeCategory WithConv

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg]
  [ConnectedSpace (PrimeSpectrum G.functions)] {X : Type} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X} {ι Y : Type*} [AddCommGroup Y]
  [Fintype ι] {R : RootDatum ι X Y} [R.IsReduced] {F : RootDecomposition φ R} {b : R.Base}
  {y : PointDerivation ℂ (AddMonoidAlgebra ℂ X)} {e f : G.LieAlg}

omit [ConnectedSpace (PrimeSpectrum G.functions)] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The characters take their heights as values at the neutral element. -/
theorem characterDifferential_eq_height (hF : IsPrincipalFrame F b y e) (m : X) :
    characterDifferential m y = (WeightRep.height b m : ℂ) := by
  obtain ⟨l, rfl⟩ := exists_torusVector_eq y
  let d : X →+ ℂ := l - (Int.castAddHom ℂ).comp (R.toLinearMap.flip b.flip.twoRho).toAddMonoidHom
  have hd (i : ι) : d (R.root i) = 0 := by
    obtain ⟨c, -, -, hc⟩ := b.exists_root_eq_sum_int i
    rw [hc, map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have h := hF.root_eq j hj
    rw [characterDifferential_torusVector] at h
    have h' : ((R.toLinearMap (R.root j) b.flip.twoRho : ℤ) : ℂ) = 2 := by
      rw [b.toLinearMap_root_twoRho_flip hj]; rfl
    rw [map_zsmul, AddMonoidHom.sub_apply, h]
    exact smul_eq_zero_of_right _ (sub_eq_zero.2 h'.symm)
  have h : torusLie φ d ∈ LieAlgebra.center ℂ G.LieAlg := by
    refine (LieModule.mem_maxTrivSubmodule ℂ _ _ _).2 fun x ↦ ?_
    obtain ⟨l', c, rfl⟩ := F.exists_eq_add_sum x
    rw [add_lie, lie_torusLie_torusLie, zero_add, sum_lie]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [smul_lie, ← lie_skew, F.lie_torus, hd, zero_smul, neg_zero, smul_zero]
  rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot, ← map_torusVector] at h
  have h' := (injective_iff_map_eq_zero (PointDerivation.map φ)).1
    (map_injective_of_surjective F.surjective) _ h
  rw [characterDifferential_torusVector, ← sub_eq_zero]
  exact (characterDifferential_torusVector m d).symm.trans (by rw [h', map_zero])

omit [ConnectedSpace (PrimeSpectrum G.functions)] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The neutral element acts on the vectors of a weight by its height. -/
theorem lieAction_map_eq_height_smul (hF : IsPrincipalFrame F b y e) {V : FDComod ℂ G.functions}
    {m : X} {v : V} (hv : v ∈ FDComod.weightSpace φ V m) :
    V.lieAction (PointDerivation.map φ y) v = (WeightRep.height b m : ℂ) • v := by
  rw [← characterDifferential_eq_height hF]
  exact action_map_apply_of_mem_weightSpace φ V hv y

omit [ConnectedSpace (PrimeSpectrum G.functions)] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The eigenvectors of the neutral element with integral eigenvalues span. -/
theorem iSup_eigenspace_lieAction_map_eq_top (hF : IsPrincipalFrame F b y e)
    (V : FDComod ℂ G.functions) :
    ⨆ n : ℤ, End.eigenspace (V.lieAction (PointDerivation.map φ y)) (n : ℂ) = ⊤ := by
  rw [eq_top_iff, ← FDComod.iSup_weightSpace φ V]
  exact iSup_le fun m v hv ↦ Submodule.mem_iSup_of_mem _
    (End.mem_eigenspace_iff.2 (lieAction_map_eq_height_smul hF hv))

/-- The points of the slice with the invariants of the multiples of the neutral element. -/
theorem killingVector_slicePoint_smul (hF : IsPrincipalFrame F b y e)
    (hehf : IsPrincipalSl2Triple e (PointDerivation.map φ y) f) (t : ℂ) :
    killingVector (slicePoint hehf (PointDerivation.map φ (t • y))).1 = e + t ^ 2 • f := by
  have hf : ⁅halfNeutral ℂ (PointDerivation.map φ y), f⁆ = (-1 : ℂ) • f := by
    have := (mem_weightPiece _).1 (f_mem_weightPiece (k := ℂ) hehf.1)
    simpa using this
  have h1 : ⁅f, e⁆ = -PointDerivation.map φ y := by rw [← lie_skew, hehf.1.lie_e_f]
  have h2 : ⁅f, PointDerivation.map φ y⁆ = (2 : ℂ) • f := by
    rw [← lie_skew, hehf.1.lie_lie_smul_f ℂ, neg_neg]
  refine killingVector_slicePoint_map hF hehf (by rw [lie_smul, lie_self, smul_zero])
    (g := toConv (expPoint f
      (exists_iterate_invariantDerivation_eq_zero (neg_ne_zero.2 one_ne_zero) hf) (-t))) ?_
  rw [lieAdjointRepresentation_apply, ofConv_toConv,
    adjoint_expPoint_of_lie_lie_lie_eq_zero]
  · simp only [lie_add, h1, lie_neg, lie_smul, h2, lie_self, lie_zero, map_smul]
    module
  · simp only [lie_add, h1, lie_neg, lie_smul, h2, lie_self]
    simp

/-- The sum of the nilpotent elements has the characteristic polynomials of the neutral element. -/
theorem charpoly_lieAction_add (hF : IsPrincipalFrame F b y e)
    (hehf : IsPrincipalSl2Triple e (PointDerivation.map φ y) f) (V : FDComod ℂ G.functions) :
    (V.lieAction (e + f)).charpoly = (V.lieAction (PointDerivation.map φ y)).charpoly :=
  Polynomial.funext fun a ↦ by
    have h := killingVector_slicePoint_smul hF hehf 1
    rw [one_pow, one_smul, one_smul] at h
    rw [← h]
    exact apply_killingVector_slicePoint hehf (PointDerivation.map φ y)
      ⟨fun x ↦ (V.lieAction x).charpoly.eval a,
        eval_charpoly_mem_polynomialFunctions V.lieAction.toLinearMap a, fun g x ↦
          congrArg (Polynomial.eval a) (charpoly_action_adjointRepresentation g x V)⟩

section Simple

variable {T : TriangularFrame φ b} {V : FDComod ℂ G.functions} [Simple V] {m : X} {x : V}

omit [Module.Finite ℤ X] in
/-- The eigenvectors of the neutral element for the lowest height form a line. -/
theorem mem_span_of_lieAction_map (hF : IsPrincipalFrame F b y e)
    (hx : (T.weightRep V).opposite.IsSingular (-m) x) (hx0 : x ≠ 0) {v : V}
    (hv : V.lieAction (PointDerivation.map φ y) v = (WeightRep.height b m : ℂ) • v) :
    v ∈ Submodule.span ℂ {x} := by
  have hV := isSimple_opposite (TriangularFrame.simple_iff_isSimple (F := T).1 ‹Simple V›)
  obtain ⟨l, rfl⟩ := exists_torusVector_eq y
  rw [map_torusVector] at hv
  refine SetLike.le_def.1 (iSup₂_le fun ν hν u hu ↦ ?_)
    (mem_iSup_weightSpace_of_lieAction_eq φ V hv)
  have h := characterDifferential_eq_height hF ν
  rw [characterDifferential_torusVector, hν, Int.cast_inj] at h
  rcases WeightRep.lowerSpan_component hx.mem (ν := -ν) (by simp [WeightRep.height, h])
    (hV.lowerSpan_eq_top hx hx0 ▸ Submodule.mem_top) (x := u)
    (by rw [← neg_neg ν] at hu; exact hu) with h0 | h0
  exacts [h0 ▸ zero_mem _, h0.2]

/-- **The lowest weight is a simple eigenvalue.** -/
theorem rootMultiplicity_charpoly_le_one (hF : IsPrincipalFrame F b y e)
    (hehf : IsPrincipalSl2Triple e (PointDerivation.map φ y) f)
    (hx : (T.weightRep V).opposite.IsSingular (-m) x) (hx0 : x ≠ 0) :
    (V.lieAction (e + f)).charpoly.rootMultiplicity (WeightRep.height b m : ℂ) ≤ 1 := by
  rw [charpoly_lieAction_add hF hehf, ← LinearMap.finrank_maxGenEigenspace_eq,
    (V.isSemisimple_lieAction_map φ y).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
  exact (Submodule.finrank_mono fun v hv ↦ mem_span_of_lieAction_map hF hx hx0
    (End.mem_eigenspace_iff.1 hv)).trans (finrank_span_singleton hx0).le

omit [ConnectedSpace (PrimeSpectrum G.functions)] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Simple V] in
/-- For a nondegenerate form with the adjoint `-h` of the neutral element `h`, the heights of the
weights are symmetric. -/
theorem exists_height_eq_neg (hF : IsPrincipalFrame F b y e) {c : V ≃ₗ[ℂ] Dual ℂ V}
    (hc : ∀ u v, c (V.lieAction (PointDerivation.map φ y) u) v =
      -c u (V.lieAction (PointDerivation.map φ y) v)) {v : V} (hv : v ∈ FDComod.weightSpace φ V m)
    (hv0 : v ≠ 0) : ∃ n, FDComod.weightSpace φ V n ≠ ⊥ ∧
      WeightRep.height b n = -WeightRep.height b m := by
  by_contra! hcon
  have hle : ⨆ n, FDComod.weightSpace φ V n ≤ LinearMap.ker (c v) := iSup_le fun n u hu ↦ ?_
  · exact hv0 (c.map_eq_zero_iff.1 (LinearMap.ext fun u ↦
      hle (FDComod.iSup_weightSpace φ V ▸ Submodule.mem_top)))
  by_contra hu0
  rw [LinearMap.mem_ker] at hu0
  have h := hc v u
  rw [lieAction_map_eq_height_smul hF hv, lieAction_map_eq_height_smul hF hu, map_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h
  have h1 : ((WeightRep.height b n + WeightRep.height b m : ℤ) : ℂ) * c v u = 0 := by
    push_cast
    linear_combination h
  exact hcon n ((Submodule.ne_bot_iff _).2 ⟨u, hu, fun h ↦ hu0 (by simp [h])⟩)
    (eq_neg_of_add_eq_zero_left (Int.cast_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hu0)))

omit [Module.Finite ℤ X] in
/-- The heights of the highest and the lowest weight are opposite. -/
theorem height_eq_neg_height (hF : IsPrincipalFrame F b y e) {c : V ≃ₗ[ℂ] Dual ℂ V}
    (hc : ∀ u v, c (V.lieAction (PointDerivation.map φ y) u) v =
      -c u (V.lieAction (PointDerivation.map φ y) v))
    (hx : (T.weightRep V).opposite.IsSingular (-m) x) (hx0 : x ≠ 0) {i : X} {v : V}
    (hv : (T.weightRep V).IsSingular i v) (hv0 : v ≠ 0) :
    WeightRep.height b i = -WeightRep.height b m := by
  have hV := TriangularFrame.simple_iff_isSimple (F := T).1 ‹Simple V›
  have hxm : x ∈ FDComod.weightSpace φ V m := by
    have h : x ∈ FDComod.weightSpace φ V (- -m) := hx.mem
    rwa [neg_neg] at h
  obtain ⟨n, hn, hnm⟩ := exists_height_eq_neg hF hc hxm hx0
  obtain ⟨n', hn', hni⟩ := exists_height_eq_neg hF hc hv.mem hv0
  have h1 : WeightRep.height b n ≤ WeightRep.height b i := by
    rcases eq_or_ne n i with rfl | hne
    exacts [le_rfl, (hV.height_lt hv hv0 hn hne).le]
  have h2 : WeightRep.height b (-n') ≤ WeightRep.height b (-m) := by
    rcases eq_or_ne n' m with rfl | hne
    exacts [le_rfl, ((isSimple_opposite hV).height_lt hx hx0 (ν := -n') (by
      change FDComod.weightSpace φ V (- -n') ≠ ⊥
      rwa [neg_neg]) (neg_injective.ne hne)).le]
  simp only [WeightRep.height, map_neg, LinearMap.neg_apply] at h1 h2 hnm hni ⊢
  omega

end Simple

end FurtherTheory.GinzburgKazhdan
