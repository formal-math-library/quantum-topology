/-
Kostant's section for an arbitrary principal triple of a connected semisimple group.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.PrincipalPinning
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Restriction

/-!
# Kostant's section for a principal triple

Let `(h, e, f)` be a principal `sl₂`-triple in the Lie algebra of a connected semisimple group.
Restriction identifies the invariant polynomial functions with the polynomial functions on the
slice of the vectors `e + s` with `⁅f, s⁆ = 0`.  So the slice meets every fibre of the invariants
in exactly one point, and two conjugate points of the slice are equal.

## Main results

* `FurtherTheory.KostantSection.existsUnique_invariant`: restriction of invariants.
* `FurtherTheory.KostantSection.existsUnique_slice`: the points of the slice are the values of the
  invariants.
* `FurtherTheory.KostantSection.eq_of_adjoint_eq`: conjugate points of the slice are equal.
-/

noncomputable section

open HopfAlgebra Module RootPairing WithConv SatakeTheory

universe u

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.IsKilling k (PointDerivation k H)] {e h f : PointDerivation k H}

/-- A principal triple is that of a root decomposition. -/
theorem exists_isPrincipalFrame (t : IsSl2Triple h e f)
    (he : finrank k (LinearMap.ker (LieAlgebra.ad k (PointDerivation k H) e)) =
      LieAlgebra.rank k (PointDerivation k H)) :
    ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X)
      (φ : H →ₐc[k] AddMonoidAlgebra k X) (ι : Type u) (_ : Finite ι)
      (R : RootDatum ι X (Module.Dual ℤ X)) (_ : R.IsReduced) (F : RootDecomposition φ R)
      (b : R.Base) (y : PointDerivation k (AddMonoidAlgebra k X)),
      PointDerivation.map φ y = h ∧ IsPrincipalFrame F b y e := by
  classical
  obtain ⟨X, _, _, _, P, ι, _, R, b, _, hR, rfl, rfl⟩ := exists_pinning_of_isSl2Triple t he
  obtain ⟨_, ι₀, _, R₀, _, ⟨F₀⟩⟩ :=
    SatakeCategory.exists_rootDecomposition_pinning isReductive_of_isSemisimple hR
  obtain ⟨F⟩ := RootDecomposition.exists_ofHasBasedRootDatum F₀ hR
  refine ⟨X, _, inferInstance, inferInstance, P.torus, ι, inferInstance, R, inferInstance, F, b,
    torusVector k X (twoRhoCheckMap k b), map_torusVector _ _, fun i hi ↦ ?_, ?_⟩
  · rw [characterDifferential_torusVector, twoRhoCheckMap_root, b.height_one_of_mem_support hi]
    norm_num
  · have hv : ∀ i ∈ b.support, ∃ c : k, c ≠ 0 ∧ c • F.rootVec i = P.rootVector (R.root i) := by
      intro i hi
      have h0 := (P.rootVector_ne_zero_iff _).2 (hR.image_support.le ⟨i, hi, rfl⟩)
      rcases F.eigen_cases h0 fun l ↦
        P.toBorelTorus.mem_weightSpace_iff_forall_lie.1 (P.rootVector_mem _) l with
        ⟨h, -⟩ | ⟨j, hj, hmem⟩
      · exact absurd h (R.ne_zero i)
      · obtain rfl := R.root.injective hj
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
        exact ⟨c, fun h ↦ h0 (by rw [← hc, h, zero_smul]), hc⟩
    choose! c hc hcv using hv
    refine ⟨c, hc, ?_⟩
    rw [SatakeTheory.principalNilpotent_eq_sum P hR,
      Finset.sum_coe_sort b.support fun i ↦ P.rootVector (R.root i)]
    exact Finset.sum_congr rfl fun i hi ↦ (hcv i hi).symm

variable (t : IsSl2Triple h e f)
  (he : finrank k (LinearMap.ker (LieAlgebra.ad k (PointDerivation k H) e)) =
    LieAlgebra.rank k (PointDerivation k H))

include t he

/-- **Restriction of invariants to the slice.** Each polynomial function on the slice is the
restriction of exactly one invariant polynomial function. -/
theorem existsUnique_invariant {q : PointDerivation k H → k}
    (hq : q ∈ polynomialFunctions k (PointDerivation k H)) :
    ∃! P, P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions ∧
      ∀ s, ⁅f, s⁆ = 0 → P (e + s) = q s := by
  obtain ⟨X, _, _, _, φ, ι, _, R, _, F, b, y, rfl, hF⟩ := exists_isPrincipalFrame t he
  exact hF.existsUnique_invariant t hq

/-- **Each fibre of the invariants meets the slice in exactly one point.** -/
theorem existsUnique_slice (x : PointDerivation k H) : ∃! s, ⁅f, s⁆ = 0 ∧
    ∀ P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions, P (e + s) = P x := by
  let N := LinearMap.ker (LieAlgebra.ad k (PointDerivation k H) f)
  have hN : ∀ s : N, ⁅f, (s : PointDerivation k H)⁆ = 0 := fun s ↦ s.2
  obtain ⟨π, hπ⟩ := N.subtype.exists_leftInverse_of_injective N.ker_subtype
  have hπ' : ∀ s : N, π s = s := LinearMap.congr_fun hπ
  choose! P hP hPu using fun (q : N → k) (hq : q ∈ polynomialFunctions k N) ↦
    existsUnique_invariant t he ((isPolynomialMap_linear π).comp_mem hq)
  have hPe : ∀ (q) (hq : q ∈ polynomialFunctions k N) (s : N), P q (e + s) = q s := fun q hq s ↦ by
    rw [(hP q hq).2 s (hN s), hπ']
  have hPeq : ∀ (q) (hq : q ∈ polynomialFunctions k N)
      (Q) (hQ : Q ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions),
      (∀ s : N, Q (e + s) = q s) → Q = P q := fun q hq Q hQ h ↦
    hPu q hq Q ⟨hQ, fun s hs ↦ by rw [show s = (⟨s, hs⟩ : N) from rfl, h, hπ']⟩
  let χ : polynomialFunctions k N →ₐ[k] k :=
    { toFun := fun q ↦ P q x
      map_one' := congrFun (hPeq 1 (one_mem _) 1 (one_mem _) fun _ ↦ rfl).symm x
      map_mul' := fun q q' ↦ congrFun (hPeq _ (mul_mem q.2 q'.2) _
        (mul_mem (hP q q.2).1 (hP q' q'.2).1) fun s ↦
          congrArg₂ (· * ·) (hPe q q.2 s) (hPe q' q'.2 s)).symm x
      map_zero' := congrFun (hPeq 0 (zero_mem _) 0 (zero_mem _) fun _ ↦ rfl).symm x
      map_add' := fun q q' ↦ congrFun (hPeq _ (add_mem q.2 q'.2) _
        (add_mem (hP q q.2).1 (hP q' q'.2).1) fun s ↦
          congrArg₂ (· + ·) (hPe q q.2 s) (hPe q' q'.2 s)).symm x
      commutes' := fun c ↦ congrFun (hPeq _ (algebraMap_mem _ c) _ (algebraMap_mem _ c)
        fun _ ↦ rfl).symm x }
  obtain ⟨s, hs⟩ := (finBasis k N).exists_eq_eval_polynomialFunctions χ
  refine ⟨s, ⟨hN s, fun Q hQ ↦ ?_⟩, fun s' ⟨hs', h⟩ ↦ ?_⟩
  · have hq : (fun s : N ↦ Q (e + s)) ∈ polynomialFunctions k N :=
      ((isPolynomialMap_const e).add (isPolynomialMap_linear N.subtype)).comp_mem hQ.1
    exact (hs ⟨_, hq⟩).symm.trans (congrFun (hPeq _ hq Q hQ fun _ ↦ rfl).symm x)
  · refine congrArg Subtype.val (a₁ := (⟨s', hs'⟩ : N)) (sub_eq_zero.1
      ((forall_dual_apply_eq_zero_iff k _).1 fun l ↦ ?_))
    have hl : (l : N → k) ∈ polynomialFunctions k N := Algebra.subset_adjoin ⟨l, rfl⟩
    rw [map_sub, sub_eq_zero, ← hPe _ hl, h _ (hP _ hl).1]
    exact hs ⟨_, hl⟩

/-- **Two conjugate points of the slice are equal.** -/
theorem eq_of_adjoint_eq {s s' : PointDerivation k H} (hs : ⁅f, s⁆ = 0) (hs' : ⁅f, s'⁆ = 0)
    {g : WithConv (H →ₐ[k] k)} (hg : lieAdjointRepresentation k H g (e + s) = e + s') : s = s' :=
  (existsUnique_slice t he (e + s')).unique ⟨hs, fun P hP ↦ by rw [← hg, hP.2]⟩
    ⟨hs', fun _ _ ↦ rfl⟩

end FurtherTheory.KostantSection
