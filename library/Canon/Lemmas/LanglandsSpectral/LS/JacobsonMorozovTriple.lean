import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Conjugation
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootSpanned
import Canon.Lemmas.LanglandsSpectral.LS.JacobsonMorozovGrading
import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.Semisimple

/-!
# Completion to a triple and conjugation of the neutral element into a torus

An element `f` with `⁅⁅e, f⁆, e⁆ = 2 • e` can be changed by the centraliser of `e` into the third
member of an `sl₂`-triple with neutral element `h = ⁅e, f⁆`.  The lowering operator then shows that
the bracket with `h` is diagonalisable, so for a connected reductive group `h` is conjugate into
the Lie algebra of any given maximal torus.

## Main results

* `LanglandsSpectral.exists_lie_eq_and_lie_eq_neg`: the completion.
* `LanglandsSpectral.isSemisimple_ad_lie`: the bracket with `h` is semisimple.
* `LanglandsSpectral.exists_conj_lie_mem_torus`: the neutral element in a given torus.
-/

open Module Module.End

namespace LanglandsSpectral

section Algebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] {e f : L}

/-- **Completion to a triple**: `f` changes to `f'` with the same bracket with `e` on which the
bracket with it has eigenvalue `-2`. -/
theorem exists_lie_eq_and_lie_eq_neg (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e)
    (hnil : IsNilpotent (LieAlgebra.ad K L e)) :
    ∃ f' : L, ⁅e, f'⁆ = ⁅e, f⁆ ∧ ⁅⁅e, f⁆, f'⁆ = -((2 : K) • f') := by
  set h := ⁅e, f⁆ with hh
  set E := LieAlgebra.ad K L e with hE
  have hpres : ∀ v ∈ LinearMap.ker E, ⁅h, v⁆ + (2 : K) • v ∈ LinearMap.ker E := fun v hv => by
    rw [LinearMap.mem_ker, hE, LieAlgebra.ad_apply] at hv ⊢
    rw [lie_add, lie_smul, hv, smul_zero, add_zero, leibniz_lie, hv, lie_zero, add_zero,
      ← lie_skew e h, he, neg_lie, smul_lie, hv, smul_zero, neg_zero]
  let T : Module.End K (LinearMap.ker E) :=
    { toFun := fun v => ⟨_, hpres v v.2⟩
      map_add' := fun v w => Subtype.ext (by simp [lie_add, smul_add]; abel)
      map_smul' := fun c v => Subtype.ext (by simp [lie_smul, smul_comm c]) }
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun v hv => ?_
    have h1 : ⁅h, (v : L)⁆ + (2 : K) • (v : L) = 0 := congrArg Subtype.val hv
    refine Subtype.ext (Submodule.disjoint_def.1
      ((independent_maxGenEigenspace (LieAlgebra.ad K L h)) (-2 : K)) _
      (eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 ?_)) ?_)
    · rw [LieAlgebra.ad_apply, eq_neg_of_add_eq_zero_left h1, neg_smul]
    · refine (iSup₂_le fun z hz => le_iSup₂_of_le (z : K) ?_ le_rfl :
        weightAtLeast K h 0 ≤ _) (centralizer_le_weightAtLeast he hnil v.2)
      exact_mod_cast (by omega : z ≠ -2)
  have hu : ⁅h, f⁆ + (2 : K) • f ∈ LinearMap.ker E := by
    rw [LinearMap.mem_ker, hE, LieAlgebra.ad_apply, lie_add, lie_smul, leibniz_lie, ← hh,
      lie_self, add_zero, ← lie_skew e h, he, neg_lie, smul_lie, ← hh, neg_add_cancel]
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hT ⟨_, hu⟩
  have hv' : ⁅h, (v : L)⁆ + (2 : K) • (v : L) = ⁅h, f⁆ + (2 : K) • f := congrArg Subtype.val hv
  refine ⟨f - v, ?_, ?_⟩
  · rw [lie_sub, show ⁅e, (v : L)⁆ = 0 from v.2, sub_zero]
  · rw [lie_sub, smul_sub, eq_sub_of_add_eq hv']
    abel

omit [FiniteDimensional K L] in
/-- The powers of the lowering operator are inverted, up to a nonzero scalar, by those of the
raising operator on a primitive vector of large enough weight. -/
theorem exists_pow_apply_pow_eq_smul {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] {h : L} {t : IsSl2Triple h e f} {m : M} {μ : ℕ}
    (P : IsSl2Triple.HasPrimitiveVectorWith t m (μ : K)) {j : ℕ} (hj : j ≤ μ) :
    ∃ c : K, c ≠ 0 ∧ ((LieModule.toEnd K L M e) ^ j) (((LieModule.toEnd K L M f) ^ j) m) =
      c • m := by
  induction j with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc, hcm⟩ := ih (Nat.le_of_succ_le hj)
    refine ⟨((j + 1 : K) * ((μ : K) - j)) * c,
      mul_ne_zero (mul_ne_zero (Nat.cast_add_one_ne_zero j)
        (sub_ne_zero.2 (Nat.cast_injective.ne (by omega)))) hc, ?_⟩
    rw [pow_succ, Module.End.mul_apply, LieModule.toEnd_apply_apply, P.lie_e_pow_succ_toEnd_f,
      map_smul, hcm, smul_smul]

omit [FiniteDimensional K L] in
/-- The eigenvectors of the bracket with `⁅e, f⁆` span when `f` completes a triple. -/
theorem iSup_eigenspace_ad_eq_top (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e)
    (hf : ⁅⁅e, f⁆, f⁆ = -((2 : K) • f)) (he0 : e ≠ 0)
    (hnil : IsNilpotent (LieAlgebra.ad K L e)) :
    ⨆ μ : K, (LieAlgebra.ad K L ⁅e, f⁆).eigenspace μ = ⊤ := by
  have h0 : ⁅e, f⁆ ≠ 0 := fun h => by
    rw [h, zero_lie, eq_comm, smul_eq_zero] at he
    exact (he.resolve_left two_ne_zero) |> he0
  have t : IsSl2Triple ⁅e, f⁆ e f :=
    ⟨h0, rfl, by rw [he, two_smul, two_nsmul], by rw [hf, two_smul, two_nsmul]⟩
  obtain ⟨n, hn⟩ := hnil
  set E := LieAlgebra.ad K L e with hE
  set S := ⨆ μ : K, (LieAlgebra.ad K L ⁅e, f⁆).eigenspace μ with hS
  suffices key : ∀ j : ℕ, LinearMap.ker (E ^ j) ≤ S by
    refine eq_top_iff.2 fun v _ => key n ?_
    rw [hn]
    rfl
  intro j
  induction j with
  | zero => exact fun v hv => by rw [show v = 0 from hv]; exact zero_mem _
  | succ j ih =>
    intro v hv
    have hv0 : ⁅e, (E ^ j) v⁆ = 0 := by
      rw [LinearMap.mem_ker, pow_succ', Module.End.mul_apply] at hv
      exact hv
    obtain ⟨y, hyS, hy⟩ : ∃ y ∈ S, (E ^ j) y = (E ^ j) v := by
      have hmem := mem_iSup_eigenspace_of_lie_eq_zero he hn (i := j) ⟨v, rfl⟩ hv0
      generalize (E ^ j) v = w at hmem
      induction hmem using Submodule.iSup_induction' with
      | mem μ w hw =>
        induction hw using Submodule.iSup_induction' with
        | mem hμ w hw =>
          obtain ⟨hwμ, hwe⟩ := hw
          rw [SetLike.mem_coe, mem_eigenspace_iff, LieAlgebra.ad_apply] at hwμ
          obtain rfl | hw0 := eq_or_ne w 0
          · exact ⟨0, zero_mem _, map_zero _⟩
          have P : IsSl2Triple.HasPrimitiveVectorWith t w (μ : K) := ⟨hw0, hwμ, hwe⟩
          obtain ⟨c, hc, hcw⟩ := exists_pow_apply_pow_eq_smul P hμ.1
          refine ⟨c⁻¹ • ((LieModule.toEnd K L L f) ^ j) w, Submodule.smul_mem _ _
            (Submodule.mem_iSup_of_mem ((μ : K) - 2 * j)
              (mem_eigenspace_iff.2 (P.lie_h_pow_toEnd_f j))), ?_⟩
          rw [map_smul]
          exact (congrArg _ hcw).trans (inv_smul_smul₀ hc w)
        | zero => exact ⟨0, zero_mem _, map_zero _⟩
        | add w w' _ _ hw hw' =>
          obtain ⟨y, hy, rfl⟩ := hw
          obtain ⟨y', hy', rfl⟩ := hw'
          exact ⟨y + y', add_mem hy hy', map_add _ _ _⟩
      | zero => exact ⟨0, zero_mem _, map_zero _⟩
      | add w w' _ _ hw hw' =>
        obtain ⟨y, hy, rfl⟩ := hw
        obtain ⟨y', hy', rfl⟩ := hw'
        exact ⟨y + y', add_mem hy hy', map_add _ _ _⟩
    have h1 : v - y ∈ LinearMap.ker (E ^ j) := by rw [LinearMap.mem_ker, map_sub, hy, sub_self]
    rw [← sub_add_cancel v y]
    exact add_mem (ih h1) hyS

/-- **The neutral element of a triple is semisimple.** -/
theorem isSemisimple_ad_lie (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e)
    (hf : ⁅⁅e, f⁆, f⁆ = -((2 : K) • f)) (hnil : IsNilpotent (LieAlgebra.ad K L e)) :
    (LieAlgebra.ad K L ⁅e, f⁆).IsSemisimple := by
  obtain rfl | he0 := eq_or_ne e 0
  · simp
  set H := LieAlgebra.ad K L ⁅e, f⁆
  let S := H.finite_hasEigenvalue.toFinset
  let p : Polynomial K := ∏ μ ∈ S, (Polynomial.X - Polynomial.C μ)
  refine isSemisimple_of_squarefree_aeval_eq_zero (p := p)
    (Polynomial.separable_prod_X_sub_C_iff'.2 fun _ _ _ _ h => h).squarefree ?_
  have hker : ∀ μ, H.eigenspace μ ≤ LinearMap.ker (Polynomial.aeval H p) := fun μ x hx => by
    obtain rfl | hx0 := eq_or_ne x 0
    · exact zero_mem _
    rw [LinearMap.mem_ker,
      Module.End.aeval_apply_of_hasEigenvector ⟨hx, hx0⟩, Polynomial.eval_prod,
      Finset.prod_eq_zero
        (Set.Finite.mem_toFinset _ |>.2 (hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩))
        (by simp), zero_smul]
  have htop := iSup_le hker
  rw [iSup_eigenspace_ad_eq_top he hf he0 hnil, top_le_iff, LinearMap.ker_eq_top] at htop
  exact htop

end Algebra

open HopfAlgebra

universe u

attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A nilpotent element of the Lie algebra of a reductive group is twice an eigenvector of a
bracket with it. -/
theorem exists_lie_lie_eq_of_mem_nilpotentCone {M : FDComod k H}
    (hnd : (LieModule.traceForm k (PointDerivation k H) M).Nondegenerate)
    {e : PointDerivation k H} (he : e ∈ nilpotentCone k H) :
    ∃ f : PointDerivation k H, ⁅⁅e, f⁆, e⁆ = (2 : k) • e := by
  refine LieModule.exists_lie_lie_eq_two_smul k hnd ?_
  have := he M
  rwa [action_eq_lieAction] at this

/-- **The neutral element of a nilpotent element is conjugate into a given torus.** -/
theorem exists_conj_lie_mem_torus (hH : IsReductive k H) {X : Type u} [AddCommGroup X]
    {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [AddCommGroup Y] [Finite ι]
    {R : RootDatum ι X Y} (F : RootDecomposition φ R) {M : FDComod k H}
    (hnd : (LieModule.traceForm k (PointDerivation k H) M).Nondegenerate)
    {e : PointDerivation k H} (he : e ∈ nilpotentCone k H) :
    ∃ (g : WithConv (H →ₐ[k] k)) (f : PointDerivation k H),
      ⁅⁅lieAdjointRepresentation k H g e, f⁆, lieAdjointRepresentation k H g e⁆ =
          (2 : k) • lieAdjointRepresentation k H g e ∧
        ⁅lieAdjointRepresentation k H g e, f⁆ ∈
          LinearMap.range (PointDerivation.map φ).toLinearMap := by
  have hnil := isNilpotent_ad_of_mem_nilpotentCone he
  obtain ⟨f₀, hf₀⟩ := exists_lie_lie_eq_of_mem_nilpotentCone hnd he
  obtain ⟨f, hef, hf⟩ := exists_lie_eq_and_lie_eq_neg hf₀ hnil
  rw [← hef] at hf₀ hf
  have hss := isSemisimple_ad_lie hf₀ hf hnil
  let D := LieAlgebra.derivedSeries k (PointDerivation k H) 1
  have hmem : ⁅e, f⁆ ∈ D :=
    lie_mem_left k _ D _ _ (hH.mem_derivedSeries_of_mem_nilpotentCone he)
  have hinv : D.toSubmodule ∈ (LieAlgebra.ad k (PointDerivation k H) ⁅e, f⁆).invtSubmodule :=
    fun x hx => D.lie_mem hx
  have hss' : (LieAlgebra.ad k D ⟨⁅e, f⁆, hmem⟩).IsSemisimple := hss.restrict hinv
  obtain ⟨c, m, v, α, hc, hcmem⟩ :=
    LieAlgebra.exists_isRootSpanned_mem hH.radical_eq_center hss'
  have hρ : ∀ (g : WithConv (H →ₐ[k] k)) (x y : PointDerivation k H),
      lieAdjointRepresentation k H g ⁅x, y⁆ =
        ⁅lieAdjointRepresentation k H g x, lieAdjointRepresentation k H g y⁆ :=
    fun g x y => PointDerivation.adjoint_bracket g.ofConv x y
  obtain ⟨g, hg⟩ := hc.exists_map_eq hasExponentials_adjointRepresentation hρ F.isRootSpanned
  exact ⟨g, lieAdjointRepresentation k H g f, by rw [← hρ, ← hρ, hf₀, map_smul],
    by rw [← hρ]; exact hg _ hcmem⟩

end LanglandsSpectral
