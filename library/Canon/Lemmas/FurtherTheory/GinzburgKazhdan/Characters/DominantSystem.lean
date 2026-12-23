/-
The weight system over the polynomial functions on the Lie algebra of a torus.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Wall.FunctionRing
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Wall.WeylGroup
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Weights.System

/-!
# The weight system of a torus

The Lie algebra of a torus of a connected group carries a nondegenerate form that is invariant under
the Weyl group.  The vectors that represent the differentials of the characters, and the
differentials themselves, realise the weights; characters of an algebra that take the derivatives of
the invariant functions along these vectors give a weight system.

## Main results

* `exists_weightSystem`: the weight system.
-/

noncomputable section

open HopfAlgebra Module

namespace FurtherTheory.GinzburgKazhdan

universe u

variable {k X : Type u} [Field k] [CharZero k] [IsAlgClosed k] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {H₀ : Type u} [CommRing H₀] [HopfAlgebra k H₀] [Algebra.FiniteType k H₀]
  [ConnectedSpace (PrimeSpectrum H₀)] {φ : H₀ →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [Finite ι]
  [AddCommGroup Y] {P : RootDatum ι X Y} [P.IsReduced] (F : RootDecomposition φ P) (b : P.Base)

/-- The Lie algebra of a torus is finite-dimensional. -/
instance finiteDimensional_pointDerivation :
    FiniteDimensional k (PointDerivation k (AddMonoidAlgebra k X)) :=
  Module.Finite.equiv (torusLieEquiv (Module.Free.chooseBasis ℤ X)).symm

variable (k X) in
/-- The differentials of the characters of a torus. -/
def differentialHom : X →+ Dual k (PointDerivation k (AddMonoidAlgebra k X)) :=
  AddMonoidHom.mk' characterDifferential fun m m' ↦ LinearMap.ext fun x ↦ by
    obtain ⟨l, rfl⟩ := exists_torusVector_eq x
    simp

omit [IsAlgClosed k] [Module.Finite ℤ X] in
/-- Different characters have different differentials. -/
theorem differentialHom_injective : Function.Injective (differentialHom k X) := by
  rw [injective_iff_map_eq_zero]
  refine fun m hm ↦ (forall_dual_apply_eq_zero_iff ℤ m).1 fun l ↦ ?_
  have := LinearMap.congr_fun hm (torusVector k X ((Int.castAddHom k).comp l.toAddMonoidHom))
  simpa [differentialHom] using this

include F in
/-- The Weyl group of the torus acts on the characters through the Weyl group of the root datum. -/
theorem exists_differentialHom_comp_eq (w : torusWeylGroup φ) : ∃ v ∈ b.flip.coweightWeyl,
    ∀ m x, differentialHom k X m (w⁻¹ • x) = differentialHom k X (v m) x := by
  obtain ⟨s, hs⟩ := F.exists_isReflectionFamily
  have hgen : Subgroup.closure (Set.range s) = ⊤ := by
    refine top_unique (F.closure_rootReflections_eq_top.ge.trans (Subgroup.closure_mono ?_))
    rintro σ ⟨i, h, h2, hσ⟩
    have hσ (x) : σ • x = x - characterDifferential (P.root i) x • h := hσ x
    have hinv (x) : σ⁻¹ • x = x - characterDifferential (P.root i) x • h := by
      rw [inv_smul_eq_iff, hσ, map_sub, map_smul, h2, smul_eq_mul]
      module
    refine (hs.exists_eq (w := σ) (a := characterDifferential (P.root i)) ?_ fun q ↦ ?_).imp
      fun _ ↦ Eq.symm
    · rintro rfl
      have h0 := hσ h
      rw [one_smul, eq_comm, sub_eq_self, h2] at h0
      rw [(smul_eq_zero.1 h0).resolve_left two_ne_zero, map_zero] at h2
      exact two_ne_zero h2.symm
    · refine Submodule.mem_span_singleton.2 ⟨-q h, LinearMap.ext fun x ↦ ?_⟩
      change _ = q (σ⁻¹ • x) - q x
      rw [hinv, map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
  induction (hgen ▸ Subgroup.mem_top w : w ∈ Subgroup.closure (Set.range s))
    using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    refine ⟨P.reflection a, reflection_mem_coweightWeyl a, fun m x ↦ ?_⟩
    refine (LinearMap.congr_fun (hs.apply_eq a (differentialHom k X m)) x).trans ?_
    have h1 : differentialHom k X m (torusVector k X (corootMap k P a)) = P.coroot' a m :=
      (characterDifferential_torusVector _ _).trans (corootMap_apply _ _)
    rw [P.reflection_apply, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.sub_apply,
      Dual.eval_apply, h1, Int.cast_smul_eq_zsmul]
    rfl
  | one => exact ⟨1, one_mem _, fun m x ↦ by simp⟩
  | mul w w' _ _ h h' =>
    obtain ⟨v, hv, hw⟩ := h
    obtain ⟨v', hv', hw'⟩ := h'
    refine ⟨v * v', mul_mem hv hv', fun m x ↦ ?_⟩
    rw [mul_inv_rev, mul_smul, hw', hw]
    rfl
  | inv w _ h =>
    obtain ⟨v, hv, hw⟩ := h
    refine ⟨v⁻¹, inv_mem hv, fun m x ↦ ?_⟩
    have := hw (v⁻¹ m) (w • x)
    rw [inv_smul_smul, ← LinearEquiv.mul_apply, mul_inv_cancel] at this
    rw [inv_inv, this]
    rfl

include F in
/-- The weights as differentials and as vectors. -/
theorem exists_isWeightRealisation
    {κ : LinearMap.BilinForm k (PointDerivation k (AddMonoidAlgebra k X))} (hκ : κ.SeparatingLeft)
    (hκw : ∀ (w : torusWeylGroup φ) x y, κ (w • x) (w • y) = κ x y)
    {v : X →+ PointDerivation k (AddMonoidAlgebra k X)}
    (hv : ∀ m, κ (v m) = characterDifferential m) :
    ∃ s : ι → torusWeylGroup φ, IsWeightRealisation b
      (Representation.ofDistribMulAction k (torusWeylGroup φ)
        (PointDerivation k (AddMonoidAlgebra k X))).dual s
      (fun i ↦ Dual.eval k _ (torusVector k X (corootMap k P i))) (differentialHom k X)
      ((Dual.eval k (PointDerivation k (AddMonoidAlgebra k X))).toAddMonoidHom.comp v) := by
  obtain ⟨s, hs⟩ := F.exists_isReflectionFamily
  refine ⟨s, hs, fun a x ↦ ?_, differentialHom_injective, fun m m' h ↦ ?_, fun w ↦ ?_⟩
  · exact (characterDifferential_torusVector _ _).trans (corootMap_apply _ _)
  · refine differentialHom_injective (k := k) ?_
    have h1 : v m = v m' := eval_apply_injective k h
    exact (hv m).symm.trans ((congrArg κ h1).trans (hv m'))
  · obtain ⟨v', hv', h⟩ := exists_differentialHom_comp_eq F b w
    refine ⟨v', hv', fun m ↦ ⟨LinearMap.ext fun x ↦ h m x, LinearMap.ext fun q ↦ ?_⟩⟩
    have h1 : w⁻¹ • v (v' m) = v m := sub_eq_zero.1 (hκ _ fun y ↦ by
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero, ← hκw w, smul_inv_smul, hv, hv]
      exact (h m (w • y)).symm.trans (by rw [inv_smul_smul]; rfl))
    exact congrArg q h1

include F in
open scoped Classical in
/-- **The weight system of a torus.**  The characters of the algebra are conjugate like the vectors
of the weights and take the derivatives of the invariant functions along them. -/
theorem exists_weightSystem [Fintype (torusWeylGroup φ)] {R O : Type*} [CommRing R] [CommRing O]
    [Algebra R O] [Algebra R (FunctionRing k (PointDerivation k (AddMonoidAlgebra k X)))]
    [SMulCommClass (torusWeylGroup φ) R (FunctionRing k (PointDerivation k (AddMonoidAlgebra k X)))]
    [Algebra.IsInvariant R (FunctionRing k (PointDerivation k (AddMonoidAlgebra k X)))
      (torusWeylGroup φ)]
    {κ : LinearMap.BilinForm k (PointDerivation k (AddMonoidAlgebra k X))} (hκ : κ.SeparatingLeft)
    (hκw : ∀ (w : torusWeylGroup φ) x y, κ (w • x) (w • y) = κ x y)
    {v : X → PointDerivation k (AddMonoidAlgebra k X)}
    (hv : ∀ m, κ (v m) = characterDifferential m)
    (char : X → O →ₐ[R] FunctionRing k (PointDerivation k (AddMonoidAlgebra k X)))
    (hchar : ∀ (w : torusWeylGroup φ) m m', w • v m = v m' → conjChar w (char m) = char m')
    (hgrad : ∀ f : FunctionRing k (PointDerivation k (AddMonoidAlgebra k X)),
      (∀ w : torusWeylGroup φ, w • f = f) →
        ∃ ξ : O, ∀ m, char m ξ = FunctionRing.derivative k _ (v m) f) (c : X) :
    ∃ S : WeightSystem R (FunctionRing k (PointDerivation k (AddMonoidAlgebra k X))) O
        (torusWeylGroup φ) (DominantCoset b c), ∀ i, S.char i = char i.1 ∧
      S.denom i = ∏ᶠ a, FunctionRing.linear k _ (characterDifferential (P.root a)) ^
        (P.coroot' a i.1).toNat := by
  have hadd (m m' : X) : v (m + m') = v m + v m' := sub_eq_zero.1 (hκ _ fun y ↦ by
    rw [map_sub, map_add, hv, hv, hv]
    exact LinearMap.congr_fun (sub_eq_zero.2 (map_add (differentialHom k X) m m')) y)
  obtain ⟨s, hs⟩ := exists_isWeightRealisation F b hκ hκw (v := AddMonoidHom.mk' v hadd) hv
  refine ⟨hs.weightSystem c FunctionRing.isPolynomialModel char (fun w m m' h ↦ hchar w m m' ?_)
    fun f hf ↦ (hgrad f hf).imp fun ξ hξ m ↦ (hξ m).trans ?_, fun i ↦ ⟨rfl, rfl⟩⟩
  · have h1 : w⁻¹ • v m' = v m := eval_apply_injective k (LinearMap.ext fun q ↦
      LinearMap.congr_fun h q)
    rw [← h1, smul_inv_smul]
  · have h1 : (evalEquiv k (PointDerivation k (AddMonoidAlgebra k X))).symm
        (Dual.eval k _ (v m)) = v m := (evalEquiv k _).symm_apply_apply _
    exact congrArg (fun x ↦ FunctionRing.derivative k _ x f) h1.symm

end FurtherTheory.GinzburgKazhdan
