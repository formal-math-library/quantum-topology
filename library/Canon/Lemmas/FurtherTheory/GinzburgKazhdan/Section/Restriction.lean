/-
Restriction of invariant functions to the slice of a principal triple.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Invariants
import Canon.Lemmas.InvariantTheory.Restriction.ZeroLocus

/-!
# Kostant's section

Let `G = Spec H` be connected with a root decomposition for a torus and let `(h, e, f)` be a
principal `sl₂`-triple for it.  The retraction to the slice `e + Lie(G)^f` makes polynomial
functions on the slice functions on `e + Lie T`; these are fixed by the simple reflections, so they
are restrictions of invariants.  Hence restriction identifies the invariant polynomial functions on
`Lie G` with the polynomial functions on the slice.

## Main results

* `FurtherTheory.KostantSection.IsPrincipalFrame.existsUnique_invariant`: the restriction.
-/

noncomputable section

open HopfAlgebra Module RootPairing WithConv

universe u

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The kernels of the powers of a surjective endomorphism of a Noetherian ring grow, so they are
zero. -/
private theorem injective_of_surjective {A : Type*} [CommRing A] [IsNoetherianRing A] {f : A →+* A}
    (hf : Function.Surjective f) : Function.Injective f := by
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition (α := Ideal A)
    ⟨fun n ↦ RingHom.ker (f ^ n), monotone_nat_of_le_succ fun n a ha ↦ by
      rw [RingHom.mem_ker] at ha ⊢
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ha, map_zero]⟩
  refine (injective_iff_map_eq_zero f).2 fun a ha ↦ ?_
  obtain ⟨b, rfl⟩ := hf.iterate n a
  have hb : b ∈ RingHom.ker (f ^ n) := (hn (n + 1) n.le_succ).ge (by
    simpa [RingHom.mem_ker, pow_succ', RingHom.coe_pow] using ha)
  simpa [RingHom.mem_ker, RingHom.coe_pow] using hb

variable {k : Type u} [Field k] {X : Type u} [AddCommGroup X] {ι Y : Type*} [AddCommGroup Y]

/-- The reflection of a root on the Lie algebra of the torus. -/
theorem torusVector_sub_smul (R : RootDatum ι X Y) (i : ι) (l : X →+ k) :
    torusVector k X l - characterDifferential (R.root i) (torusVector k X l) •
      torusVector k X (corootMap k R i) =
    torusVector k X (l.comp (R.reflection i).toLinearMap.toAddMonoidHom) := by
  rw [characterDifferential_torusVector, ← map_smul, ← map_sub]
  congr 1
  ext m
  simp [RootPairing.reflection_apply, corootMap_apply, mul_comm]

/-- A function on the Lie algebra of the torus fixed by the simple reflections is fixed by the
reflections of all roots. -/
theorem apply_sub_smul_eq [Finite ι] [CharZero k] {R : RootDatum ι X Y} [R.IsReduced] (b : R.Base)
    {E : Type*} {F₀ : PointDerivation k (AddMonoidAlgebra k X) → E}
    (h : ∀ i ∈ b.support, ∀ x, F₀ (x - characterDifferential (R.root i) x •
      torusVector k X (corootMap k R i)) = F₀ x) (i : ι) (x) :
    F₀ (x - characterDifferential (R.root i) x • torusVector k X (corootMap k R i)) = F₀ x := by
  suffices H : ∀ l : X →+ k, F₀ (torusVector k X (l.comp
      (R.reflection i).toLinearMap.toAddMonoidHom)) = F₀ (torusVector k X l) by
    obtain ⟨l, rfl⟩ := exists_torusVector_eq x
    rw [torusVector_sub_smul, H]
  have hcomp : ∀ (l : X →+ k) (i j : ι), l.comp
      (R.reflection (R.reflectionPerm j i)).toLinearMap.toAddMonoidHom =
      ((l.comp (R.reflection j).toLinearMap.toAddMonoidHom).comp
        (R.reflection i).toLinearMap.toAddMonoidHom).comp
          (R.reflection j).toLinearMap.toAddMonoidHom := fun l i j ↦ by
    rw [R.reflection_reflectionPerm]
    rfl
  refine b.induction_reflect i (p := fun i ↦ ∀ l : X →+ k, F₀ (torusVector k X (l.comp
    (R.reflection i).toLinearMap.toAddMonoidHom)) = F₀ (torusVector k X l)) (fun i hi l ↦ ?_)
    (fun i hi l ↦ ?_) fun i j hi hj l ↦ ?_
  · rw [hcomp, hi, hi, hi]
  · rw [← torusVector_sub_smul, h i hi]
  · have h1 : ∀ l : X →+ k, F₀ (torusVector k X (l.comp
        (R.reflection j).toLinearMap.toAddMonoidHom)) = F₀ (torusVector k X l) := fun l ↦ by
      rw [← torusVector_sub_smul, h j hj]
    rw [hcomp, h1, hi, h1]

variable [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Module.Free ℤ X] [Module.Finite ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} [Finite ι] {R : RootDatum ι X Y} [R.IsReduced]

omit [R.IsReduced] in
/-- A function on the Lie algebra of the torus fixed by the reflections of all roots is fixed by the
Weyl group. -/
theorem apply_eq_of_mem_torusWeylGroup [ConnectedSpace (PrimeSpectrum H)]
    (F : RootDecomposition φ R) {E : Type*} {F₀ : PointDerivation k (AddMonoidAlgebra k X) → E}
    (h : ∀ i x, F₀ (x - characterDifferential (R.root i) x •
      torusVector k X (corootMap k R i)) = F₀ x)
    {σ : PointDerivation k (AddMonoidAlgebra k X) ≃ₗ[k] PointDerivation k (AddMonoidAlgebra k X)}
    (hσ : σ ∈ torusWeylGroup φ) (x) : F₀ (σ x) = F₀ x := by
  choose s hs hsc using F.exists_rootReflection_mem
  obtain ⟨y, hy⟩ := exists_regular_integral k R
  have := finite_torusWeylGroup F.surjective
  have h1 := Representation.closure_reflections_eq_top_of_integral
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (torusWeylGroup φ).subtype)
    (fun i ↦ characterDifferential (R.root i)) (fun i ↦ torusVector k X (corootMap k R i))
    (fun i ↦ (⟨s i, hs i⟩ : torusWeylGroup φ)) (characterDifferential_root_coroot k R) hsc
    (fun g i ↦ F.exists_root_comp_eq g.2 i)
    (fun i j ↦ ⟨_, (characterDifferential_torusVector _ _).trans (corootMap_apply j _)⟩) hy
    (fun g y hy hgy ↦ Subtype.ext (F.eq_one_of_fixes_regular g.2 hy hgy))
  have h2 : (⟨σ, hσ⟩ : torusWeylGroup φ) ∈
      Subgroup.closure (Set.range fun i ↦ (⟨s i, hs i⟩ : torusWeylGroup φ)) :=
    h1 ▸ Subgroup.mem_top _
  suffices H : ∀ τ : torusWeylGroup φ, τ ∈
      Subgroup.closure (Set.range fun i ↦ (⟨s i, hs i⟩ : torusWeylGroup φ)) →
      ∀ x, F₀ (τ.1 x) = F₀ x from H _ h2 x
  intro τ hτ
  induction hτ using Subgroup.closure_induction with
  | mem τ hτ =>
    obtain ⟨i, rfl⟩ := hτ
    exact fun x ↦ (congrArg F₀ (hsc i x)).trans (h i x)
  | one => exact fun _ ↦ rfl
  | mul τ τ' _ _ h h' => exact fun x ↦ (h _).trans (h' x)
  | inv τ _ h =>
    intro x
    rw [← h]
    exact congrArg F₀ (τ.1.apply_symm_apply x)

namespace IsPrincipalFrame

variable {F : RootDecomposition φ R} {b : R.Base} {y : PointDerivation k (AddMonoidAlgebra k X)}
  {e f : PointDerivation k H} (hF : IsPrincipalFrame F b y e)
  (t : IsSl2Triple (PointDerivation.map φ y) e f) [LieAlgebra.IsKilling k (PointDerivation k H)]

include hF t

omit [Module.Finite ℤ X] in
/-- The retraction to the slice is constant on the orbits of the simple reflections. -/
theorem retraction_sub_smul {σ : PointDerivation k H → PointDerivation k H}
    (hσ : ∀ v ∈ lowerPart (k := k) (halfNeutral k (PointDerivation.map φ y)) 0, ⁅f, σ v⁆ = 0 ∧
      ∃ g, IsShiftUnipotent (halfNeutral k (PointDerivation.map φ y)) (Set.Iic (-1))
          (lieAdjointRepresentation k H g) ∧
        lieAdjointRepresentation k H g (e + v) = e + σ v) {i : ι} (hi : i ∈ b.support)
    (x : PointDerivation k (AddMonoidAlgebra k X)) :
    σ (PointDerivation.map φ
      (x - characterDifferential (R.root i) x • torusVector k X (corootMap k R i))) =
      σ (PointDerivation.map φ x) := by
  have hmem : ∀ x, PointDerivation.map φ x ∈
      lowerPart (k := k) (halfNeutral k (PointDerivation.map φ y)) 0 := fun x ↦
    weightPiece_le_lowerPart _ le_rfl (map_mem_weightPiece_zero x)
  obtain ⟨g, hg, hgx⟩ := hF.exists_adjoint_add_eq hi x
  obtain ⟨h1, g1, hg1, hgx1⟩ := hσ _ (hmem x)
  obtain ⟨h2, g2, hg2, hgx2⟩ := hσ _ (hmem (x - characterDifferential (R.root i) x •
    torusVector k X (corootMap k R i)))
  have hadd : ∀ a ∈ Set.Iic (-1 : ℤ), ∀ b ∈ Set.Iic (-1 : ℤ), a + b ∈ Set.Iic (-1 : ℤ) := by
    intro a ha b hb
    simp only [Set.mem_Iic] at ha hb ⊢
    omega
  refine (eq_of_isShiftUnipotent_slice hF.iSup_weightPiece_eq_top t
    (u := lieAdjointRepresentation k H (g2 * g * g1⁻¹)) ?_ ?_ h1 h2 ?_).symm
  · rw [map_mul, map_mul]
    exact (hg2.comp _ hadd hg).comp _ hadd (isShiftUnipotent_inv _ hg1)
  · intro v w
    simp only [lieAdjointRepresentation_apply, PointDerivation.adjoint_bracket]
  · rw [← hgx1, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      ← Module.End.mul_apply _ _ (e + _), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
      hgx, hgx2]

omit [IsAlgClosed k] [LieAlgebra.IsKilling k (PointDerivation k H)] in
/-- The slice has the dimension of the torus. -/
theorem finrank_ker_ad_f : finrank k (LinearMap.ker (LieAlgebra.ad k (PointDerivation k H) f)) =
    finrank ℤ X := by
  rw [finrank_ker_ad_f_eq hF.iSup_weightPiece_eq_top t, hF.weightPiece_zero,
    LinearMap.finrank_range_of_inj (map_injective_of_surjective F.surjective),
    finrank_pointDerivation_torus]

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **Restriction to the slice.** Each polynomial function on the slice is the restriction of
exactly one invariant polynomial function. -/
theorem existsUnique_invariant {q : PointDerivation k H → k}
    (hq : q ∈ polynomialFunctions k (PointDerivation k H)) :
    ∃! P, P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions ∧
      ∀ s, ⁅f, s⁆ = 0 → P (e + s) = q s := by
  obtain ⟨σ, hσp, hσ⟩ := exists_retraction hF.iSup_weightPiece_eq_top t
    (hasExponentials_adjointRepresentation (k := k) (H := H))
  have hmem : ∀ x, PointDerivation.map φ x ∈
      lowerPart (k := k) (halfNeutral k (PointDerivation.map φ y)) 0 := fun x ↦
    weightPiece_le_lowerPart _ le_rfl (map_mem_weightPiece_zero x)
  let N := LinearMap.ker (LieAlgebra.ad k (PointDerivation k H) f)
  let τ : PointDerivation k (AddMonoidAlgebra k X) → N := fun x ↦
    ⟨σ (PointDerivation.map φ x), (hσ _ (hmem x)).1⟩
  have hτ : IsPolynomialMap k τ := fun l ↦ by
    obtain ⟨l', hl'⟩ := l.exists_extend
    have h1 := (hσp.comp (isPolynomialMap_linear (PointDerivation.map φ).toLinearMap)) l'
    convert h1 using 1
    ext x
    exact (LinearMap.congr_fun hl' (τ x)).symm
  have hτW : ∀ w ∈ torusWeylGroup φ, ∀ x, τ (w x) = τ x := fun w hw x ↦
    apply_eq_of_mem_torusWeylGroup F (fun i x ↦ apply_sub_smul_eq b (fun j hj x ↦
      Subtype.ext (hF.retraction_sub_smul t hσ hj x)) i x) hw x
  let Ψ : polynomialFunctions k N →ₐ[k] Representation.polynomialInvariantFunctions
      ((LinearEquiv.automorphismGroup.toLinearMapMonoidHom).comp (torusWeylGroup φ).subtype) :=
    { toFun := fun q ↦ ⟨fun x ↦ q.1 (τ x), hτ.comp_mem q.2,
        fun w x ↦ congrArg q.1 (hτW w.1 w.2 x)⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  let res : (lieAdjointRepresentation k H).polynomialInvariantFunctions →
      polynomialFunctions k N := fun P ↦ ⟨fun s ↦ P.1 (e + s),
    ((isPolynomialMap_const e).add (isPolynomialMap_linear N.subtype)).comp_mem P.2.1⟩
  obtain ⟨E, hE, -⟩ := F.exists_restrictionEquiv
  have hres : ∀ P, Ψ (res P) = E P := fun P ↦ Subtype.ext <| funext fun x ↦ by
    rw [hE, ← hF.apply_e_add_map t
      (hasExponentials_adjointRepresentation (k := k) (H := H)) P.2]
    obtain ⟨-, g, -, hg⟩ := hσ _ (hmem x)
    change P.1 (e + σ (PointDerivation.map φ x)) = _
    rw [← hg]
    exact P.2.2 g _
  obtain ⟨d, p, -, hp⟩ := F.exists_invariant_generators
  let B : Basis (Fin (finrank ℤ X)) k N := finBasisOfFinrankEq k N (hF.finrank_ker_ad_f t)
  let θ : Representation.polynomialInvariantFunctions
      ((LinearEquiv.automorphismGroup.toLinearMapMonoidHom).comp (torusWeylGroup φ).subtype)
      ≃ₐ[k] polynomialFunctions k N :=
    (E.symm.trans (AlgEquiv.ofBijective _ hp).symm).trans B.polynomialFunctionEquiv
  have hN : IsNoetherianRing (polynomialFunctions k N) :=
    isNoetherianRing_of_ringEquiv _ B.polynomialFunctionEquiv.toRingEquiv
  have hinj : Function.Injective Ψ := by
    have h1 := injective_of_surjective
      (f := ((θ : _ →ₐ[k] polynomialFunctions k N).comp Ψ).toRingHom) (θ.surjective.comp fun P ↦
        ⟨res (E.symm P), (hres (E.symm P)).trans (E.apply_symm_apply P)⟩)
    exact Function.Injective.of_comp (f := θ) h1
  have hq' : (fun s : N ↦ q s) ∈ polynomialFunctions k N :=
    (isPolynomialMap_linear N.subtype).comp_mem hq
  refine ⟨(E.symm (Ψ ⟨_, hq'⟩)).1, ⟨(E.symm (Ψ ⟨_, hq'⟩)).2, fun s hs ↦ ?_⟩, fun P hP ↦ ?_⟩
  · have h1 := hinj ((hres (E.symm (Ψ ⟨_, hq'⟩))).trans (E.apply_symm_apply _))
    exact congrFun (congrArg Subtype.val h1) ⟨s, hs⟩
  · have h1 : res ⟨P, hP.1⟩ = ⟨_, hq'⟩ := Subtype.ext (funext fun s ↦ hP.2 s s.2)
    rw [← h1, hres, E.symm_apply_apply]

end IsPrincipalFrame

end FurtherTheory.KostantSection
