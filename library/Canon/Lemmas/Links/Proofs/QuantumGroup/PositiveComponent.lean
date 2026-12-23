import Canon.Lemmas.Checks.QuantumAffine.Borel.Nodes
import Canon.Lemmas.GarsideBaxter.Transfer.NodeDegree
import Canon.Lemmas.Links.QuantumGroup.PositiveComponent
import Canon.Lemmas.QuantumGroup.SerrePresentation
import Canon.Lemmas.QuantumGroup.SimplyConnected

/-!
# The root components of the positive part of a quantum affine algebra

`Published.QuantumGroup.positiveComponent` is the component `U⁺_β` of the positive part of a quantum
group, here of the one of the affine Dynkin diagram. The quantum loop algebra is a quotient of a
subalgebra of it, in which the central element is `1` and which has no degree operator.
`GarsideBaxter.Transfer.raisingSpan` is the span of the products of degree `β` of the generators
`e_o` of the loop algebra. The positive parts of the two algebras are isomorphic, and the
isomorphism takes one subspace to the other.

## Main results

* `Published.Links.PositiveComponent.exists_posPart_algHom`: the isomorphism, for every torus part
  on which the simple roots are linearly independent, if `q` is no root of unity.
* `Published.Links.PositiveComponent.not_exists_posPart_algHom`: at a root of unity no isomorphism
  takes one family of subspaces to the other, as the components `U⁺_β` are too large.
-/

open QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Transfer FurtherNotions

namespace Published.Links.PositiveComponent

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable)

/-- The null root of the affine diagram vanishes on the coroots. -/
theorem rootSum_kacLabel :
    Uq.rootSum (LatticeDatum.weightLattice (C.affineExtension hC hind))
      (∑ o, kacLabel C o • Finsupp.single o 1) = 0 := by
  refine funext fun p => ?_
  have h := sum_cartan_mul_kacLabel hC hind p
  simp only [map_sum, map_nsmul, Uq.rootSum_weightLattice_single, one_smul, Finset.sum_apply,
    nsmul_eq_mul, Pi.zero_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun o _ => mul_comm _ _

/-- **At a root of unity** no injective homomorphism takes the components
`Published.QuantumGroup.positiveComponent` to the subspaces `GarsideBaxter.Transfer.raisingSpan`:
the component of degree `0` has powers of the generators, and the subspace has only the scalars. -/
theorem not_exists_posPart_algHom (hq : IsOfFinOrder q) {Λ : Type*} [AddCommGroup Λ]
    (R : LatticeDatum (C.affineExtension hC hind) Λ) (e₀ : borel C q) :
    ¬∃ Φ : Uq.posPart ℂ q R →ₐ[ℂ] borel C q, Function.Injective Φ ∧
      ∀ β : Option I →₀ ℕ, ((QuantumGroup.positiveComponent ℂ q R β).comap
        (Uq.posPart ℂ q R).val.toLinearMap).map Φ.toLinearMap = raisingSpan C q e₀ β := by
  rintro ⟨Φ, hΦ, h⟩
  have h1 := QuantumGroup.E_pow_mem_positiveComponent (R := R) (pow_orderOf_eq_one q) none
  have h2 : Φ ⟨_, h1.1⟩ ∈ raisingSpan C q e₀ (0 : Option I →₀ ℕ) := h 0 ▸ ⟨⟨_, h1.1⟩, h1, rfl⟩
  have h3 : raisingSpan C q e₀ (0 : Option I →₀ ℕ) ≤ Submodule.span ℂ {1} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, hl, rfl⟩
    rw [List.eq_nil_iff_forall_not_mem.2 fun i => List.count_eq_zero.1 (hl i)]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h3 h2)
  refine QuantumGroup.E_pow_ne_algebraMap (q := q) (R := R) hq.orderOf_pos.ne' none c ?_
  rw [← Algebra.algebraMap_eq_smul_one, ← Φ.commutes] at hc
  exact (congrArg Subtype.val (hΦ hc)).symm

variable (hq : ¬ IsOfFinOrder q)

include hq

/-- The algebra presented by the quantum Serre relations of the affine diagram embeds in the Borel
algebra, with the generators going to the `e_o`. -/
theorem exists_serre_algHom {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (h : IsNodeZeroPair C q e₀ f₀) :
    ∃ σ : RingQuot (Uq.SerreRel ℂ q (C.affineExtension hC hind)) →ₐ[ℂ] borel C q,
      Function.Injective σ ∧ ∀ o, σ (Uq.serreGen ℂ q _ o) = nodeE C q e₀ o := by
  have hq' : ∀ n : ℤ, q ^ n = 1 → n = 0 := fun n h => by
    by_contra hn
    exact hq (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hn, h⟩)
  obtain ⟨Φ, -, hE, -, -, -⟩ := Checks.QuantumAffine.Borel.exists_algEquiv_borel hC hind hq h
  obtain ⟨g, hg⟩ := ChevalleyLoop.exists_comp_ofUq (a := kacLabel C) hq'
    (Uq.ofRootLattice q (LatticeDatum.weightLattice (C.affineExtension hC hind)))
    (by rw [Uq.ofRootLattice_K, rootSum_kacLabel, Uq.K_zero])
  let Ψ := (Φ.toAlgHom.comp (ChevalleyLoop.ofUq (a := kacLabel C) hq')).comp
    (Uq.serreToE ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)))
  have hΨ : ∀ o, Ψ (Uq.serreGen ℂ q _ o) = nodeE C q e₀ o := fun o => by simp [Ψ, hE]
  have hmem : ∀ x, Ψ x ∈ borel C q := by
    have hle : Algebra.adjoin ℂ (Set.range (Uq.serreGen ℂ q (C.affineExtension hC hind))) ≤
        (borel C q).comap Ψ := Algebra.adjoin_le (by
      rintro _ ⟨o, rfl⟩
      exact (congrArg (· ∈ borel C q) (hΨ o)).mpr (nodeE C q e₀ o).2)
    rw [Uq.adjoin_range_serreGen] at hle
    exact fun x => hle Algebra.mem_top
  have hcomp : (g.comp Φ.symm.toAlgHom).comp Ψ =
      Uq.serreToE ℂ q (LatticeDatum.weightLattice (C.affineExtension hC hind)) := by
    refine AlgHom.ext_of_adjoin_eq_top (Uq.adjoin_range_serreGen ℂ q _) ?_
    rintro _ ⟨o, rfl⟩
    have h1 := DFunLike.congr_fun hg (Uq.E ℂ q _ o)
    simpa [Ψ] using h1
  refine ⟨Ψ.codRestrict _ hmem, fun x y hxy => ?_, fun o => Subtype.ext (hΨ o)⟩
  refine Uq.serreToE_injective ℂ q (LatticeDatum.weightLattice (C.affineExtension hC hind)) ?_
  rw [← hcomp]
  exact congrArg (g.comp Φ.symm.toAlgHom) (congrArg Subtype.val hxy)

/-- **The root components.** Let `C` be indecomposable of finite type and `q` no root of unity. Let
`R` be lattice data of the affine diagram on which the simple roots are linearly independent. The
positive part of the quantum group of `R` is isomorphic to the subalgebra of the Borel algebra
generated by the `e_o`, with `E_o` going to `e_o`, and the isomorphism takes the component
`Published.QuantumGroup.positiveComponent` of degree `β` to `GarsideBaxter.Transfer.raisingSpan`. -/
theorem exists_posPart_algHom {Λ : Type*} [AddCommGroup Λ]
    (R : LatticeDatum (C.affineExtension hC hind) Λ) (hR : LinearIndependent ℤ R.pairing)
    {e₀ : borel C q} {f₀ : QuantumLoop C q} (h : IsNodeZeroPair C q e₀ f₀) :
    ∃ Φ : Uq.posPart ℂ q R →ₐ[ℂ] borel C q, Function.Injective Φ ∧
      (∀ o, Φ ⟨Uq.E ℂ q R o, Algebra.subset_adjoin ⟨o, rfl⟩⟩ = nodeE C q e₀ o) ∧
      ∀ β : Option I →₀ ℕ, ((QuantumGroup.positiveComponent ℂ q R β).comap
        (Uq.posPart ℂ q R).val.toLinearMap).map Φ.toLinearMap = raisingSpan C q e₀ β := by
  obtain ⟨σ, hσ, hσE⟩ := exists_serre_algHom hC hind hq h
  let τ := AlgEquiv.ofInjective (Uq.serreToE ℂ q R) (Uq.serreToE_injective ℂ q R)
  have hle : Uq.posPart ℂ q R ≤ (Uq.serreToE ℂ q R).range := Algebra.adjoin_le (by
    rintro _ ⟨o, rfl⟩
    exact ⟨_, Uq.serreToE_serreGen ℂ q R o⟩)
  let Φ : Uq.posPart ℂ q R →ₐ[ℂ] borel C q :=
    σ.comp (τ.symm.toAlgHom.comp (Subalgebra.inclusion hle))
  have hE : ∀ o, Φ ⟨Uq.E ℂ q R o, Algebra.subset_adjoin ⟨o, rfl⟩⟩ = nodeE C q e₀ o := fun o => by
    refine Eq.trans (congrArg σ ?_) (hσE o)
    refine τ.symm_apply_eq.2 (Subtype.ext ?_)
    exact (Uq.serreToE_serreGen ℂ q R o).symm
  refine ⟨Φ, hσ.comp (τ.symm.injective.comp (Subalgebra.inclusion_injective hle)), hE, fun β => ?_⟩
  have hprod : ∀ l : List (Option I), ∃ hl : (l.map (Uq.E ℂ q R)).prod ∈ Uq.posPart ℂ q R,
      Φ ⟨_, hl⟩ = (l.map (nodeE C q e₀)).prod := fun l => by
    induction l with
    | nil => exact ⟨one_mem _, map_one Φ⟩
    | cons o l ih =>
      obtain ⟨hl, hΦ⟩ := ih
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← hE o, ← hΦ, ← map_mul]
      exact ⟨_, rfl⟩
  have hcount : ∀ l : List (Option I), (∀ o, l.count o = β o) ↔
      ∀ o, @List.count _ instBEqOfDecidableEq o l = β o := fun l => by
    rw [lawful_beq_subsingleton (instBEqOfDecidableEq (α := Option I)) Option.instBEq]
  rw [QuantumGroup.positiveComponent_eq_span hq hR]
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · have hle' : Submodule.span ℂ {x | ∃ l : List (Option I),
        (∀ o, @List.count _ instBEqOfDecidableEq o l = β o) ∧ x = (l.map (Uq.E ℂ q R)).prod} ≤
          ((raisingSpan C q e₀ β).comap Φ.toLinearMap).map
            (Uq.posPart ℂ q R).val.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨hm, hΦ⟩ := hprod l
      exact ⟨⟨_, hm⟩, Submodule.subset_span ⟨l, (hcount l).2 hl, hΦ⟩, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle' hx
    exact (Subtype.ext hyx : y = x) ▸ hy
  · rintro _ ⟨l, hl, rfl⟩
    obtain ⟨hm, hΦ⟩ := hprod l
    exact ⟨⟨_, hm⟩, Submodule.subset_span ⟨l, (hcount l).1 hl, rfl⟩, hΦ⟩

end Published.Links.PositiveComponent
