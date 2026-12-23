/-
The dimensions in the dichromatic invariant of the restriction along a morphism out of a
Drinfeld double.
-/
import Canon.Lemmas.HandleCalculus.TripletDichromatic.RepRibbon
import Canon.Hopf.FDRep.Restrict
import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.DoubleInvolutory
import Canon.Lemmas.Hopf.FDRepGroupAlgebra
import Canon.Lemmas.LinearAlgebra.CapelliTrace
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.QuantumInvariant.Dichromatic
import Mathlib.LinearAlgebra.Trace

/-!
# Dimensions for the restriction functor of a morphism `D(H) → K`

Let `H` and `K` be semisimple Hopf algebras over an algebraically closed field of characteristic
zero and `F` the restriction along a morphism `φ : D(H) → K`.

* `HandleCalculus.trace_mulLeft_eq_sum_simpleClass`: the trace of left multiplication is the sum
  over the simple representations of their dimension times their character.
* `HandleCalculus.finrank_unitHom_eq_trace`: the morphisms from the unit to a representation
  count the trace of the normalised integral.
* `HandleCalculus.kirbyDim_fdRep_eq_finrank`: `dim Ω_C = dim K`.
* `HandleCalculus.premodularDim_double_eq`: `dim Ω_D = (dim H)²`.
* `HandleCalculus.transparentDim_restrict`: `dim (FΩ_C)' = tr L_{φ e}` for the normalised
  integral `e` of the double.
* `HandleCalculus.twist_eq_id_of_mugerCenter_double`: transparent objects have trivial twist.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

namespace HandleCalculus

universe u

variable {k : Type u} [Field k]

section Algebra

variable {A : Type u} [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- Left multiplication on a product of matrix algebras has as trace the sum of the sizes times
the traces of the components. -/
theorem trace_mulLeft_pi_matrix {N : ℕ} {d : Fin N → ℕ}
    (y : ∀ j : Fin N, Matrix (Fin (d j)) (Fin (d j)) k) :
    LinearMap.trace k (∀ j : Fin N, Matrix (Fin (d j)) (Fin (d j)) k) (LinearMap.mulLeft k y) =
      ∑ j, (d j : k) * Matrix.trace (y j) := by
  classical
  let M : Fin N → Type u := fun j => Matrix (Fin (d j)) (Fin (d j)) k
  have hsum : LinearMap.mulLeft k y = ∑ j, LinearMap.single k M j ∘ₗ
      LinearMap.mulLeft k (y j) ∘ₗ (LinearMap.proj j : (∀ j, M j) →ₗ[k] M j) := by
    refine LinearMap.ext fun z => funext fun i => ?_
    simp [M, LinearMap.sum_apply, Finset.sum_apply]
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hproj : (LinearMap.proj j : (∀ j, M j) →ₗ[k] M j) ∘ₗ LinearMap.single k M j =
      LinearMap.id := LinearMap.proj_comp_single_same _ _ _
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, hproj, LinearMap.comp_id,
    trace_mulLeft_matrix, Fintype.card_fin]

/-- The trace of left multiplication on a semisimple algebra is the sum over the simple
representations of the dimension times the character. -/
theorem trace_mulLeft_eq_sum_simpleClass [IsAlgClosed k] [IsSemisimpleRing A]
    [Fintype (TensorCat.SimpleClass (Hopf.FDRep k A))] (x : A) :
    LinearMap.trace k A (LinearMap.mulLeft k x) =
      ∑ s : TensorCat.SimpleClass (Hopf.FDRep k A),
        (Module.finrank k s.out.V : k) * LinearMap.trace k s.out.V (s.out.ρ x) := by
  obtain ⟨N, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k A
  have hs := Hopf.FDRep.simple_block e fun j => (hd j).pos
  let F : Fin N → TensorCat.SimpleClass (Hopf.FDRep k A) := fun j =>
    @TensorCat.SimpleClass.mk _ _ _ (Hopf.FDRep.block e j) (hs j)
  have hF : Function.Bijective F := by
    refine ⟨fun i j h => ?_, fun s => ?_⟩
    · exact Hopf.FDRep.eq_of_iso_block e (fun j => (hd j).pos)
        ((@TensorCat.SimpleClass.mk_eq_mk_iff _ _ _ _ _ (hs i) (hs j)).1 h)
    · obtain ⟨j, hj⟩ := Hopf.FDRep.exists_iso_block_of_simple e (fun j => (hd j).pos) s.out
      refine ⟨j, ?_⟩
      rw [← TensorCat.SimpleClass.mk_out s]
      exact (@TensorCat.SimpleClass.mk_eq_mk_iff _ _ _ _ _ (hs j) _).2 (hj.map Iso.symm)
  have hconj : e.toLinearEquiv.conj (LinearMap.mulLeft k x) = LinearMap.mulLeft k (e x) := by
    refine LinearMap.ext fun z => ?_
    simp [LinearEquiv.conj_apply]
  rw [← LinearMap.trace_conj' (LinearMap.mulLeft k x) e.toLinearEquiv, hconj,
    trace_mulLeft_pi_matrix, ← (Equiv.ofBijective F hF).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨i⟩ := @TensorCat.SimpleClass.nonempty_out_mk_iso _ _ _ (Hopf.FDRep.block e j) (hs j)
  let g : (F j).out.V ≃ₗ[k] (Hopf.FDRep.block e j).V :=
    LinearEquiv.ofLinearMap i.hom.1 i.inv.1 (congrArg Subtype.val i.inv_hom_id)
      (congrArg Subtype.val i.hom_inv_id)
  have hg : g.conj ((F j).out.ρ x) = (Hopf.FDRep.block e j).ρ x := by
    refine LinearMap.ext fun v => ?_
    rw [LinearEquiv.conj_apply_apply]
    exact (i.hom.2.apply x (g.symm v)).trans (congrArg _ (g.apply_symm_apply v))
  rw [Equiv.ofBijective_apply, g.finrank_eq, Hopf.FDRep.finrank_block,
    ← LinearMap.trace_conj' ((F j).out.ρ x) g, hg]
  congr 1
  exact (Matrix.trace_toLin'_eq (e x j)).symm

end Algebra

section Hom

variable {A : Type u} [Ring A] [HopfAlgebra k A]

/-- The space of morphisms from the unit representation to `M` has the dimension of the image of
a left integral of counit `1`, which is its trace. -/
theorem finrank_unitHom_eq_trace {Λ : A} (hΛ : Hopf.IsLeftIntegral k Λ)
    (hε : Coalgebra.counit (R := k) Λ = 1) (M : Hopf.FDRep k A) :
    (Module.finrank k (𝟙_ (Hopf.FDRep k A) ⟶ M) : k) = LinearMap.trace k M.V (M.ρ Λ) := by
  let P : Module.End k M.V := M.ρ Λ
  have hmul : ∀ (a : A) (v : M.V),
      M.ρ a (P v) = Coalgebra.counit (R := k) a • P v := fun a v => by
    rw [← Module.End.mul_apply, ← map_mul, hΛ a, map_smul, LinearMap.smul_apply]
  have hP : LinearMap.IsProj (LinearMap.range P) P :=
    ⟨fun v => LinearMap.mem_range_self P v, by
      rintro _ ⟨v, rfl⟩
      rw [hmul, hε, one_smul]⟩
  rw [hP.trace]
  congr 1
  have hfix : ∀ f : 𝟙_ (Hopf.FDRep k A) ⟶ M, P (f.1 (1 : k)) = f.1 (1 : k) := fun f => by
    rw [show P (f.1 (1 : k)) = f.1 ((𝟙_ (Hopf.FDRep k A)).ρ Λ (1 : k)) from
      (f.2.apply Λ (1 : k)).symm, Hopf.FDRep.tensorUnit_ρ_apply, hε, one_mul]
  refine LinearEquiv.finrank_eq
    { toFun := fun f => ⟨f.1 (1 : k), f.1 (1 : k), hfix f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨LinearMap.toSpanSingleton k M.V v.1,
        Hopf.FDRep.mem_intertwiners fun a => LinearMap.ext fun (c : k) => ?_⟩
      left_inv := fun f => ?_
      right_inv := fun v => ?_ }
  · obtain ⟨w, hw⟩ := v.2
    change (Coalgebra.counit (R := k) a * c) • (v : M.V) = M.ρ a (c • (v : M.V))
    rw [map_smul, ← hw, hmul, smul_smul, mul_comm]
  · refine Hopf.FDRep.hom_ext (LinearMap.ext_ring ?_)
    exact one_smul k _
  · exact Subtype.ext (one_smul k _)

/-- A transparent representation of a factorizable Hopf algebra with trivial balancing is
acted on through the counit. -/
theorem apply_eq_counit_smul_of_mugerCenter [FiniteDimensional k A] {R : A ⊗[k] A}
    (hu : Hopf.IsRibbonElement k R (Hopf.drinfeldElement k R))
    (hfac : Hopf.IsFactorizable k R) {X : Hopf.FDRep k A}
    (hX : letI := Hopf.FDRep.ribbonBraiding hu
      TensorCat.mugerCenter (Hopf.FDRep k A) X) (a : A) :
    X.ρ a = Coalgebra.counit (R := k) a • LinearMap.id := by
  let := Hopf.FDRep.ribbonBraiding hu
  obtain ⟨f, hf⟩ := hfac.bijective.2 a
  have h1 := Hopf.FDRep.apply_drinfeldReshetikhin_of_transparent hu (𝟙_ (Hopf.FDRep k A))
    (by simp [TensorCat.Centralize]) f
  have h1' := LinearMap.congr_fun h1 (1 : k)
  have hε : Coalgebra.counit (R := k)
      (TensorProduct.rid k A (f.lTensor A (TensorProduct.comm k A A R * R))) = f 1 := by
    simpa [Hopf.FDRep.tensorUnit_ρ_apply] using h1'
  rw [← hf, hε]
  exact Hopf.FDRep.apply_drinfeldReshetikhin_of_transparent hu X
    (hX (Hopf.FDRep.regular k A) True.intro) f

/-- Restriction of representations along a morphism of algebras is additive and linear. -/
theorem restrict_additive_linear {B : Type u} [Ring B] [HopfAlgebra k B] (φ : A →ₐ[k] B) :
    (Hopf.FDRep.restrict φ).Additive ∧ (Hopf.FDRep.restrict φ).Linear k :=
  ⟨⟨fun {_ _ _ _} => rfl⟩, ⟨fun _ _ => rfl⟩⟩

end Hom

section Dimensions

variable [IsAlgClosed k] [CharZero k]

/-- The Kirby colour of the representations of a semisimple Hopf algebra `K` has dimension
`dim K`. -/
theorem kirbyDim_fdRep_eq_finrank {K : Type u} [Ring K] [HopfAlgebra k K] [FiniteDimensional k K]
    [IsSemisimpleRing K] (hg : Hopf.IsPivotalElem k (1 : K)) :
    letI : PivotalCategoryB (Hopf.FDRep k K) := Hopf.FDRep.pivotalCategory hg
    Dichromatic.kirbyDim k (Hopf.FDRep k K) = (Module.finrank k K : k) := by
  let : PivotalCategoryB (Hopf.FDRep k K) := Hopf.FDRep.pivotalCategory hg
  have : TensorCat.IsFusion k (Hopf.FDRep k K) := isFusion_fdRep
  have : Finite (TensorCat.SimpleClass (Hopf.FDRep k K)) :=
    TensorCat.SimpleClass.finite_of_isFiniteAbelian k (Hopf.FDRep k K)
  have := Fintype.ofFinite (TensorCat.SimpleClass (Hopf.FDRep k K))
  rw [Dichromatic.kirbyDim, finsum_eq_sum_of_fintype]
  simp only [Hopf.FDRep.scalarDim_one (Hopf.isInvolutory_of_isSemisimpleRing k K), ← Nat.cast_pow,
    ← Nat.cast_sum, Hopf.FDRep.sum_sq_finrank_simpleClass]

variable {H : Type u} [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]

/-- The double of a semisimple Hopf algebra is semisimple. -/
theorem isSemisimpleRing_double : IsSemisimpleRing (Hopf.DrinfeldDouble k H) :=
  Hopf.DrinfeldDouble.isSemisimpleRing_of_isInvolutory k H
    (Hopf.isInvolutory_of_isSemisimpleRing k H) (finrank_ne_zero k H)

/-- The representations of the double of `H` have dimension `(dim H)²`. -/
theorem premodularDim_double_eq
    (hv : Hopf.IsRibbonElement k (Hopf.DrinfeldDouble.rMatrix k H)
      (Hopf.drinfeldElement k (Hopf.DrinfeldDouble.rMatrix k H))) :
    letI : BraidedCategory (Hopf.FDRep k (Hopf.DrinfeldDouble k H)) :=
      (Hopf.FDRep.ribbonCategory hv).1.1
    TensorCat.premodularDim k (Hopf.FDRep.ribbonCategory hv).1.2 =
      (Module.finrank k H : k) ^ 2 := by
  have := isSemisimpleRing_double (k := k) (H := H)
  let : BraidedCategory (Hopf.FDRep k (Hopf.DrinfeldDouble k H)) :=
    (Hopf.FDRep.ribbonCategory hv).1.1
  rw [TensorCat.premodularDim, if_pos (isPremodular_ribbonTwist hv), TensorCat.premodularDimAux]
  exact (Hopf.FDRep.finsum_sq_ribbonScalarDim hv).trans
    (by rw [Hopf.DrinfeldDouble.finrank_eq_sq, Nat.cast_pow])

omit [IsAlgClosed k] [CharZero k] [IsSemisimpleRing H] in
/-- The twist of the Drinfeld element is the identity on the transparent representations of the
double. -/
theorem twist_eq_id_of_mugerCenter_double
    (hv : Hopf.IsRibbonElement k (Hopf.DrinfeldDouble.rMatrix k H)
      (Hopf.drinfeldElement k (Hopf.DrinfeldDouble.rMatrix k H)))
    {Y : Hopf.FDRep k (Hopf.DrinfeldDouble k H)}
    (hY : letI : BraidedCategory (Hopf.FDRep k (Hopf.DrinfeldDouble k H)) :=
        (Hopf.FDRep.ribbonCategory hv).1.1
      TensorCat.mugerCenter (Hopf.FDRep k (Hopf.DrinfeldDouble k H)) Y) :
    (Hopf.FDRep.ribbonCategory hv).1.2.hom.app Y = 𝟙 Y := by
  have hact := apply_eq_counit_smul_of_mugerCenter hv
    (Hopf.DrinfeldDouble.isFactorizable_rMatrix k H) hY
  have hone : Coalgebra.counit (R := k)
      (Ring.inverse (Hopf.drinfeldElement k (Hopf.DrinfeldDouble.rMatrix k H))) = 1 := by
    have h := congrArg (Coalgebra.counit (R := k)) (Ring.mul_inverse_cancel _ hv.isUnit_ribbon)
    rwa [Bialgebra.counit_mul, hv.counit_eq, one_mul, Bialgebra.counit_one] at h
  refine Hopf.FDRep.hom_ext ?_
  change Y.ρ _ = LinearMap.id
  rw [hact, hone, one_smul]

variable {K : Type u} [Ring K] [HopfAlgebra k K] [FiniteDimensional k K] [IsSemisimpleRing K]

/-- The transparent part of `FΩ_C`, for the restriction along `φ : D(H) → K`, has as dimension
the trace of left multiplication by the image of the normalised integral of the double. -/
theorem transparentDim_restrict (φ : Hopf.DrinfeldDouble k H →ₐc[k] K)
    (hv : Hopf.IsRibbonElement k (Hopf.DrinfeldDouble.rMatrix k H)
      (Hopf.drinfeldElement k (Hopf.DrinfeldDouble.rMatrix k H)))
    (hg : Hopf.IsPivotalElem k (1 : K)) {eD : Hopf.DrinfeldDouble k H}
    (hl : Hopf.IsLeftIntegral k eD) (hε : Coalgebra.counit (R := k) eD = 1) :
    letI : BraidedCategory (Hopf.FDRep k (Hopf.DrinfeldDouble k H)) :=
      (Hopf.FDRep.ribbonCategory hv).1.1
    letI : PivotalCategoryB (Hopf.FDRep k K) := Hopf.FDRep.pivotalCategory hg
    Dichromatic.transparentDim k (Hopf.FDRep.ribbonCategory hv).1.2
        (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble k H →ₐ[k] K)) =
      LinearMap.trace k K (LinearMap.mulLeft k (φ eD)) := by
  classical
  have := isSemisimpleRing_double (k := k) (H := H)
  let : BraidedCategory (Hopf.FDRep k (Hopf.DrinfeldDouble k H)) :=
    (Hopf.FDRep.ribbonCategory hv).1.1
  let : PivotalCategoryB (Hopf.FDRep k K) := Hopf.FDRep.pivotalCategory hg
  have : TensorCat.IsFusion k (Hopf.FDRep k (Hopf.DrinfeldDouble k H)) := isFusion_fdRep
  have : TensorCat.IsFusion k (Hopf.FDRep k K) := isFusion_fdRep
  have : Finite (TensorCat.SimpleClass (Hopf.FDRep k K)) :=
    TensorCat.SimpleClass.finite_of_isFiniteAbelian k (Hopf.FDRep k K)
  have := Fintype.ofFinite (TensorCat.SimpleClass (Hopf.FDRep k K))
  have : Simple (𝟙_ (Hopf.FDRep k (Hopf.DrinfeldDouble k H))) :=
    TensorCat.IsFusion.simple_unit k _
  have hfac := Hopf.DrinfeldDouble.isFactorizable_rMatrix k H
  let u₀ := TensorCat.SimpleClass.mk (𝟙_ (Hopf.FDRep k (Hopf.DrinfeldDouble k H)))
  obtain ⟨eu⟩ := TensorCat.SimpleClass.nonempty_out_mk_iso
    (𝟙_ (Hopf.FDRep k (Hopf.DrinfeldDouble k H)))
  have huT : TensorCat.mugerCenter (Hopf.FDRep k (Hopf.DrinfeldDouble k H)) u₀.out :=
    TensorCat.centralizer_of_retract ⟨eu.hom, eu.inv, eu.hom_inv_id⟩
      (TensorCat.centralizer_unit ⊤)
  rw [Dichromatic.transparentDim, finsum_eq_single _ u₀ fun a ha => ?_,
    Dichromatic.transparentPart, if_pos huT, Dichromatic.imageKirbyColour,
    finsum_eq_sum_of_fintype, trace_mulLeft_eq_sum_simpleClass]
  · have hdim : TensorCat.ribbonScalarDim k (Hopf.FDRep.ribbonCategory hv).1.2 u₀.out = 1 := by
      refine (Hopf.FDRep.ribbonScalarDim_eq_finrank hv u₀.out).trans ?_
      rw [Hopf.FDRep.finrank_eq_of_iso eu]
      exact_mod_cast congrArg (Nat.cast : ℕ → k) (Module.finrank_self k)
    rw [hdim, mul_one]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Hopf.FDRep.scalarDim_one (Hopf.isInvolutory_of_isSemisimpleRing k K),
      (Linear.homCongr k eu (Iso.refl _)).finrank_eq, finrank_unitHom_eq_trace hl hε]
    rfl
  · rw [Dichromatic.transparentPart, if_neg, zero_mul]
    intro hT
    have htriv := (TensorCat.hasTrivialMugerCenter_iff_forall_simple k).1
      (Hopf.FDRep.hasTrivialMugerCenter_of_isFactorizable hv hfac)
    obtain ⟨ea⟩ := htriv a.out inferInstance hT
    refine ha ?_
    rw [← TensorCat.SimpleClass.mk_out a]
    exact (TensorCat.SimpleClass.mk_eq_mk_iff _ _).2 ⟨ea⟩

end Dimensions

end HandleCalculus
