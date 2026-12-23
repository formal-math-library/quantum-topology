import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical
import Canon.Lemmas.LanglandsStatement.LocalSystems.DualConnection

/-!
# Duality for the de Rham cohomology of a bundle with connection

Let `L` be the lattice family of a bundle in its generic fibre `V`, let `M` be a lattice family
of `V ⊗ Ω` and let `∇` be a connection on `V` carrying `L` into `M`.  The top de Rham cohomology
is the cokernel of `∇` on first cohomology.  By Serre duality and the residue theorem its dual
consists of the horizontal functionals whose twist is regular on `M`; for the family `M` of
forms with values in `L` these are the horizontal regular functionals.

## Main definitions

* `CurveField.mapH1`: a linear map carrying one family into another, on first cohomology.
* `CurveField.twistFunctional`: a functional, as a map on forms with values in `V`.
* `CurveField.formLattice`: the forms with values in a family.
* `CurveField.horizontalRegular`: the horizontal regular functionals.

## Main results

* `CurveField.dualityPairing_comp_mapH1_eq_zero_iff`: horizontality.
* `CurveField.isLatticeFamily_formLattice`: the forms with values in a lattice family are one.
* `CurveField.bijective_horizontalPairing`: the duality.
-/

open scoped TensorProduct
open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V : Type*} [AddCommGroup V] [Module k V]
  {W : Type*} [AddCommGroup W] [Module k W]

section mapH1

variable {L : Place k K → Submodule k V} {M : Place k K → Submodule k W} {f : V →ₗ[k] W}

/-- A map carrying one family into another, on adeles. -/
def mapAdeles (hf : ∀ x, ∀ v ∈ L x, f v ∈ M x) : adeles L →ₗ[k] adeles M where
  toFun a := ⟨fun x => f (a.1 x), a.2.subset fun x hx h => hx (hf x _ h)⟩
  map_add' a b := Subtype.ext (funext fun x => map_add f (a.1 x) (b.1 x))
  map_smul' c a := Subtype.ext (funext fun x => map_smul f c (a.1 x))

/-- The values of the image of an adele. -/
@[simp]
theorem coe_mapAdeles (hf : ∀ x, ∀ v ∈ L x, f v ∈ M x) (a : adeles L) (x : Place k K) :
    (mapAdeles hf a : Place k K → W) x = f (a.1 x) :=
  rfl

/-- A map carrying one family into another, on first cohomology. -/
def mapH1 (hf : ∀ x, ∀ v ∈ L x, f v ∈ M x) : H1 L →ₗ[k] H1 M :=
  Submodule.mapQ _ _ (mapAdeles hf) fun a ha => by
    obtain ⟨b, hb, _, ⟨v, rfl⟩, hab⟩ := Submodule.mem_sup.1 ha
    refine Submodule.mem_sup.2 ⟨fun x => f (b x), mem_boundedAdeles.2 fun x => ?_, _, ⟨f v, rfl⟩,
      funext fun x => ?_⟩
    · exact hf x _ (mem_boundedAdeles.1 hb x)
    · rw [Submodule.subtype_apply] at hab ⊢
      rw [coe_mapAdeles, ← hab]
      simp

/-- The image of the class of an adele. -/
@[simp]
theorem mapH1_mk (hf : ∀ x, ∀ v ∈ L x, f v ∈ M x) (a : adeles L) :
    mapH1 hf (Submodule.Quotient.mk a) = Submodule.Quotient.mk (mapAdeles hf a) :=
  rfl

end mapH1

variable [Module K V] [IsScalarTower k K V]

/-- A functional on `V`, as a map from the forms with values in `V` to the forms. -/
noncomputable def twistFunctional : (V →ₗ[K] K) →ₗ[k] V ⊗[K] Ω[K⁄k] →ₗ[K] Ω[K⁄k] where
  toFun s := (TensorProduct.lid K Ω[K⁄k]).toLinearMap ∘ₗ s.rTensor Ω[K⁄k]
  map_add' s t := by rw [LinearMap.rTensor_add, LinearMap.comp_add]
  map_smul' c s := TensorProduct.ext' fun v ω => by simp [smul_assoc]

omit [Module k V] [IsScalarTower k K V] in
/-- The twist at a pure tensor. -/
@[simp]
theorem twistFunctional_tmul (s : V →ₗ[K] K) (v : V) (ω : Ω[K⁄k]) :
    twistFunctional (k := k) s (v ⊗ₜ ω) = s v • ω := by
  simp [twistFunctional]

/-- The forms with values in a family. -/
noncomputable def formLattice [IsAlgClosed k] [IsCurveField k K] (L : Place k K → Submodule k V)
    (x : Place k K) : Submodule k (V ⊗[K] Ω[K⁄k]) :=
  Submodule.span k {w | ∃ v ∈ L x, ∃ ω ∈ regularForms x, v ⊗ₜ ω = w}

/-- The regular functionals that are horizontal for a connection. -/
noncomputable def horizontalRegular (L : Place k K → Submodule k V)
    (conn : V →ₗ[k] V ⊗[K] Ω[K⁄k]) :
    Submodule k (V →ₗ[K] K) where
  carrier := {s | (∀ x, ∀ v ∈ L x, s v ∈ regular x) ∧
    ∀ v, twistFunctional s (conn v) = D k K (s v)}
  add_mem' ha hb := ⟨fun x v hv => add_mem (ha.1 x v hv) (hb.1 x v hv), fun v => by
    simp [ha.2 v, hb.2 v]⟩
  zero_mem' := ⟨fun x _ _ => zero_mem _, fun v => by simp⟩
  smul_mem' c s hs := ⟨fun x v hv => (regular x).smul_mem c (hs.1 x v hv), fun v => by
    simp [hs.2 v]⟩

variable [IsAlgClosed k] [IsCurveField k K] [CharZero k]
  {L : Place k K → Submodule k V} {M : Place k K → Submodule k (V ⊗[K] Ω[K⁄k])}
  {conn : V →ₗ[k] V ⊗[K] Ω[K⁄k]}

/-- **The transpose of the connection on first cohomology kills a functional exactly when it is
horizontal.** -/
theorem dualityPairing_comp_mapH1_eq_zero_iff
    (hconn : ∀ (f : K) (v : V), conn (f • v) = f • conn v + v ⊗ₜ D k K f)
    (hL : IsLatticeFamily L) (hM : IsLatticeFamily M) (hLM : ∀ x, ∀ v ∈ L x, conn v ∈ M x)
    (s : V →ₗ[K] K) (hs : twistFunctional s ∈ dualForms M) :
    dualityPairing hM ⟨_, hs⟩ ∘ₗ mapH1 hLM = 0 ↔
      ∀ v, twistFunctional s (conn v) = D k K (s v) := by
  obtain ⟨ψ, hψ⟩ := exists_dualConnection conn hconn s
  have key : ∀ a : adeles L,
      formPairing hM (twistFunctional s) (mapAdeles hLM a) = formPairing hL ψ a := fun a => by
    simp only [formPairing_apply, coe_mapAdeles]
    refine finsum_congr fun x => ?_
    rw [hψ, map_sub, placeResidue_D, sub_zero]
    rfl
  refine ⟨fun h v => ?_, fun h => Submodule.linearMap_qext _ (LinearMap.ext fun a => ?_)⟩
  · have h0 : ψ v = 0 := residuePairing_injective <| LinearMap.ext fun a => by
      rw [← formPairing_smulAdele hL, ← key, map_zero, LinearMap.zero_apply]
      exact LinearMap.congr_fun h (Submodule.Quotient.mk (smulAdele hL v a))
    exact sub_eq_zero.1 ((hψ v).symm.trans h0)
  · change formPairing hM (twistFunctional s) (mapAdeles hLM a) = 0
    simp only [formPairing_apply, coe_mapAdeles, h, placeResidue_D, finsum_zero]

omit [IsAlgClosed k] [Module k V] [IsScalarTower k K V] in
/-- A basis of `V` and a nonzero form give a basis of the forms with values in `V`. -/
theorem exists_formBasis (b : Basis (Fin (finrank K V)) K V) {η : Ω[K⁄k]} (hη : η ≠ 0) :
    ∃ (b' : Basis (Fin (finrank K (V ⊗[K] Ω[K⁄k]))) K (V ⊗[K] Ω[K⁄k]))
      (e : Fin (finrank K (V ⊗[K] Ω[K⁄k])) ≃ Fin (finrank K V)), ∀ i, b' i = b (e i) ⊗ₜ η := by
  let c : Basis Unit K Ω[K⁄k] := Basis.mk (v := fun _ : Unit => η)
    (LinearIndependent.of_subsingleton () hη) fun ω _ => by
      obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero hη ω
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  let b₀ := (b.tensorProduct c).reindex (Equiv.prodPUnit _)
  let e := finCongr ((finrank_eq_card_basis b₀).trans (Fintype.card_fin _))
  exact ⟨b₀.reindex e.symm, e, fun i => by simp [b₀, c]⟩

/-- The forms with values in the lattice of a basis are the lattice of its products with a form
generating the regular forms. -/
theorem formLattice_eq_basisLattice {ι ι' : Type*} [Fintype ι] [Fintype ι'] (b : Basis ι K V)
    (x : Place k K) (hx : L x = basisLattice b x) {η : Ω[K⁄k]} (hη : η ≠ 0)
    (hreg : ∀ f : K, f • η ∈ regularForms x ↔ f ∈ x.ring)
    (b' : Basis ι' K (V ⊗[K] Ω[K⁄k])) (e : ι' ≃ ι) (hb' : ∀ i, b' i = b (e i) ⊗ₜ η) :
    formLattice L x = basisLattice b' x := by
  refine le_antisymm (Submodule.span_le.2 ?_) (basisLattice_le b' x ?_ fun i => ?_)
  · rintro _ ⟨v, hv, ω, hω, rfl⟩
    obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero hη ω
    rw [← b.sum_repr v, TensorProduct.sum_tmul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul, ← e.apply_symm_apply i,
      ← hb']
    exact smul_mem_basisLattice b'
      (mul_mem (mem_basisLattice.1 (hx ▸ hv) _) ((hreg f).1 hω)) (self_mem_basisLattice b' x _)
  · intro f hf w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, hv, ω, hω, rfl⟩ := hw
      exact Submodule.subset_span
        ⟨v, hv, f • ω, smul_mem_regularForms hf hω, by rw [TensorProduct.tmul_smul]⟩
    | zero => simp
    | add u w _ _ hu hw => rw [smul_add]; exact add_mem hu hw
    | smul c w _ hw => rw [smul_comm]; exact Submodule.smul_mem _ c hw
  · rw [hb']
    refine Submodule.subset_span ⟨_, hx ▸ self_mem_basisLattice b x _, η, ?_, rfl⟩
    rw [← one_smul K η]
    exact (hreg 1).2 (one_mem x.ring)

/-- **The forms with values in a lattice family are a lattice family.** -/
theorem isLatticeFamily_formLattice (hL : IsLatticeFamily L) :
    IsLatticeFamily (formLattice L) := by
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hL.exists_basis x
    obtain ⟨π, -, hπ⟩ := exists_ord_eq_one x
    have hη := D_ne_zero_of_ord_eq_one x hπ
    obtain ⟨b', e, he⟩ := exists_formBasis b hη
    exact ⟨b',
      formLattice_eq_basisLattice b x hb hη (smul_D_mem_regularForms_iff x hπ) b' e he⟩
  · obtain ⟨b, hb⟩ := hL.exists_generic
    obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
    obtain ⟨x₀, -⟩ := exists_notMem_ring (K := K) ht
    obtain ⟨π, -, hπ⟩ := exists_ord_eq_one x₀
    have hη := D_ne_zero_of_ord_eq_one x₀ hπ
    obtain ⟨b', e, he⟩ := exists_formBasis b hη
    refine ⟨b', (hb.union (finite_setOf_formOrder_ne_zero (D k K π))).subset fun x hx => ?_⟩
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    refine hx (formLattice_eq_basisLattice b x h.1 hη (fun f => ?_) b' e he)
    rw [smul_mem_regularForms_iff x hη, h.2, neg_zero, ordGE_zero, mem_regular]

omit [CharZero k] [Module k V] [IsScalarTower k K V] in
/-- Twisting is injective. -/
theorem twistFunctional_injective :
    Function.Injective (twistFunctional : (V →ₗ[K] K) →ₗ[k] _) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs => LinearMap.ext fun v => ?_
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨x₀, -⟩ := exists_notMem_ring (K := K) ht
  obtain ⟨π, -, hπ⟩ := exists_ord_eq_one x₀
  simpa [D_ne_zero_of_ord_eq_one x₀ hπ] using LinearMap.congr_fun hs (v ⊗ₜ D k K π)

omit [Module k V] [IsScalarTower k K V] in
/-- Every map from the forms with values in `V` to the forms is a twisted functional. -/
theorem exists_twistFunctional_eq (φ : V ⊗[K] Ω[K⁄k] →ₗ[K] Ω[K⁄k]) :
    ∃ s : V →ₗ[K] K, twistFunctional s = φ := by
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨x₀, -⟩ := exists_notMem_ring (K := K) ht
  obtain ⟨π, -, hπ⟩ := exists_ord_eq_one x₀
  have hη := D_ne_zero_of_ord_eq_one x₀ hπ
  choose f hf using fun v : V => exists_smul_eq_of_ne_zero hη (φ (v ⊗ₜ D k K π))
  refine ⟨{ toFun := f, map_add' := fun v w => ?_, map_smul' := fun c v => ?_ },
    TensorProduct.ext' fun v ω => ?_⟩
  · exact smul_left_injective K hη
      (by simp only [add_smul, hf, TensorProduct.add_tmul, map_add])
  · exact smul_left_injective K hη (by
      simp only [RingHom.id_apply, smul_eq_mul, mul_smul, hf, ← TensorProduct.smul_tmul', map_smul])
  · obtain ⟨g, rfl⟩ := exists_smul_eq_of_ne_zero hη ω
    rw [twistFunctional_tmul, TensorProduct.tmul_smul, map_smul, ← hf v]
    exact smul_comm _ g _

omit [CharZero k] in
/-- A twisted functional is regular on the forms with values in a family exactly when the
functional is regular on the family. -/
theorem twistFunctional_mem_dualForms_iff (s : V →ₗ[K] K) :
    twistFunctional s ∈ dualForms (formLattice L) ↔ ∀ x, ∀ v ∈ L x, s v ∈ regular x := by
  refine ⟨fun h x v hv => ?_, fun h x w hw => ?_⟩
  · obtain ⟨π, -, hπ⟩ := exists_ord_eq_one x
    refine mem_regular.2 ((smul_D_mem_regularForms_iff x hπ _).1 ?_)
    rw [← twistFunctional_tmul (k := k)]
    exact h x _ (Submodule.subset_span
      ⟨v, hv, _, D_mem_regularForms (mem_ring_of_ord_nonneg x (by omega)), rfl⟩)
  · induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, hv, ω, hω, rfl⟩ := hw
      rw [twistFunctional_tmul]
      exact smul_mem_regularForms (mem_regular.1 (h x v hv)) hω
    | zero => simp
    | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
    | smul c w _ hw => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c hw

/-- A horizontal regular functional, as a section of the family dual to the forms. -/
noncomputable def horizontalTwist : horizontalRegular L conn →ₗ[k] dualForms (formLattice L) :=
  (twistFunctional ∘ₗ (horizontalRegular L conn).subtype).codRestrict _ fun s =>
    (twistFunctional_mem_dualForms_iff s.1).2 s.2.1

/-- The pairing of horizontal regular functionals with top de Rham cohomology. -/
noncomputable def horizontalPairing
    (hconn : ∀ (f : K) (v : V), conn (f • v) = f • conn v + v ⊗ₜ D k K f)
    (hL : IsLatticeFamily L) (hLM : ∀ x, ∀ v ∈ L x, conn v ∈ formLattice L x) :
    horizontalRegular L conn →ₗ[k] Dual k (H1 (formLattice L) ⧸ (mapH1 hLM).range) where
  toFun s := Submodule.liftQ _
    (dualityPairing (isLatticeFamily_formLattice hL) (horizontalTwist s))
    (LinearMap.range_le_ker_iff.2
      ((dualityPairing_comp_mapH1_eq_zero_iff hconn hL _ hLM s.1 _).2 s.2.2))
  map_add' s t := Submodule.linearMap_qext _ (LinearMap.ext fun a => by simp)
  map_smul' c s := Submodule.linearMap_qext _ (LinearMap.ext fun a => by simp)

/-- **The dual of top de Rham cohomology consists of the horizontal regular functionals.** -/
theorem bijective_horizontalPairing
    (hconn : ∀ (f : K) (v : V), conn (f • v) = f • conn v + v ⊗ₜ D k K f)
    (hL : IsLatticeFamily L) (hLM : ∀ x, ∀ v ∈ L x, conn v ∈ formLattice L x) :
    Function.Bijective (horizontalPairing hconn hL hLM) := by
  have hM := isLatticeFamily_formLattice hL
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs => Subtype.ext ?_, fun μ => ?_⟩
  · refine twistFunctional_injective (k := k) ?_
    rw [ZeroMemClass.coe_zero, map_zero]
    refine congrArg Subtype.val ((bijective_dualityPairing hM).1
      (a₁ := ⟨_, (twistFunctional_mem_dualForms_iff s.1).2 s.2.1⟩) (a₂ := 0) ?_)
    rw [map_zero]
    exact LinearMap.ext fun c => LinearMap.congr_fun hs (Submodule.Quotient.mk c)
  · obtain ⟨⟨φ, hφ⟩, he⟩ := (bijective_dualityPairing hM).2 (μ ∘ₗ Submodule.mkQ _)
    obtain ⟨s, rfl⟩ := exists_twistFunctional_eq φ
    refine ⟨⟨s, (twistFunctional_mem_dualForms_iff s).1 hφ,
      (dualityPairing_comp_mapH1_eq_zero_iff hconn hL hM hLM s hφ).1 ?_⟩,
      Submodule.linearMap_qext _ he⟩
    rw [he]
    exact LinearMap.ext fun c => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ c), map_zero,
        LinearMap.zero_apply]

end CurveField
