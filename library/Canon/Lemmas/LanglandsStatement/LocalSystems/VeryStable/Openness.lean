/-
To have no nilpotent Higgs fields is an open condition.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.ConnectionSpace
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.NilpotentFamily

/-!
# To have no nilpotent Higgs fields is an open condition

The Higgs fields of the members of a family of torsors on a curve are the combinations of finitely
many elements over the parameters that solve linear equations. The coefficients of those that are
nilpotent and not zero are points of a scheme of finite type over the parameters. If it has no point
over the generic member then it lies over a proper closed subset.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_forall_hasNoNilpotentHiggs`: if a member over an
  algebraically closed field that contains the parameters has no nilpotent Higgs fields then almost
  all members have none.
-/

noncomputable section

open TensorProduct Module
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact adjointComodule antipode)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- An algebra of finite type over a field has a point over every algebraically closed extension. -/
private theorem Algebra.FiniteType.nonempty_algHom (F A K : Type*) [Field F] [CommRing A]
    [Nontrivial A] [Algebra F A] [Algebra.FiniteType F A] [Field K] [IsAlgClosed K] [Algebra F K] :
    Nonempty (A →ₐ[F] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing F (A ⧸ m)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ F m)⟩

/-- An algebra of finite type that contains a domain has a point over every algebraically closed
field that contains the domain. -/
theorem Algebra.FiniteType.exists_ringHom_comp_eq {B N K : Type*} [CommRing B] [IsDomain B]
    [CommRing N] [Algebra B N] [Algebra.FiniteType B N] [Field K] [IsAlgClosed K] {φ : B →+* K}
    (hφ : Function.Injective φ) (hN : Function.Injective (algebraMap B N)) :
    ∃ χ : N →+* K, χ.comp (algebraMap B N) = φ := by
  let : Algebra B K := φ.toAlgebra
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).2 hφ
  let : Algebra (FractionRing B) K := FractionRing.liftAlgebra B K
  have : IsScalarTower B (FractionRing B) K := FractionRing.isScalarTower_liftAlgebra B K
  have : Nontrivial (FractionRing B ⊗[B] N) :=
    ((Module.Flat.lTensor_preserves_injective_linearMap (M := FractionRing B)
      (Algebra.linearMap B N) hN).comp (_root_.TensorProduct.rid B _).symm.injective).nontrivial
  obtain ⟨e⟩ := Algebra.FiniteType.nonempty_algHom (FractionRing B) (FractionRing B ⊗[B] N) K
  let χ := (e.restrictScalars B).comp (Algebra.TensorProduct.includeRight (A := FractionRing B))
  exact ⟨χ, χ.comp_algebraMap⟩

/-- Coordinates detect whether a combination is zero in an extension of scalars. -/
theorem LinearEquiv.sum_tmul_eq_zero_iff {R S N N' : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module S N'] (e : S ⊗[R] N ≃ₗ[S] N')
    {m q : ℕ}
    {f : (Fin m → R) →ₗ[R] N} {s : N →ₗ[R] Fin m → R} (hs : f ∘ₗ s = LinearMap.id) (t : Fin q → S)
    (y : Fin q → N) :
    ∑ j, e (t j ⊗ₜ y j) = 0 ↔ ∀ i, ∑ j, t j * algebraMap R S (s (y j) i) = 0 := by
  have h2 (i) : TensorProduct.piScalarRight R S S (Fin m) (s.baseChange S (∑ j, t j ⊗ₜ y j)) i =
      ∑ j, t j * algebraMap R S (s (y j) i) := by
    simp [Algebra.smul_def, mul_comm]
  have h3 : Function.Injective (s.baseChange S) := Function.LeftInverse.injective
    (g := f.baseChange S) fun z ↦ by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hs, LinearMap.baseChange_id,
        LinearMap.id_apply]
  rw [← map_sum, e.map_eq_zero_iff, ← _root_.map_eq_zero_iff _ h3,
    ← (TensorProduct.piScalarRight R S S (Fin m)).map_eq_zero_iff, funext_iff]
  simp only [h2, Pi.zero_apply]

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

section Rows

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'} {n : ℕ} {c : Fin n → Fin n → H} {m : ℕ}
  [Algebra R R'] [IsScalarTower k R R'] {g : C.Aˣ} {a : ℕ} {ψ : (Fin a → R) →ₗ[R] T.P.rows c}

/-- Coordinates detect whether a combination of elements of the kernel is zero after a change of
parameters. -/
theorem Hom.sum_baseSMul_eq_zero_iff (h : Hom (IsScalarTower.toAlgHom k R R') T T')
    (hc : FDComod.IsComatrix (k := k) c) (hψ : Function.Surjective ((T.scaledCech c g).coprod ψ))
    {s : LinearMap.ker ((T.scaledCech c g).coprod ψ) →ₗ[R] Fin m → R}
    {f : (Fin m → R) →ₗ[R] LinearMap.ker ((T.scaledCech c g).coprod ψ)}
    (hs : f ∘ₗ s = LinearMap.id) {q : ℕ} (y : Fin q → LinearMap.ker ((T.scaledCech c g).coprod ψ))
    (t : Fin q → R') :
    (∑ j, T'.baseSMul c (t j) (h.mapPair (y j).1.1) = 0 ∧
        ∀ l, ∑ j, t j * algebraMap R R' ((y j).1.2 l) = 0) ↔
      ∀ i, ∑ j, t j * algebraMap R R' (s (y j) i) = 0 := by
  obtain ⟨e, he⟩ := h.exists_scaledKerEquiv (g := g) hc hψ
  have h1 := (AddSubmonoidClass.coe_finsetSum _ _).trans
    (Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ he (t j) (y j))
  have h2 := (congrArg Prod.fst h1).trans Prod.fst_sum
  have h3 (l) := (congrFun ((congrArg Prod.snd h1).trans Prod.snd_sum) l).trans
    (Finset.sum_apply _ _ _)
  refine Iff.trans ⟨fun h4 ↦ ?_, fun h4 ↦ ⟨?_, fun l ↦ ?_⟩⟩ (e.sum_tmul_eq_zero_iff hs t y)
  · exact Subtype.ext (Prod.ext (h2.trans h4.1) (funext fun l ↦ (h3 l).trans (h4.2 l)))
  · exact h2.symm.trans (congrArg (fun z ↦ z.1.1) h4)
  · exact (h3 l).symm.trans (congrArg (fun z ↦ z.1.2 l) h4)

end Rows

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing B] [Algebra k B] {C : TwoChartCurve k} {TB : TwoChartTorsor H C B} {n : ℕ}
  {d : Fin n → Fin n → H} {b : Basis (Fin n) k (PointDerivation k H)} {E : C.CoordinateFields}
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} {a m q : ℕ}
  {ψ : (Fin a → B) →ₗ[B] TB.P.rows fun i l ↦ antipode k (d l i)}
  {y : Fin q → LinearMap.ker ((TB.scaledCech (fun i l ↦ antipode k (d l i)) E.g).coprod ψ)}
  {s : LinearMap.ker ((TB.scaledCech (fun i l ↦ antipode k (d l i)) E.g).coprod ψ) →ₗ[B] Fin m → B}

variable (hb y s) in
/-- A nilpotent Higgs field on a member of a family as a combination of the elements `y` with
coefficients `t`. The numbers `z` show that it is not zero. -/
private structure IsNilpotentPoint {L : Type u} [Field L] [Algebra k L] {x : B →ₐ[k] L}
    {TL : TwoChartTorsor H C L} (hL : Hom x TB TL) (t : Fin q → L) (z : Fin m → L) : Prop where
  sum_eq_zero (l : Fin a) : ∑ j, t j * x ((y j).1.2 l) = 0
  sum_eq_one : ∑ i, z i * ∑ j, t j * x (s (y j) i) = 1
  isNilpotentRow : TL.P₁.IsNilpotentRow hb
    (∑ j, TL.baseSMul (fun i l ↦ antipode k (d l i)) (t j) (hL.mapPair (y j).1.1)).2

/-- If the generic member has no nilpotent Higgs fields then those of the other members are on a
proper closed subset. -/
private theorem exists_forall_isNilpotentPoint [IsAlgClosed k] [IsDomain B] {K : Type u} [Field K]
    [IsAlgClosed K] [Algebra k K] {φ : B →ₐ[k] K} (hφ : Function.Injective φ)
    {TK : TwoChartTorsor H C K} (hK : Hom φ TB TK) (h : TK.HasNoNilpotentHiggs E hb)
    (hψ : Function.Surjective ((TB.scaledCech (fun i l ↦ antipode k (d l i)) E.g).coprod ψ))
    {f : (Fin m → B) →ₗ[B]
      LinearMap.ker ((TB.scaledCech (fun i l ↦ antipode k (d l i)) E.g).coprod ψ)}
    (hs : f ∘ₗ s = LinearMap.id) :
    ∃ g : B, g ≠ 0 ∧ ∀ (L : Type u) [Field L] [Algebra k L] (x : B →ₐ[k] L)
      (TL : TwoChartTorsor H C L) (hL : Hom x TB TL) (t : Fin q → L) (z : Fin m → L),
      IsNilpotentPoint hb y s hL t z → x g = 0 := by
  have hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i) :=
    (FDComod.isComatrix_of_coact (M := adjointComodule k H) hb).transpose_antipode
  let S := MvPolynomial (Fin q ⊕ Fin m) B
  let I : Ideal S := sInf {J | ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (F : S →ₐ[k] L)
    (TL : TwoChartTorsor H C L) (hL : Hom (F.comp (IsScalarTower.toAlgHom k B S)) TB TL),
    IsNilpotentPoint hb y s hL (fun j ↦ F (.X (.inl j))) (fun i ↦ F (.X (.inr i))) ∧
      J = RingHom.ker F}
  have hI (p : S) (hp : ∀ (L : Type u) [Field L] [Algebra k L] (F : S →ₐ[k] L)
      (TL : TwoChartTorsor H C L) (hL : Hom (F.comp (IsScalarTower.toAlgHom k B S)) TB TL),
      IsNilpotentPoint hb y s hL (fun j ↦ F (.X (.inl j))) (fun i ↦ F (.X (.inr i))) → F p = 0) :
      Ideal.Quotient.mk I p = 0 := by
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Submodule.mem_sInf.2 ?_)
    rintro _ ⟨L, _, _, F, TL, hL, h1, rfl⟩
    exact hp L F TL hL h1
  by_contra! hg
  have hN : Function.Injective (algebraMap B (S ⧸ I)) :=
    (injective_iff_map_eq_zero _).2 fun g h0 ↦ by
      by_contra hg0
      obtain ⟨L, _, _, x, TL, hL, t, z, h1, hx⟩ := hg g hg0
      obtain ⟨F, rfl, rfl, rfl⟩ : ∃ F : S →ₐ[k] L, F.comp (IsScalarTower.toAlgHom k B S) = x ∧
          (fun j ↦ F (.X (.inl j))) = t ∧ (fun i ↦ F (.X (.inr i))) = z := by
        let : Algebra B L := x.toRingHom.toAlgebra
        have : IsScalarTower k B L := .of_algHom x
        exact ⟨(MvPolynomial.aeval (Sum.elim t z)).restrictScalars k,
          AlgHom.ext fun r ↦ MvPolynomial.aeval_C _ r, funext fun j ↦ MvPolynomial.aeval_X _ _,
          funext fun i ↦ MvPolynomial.aeval_X _ _⟩
      exact hx (Submodule.mem_sInf.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0) _
        ⟨L, _, _, F, TL, hL, h1, rfl⟩)
  obtain ⟨χ₀, hχ₀⟩ := Algebra.FiniteType.exists_ringHom_comp_eq (φ := φ.toRingHom) hφ hN
  let χ : S ⧸ I →ₐ[k] K := { χ₀ with
    commutes' := fun r ↦ (DFunLike.congr_fun hχ₀ (algebraMap k B r)).trans (φ.commutes r) }
  obtain ⟨TN, ⟨hTN⟩⟩ := TB.exists_hom (IsScalarTower.toAlgHom k B (S ⧸ I))
  let t : Fin q → S ⧸ I := fun j ↦ Ideal.Quotient.mk I (.X (.inl j))
  let v := ∑ j, TN.baseSMul (fun i l ↦ antipode k (d l i)) (t j) (hTN.mapPair (y j).1.1)
  have hv : TN.P₁.IsNilpotentRow hb v.2 := AffineTorsor.isNilpotentRow_of_forall fun r hr ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine hI p fun L _ _ F TL hL h1 ↦ ?_
    let χ' : S ⧸ I →ₐ[k] L := Ideal.Quotient.liftₐ I F fun p hp ↦
      Submodule.mem_sInf.1 hp _ ⟨L, _, _, F, TL, hL, h1, rfl⟩
    obtain ⟨e, he⟩ := hTN.exists_factor (χ := χ') (χ' := F.comp (IsScalarTower.toAlgHom k B S))
      (AlgHom.ext fun _ ↦ rfl) hL
    have h2 := congrArg Prod.snd (Hom.mapPair_sum_baseSMul e he t fun j ↦ (y j).1.1)
    exact hr (x := χ') e.hom₁ C.isDomain₁ (Eq.mpr (congrArg (TL.P₁.IsNilpotentRow hb) h2)
      h1.isNilpotentRow)
  have h0 (l) : ∑ j, t j * algebraMap B (S ⧸ I) ((y j).1.2 l) = 0 := by
    refine .trans ?_ (hI (∑ j, .X (.inl j) * .C ((y j).1.2 l)) fun L _ _ F TL hL h1 ↦ ?_)
    · rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (map_mul _ _ _).symm
    · rw [map_sum]
      exact (Finset.sum_congr rfl fun j _ ↦ map_mul _ _ _).trans (h1.sum_eq_zero l)
  have h1 : ∑ i, Ideal.Quotient.mk I (.X (.inr i)) * ∑ j, t j * algebraMap B (S ⧸ I) (s (y j) i) =
      1 := by
    refine sub_eq_zero.1 (.trans ?_ (hI (∑ i, .X (.inr i) * ∑ j, .X (.inl j) * .C (s (y j) i) - 1)
      fun L _ _ F TL hL h1 ↦ ?_))
    · simp only [map_sub, map_sum, map_mul, map_one]
      rfl
    · simp only [map_sub, map_sum, map_mul, map_one]
      exact sub_eq_zero.2 h1.sum_eq_one
  obtain ⟨e, he⟩ := hTN.exists_factor (χ := χ) (χ' := φ)
    (AlgHom.ext fun r ↦ (DFunLike.congr_fun hχ₀ r).symm) hK
  have h2 := Hom.mapPair_sum_baseSMul e he t fun j ↦ (y j).1.1
  let : Algebra B K := φ.toRingHom.toAlgebra
  have : IsScalarTower k B K := .of_algHom φ
  have hχ (r : B) : χ (algebraMap B (S ⧸ I) r) = algebraMap B K r := DFunLike.congr_fun hχ₀ r
  have h3 (l) : ∑ j, χ (t j) * algebraMap B K ((y j).1.2 l) = 0 := by
    simpa only [map_sum, map_mul, hχ, map_zero] using congrArg χ (h0 l)
  have h4 := Hom.coprod_sum_baseSMul (T := TB) (T' := TK) hK y (χ ∘ t)
  rw [show (fun l ↦ ∑ j, (χ ∘ t) j * algebraMap B K ((y j).1.2 l)) = 0 from funext h3, map_zero,
    add_zero] at h4
  have h5 := (Hom.sum_baseSMul_eq_zero_iff (T := TB) (T' := TK) hK hc hψ hs y (χ ∘ t)).1
    ⟨h2.symm.trans (h (e.mapPair v) ((congrArg _ h2).trans h4) (hv.mapRows e.hom₁)), h3⟩
  have h6 := congrArg χ h1
  simp only [map_sum, map_mul, hχ, map_one] at h6
  exact zero_ne_one ((Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ (h5 i)).symm.trans h6)

/-- **To have no nilpotent Higgs fields is an open condition.** -/
theorem exists_forall_hasNoNilpotentHiggs [IsAlgClosed k] [IsDomain B] {K : Type u} [Field K]
    [IsAlgClosed K] [Algebra k K] {φ : B →ₐ[k] K} (hφ : Function.Injective φ)
    {TK : TwoChartTorsor H C K} (hK : Hom φ TB TK) (h : TK.HasNoNilpotentHiggs E hb) :
    ∃ g : B, g ≠ 0 ∧ ∀ {L : Type u} [Field L] [Algebra k L] {x : B →ₐ[k] L}
      {TL : TwoChartTorsor H C L}, x g ≠ 0 → Hom x TB TL → TL.HasNoNilpotentHiggs E hb := by
  classical
  have hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i) :=
    (FDComod.isComatrix_of_coact (M := adjointComodule k H) hb).transpose_antipode
  obtain ⟨a, ψ, hψ, _, _⟩ := TB.exists_scaledCech_model E.g hc
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' B
    (LinearMap.ker ((TB.scaledCech (fun i l ↦ antipode k (d l i)) E.g).coprod ψ))
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  obtain ⟨g, hg₀, hg⟩ := exists_forall_isNilpotentPoint (y := fun j ↦ f (Pi.single j 1)) hφ hK h hψ
    hs
  refine ⟨g, hg₀, fun {L} _ _ x TL hx hL v hv hn ↦ ?_⟩
  let : Algebra B L := x.toRingHom.toAlgebra
  have : IsScalarTower k B L := .of_algHom x
  obtain ⟨t, rfl, ht⟩ := Hom.exists_eq_sum_baseSMul (T := TB) (T' := TL) hL hc hψ hf (x := v)
    (w := 0) (by rw [hv, map_zero, add_zero])
  by_contra h0
  obtain ⟨i, hi⟩ : ∃ i, ∑ j, t j * algebraMap B L (s (f (Pi.single j 1)) i) ≠ 0 := by
    by_contra! h1
    exact h0 ((Hom.sum_baseSMul_eq_zero_iff (T := TB) (T' := TL) hL hc hψ hs _ t).2 h1).1
  refine hx (hg L x TL hL t (Pi.single i (∑ j, t j * algebraMap B L (s (f (Pi.single j 1)) i))⁻¹)
    ⟨fun l ↦ (congrFun ht l).symm, ?_, hn⟩)
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul]) (by simp),
    Pi.single_eq_same]
  exact inv_mul_cancel₀ hi

end ClassicalLanglands.BunG.TwoChartTorsor
