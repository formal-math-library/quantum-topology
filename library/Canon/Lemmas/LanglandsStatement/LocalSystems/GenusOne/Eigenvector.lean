import Canon.Lemmas.AffineGroup.Torsor.HomInjective
import Canon.Lemmas.AffineGroup.Torsor.SemiInvariants
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Along
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.OrbitChart
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.CentralFrame
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.CentralPart
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.Connection
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.ConstantSections
import Canon.Lemmas.RingTheory.Derivation.Simple
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.NegativeTwist

/-!
# Eigenvectors from sections of the adjoint bundle

Let a torsor on a curve with a global field without zeros have a connection whose derivation on the
first chart is simple. The field acts on the global sections of associated bundles, and an
eigenvector is a function without zeros times a constant vector. So if an adjoint bundle of a
reductive group has more sections than the centre of the Lie algebra, the structure group has an
eigenvector in the Lie algebra which is not central, and it is fixed or nilpotent.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.coordinates`: global sections on the first chart.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.mem_range_algebraMap_of_eq`: global functions are
  constant.
* `HopfAlgebra.mem_nilpotentCone_of_lTensor_eq`: eigenvectors whose character has infinite order.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_eigensection`: eigenvectors among the sections.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_eigenvector`: **eigenvectors in the Lie algebra**.
-/

noncomputable section

open TensorProduct Module Polynomial WithConv
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact adjointComodule antipode IsReductive
  nilpotentCone)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- A map under which a subspace is stable has an eigenvector there in the kernel of every map with
smaller image. -/
theorem LinearMap.exists_eigenvector_of_finrank_lt {k X Y : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] {N : Submodule k X}
    [Module.Finite k N] {φ : X →ₗ[k] Y} {Y₀ : Submodule k Y} [Module.Finite k Y₀]
    (hφ : ∀ x ∈ N, φ x ∈ Y₀) (h : finrank k Y₀ < finrank k N) {T : End k X}
    (hT : ∀ x ∈ N, φ x = 0 → T x ∈ N ∧ φ (T x) = 0) :
    ∃ x ∈ N, φ x = 0 ∧ x ≠ 0 ∧ ∃ μ : k, T x = μ • x := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := φ.restrict hφ) h)
  have : Nontrivial ↥(N ⊓ LinearMap.ker φ) := Submodule.nontrivial_iff_ne_bot.2
    ((Submodule.ne_bot_iff _).2 ⟨x, ⟨x.2, congrArg Subtype.val hx⟩, fun e ↦ hx0 (Subtype.ext e)⟩)
  have := Submodule.finiteDimensional_of_le (inf_le_left : N ⊓ LinearMap.ker φ ≤ N)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue
    (T.restrict (p := N ⊓ LinearMap.ker φ) (q := N ⊓ LinearMap.ker φ) fun x hx ↦ hT x hx.1 hx.2)
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  exact ⟨x, x.2.1, x.2.2, fun e ↦ hx.2 (Subtype.ext e), μ, congrArg Subtype.val hx.apply_eq_smul⟩

/-- An endomorphism that is not nilpotent has the same characteristic polynomial as its multiples
only for roots of unity. -/
theorem LinearMap.exists_pow_eq_one_of_charpoly_smul {k V : Type*} [Field k] [Infinite k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] {A : End k V} (hA : ¬ IsNilpotent A) :
    ∃ m : ℕ, 0 < m ∧ ∀ c : k, (c • A).charpoly = A.charpoly → c ^ m = 1 := by
  obtain ⟨j, hj, hj'⟩ : ∃ j < finrank k V, A.charpoly.coeff j ≠ 0 := by
    by_contra! h
    refine hA ((LinearMap.isNilpotent_iff_charpoly A).2 ?_)
    have h' := A.charpoly_monic.as_sum
    rwa [LinearMap.charpoly_natDegree, Finset.sum_eq_zero fun i hi ↦ by
      rw [h i (Finset.mem_range.1 hi), map_zero, zero_mul], add_zero] at h'
  refine ⟨finrank k V - j, Nat.sub_pos_of_lt hj, fun c h ↦ ?_⟩
  have hc : c ≠ 0 := by
    rintro rfl
    exact hA ((LinearMap.isNilpotent_iff_charpoly A).2 (by
      rw [← h, zero_smul, LinearMap.charpoly_zero]))
  have key : A.charpoly.comp (C c * X) = C (c ^ finrank k V) * A.charpoly :=
    Polynomial.funext fun t ↦ by
      have e : algebraMap k (End k V) (c * t) - c • A = c • (algebraMap k (End k V) t - A) := by
        rw [smul_sub, map_mul, Algebra.smul_def c (algebraMap k (End k V) t)]
      rw [eval_comp, eval_mul, eval_mul, eval_C, eval_C, eval_X, ← h, LinearMap.eval_charpoly, e,
        LinearMap.det_smul, h, LinearMap.eval_charpoly]
  have := congrArg (coeff · j) key
  simp only [comp_C_mul_X_coeff, coeff_C_mul] at this
  rw [mul_comm] at this
  have := mul_right_cancel₀ hj' this
  rw [← Nat.sub_add_cancel hj.le, pow_add] at this
  exact (mul_eq_right₀ (pow_ne_zero j hc)).1 this.symm

namespace Derivation

variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] {D : Derivation k A A}

/-- A vector of functions that a simple derivation multiplies by one function is constant up to an
invertible function. -/
theorem IsSimple.exists_smul_eq (h : D.IsSimple) {x : ι → A} (hx : x ≠ 0) {w : A}
    (hw : ∀ j, D (x j) = w * x j) : ∃ (f : Aˣ) (e : ι → k), ∀ j, x j = e j • (f : A) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have hu : IsUnit (x i) := Ideal.span_singleton_eq_top.1 <| h.eq_top _ (fun a ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    refine Ideal.mem_span_singleton'.2 ⟨D c + c * w, ?_⟩
    rw [leibniz, hw, smul_eq_mul, smul_eq_mul]
    ring) fun e ↦ hi (Ideal.span_singleton_eq_bot.1 e)
  obtain ⟨f, hf⟩ := hu
  choose e he using fun j ↦ h.mem_range (x j * ↑f⁻¹) (by
    have h1 : D (x j * ↑f⁻¹ * f) = D (x j) := by rw [mul_assoc, f.inv_mul, mul_one]
    rw [leibniz, hf, hw, hw, ← hf, smul_eq_mul, smul_eq_mul] at h1
    exact f.isUnit.mul_left_cancel (by linear_combination h1 - w * x j * f.inv_mul))
  exact ⟨f, e, fun j ↦ by rw [Algebra.smul_def, he, mul_assoc, f.inv_mul, mul_one]⟩

end Derivation

namespace HopfAlgebra

variable {k H M : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing M] [HopfAlgebra k M] [Algebra.FiniteType k M]

/-- An eigenvector of a group in the Lie algebra of another is nilpotent if its character has
infinite order. -/
theorem mem_nilpotentCone_of_lTensor_eq {ρ : M →ₐc[k] H} {e : PointDerivation k M} {χ : H}
    (hχ : (ρ : M →ₐ[k] H).toLinearMap.lTensor (PointDerivation k M) (adjointCoact k M e) = e ⊗ₜ χ)
    (h : ∀ m : ℕ, 0 < m → χ ^ m ≠ 1) : e ∈ nilpotentCone k M := fun V ↦ by
  by_contra hV
  obtain ⟨m, hm, hm'⟩ := LinearMap.exists_pow_eq_one_of_charpoly_smul hV
  have : IsReduced H := isReduced_of_charZero (k := k)
  refine h m hm (sub_eq_zero.1
    (MvPolynomial.eq_zero_of_forall_algHom_apply_eq_zero (k := k) fun g ↦ ?_))
  have hg : PointDerivation.adjoint (g.comp (ρ : M →ₐ[k] H)) e = g χ • e := by
    refine (convAction_adjointComodule_point _ e).symm.trans ?_
    refine ((adjointComodule k M).toRightComodule.convAction_apply _ _).trans ?_
    change TensorProduct.rid k _ ((g.toLinearMap ∘ₗ (ρ : M →ₐ[k] H).toLinearMap).lTensor _
      (adjointCoact k M e)) = _
    rw [LinearMap.lTensor_comp_apply, hχ]
    simp
  rw [map_sub, map_pow, map_one, sub_eq_zero]
  refine hm' _ ?_
  rw [← map_smul, ← hg]
  exact charpoly_action_adjointRepresentation (toConv (g.comp (ρ : M →ₐ[k] H))) e V

omit [IsAlgClosed k] [CharZero k] in
/-- Fixed elements of the Lie algebra are central. -/
theorem mem_center_of_adjointCoact_eq {e : PointDerivation k M}
    (h : adjointCoact k M e = e ⊗ₜ 1) : e ∈ LieAlgebra.center k (PointDerivation k M) := by
  refine (LieModule.mem_maxTrivSubmodule k _ _ _).2 fun ξ ↦ ?_
  refine (lieAction_adjointComodule ξ e).symm.trans ?_
  refine ((adjointComodule k M).toRightComodule.convAction_apply _ _).trans ?_
  change TensorProduct.rid k _ ((PointDerivation.toForm k M ξ).lTensor _ (adjointCoact k M e)) = _
  rw [h, LinearMap.lTensor_tmul, PointDerivation.toForm_one, tmul_zero, map_zero]

omit [IsAlgClosed k] [CharZero k] in
/-- A central element on which the functionals dual to central elements vanish is zero. -/
theorem eq_zero_of_mem_center {n : ℕ} {b : Basis (Fin n) k (PointDerivation k M)}
    {d : Fin n → Fin n → M} (hb : ∀ j, adjointCoact k M (b j) = ∑ i, b i ⊗ₜ d i j)
    {v ζ : Fin (finrank k (LieAlgebra.center k (PointDerivation k M))) → Fin n → k}
    (hζ : ∀ p i, ∑ j, ζ p j • d i j = algebraMap k M (ζ p i))
    (hv : ∀ p q, ∑ i, v p i * ζ q i = if p = q then 1 else 0) {e : PointDerivation k M}
    (he : e ∈ LieAlgebra.center k (PointDerivation k M)) (h : ∀ p, ∑ i, v p i * b.repr e i = 0) :
    e = 0 := by
  let f : LieAlgebra.center k (PointDerivation k M) →ₗ[k]
      Fin (finrank k (LieAlgebra.center k (PointDerivation k M))) → k :=
    LinearMap.pi fun p ↦ (∑ i, v p i • b.coord i).domRestrict
      (LieAlgebra.center k (PointDerivation k M)).toSubmodule
  have hf x p : f x p = ∑ i, v p i * b.repr x i := by
    change (∑ i, v p i • b.coord i) (x : PointDerivation k M) = _
    simp
  have hb' q i : b.repr (b.equivFun.symm (ζ q)) i = ζ q i :=
    congrFun (b.equivFun.apply_symm_apply (ζ q)) i
  have hζ' q : b.equivFun.symm (ζ q) ∈ LieAlgebra.center k (PointDerivation k M) :=
    mem_center_of_adjointCoact_eq (by
      simp only [b.equivFun_symm_apply, map_sum, map_smul, hb, Finset.smul_sum, sum_tmul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [← tmul_smul, ← tmul_sum, hζ]
        rw [Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul'])
  have hf' : Function.Surjective f := fun w ↦ by
    refine ⟨∑ q, w q • ⟨_, hζ' q⟩, (map_sum f _ _).trans (funext fun p ↦ ?_)⟩
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, hf]
    simp [hv, hb', -Basis.equivFun_symm_apply]
  exact congrArg Subtype.val ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_fin_fun k).symm).2 hf' (a₁ := ⟨e, he⟩) (a₂ := 0) (by
      rw [map_zero]
      exact funext fun p ↦ (hf _ p).trans (h p)))

end HopfAlgebra

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k}

/-- **Global functions are constant.** -/
theorem mem_range_algebraMap_of_eq {a₀ : C.A₀} {a₁ : C.A₁} (h : C.i₀ a₀ = C.i₁ a₁) :
    a₀ ∈ Set.range (algebraMap k C.A₀) := by
  let V := C.i₁.range.comap C.i₀
  have : Module.Finite k V := C.finite_globalFunctions
  obtain ⟨r, hr⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := V)).2
    ⟨a₀, a₁, h.symm⟩
  exact ⟨r, congrArg Subtype.val hr⟩

end ClassicalLanglands.Picard.TwoChartCurve

/-- A connection and functions on the base act on the sections of associated bundles. -/
theorem HopfAlgebra.AffineTorsor.IsConnectionOver.mul_mem_rows {k H B : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B] {T : AffineTorsor k H B} {n : ℕ}
    {c : Fin n → Fin n → H} {D : Derivation k B B} {δ : Derivation k T.A T.A}
    (h : T.IsConnectionOver D δ) {x : Fin n → T.A} (hx : x ∈ T.rows c) (u : B) :
    (fun j ↦ algebraMap B T.A u * δ (x j)) ∈ T.rows c := by
  have h' : (fun j ↦ δ (x j)) ∈ T.rows c :=
    (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ by
      rw [← Derivation.coeFn_coe, ← h.isEquivariant.apply,
        (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hx]
      simp
  convert (T.rows c).smul_mem u h' using 2
  exact (Algebra.smul_def _ _).symm

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H}

/-- Invariant functions on the charts of a torsor that agree on the overlap are constant. -/
theorem mem_range_algebraMap_of_coact_eq [IsAlgClosed k] {U : TwoChartTorsor H C k} {a₀ : U.P₀.A}
    {a₁ : U.P₁.A} (h₀ : U.P₀.coaction.coact a₀ = a₀ ⊗ₜ 1)
    (h : U.ι₀.toAlgHom a₀ = U.ι₁.toAlgHom a₁) : a₀ ∈ Set.range (algebraMap k U.P₀.A) := by
  have h₁ : U.P₁.coaction.coact a₁ = a₁ ⊗ₜ 1 :=
    U.ι₁.coact_eq_of_injective (U.ι₁.injective (C.res₁_injective k)) (by
      rw [← h]
      exact U.ι₀.coact_apply h₀)
  obtain ⟨b₀, rfl⟩ := U.P₀.isTorsor.mem_range_algebraMap (RightComodule.mem_invariants.2 h₀)
  obtain ⟨b₁, rfl⟩ := U.P₁.isTorsor.mem_range_algebraMap (RightComodule.mem_invariants.2 h₁)
  rw [U.ι₀.map_algebraMap, U.ι₁.map_algebraMap] at h
  have := U.P.isTorsor.faithfullyFlat
  have h' := FaithfulSMul.algebraMap_injective (k ⊗[k] C.A) U.P.A h
  obtain ⟨b₀, rfl⟩ := (Algebra.TensorProduct.lid k C.A₀).symm.surjective b₀
  obtain ⟨b₁, rfl⟩ := (Algebra.TensorProduct.lid k C.A₁).symm.surjective b₁
  obtain ⟨r, rfl⟩ := TwoChartCurve.mem_range_algebraMap_of_eq (C := C) (a₀ := b₀) (a₁ := b₁) (by
    simpa using congrArg (Algebra.TensorProduct.lid k C.A) h')
  exact ⟨r, (IsScalarTower.algebraMap_apply k (k ⊗[k] C.A₀) U.P₀.A r).trans (congrArg _
    ((Algebra.TensorProduct.lid k C.A₀).symm.commutes r).symm)⟩

/-- Global sections are pairs of sections on the charts that agree on the overlap. -/
theorem mem_ker_cechBase {U : TwoChartTorsor H C k} {x : U.P₀.rows c × U.P₁.rows c} :
    x ∈ LinearMap.ker (U.cechBase c 0) ↔
      ∀ j, U.ι₀.toAlgHom ((x.1 : Fin n → U.P₀.A) j) = U.ι₁.toAlgHom ((x.2 : Fin n → U.P₁.A) j) := by
  have h : U.cech c 0 x = U.ι₀.mapRows x.1 - U.ι₁.mapRows x.2 := by simp [cech]
  rw [LinearMap.mem_ker, cechBase_apply, h, sub_eq_zero, Subtype.ext_iff, funext_iff]
  rfl

/-- The coordinates of a global section on the first chart. -/
def coordinates (U : TwoChartTorsor H C k) (c : Fin n → Fin n → H) :
    LinearMap.ker (U.cechBase c 0) →ₗ[k] Fin n → U.P₀.A where
  toFun x := x.1.1
  map_add' _ _ := rfl
  map_smul' r x := algebraMap_smul (k ⊗[k] C.A₀) r (x.1.1 : Fin n → U.P₀.A)

/-- The coordinates of global sections. -/
theorem mem_range_coordinates {U : TwoChartTorsor H C k} {x : Fin n → U.P₀.A} :
    x ∈ LinearMap.range (U.coordinates c) ↔ x ∈ U.P₀.rows c ∧
      ∃ y ∈ U.P₁.rows c, ∀ j, U.ι₀.toAlgHom (x j) = U.ι₁.toAlgHom (y j) :=
  ⟨fun ⟨w, hw⟩ ↦ hw ▸ ⟨w.1.1.2, _, w.1.2.2, mem_ker_cechBase.1 w.2⟩, fun ⟨h, y, hy, hxy⟩ ↦
    ⟨⟨(⟨x, h⟩, ⟨y, hy⟩), mem_ker_cechBase.2 hxy⟩, rfl⟩⟩

/-- A global section is determined by its coordinates on the first chart. -/
theorem coordinates_injective (U : TwoChartTorsor H C k) :
    Function.Injective (U.coordinates c) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  refine Subtype.ext (Prod.ext (Subtype.ext hx) (Subtype.ext (funext fun j ↦ ?_)))
  refine U.ι₁.injective (C.res₁_injective k) ((mem_ker_cechBase.1 x.2 j).symm.trans ?_)
  exact (congrArg _ (congrFun hx j)).trans ((map_zero _).trans (map_zero _).symm)

end

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {E : C.CoordinateFields} {n z : ℕ} {U : TwoChartTorsor H C k} {u₀ : C.A₀ˣ} {u₁ : C.A₁ˣ}

/-- A global field without zeros acts on the global sections of a bundle with connection. -/
theorem mul_conn_mem_range_coordinates {c : Fin n → Fin n → H} (hu : C.i₀ u₀ = E.g * C.i₁ u₁)
    (D : U.Connection E) {x : Fin n → U.P₀.A} (hx : x ∈ LinearMap.range (U.coordinates c)) :
    (fun j ↦ algebraMap (k ⊗[k] C.A₀) U.P₀.A (1 ⊗ₜ (u₀ : C.A₀)) * D.conn₀ (x j)) ∈
      LinearMap.range (U.coordinates c) := by
  obtain ⟨hx, y, hy, h⟩ := mem_range_coordinates.1 hx
  refine mem_range_coordinates.2 ⟨D.isConnection₀.mul_mem_rows hx _, _,
    D.isConnection₁.mul_mem_rows hy (1 ⊗ₜ (u₁ : C.A₁)), fun j ↦ ?_⟩
  have h1 := D.isRestriction₁ (y j)
  rw [map_one, one_mul, ← h, D.isRestriction₀] at h1
  rw [map_mul, map_mul, AffineTorsor.Hom.map_algebraMap, AffineTorsor.Hom.map_algebraMap, ← h1,
    ← mul_assoc, ← map_mul]
  refine congrArg (· * _) (congrArg _ ?_)
  simp [hu, mul_comm]

/-- If there are more global sections of an adjoint bundle than invariant functionals on the Lie
algebra, a global field without zeros has an eigenvector on which the functionals vanish. -/
theorem exists_eigensection [IsAlgClosed k] (hu : C.i₀ u₀ = E.g * C.i₁ u₁) (D : U.Connection E)
    {v : Fin z → Fin n → k} {d : Fin n → Fin n → H}
    (hv : ∀ p j, ∑ i, v p i • d i j = algebraMap k H (v p j))
    (hd : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (h : z < finrank k (LinearMap.ker (U.cechBase (fun i l ↦ antipode k (d l i)) 0))) :
    ∃ x ∈ LinearMap.range (U.coordinates fun i l ↦ antipode k (d l i)), x ≠ 0 ∧
      (∀ p, ∑ i, v p i • x i = 0) ∧ ∃ μ : k, ∀ j, D.conn₀ (x j) =
        μ • (algebraMap (k ⊗[k] C.A₀) U.P₀.A (1 ⊗ₜ (↑u₀⁻¹ : C.A₀)) * x j) := by
  have := U.finite_ker_cechBase hd 0
  rw [← LinearMap.finrank_range_of_inj U.coordinates_injective] at h
  let φ : (Fin n → U.P₀.A) →ₗ[k] Fin z → U.P₀.A :=
    LinearMap.pi fun p ↦ ∑ i, v p i • LinearMap.proj i
  have hφ x p : φ x p = ∑ i, v p i • x i := by simp [φ]
  let a := algebraMap (k ⊗[k] C.A₀) U.P₀.A (1 ⊗ₜ (u₀ : C.A₀))
  let T : End k (Fin n → U.P₀.A) := (LinearMap.mulLeft k a ∘ₗ D.conn₀.toLinearMap).compLeft (Fin n)
  have hT x j : T x j = a * D.conn₀ (x j) := rfl
  have h₁ x (hx : x ∈ LinearMap.range (U.coordinates fun i l ↦ antipode k (d l i))) :
      φ x ∈ LinearMap.range ((Algebra.linearMap k U.P₀.A).compLeft (Fin z)) := by
    obtain ⟨hx, y, hy, hxy⟩ := mem_range_coordinates.1 hx
    have key p : ∃ s, algebraMap k U.P₀.A s = φ x p := by
      rw [hφ]
      refine mem_range_algebraMap_of_coact_eq (a₁ := ∑ i, v p i • y i) ?_ (by simp [hxy])
      exact AffineTorsor.algebraMap_centralPart (hv := hv p) ⟨x, hx⟩ ▸
        U.P₀.isTorsor.isInvariantOver _
    choose s hs using key
    exact ⟨s, funext hs⟩
  obtain ⟨x, hx, hx', hx0, μ, hμ⟩ := LinearMap.exists_eigenvector_of_finrank_lt h₁
    (((LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun k)).trans_lt h) (T := T)
    fun x hx hx' ↦ ⟨mul_conn_mem_range_coordinates hu D hx, funext fun p ↦ by
      have h1 := congrArg (fun z ↦ a * D.conn₀ z) ((hφ x p).symm.trans (congrFun hx' p))
      simp only [map_sum, Derivation.map_smul, Finset.mul_sum, mul_smul_comm] at h1
      simpa [hφ, hT] using h1⟩
  refine ⟨x, hx, hx0, fun p ↦ (hφ x p).symm.trans (congrFun hx' p), μ, fun j ↦ ?_⟩
  have h1 : a * D.conn₀ (x j) = μ • x j := congrFun hμ j
  rw [← mul_smul_comm, ← h1, ← mul_assoc, ← map_mul]
  simp [← Algebra.TensorProduct.one_def]

end

variable {k H M : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing M] [HopfAlgebra k M] {C : TwoChartCurve k}
  {E : C.CoordinateFields}

/-- **Eigenvectors from sections.** If an adjoint bundle of a reductive group `Spec M` has more
sections than the centre of the Lie algebra, the structure group `Spec H` has an eigenvector in the
Lie algebra which is not central, and it is fixed or nilpotent. -/
theorem exists_eigenvector [Algebra.FiniteType k M] [ConnectedSpace (PrimeSpectrum M)]
    (hM : IsReductive k M) {u₀ : C.A₀ˣ} {u₁ : C.A₁ˣ} (hu : C.i₀ u₀ = E.g * C.i₁ u₁)
    {U : TwoChartTorsor H C k} {D : U.Connection E} (hD : D.conn₀.IsSimple) (ρ : M →ₐc[k] H) {n : ℕ}
    {b : Basis (Fin n) k (PointDerivation k M)} {d : Fin n → Fin n → M}
    (hb : ∀ j, adjointCoact k M (b j) = ∑ i, b i ⊗ₜ d i j)
    (h : finrank k (LieAlgebra.center k (PointDerivation k M)) <
      finrank k (LinearMap.ker (U.cechBase (fun i l ↦ ρ (antipode k (d l i))) 0))) :
    ∃ e ∉ LieAlgebra.center k (PointDerivation k M), ∃ χ : H,
      (ρ : M →ₐ[k] H).toLinearMap.lTensor (PointDerivation k M) (adjointCoact k M e) = e ⊗ₜ χ ∧
        (χ = 1 ∨ e ∈ nilpotentCone k M) := by
  let d' : Fin n → Fin n → H := fun i l ↦ ρ (d i l)
  have hρ : (fun i l ↦ ρ (antipode k (d l i))) = fun i l ↦ antipode k (d' l i) :=
    funext₂ fun _ _ ↦ LanglandsSpectral.map_antipode ρ _
  have hd : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d' l i) :=
    hρ ▸ LanglandsSpectral.isComatrix_comp ρ
      (FDComod.isComatrix_of_coact (M := adjointComodule k M) hb).transpose_antipode
  rw [hρ] at h
  obtain ⟨v, ζ, hv, hζ, hvζ⟩ := hM.exists_centralFrame hb
  obtain ⟨x, hx, hx0, hvx, μ, hμ⟩ := exists_eigensection hu D (v := v) (d := d') (fun p j ↦ by
    simpa [d'] using congrArg (ρ : M →ₐ[k] H) (hv p j)) hd h
  obtain ⟨hx, y, hy, hxy⟩ := mem_range_coordinates.1 hx
  obtain ⟨f, e, he⟩ := hD.exists_smul_eq hx0 fun j ↦ (hμ j).trans (smul_mul_assoc _ _ _).symm
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
  have : Nontrivial U.P₀.A := ⟨x i, 0, hi⟩
  have hi : e i ≠ 0 := fun h0 ↦ hi (by rw [he, h0, zero_smul]; rfl)
  have hrow j : e j • U.P₀.coaction.coact (f : U.P₀.A) =
      (f : U.P₀.A) ⊗ₜ ∑ l, e l • antipode k (d' j l) := by
    have h1 := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hx j
    simp only [he, map_smul] at h1
    rw [h1, tmul_sum]
    simp only [tmul_smul, smul_tmul']
  obtain ⟨ψ, hψ⟩ : ∃ ψ, U.P₀.coaction.coact (f : U.P₀.A) = (f : U.P₀.A) ⊗ₜ ψ :=
    ⟨(e i)⁻¹ • ∑ l, e l • antipode k (d' i l), by
      rw [tmul_smul, ← hrow, smul_smul, inv_mul_cancel₀ hi, one_smul]⟩
  have hinj {a b : H} (hab : (f : U.P₀.A) ⊗ₜ[k] a = (f : U.P₀.A) ⊗ₜ b) : a = b := by
    have h1 := congrArg (((↑f⁻¹ : U.P₀.A) ⊗ₜ[k] (1 : H)) * ·) hab
    simp only [Algebra.TensorProduct.tmul_mul_tmul, f.inv_mul, one_mul] at h1
    exact Algebra.TensorProduct.includeRight_injective (algebraMap k U.P₀.A).injective h1
  have hψ' j : ∑ l, e l • d' j l = e j • antipode k ψ := by
    have h1 : ∑ l, e l • antipode k (d' j l) = e j • ψ :=
      hinj ((hrow j).symm.trans (by rw [hψ, tmul_smul]))
    simpa only [map_sum, map_smul, RightComodule.antipode_antipode_of_commRing] using
      congrArg (antipode k) h1
  have hξ : (ρ : M →ₐ[k] H).toLinearMap.lTensor (PointDerivation k M)
      (adjointCoact k M (b.equivFun.symm e)) = b.equivFun.symm e ⊗ₜ antipode k ψ := by
    simp only [b.equivFun_symm_apply, map_sum, map_smul, hb, LinearMap.lTensor_tmul, sum_tmul,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_tmul, ← hψ' j, tmul_sum]
    simp only [tmul_smul]
    rfl
  have hf : D.conn₀ f = μ • (algebraMap (k ⊗[k] C.A₀) U.P₀.A (1 ⊗ₜ (↑u₀⁻¹ : C.A₀)) * f) := by
    have h1 := hμ i
    rw [he, Derivation.map_smul, mul_smul_comm, smul_comm μ] at h1
    exact smul_right_injective _ hi h1
  refine ⟨b.equivFun.symm e, fun hc ↦ hi ?_, antipode k ψ, hξ, ?_⟩
  · have h1 := HopfAlgebra.eq_zero_of_mem_center hb hζ hvζ hc fun p ↦ ?_
    · exact congrFun (b.equivFun.symm.injective (h1.trans (map_zero _).symm)) i
    · have h1 := hvx p
      simp only [he, smul_smul, ← Finset.sum_smul] at h1
      have h2 i : b.repr (b.equivFun.symm e) i = e i := congrFun (b.equivFun.apply_symm_apply e) i
      simpa only [h2] using (smul_eq_zero.1 h1).resolve_right f.ne_zero
  · by_cases hμ0 : μ = 0
    · left
      obtain ⟨s, hs⟩ := hD.mem_range f (by rw [hf, hμ0, zero_smul])
      have h1 : U.P₀.coaction.coact (f : U.P₀.A) = (f : U.P₀.A) ⊗ₜ 1 := by
        rw [← hs, Algebra.algebraMap_eq_smul_one, map_smul, U.P₀.isAlgebraCoaction.coact_one,
          Algebra.TensorProduct.one_def, smul_tmul']
      rw [hinj (hψ.symm.trans h1), HopfAlgebra.antipode_one]
    · refine .inr (HopfAlgebra.mem_nilpotentCone_of_lTensor_eq hξ fun m hm hm' ↦ ?_)
      have h1 : ψ ^ m = 1 := by
        have h2 := congrArg (HopfAlgebra.antipodeAlgHom k H) hm'
        rwa [map_pow, map_one, show HopfAlgebra.antipodeAlgHom k H (antipode k ψ) = ψ from
          RightComodule.antipode_antipode_of_commRing ψ] at h2
      have h2 : U.P₀.coaction.coact ((f : U.P₀.A) ^ m) = ((f : U.P₀.A) ^ m) ⊗ₜ 1 := by
        refine (map_pow U.P₀.isAlgebraCoaction.algHom (f : U.P₀.A) m).trans ?_
        exact (congrArg (· ^ m) hψ).trans (by rw [Algebra.TensorProduct.tmul_pow, h1])
      obtain ⟨s, hs⟩ := mem_range_algebraMap_of_coact_eq h2 (a₁ := ((e i)⁻¹ • y i) ^ m) (by
        rw [map_pow, map_pow, map_smul, ← hxy, he, map_smul, smul_smul, inv_mul_cancel₀ hi,
          one_smul])
      have h3 := D.conn₀.leibniz_pow f m
      rw [← hs, D.conn₀.map_algebraMap, hf, smul_comm _ μ, smul_comm _ μ, smul_eq_mul,
        ← Nat.cast_smul_eq_nsmul k] at h3
      have h4 : IsUnit (algebraMap (k ⊗[k] C.A₀) U.P₀.A (1 ⊗ₜ (↑u₀⁻¹ : C.A₀))) :=
        (u₀⁻¹.isUnit.map (Algebra.TensorProduct.includeRight : C.A₀ →ₐ[k] k ⊗[k] C.A₀)).map _
      exact smul_ne_zero hμ0 (smul_ne_zero (Nat.cast_ne_zero.2 hm.ne')
        ((f.isUnit.pow _).mul (h4.mul f.isUnit)).ne_zero) h3.symm

end ClassicalLanglands.BunG.TwoChartTorsor
