/-
The Artin-Rees property of torsors along a curve over a noetherian base.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Coordinates
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Horizontal

/-!
# The Artin-Rees property of torsors along a curve

Torsors under reductive groups along the curve over an `R`-algebra have the Artin-Rees property at
the points of the curve over `R`, and so do their quotients by the functions that come from another
torsor.

* `LanglandsStatement.OrbitClosure.hasArtinRees_torsor`
* `LanglandsStatement.OrbitClosure.hasArtinRees_quotient`
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)

universe u

namespace LanglandsStatement.OrbitClosure

variable {k R A : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
  {w : A →ₐ[k] k}

/-- **The Artin-Rees property** of a module with coordinates in a tensor product. -/
theorem hasArtinRees_of_coordinates [IsNoetherianRing (R ⊗[k] A)] {ι E M : Type*} [AddCommGroup E]
    [Module R E] [Module k E] [IsScalarTower k R E] [AddCommGroup M] [Module (R ⊗[k] A) M]
    (l : M →+ ι →₀ E ⊗[k] A) (hl : Function.Injective l)
    (hl' : ∀ (r : R) (a : A) x i, l ((r ⊗ₜ a : R ⊗[k] A) • x) i =
      TensorProduct.map (Algebra.lsmul k k E r) (LinearMap.mulLeft k a) (l x i)) :
    HasArtinRees (RingHom.ker (valueAt R w)) M := by
  classical
  let e₁ : (ι →₀ E ⊗[k] A) ≃ₗ[k] (ι →₀ E) ⊗[k] A := (TensorProduct.finsuppLeft k k E A ι).symm
  let e₂ : (R ⊗[k] A) ⊗[R] (ι →₀ E) ≃ₗ[R] (ι →₀ E) ⊗[k] A :=
    (AlgebraTensorModule.rightComm R k R R A (ι →₀ E)).trans
      (AlgebraTensorModule.congr (TensorProduct.lid R (ι →₀ E)) (LinearEquiv.refl k A))
  have he (r : R) (a : A) (y : ι →₀ E ⊗[k] A) :
      e₂.symm (e₁ (y.mapRange (TensorProduct.map (Algebra.lsmul k k E r) (LinearMap.mulLeft k a))
        (map_zero _))) = (r ⊗ₜ a : R ⊗[k] A) • e₂.symm (e₁ y) := by
    have he₂ (i : ι) (x : E) (b : A) :
        e₂.symm (e₁ (.single i (x ⊗ₜ b))) = (1 ⊗ₜ b) ⊗ₜ .single i x := by
      simp [e₁, e₂]
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz =>
      rw [Finsupp.mapRange_add (map_add _), map_add, map_add, hy, hz, map_add, map_add, smul_add]
    | single i t =>
      rw [Finsupp.mapRange_single]
      induction t with
      | zero => simp
      | add y z hy hz => simp only [map_add, Finsupp.single_add, hy, hz, smul_add]
      | tmul x b =>
        rw [TensorProduct.map_tmul, he₂, he₂, smul_tmul', smul_eq_mul]
        simp only [LinearMap.mulLeft_apply, Algebra.lsmul_apply, mul_one,
          Algebra.TensorProduct.tmul_mul_tmul]
        rw [← Finsupp.smul_single, ← smul_tmul, smul_tmul', smul_eq_mul, mul_one]
  let f : M →ₗ[R ⊗[k] A] (R ⊗[k] A) ⊗[R] (ι →₀ E) :=
    { toFun := fun x ↦ e₂.symm (e₁ (l x))
      map_add' := fun x y ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun s x ↦ by
        induction s with
        | zero => simp
        | add s t hs ht => simp only [add_smul, map_add, RingHom.id_apply] at hs ht ⊢; rw [hs, ht]
        | tmul r a =>
          rw [RingHom.id_apply, ← he]
          exact congrArg (fun y ↦ e₂.symm (e₁ y)) (Finsupp.ext (hl' r a x)) }
  have hf : Function.Injective f := fun x y h ↦ hl (e₁.injective (e₂.symm.injective h))
  exact HasArtinRees.of_injective
    (fun N hN ↦ TensorProduct.exists_inf_pow_smul_le_smul _ flat_quotient_ker_pow hN) f hf

variable {H Q S J : Type u} [CommRing H] [HopfAlgebra k H] [CommRing Q] [Algebra k Q] [Algebra R Q]
  [IsScalarTower k R Q] [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [CommRing J]
  [Algebra k J] [Algebra R J] [IsScalarTower k R J]

variable (R) in
/-- The functions on a torsor along the curve over an `R`-algebra as an algebra over the curve over
`R`. -/
abbrev curveAlgebra (T : AffineTorsor k H (Q ⊗[k] A)) : Algebra (R ⊗[k] A) T.A :=
  ((algebraMap (Q ⊗[k] A) T.A).comp (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R Q)
    (AlgHom.id k A)).toRingHom).toAlgebra

/-- The functions on a torsor along the curve over an `R`-algebra are a tower over the curve over
`R`. -/
theorem isScalarTower_curveAlgebra (T : AffineTorsor k H (Q ⊗[k] A)) :
    letI := curveAlgebra R T
    IsScalarTower k (R ⊗[k] A) T.A :=
  letI := curveAlgebra R T
  .of_algebraMap_eq fun c ↦ by
    rw [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply k (Q ⊗[k] A) T.A]
    simp [Algebra.TensorProduct.algebraMap_apply]

/-- Multiples of functions on the torsor by functions on the curve over `R`. -/
theorem tmul_smul_curveAlgebra (T : AffineTorsor k H (Q ⊗[k] A)) (r : R) (a : A) (x : T.A) :
    letI := curveAlgebra R T
    (r ⊗ₜ a : R ⊗[k] A) • x = (algebraMap R Q r ⊗ₜ a : Q ⊗[k] A) • x := by
  let _ := curveAlgebra R T
  rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, Algebra.smul_def]
  simp

/-- Multiples of functions on the curve over an `R`-algebra. -/
theorem map_lsmul_mulLeft (r : R) (a : A) (z : Q ⊗[k] A) :
    TensorProduct.map (Algebra.lsmul k k Q r) (LinearMap.mulLeft k a) z =
      (algebraMap R Q r ⊗ₜ a) * z := by
  induction z with
  | zero => simp
  | add y z hy hz => rw [map_add, hy, hz, mul_add]
  | tmul q b => simp [Algebra.smul_def]

/-- Torsors under reductive groups have the Artin-Rees property. -/
theorem hasArtinRees_torsor [IsNoetherianRing (R ⊗[k] A)] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (T : AffineTorsor k H (Q ⊗[k] A)) :
    letI := curveAlgebra R T
    HasArtinRees (RingHom.ker (valueAt R w)) T.A := by
  let _ := curveAlgebra R T
  obtain ⟨s, hs⟩ := T.projective hμ
  refine hasArtinRees_of_coordinates (R := R) (E := Q) s.toAddMonoidHom hs.injective
    fun r a x i ↦ ?_
  rw [map_lsmul_mulLeft, tmul_smul_curveAlgebra]
  exact DFunLike.congr_fun (map_smul s _ x) i

variable (A) in
/-- The map of families of curves over a map of the base rings. -/
abbrev baseMap (s : S →ₐ[R] J) : S ⊗[k] A →ₐ[k] J ⊗[k] A :=
  Algebra.TensorProduct.map (s.restrictScalars k) (AlgHom.id k A)

variable {s : S →ₐ[R] J} {U : AffineTorsor k H (S ⊗[k] A)} {V : AffineTorsor k H (J ⊗[k] A)}

/-- A map of torsors is linear over the curve over `R`. -/
def curveMap (b : AffineTorsor.Hom (baseMap A s) U V) :
    letI := curveAlgebra R U
    letI := curveAlgebra R V
    U.A →ₐ[R ⊗[k] A] V.A :=
  letI := curveAlgebra R U
  letI := curveAlgebra R V
  { b.toAlgHom with
    commutes' := fun x ↦ (b.map_algebraMap _).trans (congrArg (algebraMap (J ⊗[k] A) V.A) (by
      induction x with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul r a => simp)) }

/-- The kernel of the reduction of functions on the curve modulo those that come from a map. -/
theorem rTensor_mkQ_range_eq_zero_iff {z : J ⊗[k] A} :
    ((LinearMap.range s.toLinearMap).mkQ.restrictScalars k).rTensor A z = 0 ↔
      z ∈ Set.range (baseMap A s) := by
  let f : S →ₗ[k] J := s.toLinearMap.restrictScalars k
  let g : J →ₗ[k] J ⧸ LinearMap.range s.toLinearMap :=
    (LinearMap.range s.toLinearMap).mkQ.restrictScalars k
  have h : Function.Exact f g := fun x ↦ LinearMap.exact_map_mkQ_range s.toLinearMap x
  have h' : Function.Surjective g := (LinearMap.range s.toLinearMap).mkQ_surjective
  exact rTensor_exact A h h' z

/-- The functions on a torsor modulo those that come from a map of torsors have the Artin-Rees
property. -/
theorem hasArtinRees_quotient [IsNoetherianRing (R ⊗[k] A)] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (b : AffineTorsor.Hom (baseMap A s) U V) :
    letI := curveAlgebra R U
    letI := curveAlgebra R V
    HasArtinRees (RingHom.ker (valueAt R w)) (V.A ⧸ LinearMap.range (curveMap b).toLinearMap) := by
  let _ := curveAlgebra R U
  let _ := curveAlgebra R V
  obtain ⟨σ, h₁, h₂⟩ := b.exists_coordinates (U.projective hμ)
  set N := LinearMap.range (curveMap b).toLinearMap
  let p := ((LinearMap.range s.toLinearMap).mkQ.restrictScalars k).rTensor A
  let l₀ : V.A →+ U.A →₀ (J ⧸ LinearMap.range s.toLinearMap) ⊗[k] A :=
    (Finsupp.mapRange.addMonoidHom p.toAddMonoidHom).comp σ.toAddMonoidHom
  have hN (v : V.A) : l₀ v = 0 ↔ v ∈ N := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · choose c hc using fun u ↦ rTensor_mkQ_range_eq_zero_iff.1 (DFunLike.congr_fun h u)
      refine ⟨(σ v).sum fun u _ ↦ algebraMap _ U.A (c u) * u, ?_⟩
      refine (map_finsuppSum b.toAlgHom _ _).trans (.trans ?_ (h₁ v))
      exact Finsupp.sum_congr fun u _ ↦ by rw [map_mul, b.map_algebraMap, hc]; rfl
    · rintro ⟨u, rfl⟩
      exact Finsupp.ext fun u' ↦ rTensor_mkQ_range_eq_zero_iff.2 (h₂ u u')
  let l : V.A ⧸ N →+ U.A →₀ (J ⧸ LinearMap.range s.toLinearMap) ⊗[k] A :=
    QuotientAddGroup.lift N.toAddSubgroup l₀ fun v hv ↦ (hN v).2 hv
  refine hasArtinRees_of_coordinates (R := R) l ((injective_iff_map_eq_zero l).2 fun x hx ↦ ?_)
    fun r a x i ↦ ?_
  · obtain ⟨v, rfl⟩ := N.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero N).2 ((hN v).1 hx)
  · obtain ⟨v, rfl⟩ := N.mkQ_surjective x
    have hp (z : J ⊗[k] A) : p ((algebraMap R J r ⊗ₜ a) * z) =
        TensorProduct.map (Algebra.lsmul k k _ r) (LinearMap.mulLeft k a) (p z) := by
      induction z with
      | zero => simp
      | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, map_add]
      | tmul j b => simp [p, ← Algebra.smul_def]
    refine .trans ?_ (hp (σ v i))
    refine congrArg p ?_
    show σ ((r ⊗ₜ a : R ⊗[k] A) • v) i = _
    rw [tmul_smul_curveAlgebra]
    exact DFunLike.congr_fun (map_smul σ _ v) i

end LanglandsStatement.OrbitClosure
