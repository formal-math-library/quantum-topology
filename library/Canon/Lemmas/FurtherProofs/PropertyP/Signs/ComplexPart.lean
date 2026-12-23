/-
Complex linear isomorphisms near real ones.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Approximable
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Complex linear isomorphisms near real ones

## Main definitions and results

* `FurtherProofs.PropertyP.complexPart J J' T`: the complex linear part of a real operator.
* `FurtherProofs.PropertyP.exists_isInvertible_comm`: an invertible operator which is complex
  linear up to a limit of operators of finite rank differs by such a limit from a complex linear
  isomorphism.
-/

open Module

namespace FurtherProofs.PropertyP

/-- Real vector spaces of equal finite dimension with complex structures are isomorphic by a map
which respects these. -/
theorem exists_linearEquiv_comm {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {J : V →ₗ[ℝ] V} {J' : W →ₗ[ℝ] W}
    (hJ : J ∘ₗ J = -LinearMap.id) (hJ' : J' ∘ₗ J' = -LinearMap.id)
    (h : finrank ℝ V = finrank ℝ W) : ∃ e : V ≃ₗ[ℝ] W, ∀ x, e (J x) = J' (e x) := by
  let φ : ℂ →ₐ[ℝ] Module.End ℝ V := Complex.lift ⟨J, hJ⟩
  let ψ : ℂ →ₐ[ℝ] Module.End ℝ W := Complex.lift ⟨J', hJ'⟩
  let _ : Module ℂ V := Module.compHom V φ.toRingHom
  let _ : Module ℂ W := Module.compHom W ψ.toRingHom
  have hφ : ∀ (z : ℂ) (x : V), z • x = z.re • x + z.im • J x := fun z x => by
    change φ z x = _
    simp [φ, Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]
  have hψ : ∀ (z : ℂ) (x : W), z • x = z.re • x + z.im • J' x := fun z x => by
    change ψ z x = _
    simp [ψ, Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]
  have : IsScalarTower ℝ ℂ V := ⟨fun r z x => by simp [hφ, smul_smul]⟩
  have : IsScalarTower ℝ ℂ W := ⟨fun r z x => by simp [hψ, smul_smul]⟩
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have : FiniteDimensional ℂ W := Module.Finite.of_restrictScalars_finite ℝ ℂ W
  have hVW : finrank ℂ V = finrank ℂ W := by
    have h1 := finrank_mul_finrank ℝ ℂ V
    have h2 := finrank_mul_finrank ℝ ℂ W
    rw [Complex.finrank_real_complex] at h1 h2
    omega
  let e := LinearEquiv.ofFinrankEq V W hVW
  refine ⟨e.restrictScalars ℝ, fun x => ?_⟩
  have h1 : J x = Complex.I • x := by simp [hφ]
  have h2 : J' (e x) = Complex.I • e x := by simp [hψ]
  simp [h1, h2]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A closed subspace of finite codimension which is stable under a complex structure is the range
of a complex linear projection. -/
theorem exists_projection_comm {J : E →L[ℝ] E} (hJ : J ∘L J = -.id ℝ E) {V : Submodule ℝ E}
    (hV : V.ClosedComplemented) (hJV : ∀ x ∈ V, J x ∈ V) :
    ∃ q : E →L[ℝ] E, (∀ x, q x ∈ V) ∧ (∀ x ∈ V, q x = x) ∧ ∀ x, q (J x) = J (q x) := by
  obtain ⟨p, hp⟩ := hV
  have hJJ : ∀ x, J (J x) = -x := DFunLike.congr_fun hJ
  refine ⟨(2⁻¹ : ℝ) • (V.subtypeL ∘L p - J ∘L V.subtypeL ∘L p ∘L J), fun x => ?_, fun x hx => ?_,
    fun x => ?_⟩
  · exact V.smul_mem _ (sub_mem (p x).2 (hJV _ (p (J x)).2))
  · have h1 := congrArg Subtype.val (hp ⟨x, hx⟩)
    have h2 := congrArg Subtype.val (hp ⟨J x, hJV x hx⟩)
    simp only at h1 h2
    simp [h1, h2, hJJ, ← two_smul ℝ x]
  · simp [hJJ, add_comm]

/-- The complex linear part of a real linear operator. -/
noncomputable def complexPart (J : E →L[ℝ] E) (J' : F →L[ℝ] F) (T : E →L[ℝ] F) : E →L[ℝ] F :=
  (2⁻¹ : ℝ) • (T - J' ∘L T ∘L J)

variable {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {T : E →L[ℝ] F}

theorem complexPart_comp (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F) (T : E →L[ℝ] F) :
    complexPart J J' T ∘L J = J' ∘L complexPart J J' T := by
  have hJJ : ∀ x, J (J x) = -x := DFunLike.congr_fun hJ
  have hJJ' : ∀ x, J' (J' x) = -x := DFunLike.congr_fun hJ'
  ext x
  simp [complexPart, hJJ, hJJ', add_comm]

theorem complexPart_eq_self (hJ' : J' ∘L J' = -.id ℝ F) (h : T ∘L J = J' ∘L T) :
    complexPart J J' T = T := by
  have hJJ' : ∀ x, J' (J' x) = -x := DFunLike.congr_fun hJ'
  have h1 : ∀ x, T (J x) = J' (T x) := DFunLike.congr_fun h
  ext x
  simp only [complexPart, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, h1, hJJ']
  module

theorem sub_complexPart_mem (hJ' : J' ∘L J' = -.id ℝ F) (h : T ∘L J - J' ∘L T ∈ approximable E F) :
    T - complexPart J J' T ∈ approximable E F := by
  have hJJ' : ∀ x, J' (J' x) = -x := DFunLike.congr_fun hJ'
  have : T - complexPart J J' T = (2⁻¹ : ℝ) • (J' ∘L (T ∘L J - J' ∘L T)) := by
    ext x
    simp only [complexPart, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sub, hJJ']
    module
  rw [this]
  exact Submodule.smul_mem _ _ (comp_mem_approximable J' h)

/-- **Complex linear references.**  An invertible operator which is complex linear up to a limit of
operators of finite rank differs by such a limit from a complex linear isomorphism. -/
theorem exists_isInvertible_comm [CompleteSpace E] (hJ : J ∘L J = -.id ℝ E)
    (hJ' : J' ∘L J' = -.id ℝ F) (hT : T.IsInvertible) (h : T ∘L J - J' ∘L T ∈ approximable E F) :
    ∃ P : E →L[ℝ] F, P.IsInvertible ∧ P ∘L J = J' ∘L P ∧ T - P ∈ approximable E F := by
  have hJJ : ∀ x, J (J x) = -x := DFunLike.congr_fun hJ
  have hJJ' : ∀ x, J' (J' x) = -x := DFunLike.congr_fun hJ'
  -- an isomorphism which differs from the complex linear part by an operator of finite rank
  set S := complexPart J J' T
  have hSJ : ∀ x, S (J x) = J' (S x) := DFunLike.congr_fun (complexPart_comp hJ hJ' T)
  have hTS : T - S ∈ approximable E F := sub_complexPart_mem hJ' h
  obtain ⟨U, G, hG, hU⟩ : ∃ (U : E ≃L[ℝ] F) (G : E →L[ℝ] F), G ∈ finiteRank E F ∧ ↑U = S + G := by
    obtain ⟨e, rfl⟩ := hT
    have h1 : Filter.Tendsto (fun G : E →L[ℝ] F => S + G) (nhds ((e : E →L[ℝ] F) - S))
        (nhds (e : E →L[ℝ] F)) := by
      have : Continuous fun G : E →L[ℝ] F => S + G := by fun_prop
      simpa using this.tendsto ((e : E →L[ℝ] F) - S)
    obtain ⟨G, ⟨U, hU⟩, hG⟩ := mem_closure_iff_nhds.1 hTS _ (h1 (ContinuousLinearEquiv.nhds e))
    exact ⟨U, G, hG, hU⟩
  have hUx : ∀ x, U x = S x + G x := DFunLike.congr_fun hU
  -- the complex subspace on which the two agree
  set A : E →L[ℝ] F × F := G.prod (G ∘L J) with hA
  have hAfin : FiniteDimensional ℝ A.range := by
    have : A = .inl ℝ F F ∘L G + .inr ℝ F F ∘L (G ∘L J) := by
      ext x <;> simp [hA]
    rw [← mem_finiteRank_iff, this]
    exact add_mem (comp_mem_finiteRank _ hG) (comp_mem_finiteRank _ (mem_finiteRank_comp hG J))
  set V : Submodule ℝ E := A.ker with hV
  have hVmem : ∀ x, x ∈ V ↔ G x = 0 ∧ G (J x) = 0 := fun x => by simp [hV, hA]
  have hJV : ∀ x ∈ V, J x ∈ V := fun x hx => by
    rw [hVmem] at hx ⊢
    exact ⟨hx.2, by rw [hJJ, map_neg, hx.1, neg_zero]⟩
  have : FiniteDimensional ℝ (E ⧸ V) := A.toLinearMap.quotKerEquivRange.symm.finiteDimensional
  obtain ⟨q, hqV, hq, hqJ⟩ := exists_projection_comm hJ
    (Submodule.ClosedComplemented.of_finiteDimensional_quotient A.isClosed_ker) hJV
  have hSV : ∀ x ∈ V, S x = U x := fun x hx => by rw [hUx, ((hVmem x).1 hx).1, add_zero]
  -- its image
  set V' : Submodule ℝ F := V.map (U : E →ₗ[ℝ] F) with hV'
  have hUV : ∀ x ∈ V, U x ∈ V' := fun x hx => ⟨x, hx, rfl⟩
  have hUV' : ∀ y ∈ V', U.symm y ∈ V := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  have hJV' : ∀ y ∈ V', J' y ∈ V' := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨J x, hJV x hx, ?_⟩
    change U (J x) = J' (U x)
    rw [← hSV x hx, ← hSV _ (hJV x hx), hSJ]
  obtain ⟨r, hrV, hr, hrJ⟩ := exists_projection_comm hJ' (V := V')
    ⟨((U : E →L[ℝ] F) ∘L q ∘L (U.symm : F →L[ℝ] E)).codRestrict V' fun y => hUV _ (hqV _),
      fun y => Subtype.ext (by
        change U (q (U.symm y)) = y
        rw [hq _ (hUV' _ y.2), U.apply_symm_apply])⟩ hJV'
  -- the complements
  have hqq : ∀ x, x - q x ∈ q.ker := fun x => by simp [hq _ (hqV x)]
  have hrr : ∀ y, y - r y ∈ r.ker := fun y => by simp [hr _ (hrV y)]
  let φ : q.ker ≃ₗ[ℝ] r.ker :=
    { toFun x := ⟨U x - r (U x), hrr _⟩
      map_add' x y := Subtype.ext (by simp; abel)
      map_smul' c x := Subtype.ext (by simp [smul_sub])
      invFun y := ⟨U.symm y - q (U.symm y), hqq _⟩
      left_inv x := Subtype.ext (by
        have h1 : q x = 0 := x.2
        simp [hq _ (hUV' _ (hrV (U x))), h1])
      right_inv y := Subtype.ext (by
        have h1 : r y = 0 := y.2
        simp [hr _ (hUV _ (hqV (U.symm y))), h1]) }
  have : FiniteDimensional ℝ q.ker := by
    refine Module.Finite.of_injective (V.mkQ ∘ₗ q.ker.subtype)
      ((injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_)
    have h1 : (x : E) ∈ V := (Submodule.Quotient.mk_eq_zero V).1 hx
    exact (hq _ h1).symm.trans x.2
  have : FiniteDimensional ℝ r.ker := φ.finiteDimensional
  have hJq : ∀ x ∈ q.ker, J x ∈ q.ker := fun x hx => by
    change q (J x) = 0
    rw [hqJ, show q x = 0 from hx, map_zero]
  have hJr : ∀ y ∈ r.ker, J' y ∈ r.ker := fun y hy => by
    change r (J' y) = 0
    rw [hrJ, show r y = 0 from hy, map_zero]
  obtain ⟨ψ, hψ⟩ := exists_linearEquiv_comm (J := J.toLinearMap.restrict hJq)
    (J' := J'.toLinearMap.restrict hJr) (by ext x; simp [hJJ]) (by ext x; simp [hJJ'])
    φ.finrank_eq
  let Ψ := ψ.toContinuousLinearEquiv
  obtain ⟨π, hπ⟩ : ∃ π : E →L[ℝ] q.ker, ∀ x, (π x : E) = x - q x :=
    ⟨(.id ℝ E - q : E →L[ℝ] E).codRestrict q.ker hqq, fun _ => rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : F →L[ℝ] r.ker, ∀ y, (ρ y : F) = y - r y :=
    ⟨(.id ℝ F - r : F →L[ℝ] F).codRestrict r.ker hrr, fun _ => rfl⟩
  have hπV : ∀ x ∈ V, π x = 0 := fun x hx => Subtype.ext (by simp [hπ, hq x hx])
  have hπk : ∀ x : q.ker, π x = x := fun x => Subtype.ext (by simp [hπ])
  have hρV : ∀ y ∈ V', ρ y = 0 := fun y hy => Subtype.ext (by simp [hρ, hr y hy])
  have hρk : ∀ y : r.ker, ρ y = y := fun y => Subtype.ext (by simp [hρ])
  refine ⟨S ∘L q + r.ker.subtypeL ∘L Ψ ∘L π, .of_inverse
    (g := U.symm ∘L r + q.ker.subtypeL ∘L Ψ.symm ∘L ρ) ?_ ?_, ?_, ?_⟩
  · ext y
    have h1 := hUV' _ (hrV y)
    simp [hq _ h1, hSV _ h1, hπV _ h1, hπk, hρ]
  · ext x
    have h1 := hUV _ (hqV x)
    simp [hSV _ (hqV x), hr _ h1, hρV _ h1, hρk, hπ]
  · ext x
    have h1 : π (J x) = J.toLinearMap.restrict hJq (π x) := Subtype.ext (by simp [hπ, hqJ])
    have h2 : Ψ (π (J x)) = J'.toLinearMap.restrict hJr (Ψ (π x)) := by
      rw [h1]
      exact hψ _
    simp [hqJ, hSJ, h2]
  · have h1 : T - (S ∘L q + r.ker.subtypeL ∘L Ψ ∘L π) =
        (T - S) + (S ∘L q.ker.subtypeL - r.ker.subtypeL ∘L Ψ) ∘L π := by
      ext x
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        ContinuousLinearEquiv.coe_coe, hπ, map_sub]
      abel
    rw [h1]
    exact add_mem hTS (finiteRank_le_approximable (mem_finiteRank_comp
      (mem_finiteRank_of_finiteDimensional _ (.inl inferInstance)) π))

end FurtherProofs.PropertyP
