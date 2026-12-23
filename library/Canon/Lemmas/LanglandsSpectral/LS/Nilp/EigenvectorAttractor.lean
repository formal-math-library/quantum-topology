import Canon.Lemmas.LanglandsSpectral.LS.Nilp.OrbitAttractor
import Canon.Lemmas.StatementNotions.RegularSlice.BorelElement

/-!
# The points that keep a line in the Lie algebra

Let `e` be a vector of the Lie algebra of a connected reductive group which is not central.  The
points that keep the line of `e`, and fix `e` if it is not nilpotent, lie in a conjugate of the
attractor of a cocharacter that does not vanish on all roots.  For a nilpotent vector this is its
parabolic subgroup.  In general the points fix the semisimple part of `e`, which is conjugate to a
vector of the torus.

## Main results

* `LanglandsSpectral.exists_attractor_of_forall_eigenvector`
-/

noncomputable section

universe u v

open HopfAlgebra Module SatakeTheory.Parabolic WithConv

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace LanglandsSpectral

variable {k M : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing M] [HopfAlgebra k M]
  [Algebra.FiniteType k M] [ConnectedSpace (PrimeSpectrum M)] (hM : IsReductive k M)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {φ : M →ₐc[k] AddMonoidAlgebra k X} {ι : Type v}
  [Finite ι] {R : RootDatum ι X (Module.Dual ℤ X)} [R.IsReduced] (F : RootDecomposition φ R)

include hM F

/-- **The points that keep the line of a nilpotent vector** lie in a conjugate of an attractor. -/
theorem exists_attractor_of_mem_nilpotentCone {N : FDComod k M}
    (hnd : (LieModule.traceForm k (PointDerivation k M) N).Nondegenerate)
    {e : PointDerivation k M} (he : e ∈ nilpotentCone k M) (he0 : e ≠ 0) :
    ∃ (g : WithConv (M →ₐ[k] k)) (l : X →+ ℤ) (i : ι), l (R.root i) ≠ 0 ∧
      ∀ (p : WithConv (M →ₐ[k] k)) (c : k), lieAdjointRepresentation k M p e = c • e →
        ∀ a ∈ attractorIdeal (innerAction φ) l, (g * p * g⁻¹).ofConv a = 0 := by
  obtain ⟨g, f, hf, x, hx⟩ := exists_conj_lie_mem_torus hM F hnd he
  set e' := lieAdjointRepresentation k M g e with he'
  have hn : e' ∈ nilpotentCone k M := lieAdjointRepresentation_mem_nilpotentCone g he
  have he0' : e' ≠ 0 := fun h => he0 (by
    rw [← adjointRepresentation_inv_self g e, ← he', h, map_zero])
  obtain ⟨l, hl⟩ := exists_attractorIdeal_eq hnd hn hf F hx
  obtain ⟨i, hi⟩ : ∃ i, l (R.root i) ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨I, -, hI, -, hlie⟩ := exists_isHopfIdeal_eq_span hnd hn hf
    refine he0' (hnd.2 e' fun ξ => apply_eq_zero_of_mem_weightAtLeast_zero _ traceForm_lie_left hf
      (hlie ξ ?_))
    rw [hI, ← hl]
    have h1 : ξ ∈ (idealLie k (attractorIdeal (innerAction φ) l)).toSubmodule := by
      rw [toSubmodule_idealLie_attractor F l, show {i | 0 ≤ l (R.root i)} = Set.univ from
        Set.eq_univ_of_forall fun i => (h i).ge]
      change ξ ∈ LinearMap.range (torusLieHom φ) ⊔ Submodule.span k (F.rootVec '' Set.univ)
      rw [Set.image_univ, F.span_eq_top]
      trivial
    exact h1
  refine ⟨g, l, i, hi, fun p c hp a ha => ?_⟩
  let q := g * p * g⁻¹
  have hq : lieAdjointRepresentation k M q e' = c • e' := by
    rw [he', ← map_smul, ← hp]
    simp only [q, map_mul, Module.End.mul_apply, adjointRepresentation_inv_self]
  have hc : c • lieAdjointRepresentation k M q⁻¹ e' = e' := by
    rw [← map_smul, ← hq, adjointRepresentation_inv_self]
  have hc0 : c ≠ 0 := fun h => he0' (by rw [← hc, h, zero_smul])
  have hV : lieAdjointRepresentation k M q⁻¹ e' ∈ weightAtLeast k ⁅e', f⁆ 2 :=
    (Submodule.smul_mem_iff _ hc0).1 (hc.symm ▸ mem_weightAtLeast_two hf)
  rw [hl] at ha
  refine (Ideal.span_le.2 ?_ : _ ≤ RingHom.ker q.ofConv) ha
  rintro _ ⟨η, hη, rfl⟩
  exact (point_orbitFunction _ q η).trans ((forall_orthogonal_iff hnd q e' _).2 hV η hη)

omit [R.IsReduced] in
/-- **The points that fix a semisimple vector** lie in a conjugate of an attractor. -/
theorem exists_attractor_of_isSemisimple {s : PointDerivation k M}
    (hs : (LieAlgebra.ad k (PointDerivation k M) s).IsSemisimple)
    (hs0 : s ∉ LieAlgebra.center k (PointDerivation k M)) :
    ∃ (g : WithConv (M →ₐ[k] k)) (l : X →+ ℤ) (i : ι), l (R.root i) ≠ 0 ∧
      ∀ p : WithConv (M →ₐ[k] k), lieAdjointRepresentation k M p s = s →
        ∀ a ∈ attractorIdeal (innerAction φ) l, (g * p * g⁻¹).ofConv a = 0 := by
  have : Algebra.FiniteType k (AddMonoidAlgebra k X) :=
    .of_surjective (φ : M →ₐ[k] AddMonoidAlgebra k X) F.surjective
  have : AddGroup.FG X := AddMonoidAlgebra.finiteType_iff_group_fg.1 this
  have : Module.Finite ℤ X := Module.Finite.iff_addGroup_fg.2 this
  have hρ (g : WithConv (M →ₐ[k] k)) (x y : PointDerivation k M) :
      lieAdjointRepresentation k M g ⁅x, y⁆ =
        ⁅lieAdjointRepresentation k M g x, lieAdjointRepresentation k M g y⁆ :=
    PointDerivation.adjoint_bracket g.ofConv x y
  have hcen {z : PointDerivation k M} (hz : z ∈ LieAlgebra.center k (PointDerivation k M))
      (y : PointDerivation k M) : ⁅y, z⁆ = 0 := (LieModule.mem_maxTrivSubmodule k _ _ _).1 hz y
  let D := LieAlgebra.derivedSeries k (PointDerivation k M) 1
  obtain ⟨z, hz, y, hy, rfl⟩ := (LieSubmodule.mem_sup _ _ s).1
    ((LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center
      hM.radical_eq_center).sup_eq_top ▸ LieSubmodule.mem_top s)
  have hy' : (LieAlgebra.ad k D ⟨y, hy⟩).IsSemisimple := by
    have h : LieAlgebra.ad k (PointDerivation k M) (z + y) = LieAlgebra.ad k _ y := by
      rw [map_add, add_eq_right]
      exact LinearMap.ext fun x => by rw [LieAlgebra.ad_apply, ← lie_skew, hcen hz]; simp
    have hinv : D.toSubmodule ∈ (LieAlgebra.ad k (PointDerivation k M) y).invtSubmodule :=
      fun x hx => D.lie_mem hx
    exact (h ▸ hs).restrict hinv
  obtain ⟨c, m, v, α, hc, hcmem⟩ := LieAlgebra.exists_isRootSpanned_mem hM.radical_eq_center hy'
  obtain ⟨g, hg⟩ := hc.exists_map_eq hasExponentials_adjointRepresentation hρ F.isRootSpanned
  obtain ⟨h, hh⟩ := hc.exists_regular
  obtain ⟨x, hx⟩ := hg _ (add_mem (hc.mem_of_lie_eq_zero hh (hcen hz h)) hcmem)
  obtain ⟨b, rfl⟩ := exists_torusVector_eq x
  rw [LieHom.coe_toLinearMap, map_torusVector] at hx
  obtain ⟨i, hi⟩ : ∃ i, b (R.root i) ≠ 0 := by
    by_contra h
    push Not at h
    refine hs0 ((LieModule.mem_maxTrivSubmodule k _ _ _).2 fun η => ?_)
    have h1 : lieAdjointRepresentation k M g ⁅η, z + y⁆ = 0 := by
      have := Fintype.ofFinite ι
      obtain ⟨b', d, hd⟩ := F.exists_eq_add_sum (lieAdjointRepresentation k M g η)
      rw [hρ, ← hx, hd, ← lie_skew, lie_add, lie_torusLie_torusLie, lie_sum]
      simp [F.lie_torus, h]
    rw [← adjointRepresentation_inv_self g ⁅η, z + y⁆, h1, map_zero]
  let b' : X →+ k := (b (R.root i))⁻¹ • b
  obtain ⟨l, hl, m, hm, hlm⟩ := exists_addMonoidHom_int b'
  refine ⟨g, l, i, ?_, fun p hp a ha => ?_⟩
  · rw [hlm (R.root i) 1 (by simp [b', hi]), mul_one]
    exact hm.ne'
  let q := g * p * g⁻¹
  have hq : lieAdjointRepresentation k M q (PointDerivation.map φ (torusVector k X b')) =
      PointDerivation.map φ (torusVector k X b') := by
    have h1 : PointDerivation.map φ (torusVector k X b') =
        (b (R.root i))⁻¹ • lieAdjointRepresentation k M g (z + y) := by
      rw [← hx, map_torusVector]
      exact map_smul (torusLieHom φ) _ b
    rw [h1, map_smul]
    conv_rhs => rw [← hp]
    simp only [q, map_mul, Module.End.mul_apply, adjointRepresentation_inv_self]
  refine (Ideal.span_le.2 ?_ : attractorIdeal (innerAction φ) l ≤ RingHom.ker q.ofConv) ha
  rintro a ⟨y, hy, ha⟩
  exact apply_eq_zero_of_adjoint_eq hq (by
    rw [characterDifferential_torusVector]
    exact hl y hy.ne) ha

omit [ConnectedSpace (PrimeSpectrum M)] [Module.Free ℤ X] [Finite ι] [R.IsReduced] hM F in
/-- A point that fixes a vector fixes its semisimple part. -/
theorem lieAdjointRepresentation_semisimplePart {p : WithConv (M →ₐ[k] k)}
    {e : PointDerivation k M} (h : lieAdjointRepresentation k M p e = e) :
    lieAdjointRepresentation k M p e.semisimplePart = e.semisimplePart := by
  obtain ⟨N, hN⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := M)
  refine FDComod.lieAction_injective hN ?_
  let P : End k N := N.toRightComodule.convAction (toConv p.ofConv.toLinearMap)
  let P' : End k N := N.toRightComodule.convAction (toConv (pointInv p.ofConv).toLinearMap)
  have hP : P * P' = 1 := by
    rw [← map_mul, ← AlgHom.toLinearMap_convMul p (toConv (pointInv p.ofConv)),
      show p * toConv (pointInv p.ofConv) = 1 from mul_inv_cancel p, AlgHom.toLinearMap_convOne,
      map_one]
  have hP' : P' * P = 1 := by
    rw [← map_mul, ← AlgHom.toLinearMap_convMul (toConv (pointInv p.ofConv)) p,
      show toConv (pointInv p.ofConv) * p = 1 from inv_mul_cancel p, AlgHom.toLinearMap_convOne,
      map_one]
  have hconj (ξ : PointDerivation k M) :
      N.lieAction (lieAdjointRepresentation k M p ξ) = P * N.lieAction ξ * P' := by
    change N.toRightComodule.convAction
      (toConv (PointDerivation.toForm k M (PointDerivation.adjoint p.ofConv ξ))) = _
    rw [PointDerivation.toConv_toForm_adjoint, map_mul, map_mul]
    rfl
  have hcomm : P * N.lieAction e = N.lieAction e * P := by
    conv_rhs => rw [← h, hconj, mul_assoc, hP', mul_one]
  have hss : P * N.lieAction e.semisimplePart = N.lieAction e.semisimplePart * P := by
    have h1 := N.toRightComodule.lieAction_semisimplePart e
    change N.lieAction e.semisimplePart = _ at h1
    rw [h1]
    have h2 := N.toRightComodule.iSup_maxGenEigenspace_lieAction e
    exact LinearMap.ext fun v => Module.End.semisimplePart_intertwine h2 h2 P
      (fun v => LinearMap.congr_fun hcomm v) v
  rw [hconj, hss, mul_assoc, hP, mul_one]

omit [ConnectedSpace (PrimeSpectrum M)] [Module.Free ℤ X] [Finite ι] [R.IsReduced] hM F in
/-- The difference of a vector and its semisimple part is nilpotent. -/
theorem sub_semisimplePart_mem_nilpotentCone (e : PointDerivation k M) :
    e - e.semisimplePart ∈ nilpotentCone k M := fun N => by
  have h1 := N.toRightComodule.lieAction_semisimplePart e
  change N.lieAction e.semisimplePart = _ at h1
  rw [action_eq_lieAction, map_sub, h1]
  exact Module.End.isNilpotent_sub_semisimplePart_of_finite _ _

/-- **The points that keep the line of a vector which is not central**, and fix it if it is not
nilpotent, lie in a conjugate of an attractor. -/
theorem exists_attractor_of_forall_eigenvector {N : FDComod k M}
    (hnd : (LieModule.traceForm k (PointDerivation k M) N).Nondegenerate)
    {e : PointDerivation k M} (he : e ∉ LieAlgebra.center k (PointDerivation k M))
    {S : Set (WithConv (M →ₐ[k] k))}
    (hc : ∀ p ∈ S, ∃ c : k, lieAdjointRepresentation k M p e = c • e)
    (h : (∀ p ∈ S, lieAdjointRepresentation k M p e = e) ∨ e ∈ nilpotentCone k M) :
    ∃ (g : WithConv (M →ₐ[k] k)) (l : X →+ ℤ) (i : ι), l (R.root i) ≠ 0 ∧
      ∀ p ∈ S, ∀ a ∈ attractorIdeal (innerAction φ) l, (g * p * g⁻¹).ofConv a = 0 := by
  by_cases hn : e ∈ nilpotentCone k M
  · obtain ⟨g, l, i, hi, h⟩ := exists_attractor_of_mem_nilpotentCone hM F hnd hn
      fun h0 => he (h0 ▸ zero_mem _)
    exact ⟨g, l, i, hi, fun p hp => (hc p hp).elim (h p)⟩
  have hfix := h.resolve_right hn
  by_cases hs : e.semisimplePart ∈ LieAlgebra.center k (PointDerivation k M)
  · obtain ⟨g, l, i, hi, h⟩ := exists_attractor_of_mem_nilpotentCone hM F hnd
      (sub_semisimplePart_mem_nilpotentCone e) fun h0 => he (sub_eq_zero.1 h0 ▸ hs)
    exact ⟨g, l, i, hi, fun p hp => h p 1 (by
      rw [map_sub, hfix p hp, lieAdjointRepresentation_semisimplePart (hfix p hp), one_smul])⟩
  · obtain ⟨g, l, i, hi, h⟩ := exists_attractor_of_isSemisimple hM F
      (StatementNotions.isSemisimple_ad_semisimplePart e) hs
    exact ⟨g, l, i, hi, fun p hp => h p (lieAdjointRepresentation_semisimplePart (hfix p hp))⟩

end LanglandsSpectral

end
