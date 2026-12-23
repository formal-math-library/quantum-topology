import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.PlaneFamily.DeterminantClass

/-!
# Families of planes whose first Chern class generates

When the non-zero Plücker vectors of a family of complex planes over a path connected base map
over the base to a space without second cohomology, a class of degree two of the base dies on
them.  By the Gysin sequence of the determinant line it is a multiple of the first Chern class.
The punctured four-space is such a space, so this applies over the projective line to families
whose determinant line is the tautological one or its dual, with no computation of a degree.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.isDeterminantClass_map_det`: the
  Thom class of the line.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.exists_eq_zsmul_chernClass`: the
  multiple. -/

open Set Function AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology
  FurtherProofs.DInvariant.FloerAnalysis OpenCochains FurtherProofs.DInvariant.OpenCochains

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

open FurtherProofs.DInvariant

variable {B V : Type} [TopologicalSpace B] [TopologicalSpace V] [SecondCountableTopology B]
  [PathConnectedSpace B] {N : ℕ}

omit [PathConnectedSpace B] in
/-- The pull-back of the Thom class of the determinant line by the determinant is a determinant
class. -/
theorem isDeterminantClass_map_det (T : PlaneFamily B N) :
    T.IsDeterminantClass (relativeCohomology.map ℤ ℤ 2 T.det T.mapsTo_det
      (T.lineAtlas.thomClass ℤ)) := fun F x => by
  have hc : MapsTo coordDet coordIndependent ({0}ᶜ : Set ℂ) := mapsTo_preimage _ _
  have h : MapsTo ((F.lineFibre x).comp coordDet) coordIndependent T.lineNeZero :=
    (F.mapsTo_lineFibre x).comp hc
  have h1 : MapsTo (T.det.comp (F.pairs x)) coordIndependent T.lineNeZero :=
    T.mapsTo_det.comp (F.mapsTo_pairs x)
  have e : T.det.comp (F.pairs x) = (F.lineFibre x).comp coordDet :=
    ContinuousMap.ext fun p => Subtype.ext (Prod.ext rfl
      (plucker_comb (F.fst (x : B)) (F.snd (x : B)) p.1.1 p.1.2 p.2.1 p.2.2))
  refine (relativeCohomology.map_map ℤ ℤ 2 T.det (F.pairs x) T.mapsTo_det (F.mapsTo_pairs x)
    (T.lineAtlas.thomClass ℤ) h1).trans ?_
  rw [LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ 2 h1 h e),
    ← relativeCohomology.map_map ℤ ℤ 2 (F.lineFibre x) coordDet (F.mapsTo_lineFibre x) hc _ h,
    F.map_lineFibre_thomClass x]

/-- **The first Chern class generates** when the non-zero Plücker vectors map over the base to a
space without second cohomology. -/
theorem exists_eq_zsmul_chernClass (T : PlaneFamily B N)
    (hV : Subsingleton (singularCohomologyB ℤ V ℤ 2)) (p : C(V, B)) (Λ : C(↥T.lineNeZero, V))
    (hΛ : ∀ M, p (Λ M) = T.lineProj M.1) (β : singularCohomologyB ℤ B ℤ 2) :
    ∃ m : ℤ, β = m • T.chernClass ℤ := by
  have hz : ∀ b, ∃ u ∈ T.plane b, ∃ v ∈ T.plane b,
      (0 : Fin N → Fin N → ℂ) = plucker u v := fun b =>
    ⟨0, T.zero_mem_plane b, 0, T.zero_mem_plane b, by funext i k; simp [plucker]⟩
  let z : C(B, T.Line) :=
    ⟨fun b => ⟨(b, 0), hz b⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩
  have hzq : (z.comp T.lineProj).Homotopic (ContinuousMap.id T.Line) := by
    have hm : ∀ p : unitInterval × T.Line, ∃ u ∈ T.plane p.2.1.1, ∃ v ∈ T.plane p.2.1.1,
        ((p.1 : ℝ) : ℂ) • p.2.1.2 = plucker u v := fun p => by
      obtain ⟨u, hu, v, hv, e⟩ := p.2.2
      exact ⟨_, T.smul_mem_plane hu _, v, hv, by rw [e, plucker_smul_left]⟩
    have hc : Continuous fun p : unitInterval × T.Line =>
        ((p.2.1.1, ((p.1 : ℝ) : ℂ) • p.2.1.2) : B × (Fin N → Fin N → ℂ)) := by fun_prop
    refine ⟨⟨⟨fun p => (⟨(p.2.1.1, ((p.1 : ℝ) : ℂ) • p.2.1.2), hm p⟩ : T.Line), hc.subtype_mk hm⟩,
      fun p => ?_, fun p => ?_⟩⟩
    · refine Subtype.ext (Prod.ext rfl ?_)
      change (((0 : unitInterval) : ℝ) : ℂ) • p.1.2 = 0
      simp
    · refine Subtype.ext (Prod.ext rfl ?_)
      change (((1 : unitInterval) : ℝ) : ℂ) • p.1.2 = p.1.2
      simp
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (T.lineAtlas.thomClass ℤ)
  have hT := hasThomIso_of_thomHom (q := T.lineProj)
    fun n => T.lineAtlas.isExactAt_cone_thomHom η hη n
  have hd : pullToComplement ℤ T.lineProj T.lineNeZero 2 β = 0 := by
    rw [pullToComplement, show T.lineProj.comp ((ContinuousMap.id T.Line).restrict T.lineNeZero) =
        p.comp Λ from ContinuousMap.ext fun M => (hΛ M).symm, ← singularCohomologyB.map_map,
      Subsingleton.elim (singularCohomologyB.map ℤ ℤ 2 p β) 0, map_zero]
  obtain ⟨α, hα⟩ := (HasThomIso.pullToComplement_eq_zero_iff (k := 1) (z := z) rfl hzq hT
    (n := 0) β).1 hd
  have he : eulerClass z η = T.chernClass ℤ := by
    obtain ⟨τ, hτ, hτe⟩ : ∃ τ, T.IsDeterminantClass (R := ℤ) τ ∧
        τ = relativeCohomology.map ℤ ℤ 2 T.det T.mapsTo_det (T.lineAtlas.thomClass ℤ) :=
      ⟨_, isDeterminantClass_map_det T, rfl⟩
    rw [← T.chernClass_eq hτ, hτe, ← hη, relativeCohomology.forget_map]
    rw [singularCohomologyB.map_map]
    exact congrArg (fun f => singularCohomologyB.map ℤ ℤ 2 f (absoluteClass η))
      (ContinuousMap.ext fun b => Subtype.ext (Prod.ext rfl (by
        change (0 : Fin N → Fin N → ℂ) = plucker 0 0
        funext i k; simp [plucker])))
  let one : singularCohomologyB ℤ B ℤ 0 := Submodule.Quotient.mk (constantCocycle ℤ B (1 : ℤ))
  let E := singularCohomologyZeroEquivOfPathConnected ℤ B ℤ
  have h1 : E one = 1 :=
    (singularCohomologyZeroEquivOfPathConnected_mk _ (Classical.arbitrary B)).trans rfl
  have hm : α = E α • one := E.injective (by
    rw [show E (E α • one) = E α • E one from map_zsmul E.toAddMonoidHom _ _, h1,
      smul_eq_mul, mul_one])
  refine ⟨E α, ?_⟩
  rw [← hα, he]
  conv_lhs => rw [hm]
  refine (map_zsmul (AddMonoidHom.mk' (fun a : singularCohomologyB ℤ B ℤ 0 =>
    (cupProductB (LinearMap.mul ℤ ℤ) a (T.chernClass ℤ) : singularCohomologyB ℤ B ℤ 2))
    fun a a' => by simp) (E α) one).trans (congrArg (E α • ·) ?_)
  exact eq_of_heq (Sigma.mk.inj_iff.1 (gradedMonoid_mk_cupProductB_constantCocycle_left
    (LinearMap.mul ℤ ℤ) (1 : ℤ) (fun b => one_mul b) (T.chernClass ℤ))).2

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

end
