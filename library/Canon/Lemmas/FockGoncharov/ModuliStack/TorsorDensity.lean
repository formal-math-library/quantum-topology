/-
Open parts of torsors over a domain.
-/
import Canon.AlgebraicGeometry.Group.Torsor.Associated
import Canon.Lemmas.ComplementaryLemmas.GeometricSpace.Points
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Dense parts of torsors

A torsor is trivial after a faithfully flat base change.  So in a torsor over the spectrum of a
domain every nonempty open part has points above every nonempty open part of the base.

## Main statement

* `AlgebraicGeometry.Prestack.QuotientStack.exists_proj_ne_zero`: there are such points.
-/

open CategoryTheory TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Prestack.QuotientStack

variable {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {X : CommAlgCat.{u} k ⥤ Type u}
  [∀ R, MulAction (G.obj R) (X.obj R)]

/-- **Parts of a torsor over a domain.**  If a torsor over the spectrum of a domain `B` has a point
over a field that is mapped to an open subfunctor `U`, then it has such a point above the open part
`d ≠ 0` of the base. -/
theorem exists_proj_ne_zero {B : CommAlgCat.{u} k} [IsDomain B] (a : QuotientStack G X B)
    {U : Subfunctor X} (hU : ComplementaryLemmas.GeometricSpace.IsOpenSub U) {d : B} (hd : d ≠ 0)
    {K : CommAlgCat.{u} k} (hK : IsField K) {e : a.tot.obj K} (he : a.map.app K e ∈ U.obj K) :
    ∃ L : CommAlgCat.{u} k, IsField L ∧ ∃ e' : a.tot.obj L, a.map.app L e' ∈ U.obj L ∧
      (a.proj.app L e').hom d ≠ 0 := by
  obtain ⟨B₁, φ, hφ, e₁, he₁, hloc⟩ := a.isTorsor.locallyTrivial B (𝟙 B)
  have := a.isTorsor
  algebraize [φ.hom.toRingHom]
  have : IsScalarTower k B B₁ := .of_algebraMap_eq fun c => (φ.hom.commutes c).symm
  -- over a field `L` the point `e` is a translate of `e₁`
  obtain ⟨L, hL, i, ψ, h⟩ : ∃ (L : CommAlgCat.{u} k) (_ : IsField L) (i : K ⟶ L) (ψ : B₁ ⟶ L),
      (a.proj.app K e : B ⟶ K) ≫ i = φ ≫ ψ := by
    let v : B ⟶ K := a.proj.app K e
    let _ : Algebra B K := v.hom.toRingHom.toAlgebra
    have : IsScalarTower k B K := .of_algebraMap_eq fun c => (v.hom.commutes c).symm
    have : Nontrivial K := hK.nontrivial
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (K ⊗[B] B₁)
    refine ⟨.of k ((K ⊗[B] B₁) ⧸ M), (Ideal.Quotient.maximal_ideal_iff_isField_quotient M).1 hM,
      CommAlgCat.ofHom ((Ideal.Quotient.mkₐ k M).comp Algebra.TensorProduct.includeLeft),
      CommAlgCat.ofHom ((Ideal.Quotient.mkₐ k M).comp
        ((Algebra.TensorProduct.includeRight : B₁ →ₐ[B] K ⊗[B] B₁).restrictScalars k)),
      CommAlgCat.hom_ext (AlgHom.ext fun b => congrArg (Ideal.Quotient.mk M) ?_)⟩
    exact (Algebra.TensorProduct.algebraMap_apply b).symm.trans
      (Algebra.TensorProduct.algebraMap_apply' b)
  obtain ⟨g, hg, -⟩ := hloc L ψ (a.tot.map i e)
    ((NatTrans.naturality_apply a.proj i e).trans (h.trans (Category.id_comp _).symm))
  -- a translate of `e₁` over an algebra `C` that is flat over `B`
  let C : CommAlgCat.{u} k := .of k (B₁ ⊗[k] L)
  let j₁ : B₁ ⟶ C := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let j₂ : L ⟶ C := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  let μ : C ⟶ L := CommAlgCat.ofHom (Algebra.TensorProduct.lift ψ.hom (AlgHom.id k L)
    fun _ _ => Commute.all _ _)
  have hμ₁ : j₁ ≫ μ = ψ := CommAlgCat.hom_ext
    (Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ => Commute.all _ _)
  have hμ₂ : j₂ ≫ μ = 𝟙 L := CommAlgCat.hom_ext
    (Algebra.TensorProduct.lift_comp_includeRight' _ _ fun _ _ => Commute.all _ _)
  let e₂ : a.tot.obj C := (G.map j₂).hom g • a.tot.map j₁ e₁
  have hμ : a.tot.map μ e₂ = a.tot.map i e := by
    rw [a.isTorsor.map_smul, ← ConcreteCategory.comp_apply, ← G.map_comp, hμ₂,
      ← ConcreteCategory.comp_apply, ← a.tot.map_comp, hμ₁, G.map_id]
    exact hg
  obtain ⟨J, hJ⟩ := hU C (a.map.app C e₂)
  have hμJ : J.map μ.hom = ⊤ := (hJ L μ).1 (by
    rw [← NatTrans.naturality_apply, hμ, NatTrans.naturality_apply]
    exact U.map i he)
  let _ := hL.toField
  obtain ⟨c, hcJ, hc⟩ : ∃ c ∈ J, μ.hom c ≠ 0 := by
    by_contra! h0
    exact bot_ne_top ((Ideal.map_eq_bot_iff_le_ker μ.hom).2 h0 ▸ hμJ)
  -- no power of `c` is killed by a power of `d`
  have hcd : ¬ IsNilpotent (c * j₁.hom (φ.hom d)) := by
    rintro ⟨N, hN⟩
    have : Module.Flat B (B₁ ⊗[k] L) := .trans B B₁ _
    have h1 : d ^ N • (c ^ N : B₁ ⊗[k] L) = 0 := by
      rw [Algebra.smul_def, mul_comm, map_pow, ← mul_pow]
      exact hN
    rw [smul_eq_zero_iff_right (pow_ne_zero N hd)] at h1
    exact pow_ne_zero N hc ((map_pow μ.hom c N).symm.trans ((congrArg μ.hom h1).trans (map_zero _)))
  obtain ⟨q, hq, hcq⟩ : ∃ q : Ideal C, q.IsPrime ∧ c * j₁.hom (φ.hom d) ∉ q := by
    rw [nilpotent_iff_mem_prime] at hcd
    push Not at hcd
    exact hcd
  let f : C ⟶ .of k q.ResidueField := CommAlgCat.ofHom (IsScalarTower.toAlgHom k C _)
  have hf : f.hom (c * j₁.hom (φ.hom d)) ≠ 0 := fun h0 =>
    hcq (Ideal.algebraMap_residueField_eq_zero.1 h0)
  rw [map_mul, mul_ne_zero_iff] at hf
  refine ⟨_, Field.toIsField q.ResidueField, a.tot.map f e₂, ?_, ?_⟩
  · rw [NatTrans.naturality_apply, hJ]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hcJ) (isUnit_iff_ne_zero.2 hf.1)
  · have h1 : a.proj.app C e₂ = φ ≫ j₁ := by
      rw [a.isTorsor.app_smul, NatTrans.naturality_apply, he₁]
      exact congrArg (· ≫ j₁) (Category.id_comp φ)
    rw [NatTrans.naturality_apply, h1]
    exact hf.2

end AlgebraicGeometry.Prestack.QuotientStack
