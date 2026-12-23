import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.GroupSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.UnitFunctions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.UnitSection

/-!
# Maps from tensor products with constant sheaves

The constant sheaves on the charts of a quotient stack belong to the constant functions. So a map
from the tensor product of a presheaf of groups with a constant sheaf is given by its values at the
constant function `1`.

## Main definitions and results

* `WebsterWilliamson.constantOne`: the constant function `1`.
* `WebsterWilliamson.constantTensor_hom_ext`, `WebsterWilliamson.exists_constantTensor_hom`
-/

open CategoryTheory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S : QuotientStack k} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {b : ℤ}

variable (F ℓ b) in
/-- The constant function `1`. -/
def constantOne (p : (Chart S F)ᵒᵖ) : (constantSheaf F ℓ ∅ b : WeilSheaf S F ℤ_[ℓ]).obj.obj p :=
  (.const _ (Submodule.Quotient.mk 1) :
    LocallyConstant (p.unop.locus ∅) (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ p.unop.level))

variable {M : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} ℤ} {N : WeilSheaf S F ℤ_[ℓ]}

theorem groupSection_constantHom (p : (Chart S F)ᵒᵖ) (x : M.obj p) (r : ℤ_[ℓ]) :
    groupSection (constantSheaf F ℓ ∅ b) x ((constantHom (localCohomology.ringModIdeals
      (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : ℤ_[ℓ])})))
        (scalarAut _ (twistUnit k ℓ b))).app p (Submodule.Quotient.mk r :
          ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ p.unop.level)) =
            r • groupSection (constantSheaf F ℓ ∅ b) x (constantOne F ℓ b p) :=
  (congrArg _ (LocallyConstant.ext fun _ ↦ congrArg (Submodule.Quotient.mk
    (p := Ideal.span {(ℓ : ℤ_[ℓ])} ^ p.unop.level)) (mul_one r).symm)).trans
      (map_smul (groupSection (constantSheaf F ℓ ∅ b) x) r _)

/-- A map from the tensor product with a constant sheaf is determined by its values at the constant
function `1`. -/
theorem constantTensor_hom_ext
    {f g : ((groupTensor (etaleTopology S F) ℓ).obj M).obj (constantSheaf F ℓ ∅ b) ⟶ N}
    (h : ∀ p (x : M.obj p), f.hom.app p (groupSection _ x (constantOne F ℓ b p)) =
      g.hom.app p (groupSection _ x (constantOne F ℓ b p))) : f = g := by
  refine groupTensor_hom_ext_of_W ((etaleTopology S F).W_of_isLocallyBijective
    (constantHom _ _)) fun p x n ↦ ?_
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ n
  have e := groupSection_constantHom (F := F) (b := b) p x r
  refine (congrArg (f.hom.app p) e).trans (Eq.trans ?_ (congrArg (g.hom.app p) e).symm)
  exact (map_smul (f.hom.app p).hom r _).trans
    ((congrArg (r • ·) (h p x)).trans (map_smul (g.hom.app p).hom r _).symm)

/-- A map from the tensor product with a constant sheaf, by its values at the constant function
`1`. -/
theorem exists_constantTensor_hom (φ : ∀ p, M.obj p →+ N.obj.obj p)
    (hℓ : ∀ p x, ℓ ^ p.unop.level • φ p x = 0) (hφ : ∀ {p q : (Chart S F)ᵒᵖ} (f : p ⟶ q)
      (x : M.obj p), N.obj.map f (φ p x) = (twistUnit k ℓ b ^ f.unop.power).1 • φ q (M.map f x)) :
    ∃ f : ((groupTensor (etaleTopology S F) ℓ).obj M).obj (constantSheaf F ℓ ∅ b) ⟶ N,
      ∀ p x, f.hom.app p (groupSection _ x (constantOne F ℓ b p)) = φ p x := by
  let ψ (p : (Chart S F)ᵒᵖ) (x : M.obj p) :
      (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ p.unop.level) →ₗ[ℤ_[ℓ]] N.obj.obj p :=
    Submodule.liftQ _ (.toSpanSingleton ℤ_[ℓ] _ (φ p x)) fun r hr ↦ by
      rw [Ideal.span_singleton_pow] at hr
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, mul_smul, ← Nat.cast_pow,
        Nat.cast_smul_eq_nsmul, hℓ, smul_zero]
  obtain ⟨f, hf⟩ := exists_groupTensor_hom_of_W (N := constantSheaf F ℓ ∅ b) (N' := N)
    ((etaleTopology S F).W_of_isLocallyBijective (constantHom _ _)) ψ
    (fun p x y ↦ LinearMap.ext fun n ↦ by
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ n
      exact (congrArg (r • ·) (map_add (φ p) x y)).trans (smul_add r _ _)) fun {p q} f x n ↦ by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ n
    refine (congrArg (ψ q _) (valueMap_scalarAut_mk f.unop _ r)).trans
      ((map_smul (ψ q _) _ _).trans (Eq.trans ?_ (map_smul (N.obj.map f).hom r _).symm))
    exact (smul_comm _ r _).trans (congrArg (r • ·) (hφ f x).symm)
  have e (p : (Chart S F)ᵒᵖ) (x : M.obj p) :=
    (groupSection_constantHom (F := F) (b := b) p x 1).trans (one_smul ℤ_[ℓ] _)
  exact ⟨f, fun p x ↦ (congrArg (f.hom.app p) (e p x).symm).trans
    ((hf p x _).trans (one_smul ℤ_[ℓ] _))⟩

end WebsterWilliamson
