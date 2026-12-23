import Canon.Lemmas.LanglandsStatement.Satake.AmbientFamilies

/-!
# The points of the Grassmannian are the direct summands

The points of the Grassmannian of `d`-dimensional subspaces of `k^ι` with values in a `k`-algebra
`A` are the direct summands of `A^ι` of rank `d`, naturally in `A`; the point of a matrix with an
invertible maximal minor is the span of its rows.

## Main definitions and results

* `Grassmannian.rankAtStalk_orth`: the orthogonal of a submodule has the rank of the quotient.
* `Grassmannian.summandsEquiv`: the points are the direct summands of rank `d`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MainEquivalence.LatticeModel

namespace Grassmannian

section Rank

variable {A : Type u} [CommRing A] {ι : Type u} [Fintype ι]

/-- The ranks of a direct summand of `A^ι` and of the quotient by it add up to the size of `ι`. -/
theorem rankAtStalk_add_rankAtStalk_quotient (N : Submodule A (ι → A))
    [Module.Projective A ((ι → A) ⧸ N)] (p : PrimeSpectrum A) :
    Module.rankAtStalk (R := A) N p + Module.rankAtStalk (R := A) ((ι → A) ⧸ N) p =
      Fintype.card ι := by
  have := p.nontrivial
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  let e := ((LinearMap.exact_subtype_mkQ N).splitSurjectiveEquiv N.injective_subtype ⟨σ, hσ⟩).1
  have hN : Function.Surjective (LinearMap.fst A N _ ∘ₗ e.toLinearMap) :=
    Prod.fst_surjective.comp e.surjective
  have : Module.Finite A N := .of_surjective _ hN
  have : Module.Projective A N := .of_split (e.symm.toLinearMap ∘ₗ LinearMap.inl A N _)
    (LinearMap.fst A N _ ∘ₗ e.toLinearMap)
    (LinearMap.ext fun x ↦ congrArg Prod.fst (e.apply_symm_apply (x, 0)))
  rw [← Pi.add_apply, ← Module.rankAtStalk_prod, ← Module.rankAtStalk_eq_of_equiv e,
    Module.rankAtStalk_eq_finrank_of_free, Module.finrank_pi]
  rfl

/-- The orthogonal of a submodule with projective quotient has the rank of the quotient. -/
theorem rankAtStalk_orth (N : Submodule A (ι → A)) [Module.Projective A ((ι → A) ⧸ N)]
    (p : PrimeSpectrum A) : Module.rankAtStalk (R := A) (orth N) p =
      Module.rankAtStalk (R := A) ((ι → A) ⧸ N) p := by
  have := projective_quotient_orth N
  have h := (isLocallyPresented_doubleSubmodule N).quotient_properties.2.2 p
  let f : (ι ⊕ ι → A) →ₗ[A] ((ι → A) ⧸ N) × ((ι → A) ⧸ orth N) :=
    (N.mkQ ∘ₗ LinearMap.funLeft A A Sum.inl).prod ((orth N).mkQ ∘ₗ LinearMap.funLeft A A Sum.inr)
  have hf : Function.Surjective f := by
    rintro ⟨x, y⟩
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    obtain ⟨y, rfl⟩ := (orth N).mkQ_surjective y
    exact ⟨Sum.elim x y, rfl⟩
  have hker : doubleSubmodule N = LinearMap.ker f := by
    rw [LinearMap.ker_prod, LinearMap.ker_comp, LinearMap.ker_comp, Submodule.ker_mkQ,
      Submodule.ker_mkQ]
    rfl
  rw [Module.rankAtStalk_eq_of_equiv
    (Submodule.quotEquivOfEq _ _ hker ≪≫ₗ f.quotKerEquivOfSurjective hf), Module.rankAtStalk_prod,
    ← rankAtStalk_add_rankAtStalk_quotient (orth N) p, Pi.add_apply] at h
  exact (Nat.add_right_cancel h).symm

end Rank

variable {k : Type u} [CommRing k] {ι : Type u} [Fintype ι] {d : ℕ} {A : Type u} [CommRing A]
  [Algebra k A]

/-- The point of a matrix is the submodule it presents. -/
theorem pointsEquiv_chartPoint {M : Matrix (Fin d) ι A} {J : Fin d → ι}
    (h : IsUnit (M.submatrix id J).det) :
    (pointsEquiv k ι d A ⟨chartPoint M J h, point_toBase M _ _ _⟩).1 = LinearMap.ker M.mulVecLin :=
  have hM : Presents M (LinearMap.ker M.mulVecLin) := ⟨⟨J, h⟩, rfl⟩
  Classifies.submodule_unique (k := k) (pointsEquiv k ι d A _).2
    (LanglandsSatake.isLocallyPresented_ker (exists_rightInverse h).choose_spec)
    (classifies_pointsEquiv _) fun B _ _ _ _ _ _ _ hM' ↦
      (chartPoint_map B M J h (isUnit_minor_map B h)).trans <|
        chartPoint_eq_of_presents (hM.map B) hM' _ _

variable (ι d A) in
/-- The orthogonals of the submodules with quotient of rank `d` are the direct summands of rank
`d`. -/
def orthEquiv : {N : Submodule A (ι → A) // IsLocallyPresented d N} ≃
    {W : Submodule A (ι → A) // Module.Projective A ((ι → A) ⧸ W) ∧
      ∀ p, Module.rankAtStalk (R := A) W p = d} where
  toFun N :=
    have h := N.2.quotient_properties
    have := h.2.1
    ⟨orth N.1, projective_quotient_orth _, fun p ↦ (rankAtStalk_orth _ p).trans (h.2.2 p)⟩
  invFun W :=
    have := W.2.1
    have := projective_quotient_orth W.1
    ⟨orth W.1, isLocallyPresented_of_quotient fun p ↦ by
      rw [← rankAtStalk_orth, orth_orth, W.2.2 p]⟩
  left_inv N :=
    have := N.2.quotient_properties.2.1
    Subtype.ext (orth_orth N.1)
  right_inv W :=
    have := W.2.1
    Subtype.ext (orth_orth W.1)

variable (k ι d A) in
/-- **The points of the Grassmannian are the direct summands of rank `d`**, a submodule being a
direct summand when its quotient is projective. -/
def summandsEquiv : (algebraPoint k A ⟶ grassmannianScheme k ι d) ≃
    {W : Submodule A (ι → A) // Module.Projective A ((ι → A) ⧸ W) ∧
      ∀ p, Module.rankAtStalk (R := A) W p = d} :=
  ({ toFun φ := ⟨φ.left, Over.w φ⟩
     invFun φ := Over.homMk φ.1 φ.2 } : _ ≃ _).trans
    ((pointsEquiv k ι d A).trans (orthEquiv ι d A))

/-- **The bijection with the direct summands is natural.** -/
theorem summandsEquiv_map (φ : algebraPoint k A ⟶ grassmannianScheme k ι d) (B : Type u)
    [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B] :
    (summandsEquiv k ι d B (algebraPointMap k A B ≫ φ)).1 =
      extendSubmodule B (summandsEquiv k ι d A φ).1 := by
  let N := pointsEquiv k ι d A ⟨φ.left, Over.w φ⟩
  have := N.2.quotient_properties.2.1
  refine (congrArg orth ?_).trans (extendSubmodule_orth N.1 B).symm
  exact Classifies.submodule_unique (k := k) (pointsEquiv k ι d B _).2
    (isLocallyPresented_extendSubmodule N.2 B) (classifies_pointsEquiv _)
    ((classifies_pointsEquiv ⟨φ.left, Over.w φ⟩).map B)

/-- **The point of a matrix is the span of its rows.** -/
theorem summandsEquiv_chartPoint (M : Matrix (Fin d) ι A) (J : Fin d → ι)
    (h : IsUnit (M.submatrix id J).det) :
    (summandsEquiv k ι d A (Over.homMk (chartPoint M J h) (point_toBase M _ _ _))).1 =
      Submodule.span A (Set.range M.row) :=
  (congrArg orth (pointsEquiv_chartPoint h)).trans (orth_ker_eq_span h)

end Grassmannian
