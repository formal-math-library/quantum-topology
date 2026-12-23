import Canon.LanglandsStatement.PerverseCrystal
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Charts
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# The perverse degree on affine space

A smooth quasi-finite chart of affine `m`-space has dimension at most `m`, and the identity is one
of dimension `m`.  So a crystal whose values at the charts have homology in one degree `j` alone is
perverse coconnective exactly when `j ≤ -m`.  The other half of perversity, orthogonality to loops
of coconnective crystals, is not treated here.

## Main results

* `LanglandsTheory.dimension_le_of_chart_affineSpace`
* `LanglandsTheory.mem_perverseCoconnective_iff_of_degree`
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsTheory

section Dimension

variable {k : Type u} [Field k] [IsAlgClosed k] {R : Type u} [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R]

/-- An algebra of finite type with finitely many rational points over each rational value of `m`
elements has dimension at most `m`. -/
theorem ringKrullDim_le_of_finite_fibres {m : ℕ} (x : Fin m → R)
    (h : ∀ v : Fin m → k, Finite {f : R →ₐ[k] k // ∀ i, f (x i) = v i}) :
    ringKrullDim R ≤ m := by
  classical
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  rw [ringKrullDim_le_iff_isMaximal_height_le]
  intro M hM
  obtain ⟨f, hf⟩ := exists_algHom_ker_eq (k := k) M
  let s : Finset R := Finset.univ.image fun i => x i - algebraMap k R (f (x i))
  have hs : Ideal.span (s : Set R) ≤ M := by
    rw [Ideal.span_le, ← hf]
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    simp
  have hmin : M ∈ (Ideal.span (s : Set R)).minimalPrimes := by
    refine ⟨⟨hM.isPrime, hs⟩, fun P ⟨hP, hsP⟩ hPM => ?_⟩
    let toFibre : ((R ⧸ P) →ₐ[k] k) → {g : R →ₐ[k] k // ∀ i, g (x i) = f (x i)} := fun g =>
      ⟨g.comp (Ideal.Quotient.mkₐ k P), fun i => by
        have h0 : Ideal.Quotient.mk P (x i - algebraMap k R (f (x i))) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (hsP (Ideal.subset_span
            (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
        have h1 := congrArg g h0
        rw [map_zero, map_sub, map_sub, Ideal.Quotient.mk_algebraMap, AlgHom.commutes,
          sub_eq_zero] at h1
        simpa using h1⟩
    have := h fun i => f (x i)
    have : Finite ((R ⧸ P) →ₐ[k] k) := Finite.of_injective toFibre fun g g' hg => by
      refine AlgHom.ext fun z => ?_
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mkₐ_surjective k P z
      exact AlgHom.congr_fun (congrArg Subtype.val hg) z
    have : Algebra.FiniteType k (R ⧸ P) :=
      (inferInstance : Algebra.FiniteType k R).of_surjective (Ideal.Quotient.mkₐ k P)
        (Ideal.Quotient.mkₐ_surjective k P)
    have hd : ringKrullDim (R ⧸ P) = 0 := ringKrullDim_eq_zero_of_finite (k := k)
    have : Ring.KrullDimLE 0 (R ⧸ P) := Ring.krullDimLE_iff.2 hd.le
    have hPmax : P.IsMaximal :=
      Ideal.Quotient.maximal_of_isField P Ring.KrullDimLE.isField_of_isDomain
    exact (hPmax.eq_of_le hM.ne_top hPM).ge
  calc (M.height : WithBot ℕ∞) ≤ ((s.card : ℕ∞) : WithBot ℕ∞) := by
        exact_mod_cast Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
    _ ≤ m := by
        have : s.card ≤ m := Finset.card_image_le.trans_eq (Fintype.card_fin m)
        exact_mod_cast this

end Dimension

section AffineSpace

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

/-- A smooth quasi-finite chart of affine `m`-space has dimension at most `m`. -/
theorem dimension_le_of_chart_affineSpace {m d : ℕ}
    {y : (Prestack.dgPoints (affineSpacePrestack k m).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsSmoothQuasiFiniteChart (affineSpacePrestack k m) d y) : d ≤ m := by
  have := hy.1.isDomain
  have := hy.1.smooth
  let X := affineSpacePrestack k m
  let a := deRhamPointObject X y
  let e : (algebraOf ((Prestack.dgPoints.algebra X.deRham).app _ y)).1.zeroHomology ≃ₐ[k]
      X.p.obj a :=
    (((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero _)).trans
      (AlgEquiv.quotientBot k _)).symm.trans
        (reducedPiZeroEquiv ((Prestack.dgPoints.algebra X.deRham).app _ y))).trans
      (CommAlgCat.algEquivOfIso (eqToIso
        (((congrArg (fun s : ComposableArrows (CommAlgCat.{u} k) 0 => s.obj 0) y.1.1.2).trans
          (congrArg (fun A => ((animatedAlgebras.reducedPiZero k).app _ A).obj 0) y.2)).symm)))
  let coord : Fin m → affineSpaceRing k m := fun i =>
    (affineSpaceRingEquiv k m).symm (MvPolynomial.X i)
  have hd := ringKrullDim_le_of_finite_fibres (k := k)
    (fun i => e.symm (a.2.hom (coord i))) fun v => by
      let b : X.obj := affineSpaceRationalPoint k m v
      have := hy.2 b ⟨Iso.refl _⟩
      refine Finite.of_injective
        (β := {f : X.p.obj a ⟶ X.p.obj b // ∃ φ : a ⟶ b, X.p.map φ = f})
        (fun g => ⟨CommAlgCat.ofHom (g.1.comp e.symm.toAlgHom),
          CategoryOfElements.homMk a b (CommAlgCat.ofHom (g.1.comp e.symm.toAlgHom)) ?_, rfl⟩)
        fun g g' h => ?_
      · refine CommAlgCat.hom_ext ?_
        refine (AlgHom.cancel_right (f := (affineSpaceRingEquiv k m).symm.toAlgHom)
          (affineSpaceRingEquiv k m).symm.surjective).1 (MvPolynomial.algHom_ext fun i => ?_)
        show g.1 (e.symm (a.2.hom (coord i))) =
          MvPolynomial.aeval v (affineSpaceRingEquiv k m (coord i))
        rw [g.2 i]
        simp [coord]
      · refine Subtype.ext (AlgHom.ext fun x => ?_)
        have h' := AlgHom.congr_fun (congrArg (fun f => f.1.hom) h) (e x)
        change g.1 (e.symm (e x)) = g'.1 (e.symm (e x)) at h'
        rwa [e.symm_apply_apply] at h'
  rw [hy.1.dimension] at hd
  exact_mod_cast hd

omit [CharZero k] in
/-- The identity point is a chart of the dimension of the space. -/
theorem isChart_affineSpaceChart (m : ℕ) :
    IsSmoothQuasiFiniteChart (affineSpacePrestack k m) m (affineSpaceChart k m) := by
  let e := CommDGAlgCat.zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin m) k)
  have : Algebra.Smooth k (MvPolynomial (Fin m) k) := {}
  refine ⟨⟨fun i hi => CommDGAlgCat.subsingleton_homologyModule_ofAlgebra k _ hi,
    Algebra.Smooth.of_equiv e.symm, e.toMulEquiv.isDomain, ?_⟩, fun b _ => ?_⟩
  · exact (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans
      (by rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_fin])
  · refine @Finite.of_subsingleton _ ⟨fun ⟨f, φ, hf⟩ ⟨g, ψ, hg⟩ => Subtype.ext ?_⟩
    have lift_eq : ∀ χ : affineSpacePoint k m ⟶ b, χ.1 = b.2 := fun χ =>
      (Category.id_comp _).symm.trans χ.2
    exact hf.symm.trans ((lift_eq φ).trans ((lift_eq ψ).symm.trans hg))

/-- A crystal on affine `m`-space whose values at smooth charts have homology in degree `j` alone
is perverse coconnective exactly when `j` is at most `-m`. -/
theorem mem_perverseCoconnective_iff_of_degree {m : ℕ} {j : ℤ}
    {N : (Prestack.QCoh (affineSpacePrestack k m).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ d y, IsSmoothQuasiFiniteChart (affineSpacePrestack k m) d y →
      ∀ n, ValueVanishes (affineSpacePrestack k m) N y n ↔ n ≠ j) :
    N ∈ perverseCoconnective (affineSpacePrestack k m) ↔ j ≤ -(m : ℤ) := by
  have hchart := isChart_affineSpaceChart (k := k) m
  refine ⟨fun hN => not_lt.1 fun hj => (h m _ hchart j).1 (hN m _ hchart j hj) rfl,
    fun hj d y hy n hn => (h d y hy n).2 ?_⟩
  have hd : (d : ℤ) ≤ m := by exact_mod_cast dimension_le_of_chart_affineSpace hy
  have hn' : -(d : ℤ) < n := hn
  omega

end AffineSpace

end LanglandsTheory

end
