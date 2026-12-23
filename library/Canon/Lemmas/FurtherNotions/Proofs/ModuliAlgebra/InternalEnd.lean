import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Proofs
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepPresentable
import Canon.Models.FurtherNotions.ModuliAlgebra.GraphIso

/-!
# The moduli algebra is the internal End of the distinguished object

The factorisation homology of the surface of genus `g` with one disk removed, with coefficients in
`Rep_q(G)`, is a category with an action of `Rep_q(G)` and a distinguished object.  The algebra of
internal endomorphisms of this object is isomorphic to the presented moduli algebra, as an algebra
in `Rep_q(G)`.

## Main results

* `FurtherNotions.ModuliAlgebra.IsSurfaceModule D g M O`: `M` is this category and `O` this object.
* `FurtherNotions.ModuliAlgebra.exists_isSurfaceModule`: they exist.
* `FurtherNotions.ModuliAlgebra.nonempty_iso_internalEnd`: the isomorphism.
* `FurtherNotions.ModuliAlgebra.exists_algEquiv_internalEnd`: the same for the underlying algebras.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj FactorizationHomology PrTensor
  InfinityCat QuantumGroup ChainFactorization

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

variable (G q) in
/-- The category `Rep_q(G)` of the locally finite-dimensional objects, as a locally presentable
linear category. -/
abbrev repPr : Pr.{0, 0, 1} ℂ :=
  haveI : IsLocallyPresentable.{0} (LocallyFiniteLusztigRep G ℂ q) :=
    ⟨⟨_, Cardinal.fact_isRegular_aleph0, isLocallyFinitelyPresentable G ℂ q⟩⟩
  ⟨LocallyFiniteLusztigRep G ℂ q⟩

instance : IsLocallyFinitelyPresentable.{0} (repPr G q).carrier :=
  isLocallyFinitelyPresentable G ℂ q

instance : MonoidalCategory (repPr G q).carrier :=
  inferInstanceAs (MonoidalCategory (LocallyFiniteLusztigRep G ℂ q))

variable (D : RibbonDatum G ℂ q) (g : ℕ)

/-- The category `M`, with its right action of `Rep_q(G)`, is the factorisation homology of the
surface of genus `g` with one disk removed, with coefficients in `Rep_q(G)` with the braiding of the
R-matrix and its twist, and `O` is its distinguished object. -/
def IsSurfaceModule (M : Pr.{0, 0, 1} ℂ) [MonoidalRightAction (repPr G q).carrier M.carrier]
    (O : M.carrier) : Prop :=
  letI : BraidedCategory (repPr G q).carrier := braided D
  ∃ (𝔽 : (Mfld2Op.{1} false).1 ⟶ PrOp.{0} ℂ)
    (F : (InfinityCat.underlying (Mfld2Op.{1} false).2 : SSet.{2}) ⟶
      (InfinityCat.underlying (PrOp.proj.{0} ℂ) : SSet.{2})),
    F ≫ (InfinityCat.underlying (PrOp.proj ℂ)).ι =
        (InfinityCat.underlying (Mfld2Op false).2).ι ≫ 𝔽 ∧
      IsSurfaceFactorizationHomology.{1, 0} false false (PrOp.proj ℂ)
        ((Disk2Op.{1} false false).ι ≫ 𝔽) F ∧
      IsDiskAlgebraOf ((Disk2Op.{1} false false).ι ≫ 𝔽) (repPr G q) (balancing D) ∧
      IsIntervalModuleOf 𝔽 (GluingPattern.markedInterval.{1} (AGS.graphPattern g 0)).2 (repPr G q)
        (balancing D) M ∧
      IsDistinguishedObject 𝔽 (GluingPattern.markedInterval.{1} (AGS.graphPattern g 0)).1 M O

/-- The factorisation homology of the surface with coefficients in `Rep_q(G)` exists, with its
distinguished object. -/
theorem exists_isSurfaceModule : ∃ (M : Pr.{0, 0, 1} ℂ)
    (_ : MonoidalRightAction (repPr G q).carrier M.carrier) (O : M.carrier),
      IsSurfaceModule D g M O := by
  let _ : BraidedCategory (repPr G q).carrier := braided D
  obtain ⟨-, ⟨𝔽, F, M, i, O, h⟩, -⟩ := GluingPattern.nonempty_iso_internalEnd_algebra_proved
    (repPr G q) (isTensorCategory_repCat G ℂ q) (exists_abelian G ℂ q) (isRigid_repCat G ℂ q)
    (balancing D) (isTwist_balancing D) (AGS.graphPattern g 0)
  exact ⟨M, i, O, 𝔽, F, h⟩

variable {D g}

/-- **The moduli algebra is the algebra of internal endomorphisms of the distinguished object**, up
to an isomorphism of algebras in `Rep_q(G)`: acting on the distinguished object `O` has a right
adjoint, so its internal endomorphisms are defined, and they are isomorphic to the presented moduli
algebra with its action of the quantum group and its weights. -/
theorem nonempty_iso_internalEnd {M : Pr.{0, 0, 1} ℂ}
    [MonoidalRightAction (repPr G q).carrier M.carrier] {O : M.carrier}
    (h : IsSurfaceModule D g M O) :
    ∃ _ : (MonoidalRightAction.actionLeft (repPr G q).carrier O).IsLeftAdjoint,
      Nonempty (MonoidalRightAction.internalEnd O ≅
        (Mon.mk (moduliObject D g) : Mon (repPr G q).carrier)) := by
  let _ : BraidedCategory (repPr G q).carrier := braided D
  obtain ⟨⟨A⟩, -, hA⟩ := GluingPattern.nonempty_iso_internalEnd_algebra_proved
    (repPr G q) (isTensorCategory_repCat G ℂ q) (exists_abelian G ℂ q) (isRigid_repCat G ℂ q)
    (balancing D) (isTwist_balancing D) (AGS.graphPattern g 0)
  obtain ⟨hc, hA⟩ := hA A
  obtain ⟨𝔽, F, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨hO, ⟨e⟩, -⟩ := hA 𝔽 F M h1 h2 h3 h4 O h5
  obtain ⟨e', -⟩ := @exists_iso_moduliObject _ _ _ _ _ _ G q (braided D) hc D
    (isRBraiding_braided D) A g
  exact ⟨hO, ⟨e ≪≫ e'⟩⟩

open TensorProduct in
/-- **The presented moduli algebra consists of the internal endomorphisms of the distinguished
object** `O`: acting on `O` has a right adjoint, so these are defined, and `moduliAlgebra D g` is
isomorphic to the algebra that underlies them, by a map that commutes with the quantum group. -/
theorem exists_algEquiv_internalEnd {M : Pr.{0, 0, 1} ℂ}
    [MonoidalRightAction (repPr G q).carrier M.carrier] {O : M.carrier}
    (h : IsSurfaceModule D g M O) :
    ∃ (_ : (MonoidalRightAction.actionLeft (repPr G q).carrier O).IsLeftAdjoint)
      (e : moduliAlgebra D g ≃ₐ[ℂ]
        Carrier (MonoidalRightAction.internalEnd O : Mon (LocallyFiniteLusztigRep G ℂ q)).X),
      ∀ u a, e ((moduliAlgebra.action D g).act u a) =
        (MonoidalRightAction.internalEnd O :
          Mon (LocallyFiniteLusztigRep G ℂ q)).X.obj.ρ u (e a) := by
  obtain ⟨hO, ⟨i⟩⟩ := nonempty_iso_internalEnd h
  let X : Mon (LocallyFiniteLusztigRep G ℂ q) := MonoidalRightAction.internalEnd O
  let j : Mon.mk (moduliObject D g) ≅ X := i.symm
  let e : Carrier (moduliObject D g) ≃ₐ[ℂ] Carrier X.X := AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap (lin j.hom.hom) (lin j.inv.hom)
      (congrArg (fun f => lin (Mon.Hom.hom f)) j.inv_hom_id)
      (congrArg (fun f => lin (Mon.Hom.hom f)) j.hom_inv_id))
    (LinearMap.congr_fun (congrArg lin (IsMonHom.one_hom j.hom.hom)) (1 : ℂ))
    fun a b => LinearMap.congr_fun (congrArg lin (IsMonHom.mul_hom j.hom.hom))
      (a ⊗ₜ[ℂ] b : (moduliObject D g).obj.V ⊗[ℂ] (moduliObject D g).obj.V)
  exact ⟨hO, (carrierEquiv D g).trans e, fun u a => (congrArg e (rho_toRep D g u a).symm).trans
    (LinearMap.congr_fun (j.hom.hom.hom.2.1 u) _)⟩

end FurtherNotions.ModuliAlgebra

end
