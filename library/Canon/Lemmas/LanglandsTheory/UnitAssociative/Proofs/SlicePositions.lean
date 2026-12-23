import Canon.Lemmas.LanglandsTheory.Translations.Proofs.StepSlice
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepPositions

/-!
# Positions of the steps on an open part of the slice of steps

A point of the chains of steps over a point of their whole, with a chain with roots over it over
a domain of finite type, has a non-empty open part on which every point in an algebraically closed
field has a chain with roots over it with the same dominant shapes of the steps, and the same
positions if the point is rational.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.exists_open_lift`: field points lift on an open part;
* `LanglandsTheory.UnitAssociative.exists_open_sliceStepPositions`.
-/

universe u v

open CategoryTheory Opposite AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation DerivedGeometry LanglandsSpectral
open LanglandsTheory.Translations (stepsOperation stepSlice)
open LanglandsTheory.Hecke
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory.UnitAssociative

/-- **Off a hypersurface the field points under a point lift along a dominant map of prestacks**
to points off a given hypersurface. -/
theorem exists_open_lift {k : Type u} [Field k] {W V : ClassicalPrestack k}
    (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) {a : V.obj} {z : W.obj} (m : a ⟶ F.obj z)
    [IsDomain (V.p.obj a)] [Algebra.FiniteType k (V.p.obj a)]
    [IsDomain (W.p.obj z)] [Algebra.FiniteType k (W.p.obj z)]
    (hm : Function.Injective (V.p.map m).hom) {g₀ : W.p.obj z} (hg₀ : g₀ ≠ 0) :
    ∃ g : V.p.obj a, g ≠ 0 ∧ ∀ {b : V.obj} (f : a ⟶ b) (K : Type u) [Field K] [Algebra k K]
      [IsAlgClosed K] (τ : V.p.obj b ⟶ CommAlgCat.of k K), τ.hom ((V.p.map f).hom g) ≠ 0 →
        ∃ (z' : W.obj) (χ : z ⟶ z') (j : b ⟶ F.obj z') (e : W.p.obj z' ≅ CommAlgCat.of k K),
          f ≫ j = m ≫ F.map χ ∧ (W.p.map χ).hom g₀ ≠ 0 ∧
            V.p.map j ≫ eqToHom (F.w_obj z') ≫ e.hom = τ := by
  let γ : V.p.obj a ⟶ W.p.obj z := V.p.map m ≫ eqToHom (F.w_obj z)
  have hγ : Function.Injective γ.hom :=
    (CommAlgCat.algEquivOfIso (eqToIso (F.w_obj z))).injective.comp hm
  have hle : Submonoid.powers g₀ ≤ nonZeroDivisors (W.p.obj z) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hg₀
  let A := Localization.Away g₀
  have : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  have : Algebra.FiniteType k A :=
    Algebra.FiniteType.trans ‹Algebra.FiniteType k (W.p.obj z)›
      (inferInstance : Algebra.FiniteType (W.p.obj z) A)
  let loc := IsScalarTower.toAlgHom k (W.p.obj z) A
  obtain ⟨g, hg, hext⟩ :=
    exists_ne_zero_forall_extend (loc.comp γ.hom) ((IsLocalization.injective A hle).comp hγ)
  refine ⟨g, hg, fun {b} f K _ _ _ τ hne => ?_⟩
  obtain ⟨ψ, hψ⟩ := hext K (τ.hom.comp (V.p.map f).hom) hne
  let q : W.p.obj z ⟶ CommAlgCat.of k K := CommAlgCat.ofHom (ψ.comp loc)
  have hq : γ ≫ q = V.p.map f ≫ τ := CommAlgCat.hom_ext hψ
  obtain ⟨z', χ, hχ⟩ := W.exists_lift z q
  have hz' : W.p.obj z' = CommAlgCat.of k K := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hχ
  have hmap : W.p.map χ = q ≫ eqToHom hz'.symm :=
    (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ hχ).trans (by simp)
  let w : V.p.obj b ⟶ V.p.obj (F.obj z') :=
    τ ≫ eqToHom (hz'.symm.trans (F.w_obj z').symm)
  have hw : V.p.map (m ≫ F.map χ) = V.p.map f ≫ w := by
    have e : V.p.map (F.map χ) =
        eqToHom (F.w_obj z) ≫ W.p.map χ ≫ eqToHom (F.w_obj z').symm :=
      Functor.congr_hom F.w χ
    rw [Functor.map_comp, e, hmap]
    simp only [w, ← Category.assoc, ← hq]
    simp [γ]
  have := V.isStronglyCocartesian f
  have := IsHomLift.map V.p (m ≫ F.map χ)
  obtain ⟨j, ⟨hj, hfj⟩, -⟩ :=
    Functor.IsStronglyCocartesian.universal_property V.p (V.p.map f) f w _ hw (m ≫ F.map χ)
  have hjw : w = V.p.map j := @IsHomLift.eq_of_isHomLift _ _ _ _ _ _ _ _ _ hj
  refine ⟨z', χ, j, eqToIso hz', hfj, ?_, by simp [← hjw, w]⟩
  rw [hmap]
  exact (map_ne_zero_iff _ (CommAlgCat.algEquivOfIso (eqToIso hz'.symm)).injective).2
    ((IsLocalization.Away.algebraMap_isUnit (S := A) g₀).map ψ).ne_zero

section Slice

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {p : ℕ}
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hH : HopfAlgebra.IsReductive k H) (T : HopfAlgebra.BorelTorus k H Λ)
  (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
    Module.Invertible P.algebra (P.RunDet D))
  (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D : RootSet P.operation} {E : RootSet Q.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
      Submodule.span Q.algebra (Set.range p) = ⊤ ∧
        ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
  (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)

include hH hinv hpush hmul hcomp in
/-- **The positions of the steps are constant on a non-empty open part of a family in the slice
of steps**: there, after a field extension, every field point has a chain with roots over it whose
steps have the same shapes, and the same positions where it is rational. -/
theorem exists_open_sliceStepPositions (v : RootedFibre k H X (outputPart (stepsOperation p)))
    {a : (stepSlice p (forgetObj v)).obj}
    {z : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation p))) v).obj}
    (m : a ⟶ (sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
      (toOutputPart (stepsOperation p)) v).obj z)
    [IsDomain ((stepSlice p (forgetObj v)).p.obj a)]
    [Algebra.FiniteType k ((stepSlice p (forgetObj v)).p.obj a)]
    [IsDomain z.1.1.chain.algebra] [Algebra.FiniteType k z.1.1.chain.algebra]
    (hm : Function.Injective ((stepSlice p (forgetObj v)).p.map m).hom) :
    ∃ g : (stepSlice p (forgetObj v)).p.obj a, g ≠ 0 ∧
      ∃ l : Fin (p + 1) → (Λ →+ ℤ), (∀ i, T.IsDominant (l i)) ∧
        ∀ {b : (stepSlice p (forgetObj v)).obj} (f : a ⟶ b) (K : Type u) [Field K] [Algebra k K]
          [IsAlgClosed K] (τ : (stepSlice p (forgetObj v)).p.obj b ⟶ CommAlgCat.of k K),
          τ.hom (((stepSlice p (forgetObj v)).p.map f).hom g) ≠ 0 →
          ∃ (z' : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR'
              (toOutputPart (stepsOperation p))) v).obj) (χ : z ⟶ z')
            (j : b ⟶ (sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
              (toOutputPart (stepsOperation p)) v).obj z')
            (e : z'.1.1.chain.algebra ≅ CommAlgCat.of k K),
            f ≫ j = m ≫ (sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
              (toOutputPart (stepsOperation p)) v).map χ ∧
            (stepSlice p (forgetObj v)).p.map j ≫ e.hom = τ ∧
            ∀ i, ∃ G : (grassmannianGerbe k H X 0).obj, IsStep i z'.1.1 G.obj.point ∧
              HasPositionShape G.obj T (l i) ∧
              (Nonempty (z'.1.1.chain.algebra ≅ CommAlgCat.of k k) →
                G.obj.HasPosition T (l i)) := by
  let W := sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR'
    (toOutputPart (stepsOperation p))) v
  let F := sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
    (toOutputPart (stepsOperation p)) v
  obtain ⟨g₀, hg₀, l, hl, hpos⟩ :=
    exists_open_stepPositions hR hR' hH T hinv hpush hmul hcomp (Y := z.1.1) z.1.2
  have : IsDomain (W.p.obj z) := ‹IsDomain z.1.1.chain.algebra›
  have : Algebra.FiniteType k (W.p.obj z) := ‹Algebra.FiniteType k z.1.1.chain.algebra›
  obtain ⟨g, hg, hlift⟩ := exists_open_lift F m hm (g₀ := g₀) hg₀
  refine ⟨g, hg, l, hl, fun {b} f K _ _ _ τ hne => ?_⟩
  obtain ⟨z', χ, j, e, hj, hne₀, he⟩ := hlift f K τ hne
  let y : z.1.1 ⟶ z'.1.1 := χ.1.1
  refine ⟨z', χ, j, e, hj, (congrArg (_ ≫ ·) (Category.id_comp e.hom)).symm.trans he,
    hpos z'.1.1 y ?_ K ⟨e⟩ hne₀⟩
  refine IsHomLift.of_fac' _ _ _ (Prod.ext z.1.2 rfl) (Prod.ext z'.1.2 rfl) (Prod.ext ?_ ?_)
  · exact (fiber_map_fst (RootedChainPoint.toBase k H X) χ.1).trans
      (by simp)
  · rw [prod_comp, prod_comp, eqToHom_snd, eqToHom_snd]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end Slice

end LanglandsTheory.UnitAssociative

end
