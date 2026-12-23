import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.FurtherTheory.PicardTranslation.TranslatedPoincare
import Canon.Lemmas.InfinityCat.RightAdjointValueRetract
import Canon.Lemmas.SatakeTheory.Existence.Haar.TensorClasses

/-!
# The Hecke property of the transform of a Poincaré bundle

The functor `s ↦ p_*(q^* s ⊗ P)` of a Poincaré bundle `P` turns the tensor product with the value of
`P` at a line bundle into the translation by that line bundle.

## Main results

* `FurtherTheory.PicardTranslation.nonempty_iso_of_values`.
-/

noncomputable section

universe v u u₁ u₂

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement MonoidalCategory InfinityCat.Operators

namespace FurtherTheory.PicardTranslation

section Adjoint

variable {A : Type u₁} {B : Type u₂} [Category.{v} A] [Category.{v} B]

/-- An equivalence `τ` that `G` carries to a fully faithful functor `T` takes the value of a right
adjoint of `G` at `t` to that at `T t`. -/
theorem nonempty_representableBy_of_square {G : A ⥤ B} {τ : A ⥤ A} [τ.IsEquivalence] {T : B ⥤ B}
    [T.Full] [T.Faithful] (i : τ ⋙ G ≅ G ⋙ T) {t : B} {d : A}
    (r : (G.op ⋙ yoneda.obj t).RepresentableBy d) :
    Nonempty ((G.op ⋙ yoneda.obj (T.obj t)).RepresentableBy (τ.obj d)) := by
  let ε : G.obj d ⟶ t := r.homEquiv (𝟙 d)
  have hε : ∀ {N : A} (f : N ⟶ d), r.homEquiv f = G.map f ≫ ε := fun f =>
    (congrArg r.homEquiv (Category.comp_id f).symm).trans (r.homEquiv_comp f (𝟙 d))
  let ε' : G.obj (τ.obj d) ⟶ T.obj t := i.hom.app d ≫ T.map ε
  have key : ∀ N : A, Function.Bijective fun g : N ⟶ τ.obj d => G.map g ≫ ε' := fun N => by
    obtain ⟨N', ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := τ) N
    let φ : (N ⟶ τ.obj d) ≃ (G.obj N ⟶ T.obj t) :=
      (Iso.homFromEquiv e).symm.trans ((Functor.FullyFaithful.ofFullyFaithful τ).homEquiv.symm.trans
        (r.homEquiv.trans ((Functor.FullyFaithful.ofFullyFaithful T).homEquiv.trans
          (Iso.homFromEquiv ((i.app _).symm ≪≫ G.mapIso e)))))
    refine (congrArg Function.Bijective (funext fun g => ?_)).mpr φ.bijective
    obtain ⟨f, hf⟩ := τ.map_surjective (e.hom ≫ g)
    have hg : g = e.inv ≫ τ.map f := by rw [hf, Iso.inv_hom_id_assoc]
    have hφ : φ g = (G.map e.inv ≫ i.hom.app _) ≫ T.map (r.homEquiv (τ.preimage (e.hom ≫ g))) := by
      rfl
    rw [hφ, ← hf, τ.preimage_map, hε, hg]
    have hn : G.map (τ.map f) ≫ i.hom.app d = i.hom.app N' ≫ T.map (G.map f) := i.hom.naturality f
    simp [ε', reassoc_of% hn]
  exact ⟨{ homEquiv := fun {N} => Equiv.ofBijective _ (key N)
           homEquiv_comp := fun f g =>
             (congrArg (· ≫ ε') (G.map_comp f g)).trans (Category.assoc _ _ _) }⟩

end Adjoint

section Tensor

variable {k : Type u} [CommRing k] [Algebra ℚ k] {W : Prestack k}
  {x y z z' p w t t' : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌}

/-- The products `(x ⊗ z) ⊗ p` and `x ⊗ (p ⊗ z')` of sheaves are isomorphic if `z` and `z'` are. -/
theorem nonempty_iso_of_isTensorOf (i : hoObj z ≅ hoObj z')
    (hy : IsTensorOf (Prestack.qcohProj W) ![x.1, z.1] y.1)
    (ht' : IsTensorOf (Prestack.qcohProj W) ![y.1, p.1] t'.1)
    (hw : IsTensorOf (Prestack.qcohProj W) ![p.1, z'.1] w.1)
    (ht : IsTensorOf (Prestack.qcohProj W) ![x.1, w.1] t.1) : Nonempty (hoObj t' ≅ hoObj t) := by
  have := quasicategory_dgAlgebra k
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(Prestack.QCohTensor W : SSet.{u + 1}), Prestack.qcohProj W,
      Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) W⟩
  let cls (a : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌) := toSkeleton (underlyingColour (C := C) a)
  have key {a b c : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌}
      (h : IsTensorOf (Prestack.qcohProj W) ![a.1, b.1] c.1) : cls c = cls a * cls b := by
    have h' : IsTensorOf C.proj (fun i => (![a, b] i).1) c.1 := by
      convert h using 1
      funext i
      fin_cases i <;> rfl
    exact (SatakeTheory.toSkeleton_eq_prod_of_isTensorOf h').trans (Fin.prod_univ_two _)
  have hz : cls z = cls z' := Quotient.sound ⟨(underlyingToColours C).mapIso i⟩
  have e : cls t' = cls t := by
    rw [key ht', key hy, key ht, key hw, hz, mul_assoc, mul_comm (cls z')]
  have := isEquivalence_underlyingToColours C
  obtain ⟨j⟩ := Quotient.exact e
  exact ⟨(underlyingToColours C).preimageIso j⟩

/-- Pullback takes a tensor product of two sheaves to that of their pullbacks. -/
theorem isTensorOf_pullback_pair {V : Prestack k} (f : V ⟶ W)
    (h : IsTensorOf (Prestack.qcohProj W) ![x.1, y.1] t.1) :
    IsTensorOf (Prestack.qcohProj V) ![((Prestack.underlyingPullback f).app (op ⦋0⦌) x).1,
      ((Prestack.underlyingPullback f).app (op ⦋0⦌) y).1]
      ((Prestack.underlyingPullback f).app (op ⦋0⦌) t).1 := by
  have h' := Prestack.isTensorOf_underlyingPullback f (M := ![x, y]) (t := t) (by
    convert h using 1
    funext i
    fin_cases i <;> rfl)
  convert h' using 1
  funext i
  fin_cases i <;> rfl

end Tensor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}
  {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}
  (N : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
    (picardPrestack X).toBasedCategory)

/-- **The Hecke property of the transform of a Poincaré bundle** `P`: its value at `s ⊗ e`, with `e`
the value of `P` at the line bundle `N`, is the pullback of its value at `s` along the translation
by `N`. -/
theorem nonempty_iso_of_values (hP : HasPoincareLaws L a (picardTensor X) P)
    {s e s' : (Prestack.QCoh (localSystems X Z) : SSet.{u + 1}) _⦋0⦌}
    (i : hoObj e ≅ hoObj (valueAt N P)) (hs : IsTensorOf (Prestack.qcohProj _) ![s.1, e.1] s'.1)
    {t t' : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌}
    (ht : IsTensorOf (Prestack.qcohProj _) ![((Prestack.underlyingPullback
      (Prestack.prod.fst (localSystems X Z) (picardPrestack X).deRham)).app _ s).1, P.1] t.1)
    (ht' : IsTensorOf (Prestack.qcohProj _) ![((Prestack.underlyingPullback
      (Prestack.prod.fst (localSystems X Z) (picardPrestack X).deRham)).app _ s').1, P.1] t'.1)
    {d d' : (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
    (hd : IsRightAdjointValueAt (Prestack.underlyingPullback
      (Prestack.prod.snd (localSystems X Z) (picardPrestack X).deRham)) t d)
    (hd' : IsRightAdjointValueAt (Prestack.underlyingPullback
      (Prestack.prod.snd (localSystems X Z) (picardPrestack X).deRham)) t' d') :
    Nonempty (hoObj d' ≅ hoObj ((Prestack.underlyingPullback
      (ClassicalPrestack.deRhamMap (translate N))).app _ d)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have := Prestack.quasicategory_qcoh (picardPrestack X).deRham
  have := Prestack.quasicategory_qcoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham)
  let p := Prestack.prod.snd (localSystems X Z) (picardPrestack X).deRham
  let q := Prestack.prod.fst (localSystems X Z) (picardPrestack X).deRham
  let τ := ClassicalPrestack.deRhamMap (translate N)
  let T := Prestack.prod.map (𝟙 (localSystems X Z)) τ
  have hq : T ≫ q = q :=
    (show _ = q ≫ 𝟙 _ from ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (Limits.pullback.lift_fst _ _ _))).trans (Category.comp_id _)
  have hp : T ≫ p = p ≫ τ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (Limits.pullback.lift_snd _ _ _))
  -- the products with the kernel agree
  obtain ⟨j⟩ := nonempty_iso_of_isTensorOf
    ((hoFunctor.map (Prestack.underlyingPullback q)).toFunctor.mapIso i)
    (isTensorOf_pullback_pair q hs) ht' (isTensorOf_translate N hP) (by
      have h := isTensorOf_pullback_pair T ht
      rw [Prestack.underlyingPullback_underlyingPullback, hq] at h
      exact h)
  -- the translation commutes with pullback along the projection
  have hτ := isPointwiseEquivalence_translate N
  have := hτ.isEquivalence_qcohHo_map
  have := isEquivalence_qcohHo_map_prodMap (localSystems X Z) hτ
  obtain ⟨r⟩ := hd.nonempty_representableBy
  obtain ⟨r'⟩ := hd'.nonempty_representableBy
  obtain ⟨r''⟩ := nonempty_representableBy_of_square (G := (Prestack.qcohHo.map p.op).toFunctor)
    (τ := (Prestack.qcohHo.map τ.op).toFunctor) (T := (Prestack.qcohHo.map T.op).toFunctor)
    (eqToIso (congrArg Cat.Hom.toFunctor ((Prestack.qcohHo.map_comp τ.op p.op).symm.trans
      ((congrArg (fun f => Prestack.qcohHo.map (Quiver.Hom.op f)) hp.symm).trans
        (Prestack.qcohHo.map_comp p.op T.op))))) r
  exact ⟨r'.uniqueUpToIso (r''.ofIso (Functor.isoWhiskerLeft _ (yoneda.mapIso j.symm)))⟩

end FurtherTheory.PicardTranslation

end
