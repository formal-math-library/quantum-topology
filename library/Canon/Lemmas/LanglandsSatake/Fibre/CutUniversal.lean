import Canon.Lemmas.LanglandsSatake.Fibre.CutRestriction

/-!
# The universal class of a cut

Let `π : T ⟶ S` be smooth, `p` a point of `S` and `A ⟶ G ⟶ C` the localisation of a constant module
at the fibre over `p`. The line at `p` has a universal map from the constant line, adjoint to the
identity of its fibre; pulled back it is a class `e ∈ Ext¹(A, C)` composing bijectively with the
classes of `C` with values in the modules supported on the fibre.

## Main results

* `LanglandsSatake.IsSupportPart.shift`
* `LanglandsSatake.exists_universal_precomp`
* `LanglandsSatake.exists_universal_cut`
-/

universe w w' u v

open CategoryTheory Limits Pretriangulated AlgebraicGeometry DerivedGeometry TopologicalSpace
  DerivedCategory Abelian ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace LanglandsSatake

section Operations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] {O : Operations H}
  {T S : SmoothVariety k}

/-- The shifts of a supported part are supported parts. -/
theorem IsSupportPart.shift {U : T.obj.left.Opens} {A M : H T} {a : A ⟶ M}
    (h : IsSupportPart O U a) (n : ℤ) :
    IsSupportPart O U ((shiftFunctor (H T) n).map a) := by
  refine ⟨vanishesOn_shift O h.vanishesOn n, fun N hN => ?_⟩
  let adj := (shiftEquiv' (H T) (-n) n (neg_add_cancel n)).toAdjunction
  let cA : (N⟦-n⟧ ⟶ A) ≃ (N ⟶ A⟦n⟧) := adj.homEquiv N A
  let cM : (N⟦-n⟧ ⟶ M) ≃ (N ⟶ M⟦n⟧) := adj.homEquiv N M
  have he : (fun g : N ⟶ A⟦n⟧ => g ≫ a⟦n⟧' ) = cM ∘ (fun g => g ≫ a) ∘ cA.symm :=
    funext fun g => by
      obtain ⟨g, rfl⟩ := cA.surjective g
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      exact (adj.homEquiv_naturality_right g a).symm
  rw [he]
  exact cM.bijective.comp
    ((h.bijective _ (vanishesOn_shift O hN (-n))).comp cA.symm.bijective)

/-- **A universal map to the supported part.** For an object constant along `π` there is a map to
the shifted part supported on the fibre over a point which is bijective by precomposition on the
maps to the objects supported there; the shift is that of the inverse image from the point. -/
theorem exists_universal_precomp (π : T ⟶ S) (p : point ⟶ S) {U₀ : S.obj.left.Opens}
    (hp : ∀ M, IsSupportPart O U₀ ((O.bangAdj p).counit.app M)) (d m : ℤ)
    (adj : O.pull π ⋙ shiftFunctor (H T) d ⊣ O.push π)
    (adjS : O.pull (toPoint S) ⋙ shiftFunctor (H S) m ⊣ O.push (toPoint S)) (W : H point)
    {Γ A : H T} (eA : A ≅ ((O.pull π).obj ((O.pull (toPoint S)).obj W))⟦d⟧) {a : Γ ⟶ A}
    (ha : IsSupportPart O (toSchemeHom π ⁻¹ᵁ U₀) a) :
    ∃ e : A ⟶ Γ⟦-m⟧, ∀ N : H T, O.vanishesOn T (toSchemeHom π ⁻¹ᵁ U₀) N →
      Function.Bijective fun f : Γ⟦-m⟧ ⟶ N => e ≫ f := by
  let A₀ := (O.pull (toPoint S)).obj W
  let V := W⟦-m⟧
  let sP : O.star (toPoint S) ≅ O.pull (toPoint S) ⋙ shiftFunctor (H S) m :=
    (O.starAdj (toPoint S)).leftAdjointUniq adjS
  let eV : A₀ ≅ (O.star (toPoint S)).obj V :=
    ((shiftFunctorCompIsoId (H S) (-m) m (neg_add_cancel m)).app A₀).symm ≪≫
      (shiftFunctor (H S) m).mapIso (((O.pull (toPoint S)).commShiftIso (-m)).app W).symm ≪≫
      (sP.app V).symm
  let eS : (O.star p).obj A₀ ≅ V := (O.star p).mapIso eV ≪≫
    ((O.starComp p (toPoint S)).some ≪≫ eqToIso (congrArg O.star (hom_ext_point _ _)) ≪≫
      (O.star_id point).some).app V
  let e₀ : A₀ ⟶ (O.push p).obj V := (O.starAdj p).homEquiv A₀ V eS.hom
  have : IsIso (((O.starAdj p).homEquiv A₀ V).symm e₀) := by
    rw [Equiv.symm_apply_apply]; infer_instance
  let Γ₀ := (O.bang p).obj ((O.pull p).obj A₀)
  let eP : Γ₀ ≅ (O.push p).obj W := (O.bangIsoPush_of_isClosedImmersion p).some.app _ ≪≫
    (O.push p).mapIso (((O.pullComp p (toPoint S)).some ≪≫
      eqToIso (congrArg O.pull (hom_ext_point _ _)) ≪≫ (O.pull_id point).some).app W)
  have ha' : IsSupportPart O (toSchemeHom π ⁻¹ᵁ U₀)
      ((shiftFunctor (H T) d).map ((O.pull π).map ((O.bangAdj p).counit.app A₀)) ≫ eA.inv) := by
    have h := ((hp A₀).pull π).shift d
    exact ⟨h.vanishesOn, fun N hN => (congrArg Function.Bijective (funext fun g => by
      simp [Iso.homCongr])).mp (((Iso.refl N).homCongr eA.symm).bijective.comp (h.bijective N hN))⟩
  let eB : ((O.pull π).obj ((O.push p).obj V))⟦d⟧ ≅ Γ⟦-m⟧ :=
    (shiftFunctor (H T) d).mapIso ((O.pull π).mapIso
        (((O.push p).commShiftIso (-m)).app W ≪≫ (shiftFunctor (H S) (-m)).mapIso eP.symm) ≪≫
      ((O.pull π).commShiftIso (-m)).app Γ₀) ≪≫
    (shiftFunctorComm (H T) (-m) d).app _ ≪≫ (shiftFunctor (H T) (-m)).mapIso (ha'.iso ha)
  refine ⟨eA.hom ≫ (shiftFunctor (H T) d).map ((O.pull π).map e₀) ≫ eB.hom, fun N hN => ?_⟩
  exact bijective_precomp_pull π d adj e₀
    (fun N₀ hN₀ => bijective_precomp_push_point_of_isIso p hp e₀ hN₀) _ eA.symm eB (by simp) hN

end Operations

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {T S : SmoothVariety k}
  [HasExt.{w'} (SheafOfModules.{u} (differentialOperatorSheaf T.obj))]

include I in
/-- **The universal class of a cut.** -/
theorem exists_universal_cut (π : T ⟶ S) (p : point ⟶ S) {U₀ : S.obj.left.Opens}
    (hp : ∀ M, IsSupportPart I.operations U₀ ((I.operations.bangAdj p).counit.app M)) (d : ℤ)
    (adj : I.operations.pull π ⋙ shiftFunctor (Hol.{w} T) d ⊣ I.operations.push π)
    (adjS : I.operations.pull (toPoint S) ⋙ shiftFunctor (Hol.{w} S) (-2 : ℤ) ⊣
      I.operations.push (toPoint S)) (W : Hol.{w} (point (k := k)))
    {A : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf T.obj))} (hA : A.ShortExact)
    (h₁ : IsHolonomicDModule A.X₁) (h₂ : IsHolonomicDModule A.X₂) (h₃ : IsHolonomicDModule A.X₃)
    (hU : IsZeroOn A.X₃ (toSchemeHom π ⁻¹ᵁ U₀))
    (hE : ∀ C, IsHolonomicDModule C → IsZeroOn C (toSchemeHom π ⁻¹ᵁ U₀) →
      ∀ n, Subsingleton (Ext C A.X₂ n))
    (eA : (⟨(singleFunctor _ 0).obj A.X₁, holonomicComplexes_single _ h₁⟩ : Hol.{w} T) ≅
      ((I.operations.pull π).obj ((I.operations.pull (toPoint S)).obj W))⟦d⟧) :
    ∃ e : Ext A.X₁ A.X₃ 1, ∀ N, IsHolonomicDModule N → IsZeroOn N (toSchemeHom π ⁻¹ᵁ U₀) →
      ∀ n, Function.Bijective fun f : Ext A.X₃ N n => e.comp f (add_comm 1 n) := by
  let O := I.operations
  let Q := holonomicComplexes T.obj
  obtain ⟨δ, hD, -⟩ := exists_singleTriangle Q hA (holonomicComplexes_single _ h₁)
    (holonomicComplexes_single _ h₂) (holonomicComplexes_single _ h₃)
  let C : Hol.{w} T := ⟨(singleFunctor _ 0).obj A.X₃, holonomicComplexes_single _ h₃⟩
  have hvan : ∀ {N} (hN : IsHolonomicDModule N), IsZeroOn N (toSchemeHom π ⁻¹ᵁ U₀) →
      O.vanishesOn T (toSchemeHom π ⁻¹ᵁ U₀)
        (⟨(singleFunctor _ 0).obj N, holonomicComplexes_single _ hN⟩ : Hol.{w} T) :=
    fun hN hNU => (vanishesOn_single_iff I _ _ hN.1.1 (Iso.refl _)).2 hNU
  obtain ⟨e₁, he₁⟩ := exists_universal_precomp π p hp d (-2) adj adjS W eA
    (isSupportPart_of_distTriang O _ (inv_rot_of_distTriang _ hD)
      (vanishesOn_shift O (hvan h₃ hU) (-1)) (comesFrom_single I h₂ hE))
  let q : (C⟦(-1 : ℤ)⟧)⟦(-(-2) : ℤ)⟧ ≅ C⟦(1 : ℤ)⟧ :=
    ((shiftFunctorAdd' (Hol.{w} T) (-1 : ℤ) (-(-2)) 1 (by norm_num)).app C).symm
  let δ₁ : (⟨_, holonomicComplexes_single _ h₁⟩ : Hol.{w} T) ⟶ C⟦(1 : ℤ)⟧ := e₁ ≫ q.hom
  refine ⟨Ext.homEquiv.symm (Q.ι.map δ₁ ≫ ((Q.ι.commShiftIso (1 : ℤ)).app C).hom),
    fun N hN hNU n => bijective_comp_of_shift Q _ (holonomicComplexes_single _ h₁)
      (holonomicComplexes_single _ h₃) (holonomicComplexes_single _ hN) n δ₁
      ((Iso.eq_comp_inv _).2 (Ext.homEquiv.apply_symm_apply _).symm) ?_⟩
  have hb := he₁ _ (vanishesOn_shift O (vanishesOn_shift O (hvan hN hNU) (n : ℤ)) 1)
  let F := (Functor.FullyFaithful.ofFullyFaithful
    (shiftFunctor (Hol.{w} T) (1 : ℤ))).homEquiv
      (X := C) (Y := (⟨_, holonomicComplexes_single _ hN⟩ : Hol.{w} T)⟦(n : ℤ)⟧)
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp
    (hb.comp ((q.homCongr (Iso.refl _)).symm.bijective.comp F.bijective))
  simp only [δ₁, F, Function.comp_apply, Functor.FullyFaithful.homEquiv_apply]
  exact (congrArg (e₁ ≫ ·) (congrArg (q.hom ≫ ·) (Category.comp_id _))).trans
    (Category.assoc e₁ q.hom _).symm

end LanglandsSatake

end
