/-
The weights of the cohomology of complexes of equivariant coherent sheaves.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.BoundedDerived
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistAdd
import Canon.Lemmas.StatementNotions.EquivariantSheaf.LineVariety

/-!
# The weights of the cohomology of complexes of coherent sheaves

The cohomology of a bounded complex of equivariant coherent sheaves is computed from the complex of
modules that it gives.  On the line with the coordinate of weight one the functions have the weights
from zero on and the sheaf of the origin has the weight zero.

## Main definitions

* `FurtherNotions.CautisKamnitzer.weightPart`: a weight space of the cohomology over an open.
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram DerivedCategory

open FurtherTheory EquivariantSheaf

noncomputable section

namespace FurtherNotions.CautisKamnitzer

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} [IsSmoothVariety X]

/-- The part of weight `A.wt` over the open `A.pos` of the cohomology in the degree `i`. -/
abbrev weightPart (K : BoundedDerived X) (i : ℤ) (A : X.Site) : ModuleCat.{0} ℂ :=
  ((homologyFunctor (Coh X) i).obj K.obj).obj.obj.obj A

/-- The inclusion of `D(X)` in the derived category of all modules. -/
abbrev inclusion (X : GradedRingDiagram P) [IsSmoothVariety X] :
    BoundedDerived X ⥤ DerivedCategory X.Modules :=
  Bounded.ι ⋙ (isCoherent X).ι.mapDerivedCategory

/-- The weights are those of the complex of modules. -/
theorem nonempty_weightPart_iso {K : BoundedDerived X} {B : DerivedCategory X.Modules}
    (e : (inclusion X).obj K ≅ B) (i : ℤ) (A : X.Site) :
    Nonempty (weightPart K i A ≅ ((homologyFunctor X.Modules i).obj B).obj.obj A) := by
  obtain ⟨h⟩ := nonempty_homology_mapDerivedCategory_iso (isCoherent X).ι K.obj i
  exact ⟨(Linear.RightModule.valueAt ℂ A).mapIso
    (h.symm ≪≫ (homologyFunctor X.Modules i).mapIso e)⟩

/-- An object in one degree has its cohomology there and no other. -/
theorem nontrivial_homology_single {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (V : C ⥤ ModuleCat.{0} ℂ) [V.PreservesZeroMorphisms] (F : C) (n i : ℤ) :
    Nontrivial (V.obj ((homologyFunctor C i).obj ((singleFunctor C n).obj F))) ↔
      i = n ∧ Nontrivial (V.obj F) := by
  obtain ⟨g⟩ := nonempty_homology_singleFunctor_iso F n i
  refine (V.mapIso g).toLinearEquiv.toEquiv.nontrivial_congr.trans ?_
  by_cases h : i = n
  · subst h
    exact (V.mapIso (HomologicalComplex.singleObjHomologySelfIso _ _ _)).toLinearEquiv.toEquiv
      |>.nontrivial_congr.trans ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  · refine ⟨fun h' => absurd h' (not_nontrivial_iff_subsingleton.2
      (ModuleCat.isZero_iff_subsingleton.1 (V.map_isZero
        (HomologicalComplex.isZero_single_obj_homology _ _ _ _ h)))), fun h' => absurd h'.1 h⟩

/-- A coherent sheaf in one degree has its weights there and no others. -/
theorem nontrivial_weightPart_single {K : BoundedDerived X} {F : Coh X} {n : ℤ}
    (e : K.obj ≅ (singleFunctor (Coh X) n).obj F) (i : ℤ) (A : X.Site) :
    Nontrivial (weightPart K i A) ↔ i = n ∧ Nontrivial (F.obj.obj.obj A) :=
  let V := (isCoherent X).ι ⋙ Linear.RightModule.valueAt ℂ A
  (V.mapIso ((homologyFunctor (Coh X) i).mapIso e)).toLinearEquiv.toEquiv.nontrivial_congr.trans
    (nontrivial_homology_single V F n i)

/-- A twist by `m` raises the weights by `m`. -/
theorem nonempty_weightPart_twist_iso {K L : BoundedDerived X} {m : ℤ}
    (e : (inclusion X).obj L ≅ (X.derivedTwist m).obj ((inclusion X).obj K)) (i : ℤ) (U : P)
    (j : ℤ) : Nonempty (weightPart L i ⟨U, j⟩ ≅ weightPart K i ⟨U, j - m⟩) := by
  obtain ⟨f⟩ := nonempty_weightPart_iso e i ⟨U, j⟩
  obtain ⟨g⟩ := nonempty_homology_mapDerivedCategory_iso (X.twist m) ((inclusion X).obj K) i
  obtain ⟨h⟩ := nonempty_weightPart_iso (Iso.refl ((inclusion X).obj K)) i ⟨U, j - m⟩
  exact ⟨f ≪≫ (Linear.RightModule.valueAt ℂ _).mapIso g ≪≫ h.symm⟩

/-! ### The line -/

/-- The functions on the line have the weights from zero on. -/
theorem nontrivial_lineHom_iff (a b : ℤ) : Nontrivial (lineAt a ⟶ lineAt b) ↔ a ≤ b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn
    obtain ⟨f, hf⟩ := @exists_ne _ h (0 : lineAt a ⟶ lineAt b)
    refine hf (Subtype.ext ?_)
    rw [mem_piece_weightOneLine.1 f.2.1, if_neg (by show ¬ 0 ≤ b - a; omega)]
    rfl
  · refine nontrivial_of_ne (⟨Polynomial.monomial (b - a).toNat (1 : ℂ),
      mem_piece_weightOneLine.2 ?_, fun hn => absurd le_rfl hn⟩ : lineAt a ⟶ lineAt b) 0
      fun h' => one_ne_zero (α := ℂ) ((Polynomial.monomial_eq_zero_iff _ _).1
        (congrArg Subtype.val h'))
    rw [if_pos (show 0 ≤ b - a by omega)]
    simp

/-- A function of a weight that is not zero is a multiple of the coordinate. -/
theorem exists_coordHom_comp {j : ℤ} (hj : j ≠ 0) (f : lineAt 0 ⟶ lineAt j) :
    ∃ g : lineAt 1 ⟶ lineAt j, coordHom 0 ≫ g = f := by
  have hf := mem_piece_weightOneLine.1 f.2.1
  change (f.1 : Polynomial ℂ) = if 0 ≤ j - 0 then _ else _ at hf
  by_cases h : 0 ≤ j - 0
  · rw [if_pos h] at hf
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + 1 := ⟨(j - 1).toNat, by omega⟩
    refine ⟨⟨Polynomial.monomial n ((show Polynomial ℂ from f.1).coeff (n + 1)),
      mem_piece_weightOneLine.2 ?_, fun hn => absurd le_rfl hn⟩, Subtype.ext ?_⟩
    · rw [if_pos (by show (0 : ℤ) ≤ n + 1 - 1; omega),
        show ((n : ℤ) + 1 - 1).toNat = n by omega]
      simp
    · refine (coordHom_comp_val (a := 0) _).trans (Eq.trans ?_ hf.symm)
      rw [show ((n : ℤ) + 1 - 0).toNat = n + 1 by omega, Polynomial.X_mul_monomial]
  · rw [if_neg h] at hf
    exact ⟨0, Subtype.ext ((coordHom_comp_val (a := 0) _).trans ((mul_zero _).trans hf.symm))⟩

/-- The sheaf of the origin has the weight zero. -/
theorem nontrivial_originSheaf_iff (j : ℤ) :
    Nontrivial (originSheaf.obj.obj (lineAt j)) ↔ j = 0 := by
  let V := Linear.RightModule.valueAt ℂ (lineAt j)
  let p := cokernel.π (Linear.RightModule.corepMap ℂ (coordHom 0))
  have hS := shortExact_originSheaf.map_of_exact V
  constructor
  · intro h
    obtain ⟨y, hy⟩ := @exists_ne _ h 0
    obtain ⟨f, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 hS.epi_g y
    by_contra hj
    obtain ⟨g, rfl⟩ := exists_coordHom_comp hj f
    exact hy (congrArg (fun φ => φ.hom.app (lineAt j) g)
      (cokernel.condition (Linear.RightModule.corepMap ℂ (coordHom 0))))
  · rintro rfl
    refine nontrivial_of_ne (p.hom.app (lineAt 0) (𝟙 (lineAt 0))) 0 fun h => ?_
    obtain ⟨g, hg⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS.exact (𝟙 (lineAt 0)) h
    have h0 : Subsingleton (lineAt 1 ⟶ lineAt 0) :=
      not_nontrivial_iff_subsingleton.1 (mt (nontrivial_lineHom_iff 1 0).1 (by decide))
    obtain rfl : g = (0 : lineAt 1 ⟶ lineAt 0) := h0.elim _ _
    exact one_ne_zero (α := Polynomial ℂ) (congrArg Subtype.val (hg.symm.trans
      (map_zero (V.map (Linear.RightModule.corepMap ℂ (coordHom 0))).hom) : 𝟙 (lineAt 0) = 0))

end FurtherNotions.CautisKamnitzer

end
