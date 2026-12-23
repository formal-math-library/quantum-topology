import Canon.ClassicalLanglands.Representation.Character
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.ComparisonFrame
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.MultiplicativePoints

/-!
# The values of the sections of the line of a torsor of the multiplicative group

A section of the line of the weight one character is a function `a` on the torsor with
`a (p g) g = a p`.  It has a value at every point of the torsor, and the values of a generator
are invertible.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.characterLine`: the line.
* `AlgebraicGeometry.SchemeTorsor.lineValue`: the values of its sections.

## Main results

* `AlgebraicGeometry.SchemeTorsor.lineValue_act`: the values move by the inverse character.
* `AlgebraicGeometry.SchemeTorsor.lineValue_comp_mapOver`: maps of torsors preserve values.
* `AlgebraicGeometry.SchemeTorsor.isUnit_lineFun`: generators have invertible values.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped TensorProduct

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {Y Y' Z Z' : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor (multiplicativeGroup k) Y)

/-- The line of the character of weight one. -/
abbrev characterLine : Y.left.Modules :=
  P.associatedBundle (FDComod.character k (1 : ℤ))

/-- The basis vector of the representation. -/
abbrev weightVector : FDComod.character k (1 : ℤ) :=
  (1 : k)

/-- The coefficient of the basis vector. -/
def weightCoefficient (A : Type u) [CommRing A] [Algebra k A] :
    A ⊗[k] FDComod.character k (1 : ℤ) →ₗ[k] A :=
  show A ⊗[k] FDComod.character k (1 : ℤ) →ₗ[k] A from (TensorProduct.rid k A).toLinearMap

/-- The coefficient of a multiple of the basis vector. -/
theorem weightCoefficient_tmul {A : Type u} [CommRing A] [Algebra k A] (a : A) :
    weightCoefficient A (a ⊗ₜ[k] weightVector (k := k)) = a :=
  one_smul k a

/-- A vector is its coefficient times the basis vector. -/
theorem weightCoefficient_tmul_eq {A : Type u} [CommRing A] [Algebra k A]
    (x : A ⊗[k] FDComod.character k (1 : ℤ)) :
    weightCoefficient A x ⊗ₜ[k] weightVector (k := k) = x :=
  (TensorProduct.rid k A).symm_apply_apply x

/-- The function on the torsor of a section of the line. -/
def lineFun {U : Y.left.Opens} :
    Γ(P.characterLine, U) →+ totalSections Y.hom P.proj.left U :=
  (weightCoefficient _).toAddMonoidHom.comp
    (equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
      (FDComod.character k (1 : ℤ)) U).subtype.toAddMonoidHom

/-- A section is its function times the basis vector of the line. -/
theorem lineFun_tmul {U : Y.left.Opens} (s : Γ(P.characterLine, U)) :
    (show equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
      (FDComod.character k (1 : ℤ)) U from s).1 =
      P.lineFun s ⊗ₜ[k] weightVector (k := k) :=
  (weightCoefficient_tmul_eq _).symm

/-- The function is semilinear. -/
theorem lineFun_smul {U : Y.left.Opens} (r : Γ(Y.left, U)) (s : Γ(P.characterLine, U)) :
    P.lineFun (r • s) = (show totalSections Y.hom P.proj.left U from
      P.proj.left.app U r) * P.lineFun s := by
  change weightCoefficient _ ((show totalSections Y.hom P.proj.left U from
    P.proj.left.app U r) • (show equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
      (FDComod.character k (1 : ℤ)) U from s).1) = _
  rw [lineFun_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  exact weightCoefficient_tmul _

/-- The function of a restricted section. -/
theorem lineFun_map {U U' : Y.left.Opens} (h : U' ≤ U) (s : Γ(P.characterLine, U)) :
    P.lineFun (P.characterLine.presheaf.map (homOfLE h).op s) =
      totalRes Y.hom P.proj.left h (P.lineFun s) := by
  change weightCoefficient _ ((totalRes Y.hom P.proj.left h).toLinearMap.rTensor
    (FDComod.character k (1 : ℤ)) (show equivariantSections Y.hom P.proj.left P.schemeAct
      P.schemeAct_proj (FDComod.character k (1 : ℤ)) U from s).1) = _
  rw [lineFun_tmul, LinearMap.rTensor_tmul]
  exact weightCoefficient_tmul _

/-- The function of a section moves by the character. -/
theorem projMap_lineFun {U : Y.left.Opens} (s : Γ(P.characterLine, U)) :
    projMap (H := LaurentPolynomial k) Y.hom P.proj.left U (P.lineFun s) =
      actMap Y.hom P.proj.left P.schemeAct P.schemeAct_proj U (P.lineFun s) *
        groupMap Y.hom P.proj.left U (AddMonoidAlgebra.single (1 : ℤ) 1) := by
  have h := (show equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
    (FDComod.character k (1 : ℤ)) U from s).2
  change constTwist Y.hom P.proj.left (FDComod.character k (1 : ℤ)) U _ =
    actTwist Y.hom P.proj.left P.schemeAct P.schemeAct_proj (FDComod.character k (1 : ℤ)) U _ at h
  have hc : evalCoact (H := LaurentPolynomial k) Y.hom P.proj.left
      (FDComod.character k (1 : ℤ)) U (weightVector (k := k)) =
      groupMap Y.hom P.proj.left U (AddMonoidAlgebra.single (1 : ℤ) 1) ⊗ₜ[k]
        weightVector (k := k) := rfl
  rw [lineFun_tmul, actTwist_tmul, hc, TensorProduct.smul_tmul', smul_eq_mul] at h
  exact (weightCoefficient_tmul _).symm.trans
    ((congrArg (weightCoefficient _) h).trans (weightCoefficient_tmul _))

variable {P}

/-- The value of a section at a point of the torsor. -/
def lineValue (p : Z ⟶ P.tot) {U : Y.left.Opens} {W : Z.left.Opens}
    (hW : W ≤ (p ≫ P.proj).left ⁻¹ᵁ U) : Γ(P.characterLine, U) →+ Γ(Z.left, W) :=
  (p.left.appLE (P.proj.left ⁻¹ᵁ U) W hW).hom.toAddMonoidHom.comp P.lineFun

/-- The defining formula of the values. -/
theorem lineValue_apply (p : Z ⟶ P.tot) {U : Y.left.Opens} {W : Z.left.Opens}
    (hW : W ≤ (p ≫ P.proj).left ⁻¹ᵁ U) (s : Γ(P.characterLine, U)) :
    lineValue p hW s = p.left.appLE (P.proj.left ⁻¹ᵁ U) W hW (P.lineFun s) :=
  rfl

/-- Values at equal points are equal. -/
theorem lineValue_congr {p p' : Z ⟶ P.tot} (h : p = p') {U : Y.left.Opens} {W : Z.left.Opens}
    (hW : W ≤ (p ≫ P.proj).left ⁻¹ᵁ U) (s : Γ(P.characterLine, U)) :
    lineValue p hW s = lineValue p' (h ▸ hW) s := by
  subst h
  rfl

/-- The values restrict in the domain. -/
theorem map_lineValue (p : Z ⟶ P.tot) {U : Y.left.Opens} {W W' : Z.left.Opens}
    (hW : W ≤ (p ≫ P.proj).left ⁻¹ᵁ U) (h : W' ≤ W) (s : Γ(P.characterLine, U)) :
    Z.left.presheaf.map (homOfLE h).op (lineValue p hW s) = lineValue p (h.trans hW) s :=
  ConcreteCategory.congr_hom (p.left.appLE_map hW (homOfLE h).op) (P.lineFun s)

/-- The values of restricted sections. -/
theorem lineValue_map (p : Z ⟶ P.tot) {U U' : Y.left.Opens} {W : Z.left.Opens}
    (hW : W ≤ (p ≫ P.proj).left ⁻¹ᵁ U') (h : U' ≤ U) (s : Γ(P.characterLine, U)) :
    lineValue p hW (P.characterLine.presheaf.map (homOfLE h).op s) =
      lineValue p (fun _ hx => h (hW hx)) s :=
  (congrArg (p.left.appLE (P.proj.left ⁻¹ᵁ U') W hW)
    ((P.lineFun_map h s).trans (overMap_res _ _))).trans
    (ConcreteCategory.congr_hom (p.left.map_appLE (U := P.proj.left ⁻¹ᵁ U') hW
      (homOfLE (show P.proj.left ⁻¹ᵁ U' ≤ P.proj.left ⁻¹ᵁ U from fun _ hx => h hx)).op)
      (P.lineFun s))

/-- The values are semilinear. -/
theorem lineValue_smul (p : Z ⟶ P.tot) {U : Y.left.Opens} {W : Z.left.Opens}
    (hW : W ≤ (p ≫ P.proj).left ⁻¹ᵁ U) (r : Γ(Y.left, U)) (s : Γ(P.characterLine, U)) :
    lineValue p hW (r • s) = (p ≫ P.proj).left.appLE U W hW r * lineValue p hW s := by
  refine (congrArg (p.left.appLE (P.proj.left ⁻¹ᵁ U) W hW)
    (P.lineFun_smul r s)).trans ((map_mul _ _ _).trans ?_)
  exact congrArg (· * lineValue p hW s)
    (ConcreteCategory.congr_hom (Scheme.Hom.comp_appLE p.left P.proj.left U W hW) r).symm

/-- The values at a composite are the inverse images of the values. -/
theorem lineValue_comp (q : Z' ⟶ Z) (p : Z ⟶ P.tot) {U : Y.left.Opens} {W : Z.left.Opens}
    {W' : Z'.left.Opens} (hW : W ≤ (p ≫ P.proj).left ⁻¹ᵁ U) (hq : W' ≤ q.left ⁻¹ᵁ W)
    (s : Γ(P.characterLine, U)) :
    lineValue (q ≫ p) (show W' ≤ ((q ≫ p) ≫ P.proj).left ⁻¹ᵁ U from fun _ hx => hW (hq hx)) s =
      q.left.appLE W W' hq (lineValue p hW s) :=
  (ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE q.left p.left (P.proj.left ⁻¹ᵁ U) W W' hW hq) (P.lineFun s)).symm

/-- The values at the tautological point are the function of the section. -/
theorem lineValue_id {U : Y.left.Opens} (h : P.proj.left ⁻¹ᵁ U ≤ (𝟙 P.tot ≫ P.proj).left ⁻¹ᵁ U)
    (s : Γ(P.characterLine, U)) :
    lineValue (𝟙 P.tot) (W := P.proj.left ⁻¹ᵁ U) h s =
      (show Γ(P.tot.left, P.proj.left ⁻¹ᵁ U) from P.lineFun s) :=
  overMap_id (k := k) (z := P.proj.left ≫ Y.hom) (P.lineFun s)

/-- A section is determined by its function. -/
theorem lineFun_injective {U : Y.left.Opens} : Function.Injective (P.lineFun (U := U)) :=
  fun s t h => by
    refine Subtype.ext ((P.lineFun_tmul s).trans ?_)
    rw [h]
    exact (P.lineFun_tmul t).symm

/-- A translated point lies over the same point of the base. -/
theorem act_comp_proj_left (p : Z ⟶ P.tot) (g : Z ⟶ multiplicativeGroup k) :
    ((lift p g ≫ P.act) ≫ P.proj).left = (p ≫ P.proj).left := by
  rw [Category.assoc, P.act_proj, lift_fst_assoc]

/-- **The values move by the inverse of the character.** -/
theorem lineValue_act (p : Z ⟶ P.tot) (g : Z ⟶ multiplicativeGroup k) {U : Y.left.Opens}
    {W : Z.left.Opens} (hW : W ≤ (p ≫ P.proj).left ⁻¹ᵁ U)
    (hW' : W ≤ ((lift p g ≫ P.act) ≫ P.proj).left ⁻¹ᵁ U) (s : Γ(P.characterLine, U)) :
    lineValue (lift p g ≫ P.act) hW' s *
        Z.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (MultiplicativePoint.coordinate g) =
      lineValue p hW s := by
  let pr := Limits.pullback.fst (P.proj.left ≫ Y.hom)
    (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))))
  let sn := Limits.pullback.snd (P.proj.left ≫ Y.hom)
    (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))))
  have hp : p.left ≫ P.proj.left ≫ Y.hom = Z.hom := by rw [Over.w P.proj, Over.w p]
  let w : Z.left ⟶ Limits.pullback (P.proj.left ≫ Y.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))) :=
    Limits.pullback.lift p.left g.left (hp.trans (Over.w g).symm)
  have hfst : w ≫ pr = p.left := Limits.pullback.lift_fst _ _ _
  have hsnd : w ≫ sn = g.left := Limits.pullback.lift_snd _ _ _
  have hact : w ≫ P.schemeAct = (lift p g ≫ P.act).left := by
    change w ≫ (Limits.pullback.congrHom (Over.w P.proj) rfl).hom ≫ P.act.left =
      (lift p g).left ≫ P.act.left
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.act.left) ?_)
    rw [Over.lift_left]
    apply Limits.pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) ?_).trans
        (hfst.trans (Limits.pullback.lift_fst _ _ _).symm))
      exact (Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)
    · refine (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) ?_).trans
        (hsnd.trans (Limits.pullback.lift_snd _ _ _).symm))
      exact (Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hw : W ≤ w ⁻¹ᵁ pr ⁻¹ᵁ P.proj.left ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, hfst]
    exact hW
  have h : (projMap (H := LaurentPolynomial k) Y.hom P.proj.left U (P.lineFun s) :) = _ :=
    P.projMap_lineFun s
  have h' := (congrArg (fun x => (w.appLE _ W hw).hom x) h).trans (map_mul _ _ _)
  refine Eq.trans ?_ (Eq.trans h'.symm ?_)
  · refine congrArg₂ (· * ·) ?_ ?_
    · refine Eq.symm ((ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE w P.schemeAct
        (P.proj.left ⁻¹ᵁ U) (pr ⁻¹ᵁ P.proj.left ⁻¹ᵁ U) W _ hw) _).trans ?_)
      simp only [hact]
      rfl
    · refine Eq.symm ((ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE w sn
        ⊤ (pr ⁻¹ᵁ P.proj.left ⁻¹ᵁ U) W le_top hw) _).trans ?_)
      simp only [hsnd]
      rw [MultiplicativePoint.coordinate, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      exact (ConcreteCategory.congr_hom (g.left.appLE_map (U := ⊤) (V := g.left ⁻¹ᵁ ⊤) le_rfl
        (homOfLE (le_top : W ≤ g.left ⁻¹ᵁ ⊤)).op) _).symm
  · refine (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE w pr
      (P.proj.left ⁻¹ᵁ U) (pr ⁻¹ᵁ P.proj.left ⁻¹ᵁ U) W le_rfl hw) _).trans ?_
    simp only [hfst]
    rfl

/-- A map of torsors pulls the function of a section back. -/
theorem lineFun_bundleComparison {f : Y' ⟶ Y} {Q : SchemeTorsor (multiplicativeGroup k) Y'}
    (m : MapOver f Q P) {U : Y.left.Opens} (s : Γ(P.characterLine, U)) :
    Q.lineFun ((bundleComparison m (FDComod.character k (1 : ℤ))).app U s) =
      totalPullback Y.hom Y'.hom P.proj.left Q.proj.left f.left (Over.w f) m.hom.left
        (congrArg CommaMorphism.left m.isPullback.w) U (P.lineFun s) := by
  change weightCoefficient _ ((totalPullback Y.hom Y'.hom P.proj.left Q.proj.left f.left
    (Over.w f) m.hom.left (congrArg CommaMorphism.left m.isPullback.w) U).toLinearMap.rTensor
      (FDComod.character k (1 : ℤ)) (show equivariantSections Y.hom P.proj.left P.schemeAct
        P.schemeAct_proj (FDComod.character k (1 : ℤ)) U from s).1) = _
  rw [lineFun_tmul, LinearMap.rTensor_tmul]
  exact weightCoefficient_tmul _

/-- The image of a point of a mapped torsor lies over the image. -/
theorem comp_mapOver_proj {f : Y' ⟶ Y} {Q : SchemeTorsor (multiplicativeGroup k) Y'}
    (m : MapOver f Q P) (p : Z ⟶ Q.tot) : (p ≫ m.hom) ≫ P.proj = (p ≫ Q.proj) ≫ f := by
  rw [Category.assoc, m.isPullback.w, Category.assoc]

/-- **Maps of torsors preserve the values.** -/
theorem lineValue_comp_mapOver {f : Y' ⟶ Y} {Q : SchemeTorsor (multiplicativeGroup k) Y'}
    (m : MapOver f Q P) (p : Z ⟶ Q.tot) {U : Y.left.Opens} {W : Z.left.Opens}
    (hW : W ≤ (p ≫ Q.proj).left ⁻¹ᵁ f.left ⁻¹ᵁ U)
    (hW' : W ≤ ((p ≫ m.hom) ≫ P.proj).left ⁻¹ᵁ U) (s : Γ(P.characterLine, U)) :
    lineValue (p ≫ m.hom) hW' s =
      lineValue p hW ((bundleComparison m (FDComod.character k (1 : ℤ))).app U s) := by
  refine Eq.trans ?_ (congrArg (p.left.appLE (Q.proj.left ⁻¹ᵁ f.left ⁻¹ᵁ U) W hW)
    (lineFun_bundleComparison m s)).symm
  exact (ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE p.left m.hom.left (P.proj.left ⁻¹ᵁ U)
      (Q.proj.left ⁻¹ᵁ f.left ⁻¹ᵁ U) W _ hW) (P.lineFun s)).symm

variable (P)

/-- Near every point the line has a generator with invertible function. -/
theorem exists_isUnit_lineFun (y : Y.left) :
    ∃ (U : Y.left.Opens) (e : Γ(P.characterLine, U)),
      y ∈ U ∧ Scheme.Modules.IsGenerator P.characterLine e ∧ IsUnit (P.lineFun e) := by
  obtain ⟨U, e, hy, he⟩ := P.exists_spanning (FDComod.character k (1 : ℤ)) y
  have h1 : Module.finrank k (FDComod.character k (1 : ℤ)) = 1 := Module.finrank_self k
  let i : Fin (Module.finrank k (FDComod.character k (1 : ℤ))) := ⟨0, h1 ▸ zero_lt_one⟩
  have hi : ∀ j, j = i := fun j => Fin.ext (by have := j.2; omega)
  have hframe := P.isFrame_of_span he
  refine ⟨U, e i, hy, fun W hW => ?_, ?_⟩
  · have hb := hframe W hW
    let _ : Unique (Fin (Module.finrank k (FDComod.character k (1 : ℤ)))) := ⟨⟨i⟩, hi⟩
    have hcomp := hb.comp
      (Equiv.funUnique (Fin (Module.finrank k (FDComod.character k (1 : ℤ))))
        Γ(Y.left, W)).symm.bijective
    convert hcomp using 1
    funext r
    simp only [Function.comp_apply, CurveBridge.frameMap]
    exact (Finset.sum_eq_single (f := fun j => (Equiv.funUnique
      (Fin (Module.finrank k (FDComod.character k (1 : ℤ)))) Γ(Y.left, W)).symm r j •
        P.characterLine.res hW (e j)) i (fun j _ hj => (hj (hi j)).elim)
      (fun h => (h (Finset.mem_univ i)).elim)).symm
  · have hspan : (1 : totalSections Y.hom P.proj.left U) ⊗ₜ[k] weightVector (k := k) ∈
        Submodule.span (totalSections Y.hom P.proj.left U) (Set.range fun j =>
          (show equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
            (FDComod.character k (1 : ℤ)) U from e j).1) := he ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hspan
    rw [Finset.sum_eq_single i (fun j _ hj => (hj (hi j)).elim)
      (fun h => (h (Finset.mem_univ i)).elim), lineFun_tmul, TensorProduct.smul_tmul'] at hc
    have h' := congrArg (weightCoefficient (totalSections Y.hom P.proj.left U)) hc
    rw [weightCoefficient_tmul, weightCoefficient_tmul, smul_eq_mul] at h'
    exact isUnit_iff_exists_inv'.2 ⟨c i, h'⟩

/-- **The function of a generator is invertible.** -/
theorem isUnit_lineFun {U : Y.left.Opens} {s : Γ(P.characterLine, U)}
    (hs : Scheme.Modules.IsGenerator P.characterLine s) : IsUnit (P.lineFun s) := by
  refine P.tot.left.toRingedSpace.isUnit_of_isUnit_germ (P.proj.left ⁻¹ᵁ U) _ fun z hz => ?_
  obtain ⟨V, e, hy, he, hu⟩ := P.exists_isUnit_lineFun (P.proj.left z)
  let W := U ⊓ V
  obtain ⟨r, hr⟩ := (hs W inf_le_left).2
    (P.characterLine.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op e)
  obtain ⟨t, ht⟩ := (he W inf_le_right).2
    (P.characterLine.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op s)
  dsimp only at hr ht
  have h1 : IsUnit (P.lineFun (P.characterLine.presheaf.map
      (homOfLE (inf_le_right : W ≤ V)).op e)) := by
    rw [lineFun_map]
    exact hu.map _
  have h2 : IsUnit (P.lineFun (P.characterLine.presheaf.map
      (homOfLE (inf_le_left : W ≤ U)).op s)) := by
    rw [← ht]
    refine (P.lineFun_smul t _).symm ▸ IsUnit.mul ?_ h1
    refine IsUnit.map _ ((isUnit_iff_exists_inv).2 ⟨r, ?_⟩)
    refine (he W inf_le_right).1 ?_
    dsimp only
    rw [mul_smul, one_smul]
    exact (smul_comm t r _).trans ((congrArg (r • ·) ht).trans hr)
  rw [lineFun_map] at h2
  have hzW : z ∈ P.proj.left ⁻¹ᵁ W := ⟨hz, hy⟩
  have h2' : IsUnit (P.tot.left.presheaf.map (homOfLE
      (show P.proj.left ⁻¹ᵁ W ≤ P.proj.left ⁻¹ᵁ U from fun _ hx => hx.1)).op (P.lineFun s)) :=
    Eq.subst (motive := IsUnit) (overMap_res _ (P.lineFun s)) h2
  have h3 := h2'.map (P.tot.left.presheaf.germ (P.proj.left ⁻¹ᵁ W) z hzW).hom
  refine Eq.subst (motive := IsUnit) ?_ h3
  exact ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res P.tot.left.presheaf
    (homOfLE (show P.proj.left ⁻¹ᵁ W ≤ P.proj.left ⁻¹ᵁ U from fun _ hx => hx.1)) z hzW)
      (P.lineFun s)

/-- The values of a generator are invertible. -/
theorem isUnit_lineValue {U : Y.left.Opens} {s : Γ(P.characterLine, U)}
    (hs : Scheme.Modules.IsGenerator P.characterLine s) (p : Z ⟶ P.tot) {W : Z.left.Opens}
    (hW : W ≤ (p ≫ P.proj).left ⁻¹ᵁ U) : IsUnit (lineValue p hW s) :=
  (P.isUnit_lineFun hs).map (p.left.appLE (P.proj.left ⁻¹ᵁ U) W hW).hom

end AlgebraicGeometry.SchemeTorsor

end
