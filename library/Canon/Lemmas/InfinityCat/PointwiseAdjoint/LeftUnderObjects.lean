import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftExtension
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftSection
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionFamilies
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionArrows
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.UnderObjects

/-!
# Objects under a coCartesian section as families of arrows out of it

Let `q : X ⟶ S` be a coCartesian fibration, `g : B ⊗ Z ⟶ S`, `t` a vertex of `Z`, `p : N ⟶ B` the
pullback of `q` along `g (-, t)`, `a : A ⟶ B` and `G` restriction along `a` of the coCartesian
sections. For a coCartesian section `F` over `A`, giving the vertex `c`, maps to `c / G` are
families of sections over `B` with families of arrows from `F` to their restrictions. So boundaries
of such families that start at those of a strongly initial vertex of `c / G` fill.

## Main results

* `InfinityCat.sectionUnder.exists_families`, `InfinityCat.sectionUnder.exists_underObjects`: maps
  to `c / G` are the families.
* `InfinityCat.sectionUnder.exists_fill`: boundaries that start at a strongly initial one fill.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

/-- The cylinder of a parameter brought to the second variable. -/
abbrev paramCylinder (A T : SSet.{u}) : Δ[1] ⊗ (A ⊗ T) ⟶ A ⊗ (T ⊗ Δ[1]) :=
  CartesianMonoidalCategory.lift (snd _ _ ≫ fst A T)
    (CartesianMonoidalCategory.lift (snd _ _ ≫ snd A T) (fst _ _))

/-- The cylinder of a parameter brought to the first variable. -/
abbrev cylinderParam (A T : SSet.{u}) : A ⊗ (T ⊗ Δ[1]) ⟶ Δ[1] ⊗ (A ⊗ T) :=
  CartesianMonoidalCategory.lift (snd _ _ ≫ snd T Δ[1])
    (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ fst T Δ[1]))

/-- The two movements of the parameter are inverse. -/
theorem cylinderParam_paramCylinder (A T : SSet.{u}) :
    cylinderParam A T ≫ paramCylinder A T = 𝟙 _ := by
  ext ⟨⟨d⟩⟩ ⟨x, y, z⟩ <;> rfl

/-- The two movements of the parameter are inverse. -/
theorem paramCylinder_cylinderParam (A T : SSet.{u}) :
    paramCylinder A T ≫ cylinderParam A T = 𝟙 _ := by
  ext ⟨⟨d⟩⟩ ⟨x, y, z⟩ <;> rfl

/-- The movement of the parameter is natural. -/
theorem paramCylinder_naturality (A : SSet.{u}) {T T' : SSet.{u}} (k : T' ⟶ T) :
    (Δ[1] : SSet.{u}) ◁ (A ◁ k) ≫ paramCylinder A T = paramCylinder A T' ≫ A ◁ (k ▷ Δ[1]) := by
  ext ⟨⟨d⟩⟩ ⟨x, y, z⟩ <;> rfl

/-- The start of the moved cylinder. -/
theorem endIncl_zero_paramCylinder (A T : SSet.{u}) :
    endIncl 0 (A ⊗ T) ≫ paramCylinder A T = A ◁ ι₀ := by
  ext ⟨⟨d⟩⟩ ⟨x, y⟩ <;> rfl

/-- The end of the moved cylinder. -/
theorem endIncl_one_paramCylinder (A T : SSet.{u}) :
    endIncl 1 (A ⊗ T) ≫ paramCylinder A T = A ◁ ι₁ := by
  ext ⟨⟨d⟩⟩ ⟨x, y⟩ <;> rfl

/-- The moved cylinder can be cancelled. -/
theorem paramCylinder_cancel {A T Y : SSet.{u}} {f f' : A ⊗ (T ⊗ Δ[1]) ⟶ Y}
    (e : paramCylinder A T ≫ f = paramCylinder A T ≫ f') : f = f' := by
  rw [← Category.id_comp f, ← cylinderParam_paramCylinder, Category.assoc, e,
    reassoc_of% cylinderParam_paramCylinder]

variable {A B X S Z : SSet.{u}} {q : X ⟶ S} {g : B ⊗ Z ⟶ S} {g' : A ⊗ Z ⟶ S} {t : Z _⦋0⦌}
  {a : A ⟶ B}

/-- The pulled back fibration over `B`. -/
abbrev sectionsBase (q : X ⟶ S) (g : B ⊗ Z ⟶ S) (t : Z _⦋0⦌) :
    pullback q (CartesianMonoidalCategory.lift (𝟙 B) (SSet.const t) ≫ g) ⟶ B :=
  pullback.snd _ _

namespace sectionUnder

/-- The base map over `A` at the vertex. -/
theorem base_comp (hga : a ▷ Z ≫ g = g') : CartesianMonoidalCategory.lift (𝟙 A) (SSet.const t) ≫ g' =
    a ≫ CartesianMonoidalCategory.lift (𝟙 B) (SSet.const t) ≫ g := by
  rw [← hga, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ g) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

variable {N : SSet.{u}} {p : N ⟶ B} {toX : N ⟶ X}
  (hsq : IsPullback toX p q (CartesianMonoidalCategory.lift (𝟙 B) (SSet.const t) ≫ g))

include hsq

/-- The edges coCartesian in the pulled back fibration are those coCartesian in `X`. -/
theorem isCoCartesianEdge_toX (hq : IsCoCartesianFibration q) (x) :
    IsCoCartesianEdge q (toX.app _ x) ↔ IsCoCartesianEdge p x :=
  Straightening.isCoCartesianEdge_app_iff_of_isPullback hq hsq x

omit hsq in
/-- The value over a parameter of the restricted section is given by the section. -/
theorem family_const {T : SSet.{u}} {c : (fibre (coCartesianSectionsProj q g') t : SSet.{u}) _⦋0⦌}
    {cf : A ⟶ X} (hc : fibreSections.family (SSet.const (X := Δ[0]) c) = fst A Δ[0] ≫ cf) :
    fibreSections.family (SSet.const (X := T) c : T ⟶ _) = fst A T ≫ cf := by
  rw [show (SSet.const c : T ⟶ _) = (SSet.const (stdSimplex.obj₀Equiv.symm 0) : T ⟶ Δ[0]) ≫
      SSet.const c from (comp_const _ _).symm, fibreSections.family_comp, hc,
    whiskerLeft_fst_assoc]

/-- A coCartesian section over `A` is a vertex of the sections over `A` at the vertex. -/
theorem exists_vertex (hq : IsCoCartesianFibration q) (hga : a ▷ Z ≫ g = g')
    (F : A ⟶ N)
    (hFp : F ≫ p = a)
    (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e)) :
    ∃ c : (fibre (coCartesianSectionsProj q g') t : SSet.{u}) _⦋0⦌,
      ∀ T : SSet.{u}, fibreSections.family (SSet.const (X := T) c : T ⟶ _) =
        fst A T ≫ F ≫ toX := by
  obtain ⟨φ, hφ⟩ := fibreSections.exists_family_eq (q := q) (g := g') (t := t)
    (fst A (Δ[0] : SSet.{u}) ≫ F ≫ toX)
    (by rw [Category.assoc, Category.assoc, hsq.w, reassoc_of% hFp, base_comp hga])
    (fun e y => (isCoCartesianEdge_toX hsq hq _).2 (hFe e))
  refine ⟨SSet.yonedaEquiv φ, fun T => family_const ?_⟩
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, hφ]

/-- A vertex of the sections over `A` at the vertex is a coCartesian section over `A`. -/
theorem exists_section (hq : IsCoCartesianFibration q) (hga : a ▷ Z ≫ g = g')
    (c : (fibre (coCartesianSectionsProj q g') t : SSet.{u}) _⦋0⦌) :
    ∃ F : A ⟶ N, F ≫ p = a ∧ (∀ e, IsCoCartesianEdge p (F.app _ e)) ∧
      ∀ T : SSet.{u}, fibreSections.family (SSet.const (X := T) c : T ⟶ _) =
        fst A T ≫ F ≫ toX := by
  let cf : A ⟶ X := CartesianMonoidalCategory.lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    ≫ fibreSections.family (SSet.const (X := Δ[0]) c)
  have hcf : cf ≫ q = a ≫ CartesianMonoidalCategory.lift (𝟙 B) (SSet.const t) ≫ g := by
    rw [Category.assoc, fibreSections.family_over, base_comp hga, lift_fst_assoc, Category.id_comp]
  refine ⟨hsq.lift cf a hcf, hsq.lift_snd _ _ _, fun e => (isCoCartesianEdge_toX hsq hq _).1 ?_,
    fun T => family_const ?_⟩
  · rw [← NatTrans.comp_app_apply, IsPullback.lift_fst, NatTrans.comp_app_apply,
      lift_id_const_app_one]
    exact fibreSections.isCoCartesianEdge_family _ e _
  · rw [IsPullback.lift_fst, ← Category.assoc]
    refine ((congrArg (· ≫ fibreSections.family (SSet.const (X := Δ[0]) c))
      (CartesianMonoidalCategory.hom_ext _ (𝟙 (A ⊗ Δ[0])) ?_
        (stdSimplex.isTerminalObj₀.hom_ext _ _))).trans (Category.id_comp _)).symm
    simp

variable {F : A ⟶ N}

omit hsq in
/-- The ends and the point of a family of arrows out of `F`. -/
theorem arrow_ends (hFp : F ≫ p = a) {T : SSet.{u}}
    (w : A ⊗ T ⟶ arrowsFromSection p a F)
    (Φ : B ⊗ T ⟶ N)
    (hΦ : Φ ≫ p = fst B T)
    (hw : w ≫ sectionArrows.proj p (pullback.snd p a ≫ F)
      (pullback.fst p a) = sectionComma.endPoint p a Φ hΦ) :
    endIncl 0 _ ≫ sectionArrows.arrow w = fst A T ≫ F ∧
      endIncl 1 _ ≫ sectionArrows.arrow w = a ▷ T ≫ Φ ∧
      sectionArrows.arrow w ≫ p = snd _ _ ≫ fst A T ≫ a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sectionArrows.endIncl_zero_arrow, reassoc_of% hw, sectionComma.endPoint,
      pullback.lift_snd_assoc]
  · rw [sectionArrows.endIncl_one_arrow, reassoc_of% hw, sectionComma.endPoint, pullback.lift_fst]
  · rw [sectionArrows.arrow_comp_proj, reassoc_of% hw]
    simp only [sectionComma.endPoint, Category.assoc, pullback.lift_snd_assoc, hFp]

/-- Families of arrows out of `F` are determined by their sections and their cylinders in `X`. -/
theorem arrows_hom_ext (hFp : F ≫ p = a) {T : SSet.{u}}
    {w w' : A ⊗ T ⟶ arrowsFromSection p a F}
    {Φ : B ⊗ T ⟶ N}
    (hΦ : Φ ≫ p = fst B T)
    (hw : w ≫ sectionArrows.proj p (pullback.snd p a ≫ F)
      (pullback.fst p a) = sectionComma.endPoint p a Φ hΦ)
    (hw' : w' ≫ sectionArrows.proj p (pullback.snd p a ≫ F)
      (pullback.fst p a) = sectionComma.endPoint p a Φ hΦ)
    (e : sectionArrows.arrow w ≫ toX = sectionArrows.arrow w' ≫ toX) :
    w = w' :=
  sectionArrows.hom_ext (hw.trans hw'.symm) (hsq.hom_ext e
    ((arrow_ends hFp w Φ hΦ hw).2.2.trans (arrow_ends hFp w' Φ hΦ hw').2.2.symm))

omit hsq in
/-- The ends are natural in the parameter. -/
theorem whiskerLeft_endPoint {T T' : SSet.{u}} (k : T' ⟶ T)
    {Φ : B ⊗ T ⟶ N}
    {Φ' : B ⊗ T' ⟶ N}
    (e : B ◁ k ≫ Φ = Φ') (hΦ : Φ ≫ p = fst B T)
    (hΦ' : Φ' ≫ p = fst B T') :
    A ◁ k ≫ sectionComma.endPoint p a Φ hΦ =
      sectionComma.endPoint p a Φ' hΦ' := by
  refine pullback.hom_ext ?_ ?_
  · simp only [sectionComma.endPoint, Category.assoc, pullback.lift_fst, ← e,
      whisker_exchange_assoc]
  · simp only [sectionComma.endPoint, Category.assoc, pullback.lift_snd, whiskerLeft_fst]

variable {G : (fibre (coCartesianSectionsProj q g) t : SSet.{u}) ⟶
    (fibre (coCartesianSectionsProj q g') t : SSet.{u})}
  {c : (fibre (coCartesianSectionsProj q g') t : SSet.{u}) _⦋0⦌}

/-- **A map to `c / G` is a family of sections with a family of arrows from `F`.** -/
theorem exists_families (hga : a ▷ Z ≫ g = g') (hFp : F ≫ p = a)
    (hG : ∀ {T : SSet.{u}} (φ : T ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u})),
      fibreSections.family (φ ≫ G) = a ▷ T ≫ fibreSections.family φ)
    (hc : ∀ T : SSet.{u}, fibreSections.family (SSet.const (X := T) c : T ⟶ _) =
      fst A T ≫ F ≫ toX) {T : SSet.{u}} (f : T ⟶ underObjects G c) :
    ∃ (Φ : B ⊗ T ⟶ N)
      (hΦ : Φ ≫ p = fst B T)
      (w : A ⊗ T ⟶ arrowsFromSection p a F),
      Φ ≫ toX = fibreSections.family (f ≫ underObjects.base G c) ∧
      w ≫ sectionArrows.proj p (pullback.snd p a ≫ F)
        (pullback.fst p a) =
          sectionComma.endPoint p a Φ hΦ ∧
      sectionArrows.arrow w ≫ toX =
        paramCylinder A T ≫ fibreSections.family (underObjects.homotopy f) := by
  let Φ : B ⊗ T ⟶ N := hsq.lift (fibreSections.family (f ≫ underObjects.base G c))
    (fst B T) (fibreSections.family_over _)
  let K : Δ[1] ⊗ (A ⊗ T) ⟶ N := hsq.lift
    (paramCylinder A T ≫ fibreSections.family (underObjects.homotopy f))
    (snd _ _ ≫ fst A T ≫ a) (by
      rw [Category.assoc, fibreSections.family_over, lift_fst_assoc, base_comp hga]
      simp only [Category.assoc])
  have hΦ : Φ ≫ p = fst B T := hsq.lift_snd _ _ _
  obtain ⟨w, hw, hwK⟩ := sectionArrows.exists_lift (q := p) (a := pullback.snd p a ≫ F)
    (b := pullback.fst p a) (sectionComma.endPoint p a Φ hΦ) K
    (by
      rw [sectionComma.endPoint, pullback.lift_snd_assoc]
      refine hsq.hom_ext ?_ ?_
      · simp only [K, Category.assoc, IsPullback.lift_fst]
        rw [← Category.assoc, endIncl_zero_paramCylinder, ← fibreSections.family_comp,
          (underObjects.homotopy_ends f).1, hc]
      · simp only [K, Category.assoc, IsPullback.lift_snd, lift_snd_assoc, Category.id_comp]
        rw [hFp])
    (by
      rw [sectionComma.endPoint, pullback.lift_fst]
      refine hsq.hom_ext ?_ ?_
      · simp only [K, Φ, Category.assoc, IsPullback.lift_fst]
        rw [← Category.assoc, endIncl_one_paramCylinder, ← fibreSections.family_comp,
          (underObjects.homotopy_ends f).2]
        exact hG _
      · simp only [K, Φ, Category.assoc, IsPullback.lift_snd, lift_snd_assoc, Category.id_comp,
          whiskerRight_fst])
    (by
      simp only [K, sectionComma.endPoint, Category.assoc, pullback.lift_snd_assoc, hFp]
      exact hsq.lift_snd _ _ _)
  exact ⟨Φ, hΦ, w, hsq.lift_fst _ _ _, hw, by rw [hwK]; exact hsq.lift_fst _ _ _⟩

/-- **A family of coCartesian sections with a family of arrows from `F` is a map to `c / G`.** -/
theorem exists_underObjects (hq : IsCoCartesianFibration q) (hga : a ▷ Z ≫ g = g')
    (hFp : F ≫ p = a)
    (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e))
    (hG : ∀ {T : SSet.{u}} (φ : T ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u})),
      fibreSections.family (φ ≫ G) = a ▷ T ≫ fibreSections.family φ)
    (hc : ∀ T : SSet.{u}, fibreSections.family (SSet.const (X := T) c : T ⟶ _) =
      fst A T ≫ F ≫ toX) {T : SSet.{u}}
    (Φ : B ⊗ T ⟶ N)
    (hΦ : Φ ≫ p = fst B T)
    (hΦe : ∀ (e : B _⦋1⦌) (y : T _⦋0⦌),
      IsCoCartesianEdge p (Φ.app _ (e, T.σ 0 y)))
    (w : A ⊗ T ⟶ arrowsFromSection p a F)
    (hw : w ≫ sectionArrows.proj p (pullback.snd p a ≫ F)
      (pullback.fst p a) = sectionComma.endPoint p a Φ hΦ) :
    ∃ f : T ⟶ underObjects G c,
      fibreSections.family (f ≫ underObjects.base G c) = Φ ≫ toX ∧
      paramCylinder A T ≫ fibreSections.family (underObjects.homotopy f) =
        sectionArrows.arrow w ≫ toX := by
  have hpe := isCoCartesianEdge_toX hsq hq
  obtain ⟨e₀, e₁, ev⟩ := arrow_ends hFp w Φ hΦ hw
  obtain ⟨φ, hφ⟩ := fibreSections.exists_family_eq (q := q) (g := g) (t := t) (Φ ≫ toX)
    (by
      rw [Category.assoc, hsq.w, ← Category.assoc]
      exact congrArg (· ≫ _) hΦ)
    (fun e y => (hpe _).2 (hΦe e y))
  obtain ⟨H, hH⟩ := fibreSections.exists_family_eq (q := q) (g := g') (t := t)
    (cylinderParam A T ≫ sectionArrows.arrow w ≫ toX)
    (by
      rw [Category.assoc, Category.assoc, hsq.w, reassoc_of% ev, base_comp hga]
      simp only [← Category.assoc]
      refine congrArg (fun k => (k ≫ _) ≫ _) (congrArg (· ≫ a) ?_)
      simp)
    (fun e z => by
      obtain ⟨y, ζ⟩ := z
      obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective ζ
      have hz : (cylinderParam A T).app _
          (e, (T ⊗ Δ[1] : SSet.{u}).σ 0 (y, stdSimplex.obj₀Equiv.symm ε)) =
          (endIncl ε (A ⊗ T)).app _ (e, T.σ 0 y) :=
        Prod.ext (const_app_one (A := A ⊗ T) (stdSimplex.obj₀Equiv.symm ε) (e, T.σ 0 y)).symm rfl
      change IsCoCartesianEdge q ((sectionArrows.arrow w ≫ toX).app _
        ((cylinderParam A T).app _ (e, (T ⊗ Δ[1] : SSet.{u}).σ 0 (y, stdSimplex.obj₀Equiv.symm ε))))
      rw [hz]
      change IsCoCartesianEdge q (toX.app _
        ((endIncl ε (A ⊗ T) ≫ sectionArrows.arrow w).app _ (e, T.σ 0 y)))
      match ε with
      | 0 => rw [e₀]; exact (hpe _).2 (hFe e)
      | 1 => rw [e₁]; exact (hpe _).2 (hΦe _ y))
  have hends' : ι₀ ≫ H = SSet.const c ∧ ι₁ ≫ H = φ ≫ G := by
    refine ⟨fibreSections.hom_ext ?_, fibreSections.hom_ext ?_⟩
    · rw [fibreSections.family_comp, hH, hc, ← endIncl_zero_paramCylinder, Category.assoc,
        reassoc_of% paramCylinder_cylinderParam, reassoc_of% e₀]
    · rw [fibreSections.family_comp, hH, hG, hφ, ← endIncl_one_paramCylinder, Category.assoc,
        reassoc_of% paramCylinder_cylinderParam, reassoc_of% e₁]
  refine ⟨underObjects.mk φ H hends'.1 hends'.2, ?_, ?_⟩
  · rw [underObjects.mk_base, hφ]
  · rw [underObjects.homotopy_mk, hH, reassoc_of% paramCylinder_cylinderParam]

/-- **A boundary of families of arrows out of `F` that starts at those of a strongly initial object
under it fills.** -/
theorem exists_fill (hq : IsCoCartesianFibration q) (hga : a ▷ Z ≫ g = g')
    (hFp : F ≫ p = a) (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e))
    (hG : ∀ {T : SSet.{u}} (φ : T ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u})),
      fibreSections.family (φ ≫ G) = a ▷ T ≫ fibreSections.family φ)
    (hc : ∀ T : SSet.{u}, fibreSections.family (SSet.const (X := T) c : T ⟶ _) =
      fst A T ≫ F ≫ toX)
    {v : (underObjects G c) _⦋0⦌} (hv : IsStronglyInitial v)
    {Φ₀ : B ⊗ Δ[0] ⟶ N}
    (hΦ₀X : Φ₀ ≫ toX =
      fibreSections.family (SSet.yonedaEquiv.symm v ≫ underObjects.base G c))
    {w₀ : A ⊗ Δ[0] ⟶ arrowsFromSection p a F}
    (hw₀X : sectionArrows.arrow w₀ ≫ toX =
      paramCylinder A Δ[0] ≫ fibreSections.family (underObjects.homotopy (SSet.yonedaEquiv.symm v)))
    (n : ℕ) (Φ : B ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ N) (hΦ : Φ ≫ p = fst B _)
    (w : A ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ arrowsFromSection p a F)
    (hΦe : ∀ (e : B _⦋1⦌) τ, IsCoCartesianEdge p (Φ.app _ (e, (∂Δ[n + 1] : SSet.{u}).σ 0 τ)))
    (hw : w ≫ sectionArrows.proj p (pullback.snd p a ≫ F) (pullback.fst p a) =
      sectionComma.endPoint p a Φ hΦ)
    (hΦj : B ◁ (SSet.const (boundaryVertex n 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ Φ = Φ₀)
    (hwj : A ◁ (SSet.const (boundaryVertex n 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ w = w₀) :
    ∃ (Φ' : B ⊗ Δ[n + 1] ⟶ N) (hΦ' : Φ' ≫ p = fst B _)
      (w' : A ⊗ Δ[n + 1] ⟶ arrowsFromSection p a F),
      (∀ (e : B _⦋1⦌) τ, IsCoCartesianEdge p (Φ'.app _ (e, (Δ[n + 1] : SSet.{u}).σ 0 τ))) ∧
      w' ≫ sectionArrows.proj p (pullback.snd p a ≫ F) (pullback.fst p a) =
        sectionComma.endPoint p a Φ' hΦ' ∧
      B ◁ ∂Δ[n + 1].ι ≫ Φ' = Φ ∧ A ◁ ∂Δ[n + 1].ι ≫ w' = w := by
  have hpe := isCoCartesianEdge_toX hsq hq
  let fv : (Δ[0] : SSet.{u}) ⟶ underObjects G c := SSet.yonedaEquiv.symm v
  have hfam : ∀ {T : SSet.{u}} (f : T ⟶ underObjects G c)
      {Φ : B ⊗ T ⟶ N},
      Φ ≫ toX = fibreSections.family (f ≫ underObjects.base G c) →
      ∀ (e : B _⦋1⦌) (y : T _⦋0⦌),
        IsCoCartesianEdge p (Φ.app _ (e, T.σ 0 y)) := fun f Φ hΦX e y =>
    (hpe _).1 (by
      change IsCoCartesianEdge q ((Φ ≫ toX).app _ _)
      rw [hΦX]
      exact fibreSections.isCoCartesianEdge_family _ e y)
  let j : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) := SSet.const (boundaryVertex n 0)
  obtain ⟨f, hfΦ, hfw⟩ := exists_underObjects hsq hq hga hFp hFe hG hc Φ hΦ hΦe w hw
  have hjf : j ≫ f = fv := by
    refine underObjects.hom_ext (fibreSections.hom_ext ?_)
      (fibreSections.hom_ext (paramCylinder_cancel ?_))
    · rw [Category.assoc, fibreSections.family_comp, hfΦ, ← Category.assoc, hΦj, hΦ₀X]
    · rw [underObjects.homotopy_comp, fibreSections.family_comp, ← Category.assoc,
        ← paramCylinder_naturality, Category.assoc, hfw, ← hw₀X, ← hwj, sectionArrows.arrow_comp,
        Category.assoc]
  obtain ⟨σ, hσ⟩ := hv n f (by
    rw [show v = SSet.yonedaEquiv fv from (Equiv.apply_symm_apply _ _).symm]
    rw [← hjf, const_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply])
  obtain ⟨Φ', hΦ', w', hΦ'X, hw', hw'X⟩ := exists_families hsq hga hFp hG hc σ
  have hΦ'Φ : B ◁ ∂Δ[n + 1].ι ≫ Φ' = Φ := by
    refine hsq.hom_ext ?_ ?_
    · rw [Category.assoc, hΦ'X, ← fibreSections.family_comp, ← Category.assoc, hσ, hfΦ]
    · rw [Category.assoc, hΦ', whiskerLeft_fst,
        hΦ]
  refine ⟨Φ', hΦ', w', hfam σ hΦ'X, hw', hΦ'Φ, arrows_hom_ext hsq hFp hΦ ?_ hw ?_⟩
  · rw [Category.assoc, hw', whiskerLeft_endPoint _ hΦ'Φ hΦ' hΦ]
  · rw [sectionArrows.arrow_comp, Category.assoc, hw'X, ← Category.assoc,
      paramCylinder_naturality, Category.assoc, ← fibreSections.family_comp,
      ← underObjects.homotopy_comp, hσ, hfw]

end sectionUnder

end InfinityCat
