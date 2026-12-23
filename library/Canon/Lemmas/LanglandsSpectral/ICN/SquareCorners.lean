import Canon.Lemmas.DerivedGeometry.Laft.SquareForms
import Canon.Lemmas.DerivedGeometry.Postnikov.LevelHomology
import Canon.Lemmas.LanglandsSpectral.ICN.FormsFamilyClasses
import Canon.Lemmas.LanglandsSpectral.ICN.TopDegreeForms

/-!
# The corners of the Postnikov squares

Over semifree algebras the apex of the square of step `n` is the stage `n + 1` of the tower and
its left corner is the stage `n` up to homology.  The other two corners, and the stage `0`, do not
see the forms: they vanish above a degree and their elements of that degree are cycles, so a
Poincaré lemma makes their maps take values in constants.

## Main results

* `LanglandsSpectral.hasConstantMaps_stage_zero`, `hasConstantMaps_squareRight`,
  `hasConstantMaps_squareBase`: the corners with constant maps.
* `LanglandsSpectral.areNaturallyEquivalent_squareLeft`, `corner_squareApex`: the other corners.
* `LanglandsSpectral.cornerMapOf_baseCycle`: a map of algebras on the top classes of the base.
-/

universe u

open CategoryTheory Limits Simplicial Opposite DirectSum DerivedGeometry
open CommDGAlgCat (map_mem_cycles)

noncomputable section

namespace LanglandsSpectral

section Criterion

variable {k : Type u} [CommRing k] {J : Type} [SmallCategory J] {F : FormsFamily k J} {i : J}

/-- Maps are constant when they are so on homogeneous elements. -/
theorem hasConstantMaps_of_homogeneous
    (h : ∀ {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
      (ψ : R.1 ⟶ (tensorForms S.1).obj d) (θ : d ⟶ op ⦋0⦌) (q : ℤ),
      ∀ x ∈ ((F.obj R).obj i).obj.deg q,
        (((tensorForms ((F.obj S).obj i)).map θ ≫ pointValue _) ≫ constants _ d).hom.toAlgHom
          ((F.app ψ (𝟙 i)).hom.toAlgHom x) = (F.app ψ (𝟙 i)).hom.toAlgHom x) :
    HasConstantMaps F i := fun {R S d} ψ θ => hom_ext_apply fun x => by
  classical
  let a := ((tensorForms ((F.obj S).obj i)).map θ ≫ pointValue _) ≫ constants _ d
  show a.hom.toAlgHom ((F.app ψ (𝟙 i)).hom.toAlgHom x) = (F.app ψ (𝟙 i)).hom.toAlgHom x
  induction x using DirectSum.Decomposition.inductionOn ((F.obj R).obj i).obj.deg with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous q x => exact h ψ θ q x x.2

/-- A cycle of the top degree of the target goes to a constant. -/
theorem constants_app_of_top [Algebra ℚ k] {R S : (semifreeAlgebras k).Obj}
    {d : SimplexCategoryᵒᵖ} (ψ : R.1 ⟶ (tensorForms S.1).obj d) (θ : d ⟶ op ⦋0⦌) {p : ℤ}
    (hS : ∀ j, p < j → ∀ b ∈ ((F.obj S).obj i).obj.deg j, b = 0)
    {x : ((F.obj R).obj i).obj.carrier} (hx : x ∈ ((F.obj R).obj i).obj.deg p)
    (hdx : ((F.obj R).obj i).obj.d x = 0) :
    (((tensorForms ((F.obj S).obj i)).map θ ≫ pointValue _) ≫ constants _ d).hom.toAlgHom
      ((F.app ψ (𝟙 i)).hom.toAlgHom x) = (F.app ψ (𝟙 i)).hom.toAlgHom x :=
  constants_pointValue_of_top hS θ ((F.app ψ (𝟙 i)).hom.map_mem hx) (by
    rw [← (F.app ψ (𝟙 i)).hom.map_d, hdx, map_zero])

/-- **A corner in degree zero alone has constant maps.** -/
theorem hasConstantMaps_of_discrete [Algebra ℚ k]
    (hF : ∀ R, ∀ q, q ≠ 0 → ∀ x ∈ ((F.obj R).obj i).obj.deg q, x = 0) : HasConstantMaps F i :=
  hasConstantMaps_of_homogeneous fun {R S d} ψ θ q x hx => by
    by_cases hq : q = 0
    · subst hq
      exact constants_app_of_top ψ θ (fun j hj => hF S j hj.ne') hx
        (hF R _ (by norm_num) _ (((F.obj R).obj i).obj.d_mem hx))
    · rw [hF R q hq x hx, map_zero, map_zero]

end Criterion

section Vertices

variable {k : Type u} [CommRing k] {T U : CommDGAlgCat.{u} k}

/-- A constant map followed by a map of coefficients is constant. -/
theorem constants_value_natural (g : T ⟶ U) {d : SimplexCategoryᵒᵖ} (θ : d ⟶ op ⦋0⦌) :
    (tensorFormsHom g).app d ≫ ((tensorForms U).map θ ≫ pointValue U) ≫ constants U d =
      (((tensorForms T).map θ ≫ pointValue T) ≫ constants T d) ≫ (tensorFormsHom g).app d := by
  simp only [Category.assoc]
  rw [constants_tensorFormsHom, ← (tensorFormsHom g).naturality_assoc θ,
    reassoc_of% tensorFormsHom_pointValue g]

/-- The maps of a family made from vertices, at an identity. -/
theorem comp_tensorFormsHom_id {A B : CommDGAlgCat.{u} k} {d : SimplexCategoryᵒᵖ}
    (a : A ⟶ (tensorForms B).obj d) : a ≫ (tensorFormsHom (𝟙 B)).app d = a := by
  rw [tensorFormsHom_id]
  exact Category.comp_id a

end Vertices

variable {k : Type u} [Field k] (n : ℕ)

/-- The maps of the squares at their corners. -/
theorem postnikovSquareForms_app {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
    (ψ : R.1 ⟶ (tensorForms S.1).obj d) (x : WithInitial WalkingCospan) :
    (postnikovSquareForms k n).app ψ (𝟙 x) = squareFormsVertex n ψ x := by
  show squareFormsVertex n ψ x ≫
    (tensorFormsHom (((squareCones n).obj (toStrictSemifree S)).map (𝟙 x))).app d = _
  rw [CategoryTheory.Functor.map_id]
  exact comp_tensorFormsHom_id _

/-- The maps of the towers at their vertices. -/
theorem postnikovTowerForms_app {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
    (ψ : R.1 ⟶ (tensorForms S.1).obj d) (x : WithInitial ℕᵒᵖ) :
    (postnikovTowerForms k).app ψ (𝟙 x) = towerFormsVertex ψ x := by
  show towerFormsVertex ψ x ≫
    (tensorFormsHom ((towerCones.obj (toStrictSemifree S)).map (𝟙 x))).app d = _
  rw [CategoryTheory.Functor.map_id]
  exact comp_tensorFormsHom_id _

variable [CharZero k]

/-- The stage `0` has constant maps. -/
theorem hasConstantMaps_stage_zero :
    HasConstantMaps (postnikovTowerForms k) (WithInitial.of (op 0)) :=
  hasConstantMaps_of_discrete fun R q hq x hx => by
    rcases lt_or_gt_of_ne hq with hq | hq
    · exact eq_zero_of_connective (postnikov_connective (toStrictSemifree R).deg_eq_bot 0) hq hx
    · exact eq_zero_of_lt_deg (toStrictSemifree R).deg_eq_bot (by exact_mod_cast hq) hx

/-- The right corner has constant maps. -/
theorem hasConstantMaps_squareRight :
    HasConstantMaps (postnikovSquareForms k n) (WithInitial.of WalkingCospan.right) :=
  hasConstantMaps_of_discrete fun R _ hq _ hx =>
    eq_zero_of_mem_annQuotient (toStrictSemifree R).deg_eq_bot n hq hx

/-- **The base has constant maps.** -/
theorem hasConstantMaps_squareBase :
    HasConstantMaps (postnikovSquareForms k n) (WithInitial.of WalkingCospan.one) :=
  hasConstantMaps_of_homogeneous fun {R S d} ψ θ q x hx => by
    let hR := (toStrictSemifree R).deg_eq_bot
    let hS := (toStrictSemifree S).deg_eq_bot
    by_cases hq₀ : q = 0
    · subst hq₀
      let z := (postnikovSquareZero hR n).baseRetraction.hom.toAlgHom x
      have hz : (postnikovSquareZero hR n).bottom.hom.toAlgHom z = x :=
        bottom_baseRetraction_eq hR (by omega) hx
      have hc := isCarried_semifree ψ n
      let a := squareFormsVertex n ψ (WithInitial.of WalkingCospan.right)
      have hb := apply_eq_of_eq (SquareZeroIdeals.bottom_baseForms hc) z
      have he : ((postnikovSquareForms k n).app ψ
          (𝟙 (WithInitial.of WalkingCospan.one))).hom.toAlgHom x =
          (a ≫ (tensorFormsHom (postnikovSquareZero hS n).bottom).app d).hom.toAlgHom z := by
        rw [postnikovSquareForms_app, ← hz]
        exact hb
      have ha : (((tensorForms _).map θ ≫ pointValue _) ≫ constants _ d).hom.toAlgHom
          (a.hom.toAlgHom z) = a.hom.toAlgHom z := by
        have h := apply_eq_of_eq (hasConstantMaps_squareRight n ψ θ) z
        rw [postnikovSquareForms_app] at h
        exact h
      refine (congrArg _ he).trans (Eq.trans ?_ he.symm)
      refine (apply_eq_of_eq (constants_value_natural (postnikovSquareZero hS n).bottom θ)
        (a.hom.toAlgHom z)).trans ?_
      exact congrArg ((tensorFormsHom (postnikovSquareZero hS n).bottom).app d).hom.toAlgHom ha
    by_cases hq₂ : q = (n : ℤ) + 2
    · subst hq₂
      exact constants_app_of_top ψ θ
        (fun j hj b hb => eq_zero_of_mem_base hS n (by omega) hj.ne' hb) hx
        (eq_zero_of_mem_base hR n (by omega) (by omega)
          ((postnikovSquareZero hR n).base.obj.d_mem hx))
    · rw [show x = 0 from eq_zero_of_mem_base hR n hq₀ hq₂ hx, map_zero, map_zero]

omit [CharZero k] in
/-- The left corner maps naturally to the stage `n`. -/
theorem toQuot_forget_natural {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
    (ψ : R.1 ⟶ (tensorForms S.1).obj d) :
    ((postnikovSquareZero (toStrictSemifree R).deg_eq_bot n).toQuot ≫
        postnikovForget (toStrictSemifree R).deg_eq_bot n) ≫
      stageForms (toStrictSemifree R).deg_eq_bot (toStrictSemifree S).deg_eq_bot ψ n =
    SquareZeroIdeals.coverForms (isCarried_semifree ψ n) ≫
      (tensorFormsHom ((postnikovSquareZero (toStrictSemifree S).deg_eq_bot n).toQuot ≫
        postnikovForget (toStrictSemifree S).deg_eq_bot n)).app d := by
  classical
  let hR := (toStrictSemifree R).deg_eq_bot
  let hS := (toStrictSemifree S).deg_eq_bot
  refine hom_ext_apply fun c => ?_
  induction c using DirectSum.Decomposition.inductionOn
      (postnikovSquareZero hR n).cover.obj.deg with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous q c =>
    by_cases hq : (n : ℤ) < q
    · have h : ∀ z ∈ ((tensorForms (postnikov hS n)).obj d).obj.deg q, z = 0 :=
        fun z hz => eq_zero_of_mem_tensorForms_deg
          (fun _ hj _ ht => eq_zero_of_lt_deg hS hj ht) hq hz
      exact (h _ (DGAlgCat.Hom.map_mem _ c.2)).trans (h _ (DGAlgCat.Hom.map_mem _ c.2)).symm
    · have hsnd : ((postnikovSquareZero hR n).coverVal c).snd = 0 := by
        obtain h | ⟨h, -⟩ := mem_topCycles hR (coverVal_snd_mem_topCycles hR n c.2)
        · exact h
        · omega
      rw [show c.1 = (postnikovSquareZero hR n).incl.hom.toAlgHom
        ((postnikovSquareZero hR n).coverVal c).fst from
          (postnikovSquareZero hR n).cover_ext rfl hsnd]
      have e : (postnikovSquareZero hR n).incl ≫ ((postnikovSquareZero hR n).toQuot ≫
            postnikovForget hR n) ≫ stageForms hR hS ψ n =
          (postnikovSquareZero hR n).incl ≫ SquareZeroIdeals.coverForms (isCarried_semifree ψ n) ≫
            (tensorFormsHom ((postnikovSquareZero hS n).toQuot ≫ postnikovForget hS n)).app d := by
        rw [SquareZeroIdeals.incl_coverForms_assoc (isCarried_semifree ψ n),
          ← NatTrans.comp_app, ← tensorFormsHom_comp, SquareZeroIdeals.incl_toQuot_assoc,
          Category.assoc, SquareZeroIdeals.incl_toQuot_assoc,
          commQuotientMap_postnikovForget_assoc, commQuotientMap_postnikovForget]
        refine DGQuotient.hom_ext ?_
        refine (show postnikovMap hR (n + 1) ≫ postnikovStep hR n ≫ stageForms hR hS ψ n =
          postnikovMap hR (n + 1) ≫ stageForms hR hS ψ (n + 1) ≫
            (tensorFormsHom (postnikovStep hS n)).app d from ?_)
        refine (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (postnikovMap_step hR n)).trans ?_)
        rw [postnikovMap_stageForms]
        refine Eq.trans ?_ ((congrArg (· ≫ _) (postnikovMap_stageForms hR hS ψ (n + 1))).symm.trans
          (Category.assoc _ _ _))
        rw [Category.assoc, ← NatTrans.comp_app, ← tensorFormsHom_comp,
          postnikovMap_step]
      exact apply_eq_of_eq e _

/-- **The left corner is the stage `n`.** -/
theorem areNaturallyEquivalent_squareLeft :
    InfinityCat.AreNaturallyEquivalent
      ((postnikovSquareForms k n).corner (WithInitial.of WalkingCospan.left))
      ((postnikovTowerForms k).corner (WithInitial.of (op n))) := by
  refine FormsFamily.areNaturallyEquivalent_corner_of_natural
    (F := postnikovSquareForms k n) (G := postnikovTowerForms k)
    (fun R => (postnikovSquareZero (toStrictSemifree R).deg_eq_bot n).toQuot ≫
      postnikovForget (toStrictSemifree R).deg_eq_bot n)
    (fun R => SquareZeroIdeals.cover_connective _
      (postnikov_connective (toStrictSemifree R).deg_eq_bot (n + 1)))
    (fun R => postnikov_connective (toStrictSemifree R).deg_eq_bot n)
    (fun R => isHomologyBijective_toQuot_forget (toStrictSemifree R).deg_eq_bot n)
    fun {R S d} ψ => ?_
  rw [postnikovSquareForms_app, postnikovTowerForms_app]
  exact toQuot_forget_natural n ψ

omit [CharZero k] in
/-- **The apex is the stage `n + 1`.** -/
theorem corner_squareApex :
    (postnikovSquareForms k n).corner WithInitial.star =
      (postnikovTowerForms k).corner (WithInitial.of (op (n + 1))) := by
  rw [← FormsFamily.cornerMap_formsToAnimated, ← FormsFamily.cornerMap_formsToAnimated]
  congr 1
  ext d S
  refine EnrichedFunctor.ext _ (fun a => rfl) (fun a b => (Category.comp_id _).trans ?_)
  ext l σ
  refine congrArg (mapsUnderFormsEquiv _ _ l).symm ?_
  exact (postnikovSquareForms_app n _ WithInitial.star).trans
    (postnikovTowerForms_app _ (WithInitial.of (op (n + 1)))).symm

omit [CharZero k] in
/-- On an odd element a map of covers is that of its coefficient, when this is constant. -/
theorem coverForms_coverMk {A B : CommDGAlgCat.{u} k} {d : SimplexCategoryᵒᵖ}
    {T : SquareZeroIdeals A} {T' : SquareZeroIdeals B} {ψ : A ⟶ (tensorForms B).obj d}
    (hψ : T.IsCarried T' ψ) {b : A.obj.carrier} (hb : b ∈ T.ker) {b' : B.obj.carrier}
    (hb' : b' ∈ T'.ker) (h : ψ.hom.toAlgHom b = (constants B d).hom.toAlgHom b') :
    (SquareZeroIdeals.coverForms hψ).hom.toAlgHom (T.coverMk 0 b hb) =
      (constants T'.cover d).hom.toAlgHom (T'.coverMk 0 b' hb') := by
  apply T'.tensorFormsHom_coverExtension_injective d
  have odd : ∀ {C : CommDGAlgCat.{u} k} (U : SquareZeroIdeals C) (c : C.obj.carrier)
      (hc : c ∈ U.ker), U.coverExtension.hom.toAlgHom (U.coverMk 0 c hc) =
        oddElement C * (extensionIncl C).hom.toAlgHom c := fun U c _ =>
    OddExtension.ext (show (0 : _) = 0 * c from (zero_mul c).symm)
      (show c = 1 * c + Twist.twist _ 0 * 0 by simp)
  refine (apply_eq_of_eq (SquareZeroIdeals.coverForms_coverExtension hψ) _).trans ?_
  refine Eq.trans ?_ (apply_eq_of_eq (constants_tensorFormsHom T'.coverExtension d) _).symm
  show (extensionForms ψ).hom.toAlgHom (T.coverExtension.hom.toAlgHom _) =
    (constants _ d).hom.toAlgHom (T'.coverExtension.hom.toAlgHom _)
  rw [odd, odd]
  refine (map_mul _ _ _).trans (Eq.trans ?_
    (map_mul (constants (contractibleExtension B) d).hom.toAlgHom _ _).symm)
  refine congrArg₂ (· * ·) (extensionForms_odd ψ) ?_
  refine (apply_eq_of_eq (extensionIncl_extensionForms ψ) b).trans ?_
  exact (congrArg _ h).trans (apply_eq_of_eq (constants_tensorFormsHom (extensionIncl B) d) b')

omit [CharZero k] in
/-- A map of algebras takes a top class of the base to that of the image of the cycle. -/
theorem cornerMapOf_baseCycle {R S : (semifreeAlgebras k).Obj} (g : R.1 ⟶ S.1)
    (z : CommDGAlgCat.homogeneousCycles R.1 ((n : ℤ) + 1)) :
    (cornerMapOf (postnikovSquareForms k n) (WithInitial.of WalkingCospan.one) g).hom.toAlgHom
        (baseCycle (toStrictSemifree R).deg_eq_bot n
          ⟨_, map_mem_cycles (postnikovMap (toStrictSemifree R).deg_eq_bot (n + 1)) z.2⟩).1 =
      (baseCycle (toStrictSemifree S).deg_eq_bot n
        ⟨_, map_mem_cycles (postnikovMap (toStrictSemifree S).deg_eq_bot (n + 1))
          (map_mem_cycles g z.2)⟩).1 := by
  let hR := (toStrictSemifree R).deg_eq_bot
  let hS := (toStrictSemifree S).deg_eq_bot
  let ψ : R.1 ⟶ (tensorForms S.1).obj (op ⦋0⦌) := g ≫ constants S.1 _
  let y : CommDGAlgCat.homogeneousCycles (postnikov hS (n + 1)) ((n : ℤ) + 1) :=
    ⟨_, map_mem_cycles (postnikovMap hS (n + 1)) (map_mem_cycles g z.2)⟩
  have h : (stageForms hR hS ψ (n + 1)).hom.toAlgHom
      ((postnikovMap hR (n + 1)).hom.toAlgHom z.1) = (constants _ _).hom.toAlgHom y.1 :=
    (apply_eq_of_eq (postnikovMap_stageForms hR hS ψ (n + 1)) z.1).trans
      (apply_eq_of_eq (constants_tensorFormsHom (postnikovMap hS (n + 1)) _) (g.hom.toAlgHom z.1))
  have hc := coverForms_coverMk (isCarried_semifree ψ n) (mem_ker_of_cycle hR n
    ⟨_, map_mem_cycles (postnikovMap hR (n + 1)) z.2⟩) (mem_ker_of_cycle hS n y) h
  show (pointValue _).hom.toAlgHom (((postnikovSquareForms k n).app ψ (𝟙 _)).hom.toAlgHom _) = _
  rw [postnikovSquareForms_app]
  refine (congrArg _ (apply_eq_of_eq (SquareZeroIdeals.toBase_baseForms
    (isCarried_semifree ψ n)) _)).trans ?_
  refine (congrArg (fun v => (pointValue (postnikovSquareZero hS n).base).hom.toAlgHom
    (((tensorFormsHom (postnikovSquareZero hS n).toBase).app _).hom.toAlgHom v)) hc).trans ?_
  refine (congrArg _ (apply_eq_of_eq
    (constants_tensorFormsHom (postnikovSquareZero hS n).toBase _) _)).trans ?_
  exact apply_eq_of_eq (constants_comp_pointValue (postnikovSquareZero hS n).base) _

end LanglandsSpectral

end
