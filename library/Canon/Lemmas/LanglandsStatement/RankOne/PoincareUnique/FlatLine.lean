import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Constants
import Canon.Lemmas.ClassicalLanglands.SixOperations.FreeExchange
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.GeneratorForm
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.PuncturedForms
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.PuncturedUnits

/-!
# Flat lines on a group that are trivial on a punctured curve

Let a smooth connected commutative group over an algebraically closed field of characteristic zero
have only constant functions, and let the rational points of a smooth projective curve generate its
rational points. A D-module on the group that is free of rank one on the functions, and whose
inverse image on the curve without one point is the structure module, is the structure module.

A generator of the D-module is an eigenvector of the invariant vector fields. On the punctured curve
it becomes a unit, so a constant, and the invariant form of its eigenvalues vanishes there. The
curve generates the group, so the form is zero and the generator is horizontal.

## Main results

* `ClassicalLanglands.isHorizontalSection_of_punctured`: the generator is horizontal;
* `ClassicalLanglands.nonempty_iso_structureModule`: the D-module is the structure module.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct
open CartesianMonoidalCategory MonoidalCategory MonObj

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {G : Over (Spec (CommRingCat.of k))}
  {N : SheafOfModules.{u} (differentialOperatorSheaf G)} {τ : sectionsModule G N ⊤}
  (hτ : ∀ U : G.left.Opens, Function.Bijective (multiples τ U))

omit [CharZero k] in
/-- A D-module whose functions are those of the scheme has a generator. -/
theorem exists_bijective_multiples
    (ε : SheafOfModules.unit G.left.ringCatSheaf ≅ (forgetAction G).obj N) :
    ∃ τ : sectionsModule G N ⊤, ∀ U : G.left.Opens, Function.Bijective (multiples τ U) := by
  let τ : sectionsModule G N ⊤ := (ε.hom.val.app (op ⊤)).hom (1 : Γ(G.left, ⊤))
  refine ⟨τ, fun U => ?_⟩
  have h : ∀ a : Γ(G.left, U), multiples τ U a = (ε.hom.val.app (op U)).hom a := fun a => by
    have h1 : (ε.hom.val.app (op U)).hom (1 : Γ(G.left, U)) =
        restrictModule G N (le_top : U ≤ ⊤) τ := by
      refine Eq.trans ?_ (PresheafOfModules.naturality_apply ε.hom.val
        (homOfLE (le_top : U ≤ ⊤)).op (1 : Γ(G.left, ⊤)))
      exact congrArg (ε.hom.val.app (op U)).hom (map_one (restrictSections G le_top)).symm
    refine Eq.trans ?_ (congrArg (ε.hom.val.app (op U)).hom (mul_one a))
    refine Eq.trans ?_ ((ε.hom.val.app (op U)).hom.map_smul a (1 : Γ(G.left, U))).symm
    exact congrArg (fun t : sectionsModule G N U => mulOn G U a • t) h1.symm
  refine Function.bijective_iff_has_inverse.2 ⟨(ε.inv.val.app (op U)).hom, fun a => ?_, fun x => ?_⟩
  · exact (congrArg (ε.inv.val.app (op U)).hom (h a)).trans
      (congrArg (fun ψ : SheafOfModules.unit G.left.ringCatSheaf ⟶ _ =>
        (ψ.val.app (op U)).hom a) ε.hom_inv_id)
  · exact (h _).trans
      (congrArg (fun ψ : (forgetAction G).obj N ⟶ _ => (ψ.val.app (op U)).hom x) ε.inv_hom_id)

include hτ in
/-- A trivialisation of the inverse image sends the pullback of a generator to a unit. -/
theorem exists_dModuleMap_isUnit [Smooth G.hom] {Z : Over (Spec (CommRingCat.of k))} {g : Z ⟶ G}
    (hN : isQuasicoherentDModule G N) (e : transferPullback g N ≅ structureModule Z) :
    ∃ (φ : DModuleMap g N (structureModule Z)) (w : Γ(Z.left, ⊤)), φ.app ⊤ τ = w ∧ IsUnit w := by
  let L := structureModule Z
  have aux : ∀ g' : Z ⟶ G, g' = g → ∀ φ' : DModuleMap g' N L, ∃ φ : DModuleMap g N L,
      ∀ w : Γ(Z.left, ⊤), φ'.app ⊤ τ = w → φ.app ⊤ τ = w := by
    rintro _ rfl φ'
    exact ⟨φ', fun _ h => h⟩
  obtain ⟨φ, hφ⟩ := aux _ (Category.id_comp g) ((transferUnit g N).comp (DModuleMap.ofHom e.hom))
  refine ⟨φ, _, hφ _ rfl, ?_⟩
  refine Z.left.toRingedSpace.isUnit_of_isUnit_germ _ _ fun z hz => ?_
  obtain ⟨V, hV, hzV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show g.left z ∈ (⊤ : G.left.Opens) from trivial)
  obtain ⟨W, hW, hzW, hWV⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ g.left ⁻¹ᵁ V from hzV)
  have hWV' : W ≤ g.left ⁻¹ᵁ V := fun y hy => hWV hy
  let T := transferPullback g N
  let t : sectionsModule Z T W := transferUnitOn g N hWV' (restrictModule G N (le_top : V ≤ ⊤) τ)
  have hgen : ∀ y : sectionsModule Z T W, ∃ b : Γ(Z.left, W), mulOn Z W b • t = y := by
    intro y
    have hy := (closure_range_transferUnitOn g hN hV hW hWV').ge (AddSubgroup.mem_top y)
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨⟨b, m⟩, rfl⟩ := hy
      obtain ⟨a, rfl⟩ := (hτ V).2 m
      refine ⟨b * pullbackSections g hWV' a, ?_⟩
      refine Eq.trans ?_ (congrArg (functionSMul T b)
        (transferUnitOn_functionSMul g N hWV' a _)).symm
      rw [map_mul]
      exact mul_smul (mulOn Z W b) _ t
    | zero => exact ⟨0, by rw [map_zero, zero_smul]⟩
    | add p q _ _ hp hq =>
      obtain ⟨b, rfl⟩ := hp
      obtain ⟨b', rfl⟩ := hq
      exact ⟨b + b', by rw [map_add, add_smul]⟩
    | neg p _ hp =>
      obtain ⟨b, rfl⟩ := hp
      exact ⟨-b, by rw [map_neg, neg_smul]⟩
  obtain ⟨b, hb⟩ := hgen ((e.inv.val.app (op W)).hom (1 : Γ(Z.left, W)))
  let r : Γ(Z.left, W) := (e.hom.val.app (op W)).hom t
  have h1 : b * r = 1 := by
    have h := congrArg (e.hom.val.app (op W)).hom hb
    have h' : (e.hom.val.app (op W)).hom ((e.inv.val.app (op W)).hom (1 : Γ(Z.left, W))) =
        (1 : Γ(Z.left, W)) :=
      congrArg (fun ψ : structureModule Z ⟶ structureModule Z =>
        (ψ.val.app (op W)).hom (1 : Γ(Z.left, W))) e.inv_hom_id
    refine Eq.trans ?_ (h.trans h')
    refine Eq.trans ?_ ((e.hom.val.app (op W)).hom.map_smul _ _).symm
    exact congrArg (· * r) (restrictSections_self Z W b).symm
  have hr : restrictSections Z (le_top : W ≤ ⊤)
      ((e.hom.val.app (op ⊤)).hom (transferUnitOn g N le_rfl τ)) = r := by
    refine (PresheafOfModules.naturality_apply e.hom.val (homOfLE (le_top : W ≤ ⊤)).op _).symm.trans
      (congrArg (e.hom.val.app (op W)).hom ?_)
    exact (restrict_transferUnitOn g N le_rfl (le_top : W ≤ ⊤) τ).trans
      (transferUnitOn_restrict g N hWV' (le_top : V ≤ ⊤) τ).symm
  refine (congrArg IsUnit ?_).mpr ((IsUnit.of_mul_eq_one_right _ h1).map
    (Z.left.presheaf.germ W z hzW).hom)
  rw [← hr]
  exact (TopCat.Presheaf.germ_res_apply Z.left.presheaf (homOfLE (le_top : W ≤ ⊤)) z hzW _).symm

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

omit [CharZero k] in
/-- A unit on an open subscheme containing all points of the curve but one is constant. -/
theorem exists_eq_algebraMap_of_isUnit {U₀ : Over (Spec (CommRingCat.of k))} (j : U₀ ⟶ X)
    [IsOpenImmersion j.left] {y : X.left} (hy : IsClosed ({y} : Set X.left))
    (hj : ∀ x, x ≠ y → x ∈ Set.range j.left) {w : Γ(U₀.left, ⊤)} (hw : IsUnit w) :
    ∃ c : k, w = algebraMap k Γ(U₀.left, ⊤) c := by
  obtain ⟨c, hc⟩ := CurveBridge.exists_eq_constants_of_isUnit X.hom hy (U := j.left ''ᵁ ⊤)
    (fun x hx => by obtain ⟨u, rfl⟩ := hj x hx; exact ⟨u, trivial, rfl⟩)
    (s := (j.left.appIso ⊤).inv w) (hw.map (j.left.appIso ⊤).inv.hom)
  refine ⟨c, ?_⟩
  have h : (j.left.appIso ⊤).hom ((j.left.appIso ⊤).inv w) = w :=
    (j.left.appIso ⊤).commRingCatIsoToRingEquiv.apply_symm_apply w
  rw [← h, hc, Scheme.Hom.appIso_hom']
  exact (pullbackSections j (j.left.preimage_image_eq ⊤).ge).commutes c

variable [GrpObj G] [IsCommMonObj G] [IsIntegral G.left] [Smooth G.hom] {f : X ⟶ G} {m : ℕ}
  (hgen : ∀ a : 𝟙_ _ ⟶ G, ∃ y : Fin m → (𝟙_ _ ⟶ X), (List.ofFn fun i ↦ y i ≫ f).prod = a)

include hτ hgen in
/-- **The generator of a flat line on a group is horizontal** if the line is trivial over all points
of a generating curve but one. -/
theorem isHorizontalSection_of_punctured (hG : Function.Surjective (algebraMap k Γ(G.left, ⊤)))
    (hN : isQuasicoherentDModule G N) {U₀ : Over (Spec (CommRingCat.of k))} (j : U₀ ⟶ X)
    [IsOpenImmersion j.left] {y : X.left} (hy : IsClosed ({y} : Set X.left))
    (hj : ∀ x, x ≠ y → x ∈ Set.range j.left)
    (e : transferPullback (j ≫ f) N ≅ structureModule U₀) : IsHorizontalSection N τ := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨φ, w, hw, hu⟩ := exists_dModuleMap_isUnit hτ hN e
  obtain ⟨c₀, rfl⟩ := exists_eq_algebraMap_of_isUnit j hy hj hu
  obtain ⟨W₀, hW₀, ε, n, hb, hε⟩ := exists_cotangentChart (G := G)
  let := ε.toRingHom.toAlgebra
  obtain ⟨b⟩ := hb
  have : IsScalarTower k Γ(G.left, W₀) k := IsScalarTower.of_algebraMap_eq' ε.comp_algebraMap.symm
  let j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(G.left, W₀))) ⟶ G :=
    affineChart hW₀
  have : IsOpenImmersion j₀.left := isOpenImmersion_affineChart hW₀
  have h₀ : chartPoint k Γ(G.left, W₀) j₀ = 1 := hε
  let F := cotangentFrame b j₀ h₀
  have hc : ∀ i : Fin n, ∃ c : k, (F.field i).1 • τ = mulOn G ⊤ (algebraMap k Γ(G.left, ⊤) c) • τ :=
    fun i => by
      obtain ⟨a, ha⟩ := (hτ ⊤).2 ((F.field i).1 • τ)
      obtain ⟨c, rfl⟩ := hG a
      refine ⟨c, ha.symm.trans (congrArg (fun t : sectionsModule G N ⊤ =>
        mulOn G ⊤ (algebraMap k Γ(G.left, ⊤) c) • t) ?_)⟩
      exact ConcreteCategory.congr_hom (N.val.presheaf.map_id _) τ
  choose c hc using hc
  have hc0 : c = 0 := by
    have : Nonempty U₀.left := by
      obtain ⟨u, -⟩ := hj _ (CurveBridge.genericPoint_ne_of_isClosed X.hom hy)
      exact ⟨u⟩
    refine eq_zero_of_sum_frameCoeff_comp b j₀ h₀ f hgen j c fun V P => ?_
    have h := vectorField_app_generator hτ b j₀ h₀ φ hw hc P
    have hw' := hu.map (restrictSections U₀ (le_top : V ≤ ⊤))
    rw [AlgHom.commutes] at h hw'
    rw [vectorField_constant (v := P.1) P.2] at h
    exact (hw'.mul_left_eq_zero).1 h.symm
  intro U θ
  obtain ⟨a, rfl⟩ := (F.bijective U).2 θ
  have hF : ∀ i : Fin n, (restrictVectorField (le_top : U ≤ ⊤) (F.field i)).1 •
      restrictModule G N (le_top : U ≤ ⊤) τ = 0 := fun i => by
    refine (restrictModule_smul G N (le_top : U ≤ ⊤) (F.field i).1 τ).symm.trans ?_
    rw [hc i, hc0, Pi.zero_apply, map_zero, map_zero, zero_smul, map_zero]
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_smul]
  exact Finset.sum_eq_zero fun i _ => (mul_smul (mulOn G U (a i)) _ _).trans
    ((congrArg (mulOn G U (a i) • ·) (hF i)).trans (smul_zero _))

include hgen in
/-- **A flat line on a group trivial over all points of a generating curve but one is trivial.** -/
theorem nonempty_iso_structureModule (hG : Function.Surjective (algebraMap k Γ(G.left, ⊤)))
    (ε : SheafOfModules.unit G.left.ringCatSheaf ≅ (forgetAction G).obj N)
    {U₀ : Over (Spec (CommRingCat.of k))} (j : U₀ ⟶ X)
    [IsOpenImmersion j.left] {y : X.left} (hy : IsClosed ({y} : Set X.left))
    (hj : ∀ x, x ≠ y → x ∈ Set.range j.left)
    (e : transferPullback (j ≫ f) N ≅ structureModule U₀) : Nonempty (structureModule G ≅ N) := by
  obtain ⟨τ, hτ⟩ := exists_bijective_multiples ε
  have hN : isQuasicoherentDModule G N :=
    (SheafOfModules.isQuasicoherent G.left.ringCatSheaf).prop_of_iso ε (unit_isQuasicoherent G)
  have h := isHorizontalSection_of_punctured hτ hgen hG hN j hy hj e
  have := RelativeBimodule.isIso_of_bijective_below (horizontalHom h)
    fun _ => ⟨⊤, trivial, fun U _ => hτ U⟩
  exact ⟨asIso (horizontalHom h)⟩

end ClassicalLanglands
