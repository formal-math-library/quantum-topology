import Canon.Lemmas.HigherCat.SpacesOverOrbits
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.MapSpace
import Canon.Lemmas.SSet.CofreeCochains

/-!
# Superspaces are spaces over `K(ℤ/2, 2)`

The simplicial group `Bℤ/2` consists of the one-cocycles of the simplices with values in `ℤ/2`.  By
addition it acts freely on the one-cochains, which form a contractible simplicial set, and the
coboundary is the map to the orbits, the simplicial set of two-cocycles.  This is `K(ℤ/2, 2)`, so a
superspace is, up to weak equivalence, a space over `K(ℤ/2, 2)`.

## Main result

* `HigherFusion.Superspace.exists_over_cocycleSpace`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat SSet

namespace HigherFusion.Superspace

/-- The element of `ℤ/2` on an arrow of a simplex of `Bℤ/2`. -/
def arrowValue {n : SimplexCategoryᵒᵖ} (g : BZTwo.{u}.X.obj n) {i j : Fin (n.unop.len + 1)}
    (h : i ≤ j) : ULift.{u} (ZMod 2) :=
  ⟨Multiplicative.toAdd (@id Parity.{u} (g.map (homOfLE h))).down⟩

/-- The elements on composable arrows are added. -/
theorem arrowValue_comp {n : SimplexCategoryᵒᵖ} (g : BZTwo.{u}.X.obj n)
    {i j k : Fin (n.unop.len + 1)} (h : i ≤ j) (h' : j ≤ k) :
    arrowValue g (h.trans h') = arrowValue g h' + arrowValue g h :=
  congrArg (fun z : Parity.{u} => (⟨Multiplicative.toAdd z.down⟩ : ULift.{u} (ZMod 2)))
    (g.map_comp (homOfLE h) (homOfLE h'))

/-- A simplex of `Bℤ/2` is determined by its elements. -/
theorem ext_arrowValue {n : SimplexCategoryᵒᵖ} {g g' : BZTwo.{u}.X.obj n}
    (h : ∀ (i j : Fin (n.unop.len + 1)) (h : i ≤ j), arrowValue g h = arrowValue g' h) : g = g' :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => by
    have e : g.map f = g'.map f := ULift.ext _ _
      (Multiplicative.toAdd.injective (congrArg ULift.down (h i j (leOfHom f))))
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact e

/-- The element of `ℤ/2` on an edge of `Bℤ/2`. -/
def edgeValue (g : BZTwo.{u}.X _⦋1⦌) : ULift.{u} (ZMod 2) :=
  arrowValue g (Fin.zero_le (1 : Fin 2))

/-- The elements on the edges form a cocycle. -/
theorem coboundary_edgeValue : coboundary edgeValue.{u} = 0 := by
  funext y
  rw [coboundary, Fin.sum_univ_three]
  change (-1 : ℤ) ^ 0 • arrowValue y (show (1 : Fin 3) ≤ 2 by decide) +
    (-1 : ℤ) ^ 1 • arrowValue y (show (0 : Fin 3) ≤ 2 by decide) +
    (-1 : ℤ) ^ 2 • arrowValue y (show (0 : Fin 3) ≤ 1 by decide) = 0
  rw [arrowValue_comp y (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)]
  simp

/-- Every coboundary of a function on the vertices comes from a simplex of `Bℤ/2`. -/
theorem exists_edgeValue_eq {n : SimplexCategoryᵒᵖ}
    (f : (SSet.stdSimplex.{u}.obj n.unop) _⦋0⦌ → ULift.{u} (ZMod 2)) :
    ∃ g : BZTwo.{u}.X.obj n, ∀ φ : ⦋1⦌ ⟶ n.unop,
      edgeValue (BZTwo.{u}.X.map φ.op g) = coboundary f (stdSimplex.objEquiv.symm φ) := by
  let v (i : Fin (n.unop.len + 1)) : Parity.{u} :=
    ⟨.ofAdd (f (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n.unop i))).down⟩
  refine ⟨{ obj _ := SingleObj.star _
            map {i j} _ := (v j * (v i)⁻¹ : Parity.{u})
            map_id i := mul_inv_cancel (v i)
            map_comp {i j k} _ _ := (by group : v k * (v i)⁻¹ = v k * (v j)⁻¹ * (v j * (v i)⁻¹)) },
    fun φ => ?_⟩
  let w (i : Fin (n.unop.len + 1)) :=
    f (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n.unop i))
  have h₀ : (SSet.stdSimplex.{u}.obj n.unop).δ 0 (stdSimplex.objEquiv.symm φ) =
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n.unop (φ.toOrderHom 1)) :=
    SSet.stdSimplex.ext _ _ fun x => by
      fin_cases x
      rfl
  have h₁ : (SSet.stdSimplex.{u}.obj n.unop).δ 1 (stdSimplex.objEquiv.symm φ) =
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n.unop (φ.toOrderHom 0)) :=
    SSet.stdSimplex.ext _ _ fun x => by
      fin_cases x
      rfl
  rw [coboundary, Fin.sum_univ_two, h₀, h₁]
  change w (φ.toOrderHom 1) + -w (φ.toOrderHom 0) = (-1 : ℤ) ^ 0 • w _ + (-1 : ℤ) ^ 1 • w _
  simp

/-- The simplicial set of one-cochains. -/
abbrev cochains : SSet.{u} := cofreeCochains (ULift.{u} (ZMod 2)) fun _ : Unit => 1

/-- A cocycle of `Bℤ/2` is added to a cochain. -/
def cochainSmul : BZTwo.{u}.X ⊗ cochains.{u} ⟶ cochains.{u} :=
  cofreeCochains.lift fun _ x => edgeValue x.1 + cofreeCochains.gen () x.2

/-- The sum on an edge. -/
theorem gen_cochainSmul (g : BZTwo.{u}.X _⦋1⦌) (c : cochains.{u} _⦋1⦌) :
    cofreeCochains.gen () (cochainSmul.app _ (g, c)) = edgeValue g + cofreeCochains.gen () c :=
  congrFun (cofreeCochains.pullCochain_lift (X := BZTwo.{u}.X ⊗ cochains.{u}) (deg := fun _ => 1)
    (fun _ x => edgeValue x.1 + cofreeCochains.gen () x.2) ()) (g, c)

/-- `Bℤ/2` acts on the one-cochains by addition of cocycles. -/
instance : ModObj BZTwo.{u}.X cochains.{u} where
  smul := cochainSmul
  one_smul := cofreeCochains.hom_ext fun _ => funext fun x =>
    (gen_cochainSmul _ x.2).trans (zero_add _)
  mul_smul := cofreeCochains.hom_ext fun _ => funext fun x =>
    (gen_cochainSmul _ x.2).trans ((add_assoc _ _ _).trans
      ((congrArg (edgeValue x.1.1 + ·) (gen_cochainSmul x.1.2 x.2).symm).trans
        (gen_cochainSmul x.1.1 (cochainSmul.app _ (x.1.2, x.2))).symm))

/-- The value of a cochain at an edge. -/
theorem gen_map {n : SimplexCategoryᵒᵖ} (c : cochains.{u}.obj n) (φ : ⦋1⦌ ⟶ n.unop) :
    cofreeCochains.gen () (cochains.{u}.map φ.op c) = c () (stdSimplex.objEquiv.symm φ) := by
  change c () ((SSet.stdSimplex.map φ).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = _
  rw [← stdSimplex.objEquiv_symm_comp, Category.id_comp]

/-- The action on a simplex of cochains. -/
theorem smulApp_apply {n : SimplexCategoryᵒᵖ} (g : BZTwo.{u}.X.obj n) (c : cochains.{u}.obj n)
    (φ : ⦋1⦌ ⟶ n.unop) : smulApp BZTwo.X cochains g c () (stdSimplex.objEquiv.symm φ) =
      edgeValue (BZTwo.{u}.X.map φ.op g) + c () (stdSimplex.objEquiv.symm φ) := by
  refine (gen_map (smulApp BZTwo.X cochains g c) φ).symm.trans ?_
  refine Eq.trans ?_ (congrArg (edgeValue (BZTwo.{u}.X.map φ.op g) + ·) (gen_map c φ))
  exact (congrArg _ (map_smulApp BZTwo.X cochains φ.op g c)).trans (gen_cochainSmul _ _)

/-- The coboundary of one-cochains, a map to `K(ℤ/2, 2)`. -/
def coboundaryMap : cochains.{u} ⟶ cocycleSpace (ULift.{u} (ZMod 2)) 2 :=
  cocycleSpace.lift (coboundary (cofreeCochains.gen ())) (coboundary_coboundary _)

/-- The coboundary of a simplex of cochains. -/
theorem coboundaryMap_app {n : SimplexCategoryᵒᵖ} (c : cochains.{u}.obj n) :
    (coboundaryMap.app n c).1 = coboundary (c ()) := by
  refine (coboundary_pullCochain _ _).symm.trans (congrArg coboundary (funext fun σ => ?_))
  obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective σ
  rw [pullCochain_apply, yonedaEquiv_symm_app_objEquiv_symm, gen_map]

/-- Addition of a cocycle does not change the coboundary. -/
theorem cochainSmul_comp_coboundaryMap :
    cochainSmul.{u} ≫ coboundaryMap = snd _ _ ≫ coboundaryMap := by
  refine cocycleSpace.hom_ext ?_
  have e : pullCochain cochainSmul (cofreeCochains.gen ()) =
      pullCochain (fst BZTwo.{u}.X cochains.{u}) edgeValue +
        pullCochain (snd BZTwo.{u}.X cochains.{u}) (cofreeCochains.gen ()) :=
    funext fun x => gen_cochainSmul x.1 x.2
  rw [pullCochain_comp, pullCochain_comp, coboundaryMap, cocycleSpace.pullCochain_lift,
    ← coboundary_pullCochain, ← coboundary_pullCochain, e]
  refine ((coboundaryHom (BZTwo.{u}.X ⊗ cochains.{u}) 1).map_add _ _).trans ?_
  rw [coboundaryHom_apply, coboundary_pullCochain, coboundary_edgeValue, pullCochain_zero]
  exact zero_add _

/-- The space `K(ℤ/2, 2)` consists of the orbits of `Bℤ/2` on the one-cochains. -/
theorem isOrbitMap_coboundaryMap : IsOrbitMap BZTwo.{u}.X coboundaryMap.{u} where
  surjective n b := by
    obtain ⟨e, he⟩ := exists_coboundary_eq_of_stdSimplex b.1 b.2
    exact ⟨fun _ => e, Subtype.ext ((coboundaryMap_app _).trans he)⟩
  eq_iff {n e e'} := by
    refine ⟨fun h => ?_, ?_⟩
    · have e₀ : coboundary (e' ()) = coboundary (e ()) := (coboundaryMap_app e').symm.trans
        ((congrArg Subtype.val h).symm.trans (coboundaryMap_app e))
      have h' : coboundary (e' () - e ()) = 0 :=
        ((coboundaryHom (SSet.stdSimplex.{u}.obj n.unop) 1).map_sub (e' ()) (e ())).trans
          (sub_eq_zero.2 e₀)
      obtain ⟨f, hf⟩ := exists_coboundary_eq_of_stdSimplex _ h'
      obtain ⟨g, hg⟩ := exists_edgeValue_eq f
      refine ⟨g, funext fun _ => funext fun σ => ?_⟩
      obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective σ
      exact (smulApp_apply g e φ).trans
        ((congrArg (· + _) ((hg φ).trans (congrFun hf _))).trans (sub_add_cancel _ _))
    · rintro ⟨g, rfl⟩
      exact (congrArg (fun φ => φ.app n (g, e)) cochainSmul_comp_coboundaryMap).symm

/-- `Bℤ/2` acts freely on the one-cochains. -/
theorem isLevelwiseFree_cochains : CobordismLurie.IsLevelwiseFree BZTwo.{u}.X cochains.{u} :=
  fun n c g g' h => ext_arrowValue fun i j hij => by
    let φ : ⦋1⦌ ⟶ n.unop := SimplexCategory.mkOfLe (n := n.unop.len) i j hij
    exact add_right_cancel ((smulApp_apply g c φ).symm.trans
      ((congrFun (congrFun h ()) _).trans (smulApp_apply g' c φ)))

/-- **Superspaces are the spaces over `K(ℤ/2, 2)`**, up to natural weak equivalences: this is what a
space with an action of the loop group `Bℤ/2` of `K(ℤ/2, 2)` is. -/
theorem exists_over_cocycleSpace :
    ∃ (Φ : Over (cocycleSpace (ULift.{u} (ZMod 2)) 2) ⥤ Superspace.{u})
      (Ψ : Superspace.{u} ⥤ Over (cocycleSpace (ULift.{u} (ZMod 2)) 2))
      (α : Ψ ⋙ Φ ⟶ 𝟭 _) (β : 𝟭 _ ⟶ Φ ⋙ Ψ),
      (∀ {Y Z : Over _} (f : Y ⟶ Z), HigherCat.IsWeakEquivalence f.left →
        IsEquivariantWeakEquivalence (Φ.map f)) ∧
      (∀ {X Y : Superspace.{u}} (f : X ⟶ Y), IsEquivariantWeakEquivalence f →
        HigherCat.IsWeakEquivalence (Ψ.map f).left) ∧
      (∀ X, IsEquivariantWeakEquivalence (α.app X)) ∧
        ∀ Y, HigherCat.IsWeakEquivalence (β.app Y).left := by
  have hE' (n : ℕ) := cofreeCochains.exists_extension (A := ULift.{u} (ZMod 2))
    (deg := fun _ : Unit => 1) (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
  exact ⟨bundleSpace isOrbitMap_coboundaryMap, borelSpace isOrbitMap_coboundaryMap,
    bundleCounit _ isLevelwiseFree_cochains, borelUnit _,
    isEquivariantWeakEquivalence_bundleSpace_map _ isLevelwiseFree_cochains,
    isWeakEquivalence_borelSpace_map _ isLevelwiseFree_cochains,
    isEquivariantWeakEquivalence_bundleCounit _ _ hE',
    isWeakEquivalence_borelUnit _ isLevelwiseFree_cochains hE'⟩

end HigherFusion.Superspace
