import Canon.Lemmas.InfinityCat.LinearFunctors.DetectedFunctors
import Canon.Lemmas.InfinityCat.LinearFunctors.FromAction.ExtensionValues
import Canon.Lemmas.InfinityCat.LinearFunctors.FromAction.MonoidalOfSegal

/-!
# The extension of a family along `γ` is left tensored

Let `P` be a coCartesian fibration over `Δᵒᵖ × [1]` with the Segal condition.  Its extension along
`γ` is an infinity-category left tensored over `LM^⊗`, and the base change of the extension along
`γ` is equivalent to `P`.

## Main results

* `InfinityCat.LeftModuleApproximation.isLeftTensored_fibredSections`
* `InfinityCat.LeftModuleApproximation.exists_isEquivalenceOver_of_isPullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open ComplementaryLemmas.OperatorNerve
open InfinityCat.DetectedFunctors (isFibered_comma_fst identitiesOf toCommaFiber)

attribute [local instance] uliftCategory

noncomputable section

namespace InfinityCat.LeftModuleApproximation

/-- The fibre of a map with linearly ordered fibres over the map to a point of a finite pointed
set. -/
theorem fibre_eq_of_toFinPointed {n : ℕ} {f : Ass.Hom n 1} {i : Fin n}
    (h : f.toFinPointed = FinPointed.proj n i) : f.fibre 0 = [i] :=
  BMInert.eq_singleton_of_nodup (f.nodup 0) i fun k => (f.mem_fibre k 0).trans (by
    rw [h]
    exact ((assocProj n i).mem_fibre k 0).symm.trans List.mem_singleton)

/-- Edges of `LM^⊗` over the maps to points select points. -/
theorem exists_of_app_eq_proj {x : ULift.{u} LM} {i : Fin x.down.n}
    {y : (nerve (ULift.{u} LM)) _⦋0⦌} {e : Edge (nerveEquiv.symm x) y}
    (he : (projection (orders ⋙ Ass.toFinPointed)).app _ e.edge =
      finStarEdge (FinPointed.proj x.down.n i)) :
    ∃ (z : ULift.{u} LM) (a : x ⟶ z), nerveEquiv.symm z = y ∧ z.down.n = 1 ∧
      (∀ j, (ULift.downFunctor.map a).toAss.fibre j = [i]) ∧ e.edge = ComposableArrows.mk₁ a := by
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨a, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨hx, hz, ha⟩ := (projection_app_mk₁_eq_iff _ _ a).1 he
  obtain ⟨c, hc⟩ := exists_eq_ofColor (show z.down.n = 1 from hz)
  obtain rfl : z = ULift.up (LM.ofColor c) := ULift.ext _ _ hc
  refine ⟨_, a, rfl, rfl, fun j => ?_, rfl⟩
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact fibre_eq_of_toFinPointed (ha.trans ((Category.id_comp _).trans (Category.comp_id _)))

/-- Every edge of `LM^⊗` over an inert map is inert. -/
theorem isInertOver_lmProj_of_inert {e : lmNerve.{u} _⦋1⦌}
    (he : FinPointed.inert (lmProj.app _ e).down.hom) : IsInertOver lmProj e := by
  obtain ⟨e⟩ := e
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact ⟨he, isCocartesianEdge_uliftFunctor_nerveMap (LM.toAss ⋙ Ass.toFinPointed) _
    (LM.isCoCartesian_of_inert _ he)⟩

variable {E : SSet.{u}} {P : E ⟶ nerve (ULift.{u} (SimplexCategoryᵒᵖ × Fin 2))}

/-- **The extension along `γ`** of a family with the Segal condition is left tensored. -/
theorem isLeftTensored_fibredSections (hP : IsCoCartesianFibration P) (hS : HasSegalFibres P) :
    SSet.IsLeftTensored (fibredSectionsProj (Comma.fst (𝟭 (ULift.{u} LM)) lmGamma)
      (valuesOver lmGamma P) ≫ lmNerveIso.inv) := by
  have sq := IsPullback.of_hasPullback P (nerveMap (Comma.snd (𝟭 (ULift.{u} LM)) lmGamma))
  have : (Comma.fst (𝟭 (ULift.{u} LM)) lmGamma).IsFibered := isFibered_comma_fst lmGamma
  have hW := isCoCartesianFibration_fibredSections (π := Comma.fst (𝟭 (ULift.{u} LM)) lmGamma)
    (hP.of_isPullback sq)
  have h := isOMonoidal_of_segal isInfinityOperad hW fun n x X ρ hx hρ => by
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    obtain rfl : x.down.n = n := (projection_app_mk₀_eq_iff _).1 hx
    choose z a hX hz ha he using fun i => exists_of_app_eq_proj (hρ i).2
    exact KanExtension.exists_isEquivalence_pi_lift_congr (φ := fun i => nerve.edgeMk (a i)) rfl
      (fun i => (he i).symm) (exists_isEquivalence_pi_lift_fibredSections hP hS a hz ha)
  exact ⟨(ComplementaryLemmas.isCocartesianFibration_iff _).2 (BaseIso.isCoCartesianFibration _
    lmNerveIso.symm hW), h.totalOperad, fun e he => isInertOver_lmProj_of_inert he.1⟩

/-- A value of `γ` maps to each of its points by a value of `γ`. -/
theorem exists_fibre_map_eq (s : ULift.{u} (SimplexCategoryᵒᵖ × Fin 2))
    (i : Fin (lmGamma.obj s).down.n) : ∃ (t : ULift.{u} (SimplexCategoryᵒᵖ × Fin 2)) (f : s ⟶ t),
      (lmGamma.obj t).down.n = 1 ∧
        ∀ j, (ULift.downFunctor.map (lmGamma.map f)).toAss.fibre j = [i] := by
  let w := (point (x := lmGamma.obj s) i).obj
  obtain ⟨f, hf⟩ := exists_comp_map_eq (x := lcutGammaFunctor.obj s.down) (s := s.down)
    (t := w.right.down) (v := 𝟙 _) (w := w.hom) (l := id) (m := fun _ => i) (fun _ => rfl)
    (fun _ => rfl) (single_n _) (i := i) (j := ⟨0, Nat.one_pos.trans_eq (single_n _).symm⟩) rfl
  refine ⟨w.right, f, single_n _, fun j => ?_⟩
  have h : lcutGammaFunctor.map f = w.hom := (Category.id_comp _).symm.trans hf
  exact congrArg (fun g : lcutGammaFunctor.obj s.down ⟶ _ => g.toAss.fibre j) h

variable (hP : IsCoCartesianFibration P) (hS : HasSegalFibres P)

include hP hS

/-- The value of the extension at the identity of a value of `γ`. -/
theorem isEquivalence_fibredEval_identitiesOf (s : ULift.{u} (SimplexCategoryᵒᵖ × Fin 2))
    {y : (nerve (Comma (𝟭 (ULift.{u} LM)) lmGamma.{u})) _⦋0⦌}
    (hy : y = nerveEquiv.symm ((identitiesOf lmGamma).obj s))
    {t : (nerve (ULift.{u} LM)) _⦋0⦌} (ht : t = nerveEquiv.symm (lmGamma.obj s))
    (h : (nerveMap (Comma.fst _ _)).app _ y = t) :
    IsEquivalence (fibredEval (p := valuesOver lmGamma P) h) := by
  subst ht
  have sq := IsPullback.of_hasPullback P (nerveMap (Comma.snd (𝟭 (ULift.{u} LM)) lmGamma))
  have : (Comma.fst (𝟭 (ULift.{u} LM)) lmGamma).IsFibered := isFibered_comma_fst lmGamma
  choose t f ht hf using exists_fibre_map_eq s
  obtain ⟨F, hF, hFe⟩ := hS s t f ht hf
  let d (i) : StructuredArrow (lmGamma.obj s) lmGamma := StructuredArrow.mk (lmGamma.map (f i))
  let φ (i) : (identitiesOf lmGamma).obj s ⟶ ((toCommaFiber lmGamma _).obj (d i)).1 :=
    { left := 𝟙 _, right := f i }
  subst hy
  obtain ⟨G, hG, hGe⟩ := exists_isAssociatedFunctor_of_isPullback_of_eq sq
    (fun i => nerve.edgeMk (φ i)) (fun i => nerve.edgeMk (f i)) (fun i => nerveMap_app_mk₁ _ _)
    (ComposableArrows.ext₀ rfl) (fun i => ComposableArrows.ext₀ rfl) F hF hFe
  exact isEquivalence_fibredEval_of_pi_lift (hP.of_isPullback sq) h
    (fun i => ComposableArrows.ext₀ rfl) (fun i => (nerveMap_app_mk₁ _ _).trans
      (nerve.σ₀_mk₀_eq _).symm) hG hGe
    (isEquivalence_pi_lift_fibredEval_of_points hP hS (d := d) ht hf (fun _ => rfl) _)

/-- **The extension of a family along `γ` restricts to the family.** -/
theorem exists_isEquivalenceOver_of_isPullback {K : SSet.{u}}
    {a : K ⟶ fibredSections (Comma.fst (𝟭 (ULift.{u} LM)) lmGamma) (valuesOver lmGamma P)}
    {b : K ⟶ nerve (ULift.{u} (SimplexCategoryᵒᵖ × Fin 2))}
    (sq : IsPullback a b (fibredSectionsProj _ _) (nerveMap lmGamma)) :
    ∃ F : K ⟶ E, IsEquivalenceOver b P F := by
  have : (Comma.fst (𝟭 (ULift.{u} LM)) lmGamma).IsFibered := isFibered_comma_fst lmGamma
  let σ : ULift.{u} (SimplexCategoryᵒᵖ × Fin 2) ⥤ Comma (𝟭 (ULift.{u} LM)) lmGamma :=
    identitiesOf lmGamma
  have sq₀ := IsPullback.of_hasPullback P (nerveMap (Comma.snd (𝟭 (ULift.{u} LM)) lmGamma))
  have ha : pullback.lift (𝟙 E) (P ≫ nerveMap σ) (Category.id_comp P) ≫
      pullback.fst P (nerveMap (Comma.snd (𝟭 (ULift.{u} LM)) lmGamma)) = 𝟙 E :=
    pullback.lift_fst _ _ _
  have sq' : IsPullback (pullback.lift (𝟙 E) (P ≫ nerveMap σ) (Category.id_comp P)) P
      (valuesOver lmGamma P) (nerveMap σ) :=
    .of_right (by
      rw [ha]
      exact IsPullback.id_horiz P) (pullback.lift_snd _ _ _) sq₀
  have key := exists_isEquivalenceOver_of_fibredEval (σ := σ) (hP.of_isPullback sq₀) sq sq'
    fun j h => by
      obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective j
      refine isEquivalence_fibredEval_identitiesOf hP hS s ?_ ?_ h
      · exact ComposableArrows.ext₀ rfl
      · exact ComposableArrows.ext₀ rfl
  obtain ⟨F, -, hF⟩ := key
  exact ⟨F, hF⟩

end InfinityCat.LeftModuleApproximation
