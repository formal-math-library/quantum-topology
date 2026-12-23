import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.FurtherTheory.LeftTensored.SelfTensored
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.InfinityCat.TransportTensor

/-!
# The action on a monoidal infinity-category through a monoidal functor

Let `f : A ⟶ B` be a monoidal functor.  As left tensored over `A` through `f`, the
infinity-category `B` has the action `(a, b) ↦ f a ⊗ b`: the marked source identifies the objects
over the empty family with the underlying infinity-category of `B`, and it turns transport in the
tensored infinity-category into transport in `B`.

See more: Lurie, *Higher algebra*, 4.2.1 and 4.2.2.

## Main results

* `FurtherTheory.ModuleAlong.exists_isActionFunctor`: a left-tensored infinity-category has an
  action functor.
* `FurtherTheory.ModuleAlong.areNaturallyEquivalent_action`,
  `FurtherTheory.ModuleAlong.exists_action`: it is `(a, b) ↦ f a ⊗ b`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet InfinityCat

noncomputable section

namespace FurtherTheory.ModuleAlong

variable {A B M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The edge of the vertex `1` of `[1]` is the one of the last vertex. -/
theorem edgeOf_δ_zero :
    NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 2)) = NDelta.lastVertexEdge 1 := by
  refine congrArg NDelta.edgeOf ?_
  ext i : 3
  fin_cases i
  rfl

/-- An edge of `N(Δᵒᵖ)` with a marked vertex added. -/
theorem addMarked_edge {a b : SimplexCategory} {g : a ⟶ b}
    {g' : SimplexCategory.addTop.obj a ⟶ SimplexCategory.addTop.obj b}
    (h : ∀ i, (SimplexCategory.addTop.map g).toOrderHom i = g'.toOrderHom i) :
    NDelta.addMarked.{u}.app (op ⦋1⦌) (NDelta.edgeOf g).edge = (NDelta.edgeOf g').edge := by
  refine (InfinityCat.nerveMap_app_mk₁ DeltaN.addMarked.{u}.op _).trans ?_
  refine congrArg ComposableArrows.mk₁ (congrArg Quiver.Hom.op (funext fun _ => ?_))
  ext i : 3
  exact h i

/-- A left-tensored infinity-category has an action functor. -/
theorem exists_isActionFunctor (h : IsLeftTensored p r) : ∃ T, IsActionFunctor p r T := by
  obtain ⟨F, hF, hE⟩ := h.segal 1
  obtain ⟨D, hD⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration h.isCoCartesianFibration
    (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2)))
  obtain ⟨-, -, s, hs, -⟩ := hE
  refine ⟨s ≫ D, F, D, edgeOf_δ_zero ▸ hF, hD, ?_⟩
  have h' := hs.comp_right D
  rw [Category.id_comp, Category.assoc] at h'
  exact h'

variable {f : A ⟶ B}

/-- The marked source lies over the base with a marked vertex added. -/
theorem source_comp (hf : f ≫ q = p) :
    leftModuleOfFunctor.source q f ≫ q =
      (leftModuleOfFunctor.toAlgebra q f ≫ p) ≫ NDelta.addMarked := by
  rw [leftModuleOfFunctor.source, Category.assoc, selfTensored.source_comp, selfTensored.toBase,
    leftModuleOfFunctor.toAlgebra, ← hf]
  simp only [← Category.assoc]
  rw [pullback.condition]

/-- The marked source of the objects over families of `n` objects. -/
def fibreSource (hf : f ≫ q = p) (n : ℕ) :
    (fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶
      fibre q (NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌) :=
  Subcomplex.lift ((fibre _ _).ι ≫ leftModuleOfFunctor.source q f) (range_le_fibre _ _ _ (by
    rw [Category.assoc, source_comp hf, ← Category.assoc, fibre_ι_comp, SSet.const_comp,
      FoundationalLemmas.SelfTensoredFibres.addMarked_pt]))

/-- The marked source of an object over a family. -/
theorem fibreSource_ι (hf : f ≫ q = p) (n : ℕ) :
    fibreSource hf n ≫ (fibre q _).ι = (fibre _ _).ι ≫ leftModuleOfFunctor.source q f :=
  Subcomplex.lift_ι _ _

/-- The marked source identifies the objects over the empty family with the underlying
infinity-category of `B`. -/
theorem isEquivalence_fibreSource_zero (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : f ≫ q = p) : InfinityCat.IsEquivalence (fibreSource hf 0) := by
  have sq : IsPullback (pullback.snd f _) (leftModuleOfFunctor.toAlgebra q f)
      (selfTensored.toOperad q) f := (IsPullback.of_hasPullback f (selfTensored.toOperad q)).flip
  have h : fibreMap (q := selfTensored.toBase q) _ (LeftTensored.comp_eq_of_isPullback hf sq) _ ≫
      LeftTensored.fibreSource q 0 = fibreSource hf 0 := by
    rw [← cancel_mono (fibre q _).ι, Category.assoc, LeftTensored.fibreSource_ι, fibreSource_ι]
    exact Subcomplex.lift_ι_assoc _ _ _
  exact h ▸ (LeftTensored.isEquivalence_underlying_of_isPullback hp
    (LeftTensored.isLeftTensored_selfTensored hq) hf sq).comp
      (LeftTensored.isEquivalence_fibreSource hq.isCoCartesianFibration 0)

/-- The marked source turns transport along an edge into transport along the edge with a marked
vertex added. -/
theorem areNaturallyEquivalent_fibreSource_comp (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) (hf : IsMonoidalFunctor p q f) {m n : ℕ}
    {e : SSet.Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋n⦌) (NDelta.pt fun _ : Fin 1 => ⦋m⦌)}
    {e' : SSet.Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋n + 1⦌) (NDelta.pt fun _ : Fin 1 => ⦋m + 1⦌)}
    (he : NDelta.addMarked.{u}.app (op ⦋1⦌) e.edge = e'.edge)
    {F : (fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) :
        SSet.{u}) ⟶
      fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋m⦌)}
    (hF : IsAssociatedFunctor (leftModuleOfFunctor.toAlgebra q f ≫ p) e F)
    {G : (fibre q (NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌) : SSet.{u}) ⟶
      fibre q (NDelta.pt fun _ : Fin 1 => ⦋m + 1⦌)}
    (hG : IsAssociatedFunctor q e' G) :
    AreNaturallyEquivalent (fibreSource hf.1 n ≫ G) (F ≫ fibreSource hf.1 m) := by
  obtain ⟨a, ⟨ha, hac⟩, ha₀, ha₁⟩ := hF
  obtain ⟨b, ⟨hb, hbc⟩, hb₀, hb₁⟩ := hG
  refine Straightening.areNaturallyEquivalent_of_transformations hq e'.tgt_eq
    (G := fibreSource hf.1 n ▷ Δ[1] ≫ b) (G' := a ≫ leftModuleOfFunctor.source q f)
    ⟨by rw [Category.assoc, hb, whiskerRight_snd_assoc], fun x => ?_⟩
    ⟨?_, fun x => ?_⟩ ?_ ?_ ?_
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hbc _
  · rw [Category.assoc, source_comp hf.1, ← Category.assoc, ha, Category.assoc,
      SSet.yonedaEquiv_symm_comp, he]
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact ((hf.isCoCartesianEdge_module_iff hp hq _).1 (hac x)).2
  · rw [ι₀_comp_assoc, hb₀, fibreSource_ι, ← Category.assoc ι₀, ha₀]
  · rw [ι₁_comp_assoc, hb₁, Category.assoc]
  · rw [← Category.assoc, ha₁, Category.assoc, Category.assoc, fibreSource_ι]

/-- The family of an object is the image of the family of its marked source without the last
entry. -/
theorem areNaturallyEquivalent_fibreMap_comp (hq : IsCoCartesianFibration q) (hf : f ≫ q = p)
    (n : ℕ) {F : (fibre q (NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌) : SSet.{u}) ⟶
      fibre q (NDelta.pt fun _ : Fin 1 => ⦋n⦌)}
    (hF : IsAssociatedFunctor q (LeftTensored.forgetMarkedEdge n) F) :
    AreNaturallyEquivalent (fibreSource hf n ≫ F)
      (fibreMap (leftModuleOfFunctor.toAlgebra q f) rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌) ≫
        fibreMap f hf (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) := by
  refine LeftTensored.areNaturallyEquivalent_of_marked hq hF
    ((fibre _ _).ι ≫ pullback.snd f (selfTensored.toOperad q)) (fibreSource_ι hf n) ?_
  simp only [fibreMap, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  exact congrArg _ pullback.condition

/-- **The action is `(a, b) ↦ f a ⊗ b`.**  Through a monoidal functor `f`, every action functor of
`B`, as left tensored over `A`, is a tensor product of `B` with the first variable in `A`. -/
theorem areNaturallyEquivalent_action (hp : IsDeltaMonoidal 1 p) (hf : IsMonoidalFunctor p q f)
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗
        (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f) : SSet.{u}) ⟶
      tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f)}
    (hT : IsActionFunctor p (leftModuleOfFunctor.toAlgebra q f) T)
    {T' : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
      deltaUnderlying 1 q} (hT' : IsMonoidalProduct q T') :
    AreNaturallyEquivalent (T ≫ fibreSource hf.1 0)
      ((fibreMap f hf.1 (NDelta.corolla 1) ⊗ₘ fibreSource hf.1 0) ≫ T') := by
  obtain ⟨F, D, hF, hD, hDT⟩ := hT
  obtain ⟨hq, F₀, F₁, D', G, hF₀, hF₁, hD', hunit, -, hGD⟩ := hT'
  have hA := hp.isCoCartesianFibration
  have hB := hq.isCoCartesianFibration
  have hL := LeftTensored.isLeftTensored_leftModuleOfFunctor hp hq hf
  have := hB.1
  have := quasicategory_fibre q (NDelta.corolla.{u} 1)
  have := hL.isCoCartesianFibration.1
  have := quasicategory_fibre (leftModuleOfFunctor.toAlgebra q f ≫ p)
    (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  -- the two edges into `[0]` and forgetting the marked entry, seen at the marked source
  have e₁ : NDelta.addMarked.{u}.app (op ⦋1⦌) (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).edge =
      (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 3))).edge :=
    addMarked_edge fun i => by fin_cases i <;> rfl
  have e₂ : NDelta.addMarked.{u}.app (op ⦋1⦌) (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge =
      (NDelta.cellEdge (fun _ : Fin 1 => ⦋2⦌) fun _ => (1 : Fin 2)).edge := by
    refine (addMarked_edge (g' := SimplexCategory.mkOfSucc (1 : Fin 2)) fun i => ?_).trans ?_
    · fin_cases i <;> rfl
    · rfl
  have h₁ : AreNaturallyEquivalent (fibreSource hf.1 1 ≫ D') (D ≫ fibreSource hf.1 0) :=
    areNaturallyEquivalent_fibreSource_comp hA hB hf e₁ hD hD'
  have h₂ : AreNaturallyEquivalent (fibreSource hf.1 1 ≫ F₁) (F ≫ fibreSource hf.1 0) :=
    areNaturallyEquivalent_fibreSource_comp hA hB hf e₂ hF hF₁
  have e₀ : NDelta.cellEdge.{u} (fun _ : Fin 1 => ⦋2⦌) (fun _ => (0 : Fin 2)) =
      LeftTensored.forgetMarkedEdge 1 := by
    refine SSet.Edge.ext (congrArg ComposableArrows.mk₁ (congrArg Quiver.Hom.op ?_))
    refine funext fun _ => ?_
    ext i : 3
    fin_cases i <;> rfl
  have h₀ := areNaturallyEquivalent_fibreMap_comp hB hf.1 1 (F := F₀) (e₀ ▸ hF₀)
  -- the family and the last entry are an equivalence
  obtain ⟨F', hF', hE⟩ := hL.segal 1
  have hFF : AreNaturallyEquivalent F' F :=
    hF'.areNaturallyEquivalent hL.isCoCartesianFibration (by rw [edgeOf_δ_zero]) hF
  refine (hE.of_areNaturallyEquivalent (hFF.lift _)).cancel_left ?_
  let M₁ : SSet.{u} :=
    fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌)
  let P : M₁ ⟶ deltaUnderlying 1 p := fibreMap (leftModuleOfFunctor.toAlgebra q f) rfl _
  let g : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 q := fibreMap f hf.1 _
  let S₀ : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f) : SSet.{u}) ⟶
    deltaUnderlying 1 q := fibreSource hf.1 0
  let S₁ : M₁ ⟶ fibre q (NDelta.pt fun _ : Fin 1 => ⦋2⦌) := fibreSource hf.1 1
  have h₃ : AreNaturallyEquivalent (lift P F ≫ T ≫ S₀) (S₁ ≫ D') :=
    (AreNaturallyEquivalent.symm (hDT.comp_right S₀)).trans h₁.symm
  have h₄ : AreNaturallyEquivalent (S₁ ≫ lift F₀ F₁) (lift P F ≫ (g ⊗ₘ S₀)) := by
    rw [comp_lift, lift_map]
    exact h₀.prod_lift h₂
  have h₅ : AreNaturallyEquivalent (S₁ ≫ D') (S₁ ≫ lift F₀ F₁ ≫ T') :=
    ((hunit.comp_right D').trans (hGD.comp_left (lift F₀ F₁))).comp_left S₁
  exact h₃.trans (h₅.trans (h₄.comp_right T'))

/-- **The action, without the names of the comparison functors**: for a restriction `F` of `f` to
the underlying infinity-categories and an equivalence `S` it is `(a, b) ↦ F a ⊗ b`. -/
theorem exists_action (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f) :
    ∃ (F : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 q)
      (S : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f) : SSet.{u}) ⟶
        deltaUnderlying 1 q),
      F ≫ (deltaUnderlying 1 q).ι = (deltaUnderlying 1 p).ι ≫ f ∧ InfinityCat.IsEquivalence S ∧
        ∀ T T', IsActionFunctor p (leftModuleOfFunctor.toAlgebra q f) T → IsMonoidalProduct q T' →
          AreNaturallyEquivalent (T ≫ S) ((F ⊗ₘ S) ≫ T') :=
  ⟨fibreMap f hf.1 _, fibreSource hf.1 0, Subcomplex.lift_ι _ _,
    isEquivalence_fibreSource_zero hp hq hf.1, fun _ _ hT hT' =>
      areNaturallyEquivalent_action hp hf hT hT'⟩

end FurtherTheory.ModuleAlong

end
