import Canon.InfinityCat.LocallyCoCartesianEdge
import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.HornCollapse
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.ZeroStableCategory
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Two parallel edges over the interval

Over the nerve of two points in order, the nerve of two parallel morphisms has points as fibres.
So either section keeps colimits on each fibre, while neither keeps locally coCartesian edges:
neither morphism factors through the other.

## Main results

* `LanglandsTheory.ParallelEdges.preservesSmallColimits_fibreMap`: colimits are kept on each fibre.
* `LanglandsTheory.ParallelEdges.not_isLocallyCoCartesianEdge_left`: the edge is not a value.
-/

universe u w

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat

noncomputable section

namespace LanglandsTheory.ParallelEdges

/-- Two points in order. -/
abbrev Two : Type u := ULift.{u} (Fin 2)

/-- The morphism from the first point to the second. -/
abbrev twoHom : (ULift.up 0 : Two.{u}) ⟶ ULift.up 1 :=
  homOfLE (Fin.zero_le (1 : Fin 2))

/-- Two objects and two parallel morphisms. -/
abbrev Pair : Type u := AsSmall.{u} WalkingParallelPair

/-- The projection to the two points. -/
def proj : Pair.{u} ⥤ Two.{u} :=
  AsSmall.down ⋙ parallelPair twoHom twoHom

/-- One of the two morphisms, as an edge. -/
def edge (f : WalkingParallelPair.zero ⟶ WalkingParallelPair.one) : (nerve Pair.{u}) _⦋1⦌ :=
  ComposableArrows.mk₁ (AsSmall.up.map f)

/-- The section through the first morphism. -/
def left : nerve Two.{u} ⟶ nerve Pair.{u} :=
  nerveMap ((Monotone.functor (f := ULift.down) fun (_ _ : Two.{u}) h => h) ⋙
    (edge.{u} WalkingParallelPairHom.left : ComposableArrows Pair.{u} 1))

/-- It is a section. -/
theorem left_proj : left.{u} ≫ nerveMap proj = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun c => ?_)
  refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨a, ha⟩ : ∃ a, c.obj i = ULift.up a := ⟨_, rfl⟩
  change proj.obj ((edge.{u} WalkingParallelPairHom.left : ComposableArrows Pair.{u} 1).obj
    (c.obj i).down) = c.obj i
  rw [ha]
  fin_cases a <;> rfl

/-- The fibres of the pair are points. -/
theorem hom_ext_fibre {s : (nerve Two.{u}) _⦋0⦌} {W : SSet.{u}}
    (a b : W ⟶ fibre (nerveMap proj.{u}) s) : a = b := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun w => Subtype.ext ?_)
  have hv : ∀ (c : ComposableArrows Pair.{u} d.unop.len)
      (_ : c ∈ (fibre (nerveMap proj.{u}) s).obj d) i, proj.obj (c.obj i) = s.obj 0 :=
    fun c hc i => by
    have h := (vertex_mem_fibre_iff _ _ _).1
      (((fibre (nerveMap proj.{u}) s).map (SimplexCategory.const ⦋0⦌ d.unop i).op) hc)
    exact congrArg (fun z : ComposableArrows Two.{u} 0 => z.obj 0) h
  have hinj : Function.Injective proj.{u}.obj := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ h
    · rfl
    · exact absurd (congrArg ULift.down h) (by decide)
    · exact absurd (congrArg ULift.down h) (by decide)
    · rfl
  have hend : ∀ {p q : Pair.{u}} (f g : p ⟶ q), p = q → f = g := by
    rintro ⟨p⟩ ⟨q⟩ ⟨f⟩ ⟨g⟩ h
    cases h
    change WalkingParallelPairHom _ _ at f g
    cases p <;> cases f <;> cases g <;> rfl
  refine CategoryTheory.Functor.ext (fun i => hinj ((hv _ (a.app d w).2 i).trans
    (hv _ (b.app d w).2 i).symm)) fun i j φ => hend _ _ (hinj ?_)
  exact (hv _ (a.app d w).2 i).trans (hv _ (a.app d w).2 j).symm

/-- On each fibre the section keeps colimits. -/
theorem preservesSmallColimits_fibreMap (s : (nerve Two.{u}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{w} (fibreMap left.{u} left_proj s) := by
  intro K hK p c hc
  let F := fibreMap left.{u} left_proj s
  let y := F.app _ (SSet.coconeApex c)
  have hT : IsTerminal (fibre (nerveMap proj.{u}) s : SSet.{u}) :=
    IsTerminal.ofUniqueHom (fun _ => SSet.const y) fun _ _ => hom_ext_fibre _ _
  have : SSet.Quasicategory (fibre (nerveMap proj.{u}) s : SSet.{u}) :=
    ⟨fun _ _ _ _ _ => ⟨hT.from _, hT.hom_ext _ _⟩⟩
  have h : SSet.PreservesSmallColimits.{w} F := (hom_ext_fibre F (SSet.const y)).symm ▸
    InfinityCat.preservesSmallColimits_const_of_isHomInitial
      (InfinityCat.isZeroVertex_of_isTerminal hT y).1
  exact h K hK p c hc

/-- The first morphism is not a value: the second does not factor through it. -/
theorem not_isLocallyCoCartesianEdge_left :
    ¬ IsLocallyCoCartesianEdge (nerveMap proj.{u}) (edge WalkingParallelPairHom.left) := by
  intro he
  let e := edge.{u} WalkingParallelPairHom.left
  let r := edge.{u} WalkingParallelPairHom.right
  let π := nerveMap proj.{u}
  let f : Δ[1] ⟶ nerve Two.{u} := SSet.yonedaEquiv.symm (π.app _ e)
  have hr : π.app _ r = π.app _ e :=
    ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  let r' : Δ[1] ⟶ pullback π f := pullback.lift (SSet.yonedaEquiv.symm r) (𝟙 _)
    ((SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg SSet.yonedaEquiv.symm hr).trans (Category.id_comp _).symm))
  let p : pullback π f ⟶ nerve Pair.{u} := pullback.fst _ _
  have he' : p.app _ (edgeOverImage π e) = e := by
    rw [edgeOverImage, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hr' : p.app _ (SSet.yonedaEquiv r') = r := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hd : (pullback π f).δ 1 (SSet.yonedaEquiv r') =
      (pullback π f).δ 1 (edgeOverImage π e) := by
    rw [edgeOverImage, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    refine congrArg _ (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst]
      refine SSet.yonedaEquiv.injective ?_
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact ComposableArrows.ext₀ rfl
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
  let ι : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  have hsnd : ∀ g : Δ[1] ⟶ pullback π f, g ≫ pullback.snd _ _ = 𝟙 _ →
      (pullback.snd π f).app _ (SSet.yonedaEquiv g) = ι :=
    fun g hg => (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg _ hg)
  obtain ⟨σ, hσ₂, hσ₁, -⟩ := IsCoCartesianEdge.exists_two_simplex he (SSet.yonedaEquiv r') hd
    ((Δ[1] : SSet.{u}).σ 1 ι)
    ((δ_comp_σ_succ_apply 1 ι).trans (hsnd _ (pullback.lift_snd _ _ _)).symm)
    ((δ_comp_σ_self_apply 1 ι).trans (hsnd _ (pullback.lift_snd _ _ _)).symm)
  let t : ComposableArrows Pair.{u} 2 := p.app _ σ
  have t₂ : (nerve Pair.{u}).δ 2 t = e :=
    (SSet.δ_naturality_apply p _ σ).symm.trans ((congrArg _ hσ₂).trans he')
  have t₁ : (nerve Pair.{u}).δ 1 t = r :=
    (SSet.δ_naturality_apply p _ σ).symm.trans ((congrArg _ hσ₁).trans hr')
  let isRight {a b : Pair.{u}} (g : a ⟶ b) : Bool :=
    WalkingParallelPairHom.casesOn (motive := fun _ _ _ => Bool) g.down false true fun _ => false
  have hb : t.obj 1 = AsSmall.up.obj WalkingParallelPair.one :=
    congrArg (fun c : ComposableArrows Pair.{u} 1 => c.obj 1) t₂
  have hc : ∀ {a b c : Pair.{u}} (g : a ⟶ b) (g' : b ⟶ c),
      b = AsSmall.up.obj WalkingParallelPair.one → isRight (g ≫ g') = isRight g := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨g⟩ ⟨g'⟩ hb
    cases hb
    change WalkingParallelPairHom _ _ at g g'
    cases g'
    cases g <;> rfl
  have hA : isRight (t.map' 0 1) = false :=
    congrArg (fun c : ComposableArrows Pair.{u} 1 => isRight (c.map' 0 1)) t₂
  have hC : isRight (t.map' 0 2) = true :=
    congrArg (fun c : ComposableArrows Pair.{u} 1 => isRight (c.map' 0 1)) t₁
  rw [t.map'_comp 0 1 2 (by omega) (by omega), hc _ _ hb, hA] at hC
  exact Bool.false_ne_true hC

end LanglandsTheory.ParallelEdges
