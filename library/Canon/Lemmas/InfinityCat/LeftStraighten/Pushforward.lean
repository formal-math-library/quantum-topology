import Canon.Lemmas.InfinityCat.LeftStraighten.Family
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Pushing forward a simplicial set over a subcomplex

Let `q : P ⟶ D` be a map to a subcomplex of `C`.  The pushforward has over a simplex of `C` the
families of simplices of `P` over its restrictions to `D`.  It contains `P` as its part over `D`,
and its projection to `C` lifts against every monomorphism when `q` does.

## Main definitions and results

* `InfinityCat.LeftStraighten.pushforward q`, with `pushforwardIncl` and
  `exists_incl_of_mem`: the part over `D` is `P`.
* `rlp_monomorphisms_pushforward`: pushforwards of trivial fibrations are trivial fibrations.
-/

universe u

open CategoryTheory Simplicial Opposite MorphismProperty
open SSet (Subcomplex)

namespace InfinityCat.LeftStraighten

variable {C P : SSet.{u}} {D : C.Subcomplex} (q : P ⟶ (D : SSet.{u}))

/-- A family of simplices of `P` over the restrictions of a simplex of `C` to `D`. -/
@[ext]
structure PartialSection {d : SimplexCategoryᵒᵖ} (z : C.obj d) : Type u where
  /-- The simplex over a restriction. -/
  val {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') : C.map θ z ∈ D.obj d' → P.obj d'
  app_val {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (h : C.map θ z ∈ D.obj d') :
    (q.app d' (val θ h)).1 = C.map θ z
  map_val {d' d'' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (θ' : d' ⟶ d'')
    (h : C.map θ z ∈ D.obj d') (h' : C.map (θ ≫ θ') z ∈ D.obj d'') :
    P.map θ' (val θ h) = val (θ ≫ θ') h'

variable {q}

/-- Equal operators give equal values. -/
theorem PartialSection.val_congr {d d' : SimplexCategoryᵒᵖ} {z : C.obj d}
    (v : PartialSection q z) {θ θ' : d ⟶ d'} (hθ : θ = θ') (h : C.map θ z ∈ D.obj d') :
    v.val θ h = v.val θ' (hθ ▸ h) := by
  subst hθ; rfl

variable (q)

/-- The pushforward of `q`, as a family over `C`. -/
def pushforward : Family C where
  Fibre z := PartialSection q z
  act {d d' z z'} φ hφ v :=
    { val := fun θ h => v.val (φ ≫ θ) (by rw [Functor.map_comp_apply, hφ]; exact h)
      app_val := fun θ h => by rw [v.app_val, Functor.map_comp_apply, hφ]
      map_val := fun θ θ' h h' => by
        refine (v.map_val (φ ≫ θ) θ' _ (by
          rw [Category.assoc, Functor.map_comp_apply, hφ]; exact h')).trans ?_
        exact v.val_congr (Category.assoc _ _ _) _ }
  act_id h v := by
    ext d' θ hθ
    exact v.val_congr (Category.id_comp θ) _
  act_act θ h θ' h' v := by
    ext d' φ hφ
    exact v.val_congr (Category.assoc θ θ' φ).symm _

/-- Equal simplices of the pushforward have equal values. -/
theorem val_eq_of_eq {d d' : SimplexCategoryᵒᵖ} {t t' : (pushforward q).total.obj d} (ht : t = t')
    {θ θ' : d ⟶ d'} (hθ : θ = θ') (h : C.map θ t.1 ∈ D.obj d') :
    t.2.val θ h = t'.2.val θ' (ht ▸ hθ ▸ h) := by
  subst ht hθ; rfl

/-- Simplices of the pushforward are determined by their projection and values. -/
theorem pushforward_total_ext {d : SimplexCategoryᵒᵖ} {t t' : (pushforward q).total.obj d}
    (h₁ : t.1 = t'.1) (h₂ : ∀ {d'} (θ : d ⟶ d') (h : C.map θ t.1 ∈ D.obj d'),
      t.2.val θ h = t'.2.val θ (h₁ ▸ h)) : t = t' := by
  obtain ⟨z, v⟩ := t
  obtain ⟨z', v'⟩ := t'
  dsimp only at h₁
  subst h₁
  exact congrArg (Sigma.mk z) (PartialSection.ext (funext fun _ => funext fun θ => funext fun h =>
    h₂ θ h))

/-- The inclusion of `P` into the pushforward. -/
def pushforwardIncl : P ⟶ (pushforward q).total where
  app d := ↾fun x => ⟨(q.app d x).1,
    { val := fun θ _ => P.map θ x
      app_val := fun θ _ => congrArg Subtype.val (NatTrans.naturality_apply q θ x)
      map_val := fun θ θ' _ _ => (Functor.map_comp_apply P θ θ' x).symm }⟩
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => pushforward_total_ext q
      (congrArg Subtype.val (NatTrans.naturality_apply q φ x)) fun θ _ => ?_
    exact (Functor.map_comp_apply P φ θ x).symm

@[reassoc (attr := simp)]
theorem pushforwardIncl_proj : pushforwardIncl q ≫ (pushforward q).proj = q ≫ D.ι := rfl

/-- A simplex of the pushforward over `D` is the image of its value. -/
theorem exists_incl_of_mem {d : SimplexCategoryᵒᵖ} (t : (pushforward q).total.obj d)
    (ht : t.1 ∈ D.obj d) :
    (pushforwardIncl q).app d (t.2.val (𝟙 d) (by rw [Functor.map_id_apply]; exact ht)) = t := by
  refine pushforward_total_ext q ((t.2.app_val _ _).trans (Functor.map_id_apply C d _))
    fun θ h => ?_
  refine (t.2.map_val (𝟙 d) θ _ ?_).trans (t.2.val_congr (Category.id_comp θ) _)
  rw [Category.id_comp]
  exact (congrArg (C.map θ) ((t.2.app_val _ _).trans (Functor.map_id_apply C d _))) ▸ h

variable {q}

/-- The pushforward of a trivial fibration is a trivial fibration. -/
theorem rlp_monomorphisms_pushforward (hq : (monomorphisms SSet.{u}).rlp q) :
    (monomorphisms SSet.{u}).rlp (pushforward q).proj := by
  rintro M N m (_ : Mono m)
  refine ⟨fun {top bot} sq => ?_⟩
  have hsq : ∀ {d} (x : M.obj d), (top.app d x).1 = bot.app d (m.app d x) := fun x =>
    congrArg (fun φ : M ⟶ C => φ.app _ x) sq.w
  let M' := D.preimage (m ≫ bot)
  let N' := D.preimage bot
  let a : (M' : SSet.{u}) ⟶ P :=
    { app := fun d => ↾fun x => (top.app d x.1).2.val (𝟙 d) (by
        rw [Functor.map_id_apply, hsq]; exact x.2)
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        have hθ : C.map θ (top.app d x.1).1 ∈ D.obj d' := by
          rw [hsq]; exact D.map θ x.2
        refine (val_eq_of_eq q (NatTrans.naturality_apply top θ x.1) rfl _).trans ?_
        refine ((top.app d x.1).2.val_congr (θ' := 𝟙 d ≫ θ) (by simp) _).trans ?_
        exact ((top.app d x.1).2.map_val (𝟙 d) θ _ _).symm }
  let b : (M' : SSet.{u}) ⟶ (N' : SSet.{u}) := Subcomplex.lift (M'.ι ≫ m) (by
    rintro d _ ⟨x, rfl⟩; exact x.2)
  have : Mono b := mono_of_mono_fac (Subcomplex.lift_ι _ _)
  have := hq b (monomorphisms.infer_property b)
  let c : (N' : SSet.{u}) ⟶ (D : SSet.{u}) := Subcomplex.lift (N'.ι ≫ bot) (by
    rintro d _ ⟨x, rfl⟩; exact x.2)
  have sq' : CommSq a b q c := ⟨by
    ext d x
    refine Subtype.ext ?_
    exact ((top.app d x.1).2.app_val _ _).trans ((Functor.map_id_apply C d _).trans (hsq x.1))⟩
  let l : N ⟶ (pushforward q).total :=
    { app := fun d => ↾fun x => ⟨bot.app d x,
        { val := fun θ h => sq'.lift.app _ ⟨N.map θ x, by
            change bot.app _ (N.map θ x) ∈ D.obj _
            rw [NatTrans.naturality_apply]; exact h⟩
          app_val := fun {d'} θ h => by
            refine (congrArg (fun φ : (N' : SSet.{u}) ⟶ (D : SSet.{u}) =>
              (φ.app d' ⟨N.map θ x, _⟩).1) sq'.fac_right).trans ?_
            exact NatTrans.naturality_apply bot θ x
          map_val := fun {d' d''} θ θ' h h' => by
            refine (NatTrans.naturality_apply sq'.lift θ' _).symm.trans ?_
            refine congrArg (sq'.lift.app d'') (Subtype.ext ?_)
            exact (Functor.map_comp_apply N θ θ' x).symm }⟩
      naturality := fun d d' φ => by
        refine ConcreteCategory.hom_ext _ _ fun x => pushforward_total_ext q
          (NatTrans.naturality_apply bot φ x) fun θ _ => ?_
        exact congrArg (sq'.lift.app _) (Subtype.ext (Functor.map_comp_apply N φ θ x).symm) }
  refine ⟨⟨⟨l, ?_, rfl⟩⟩⟩
  ext d x
  refine pushforward_total_ext q (hsq x).symm fun {d'} θ h => ?_
  have hx : M.map θ x ∈ M'.obj d' := by
    change bot.app d' (m.app d' (M.map θ x)) ∈ D.obj d'
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact h
  change sq'.lift.app d' ⟨N.map θ (m.app d x), _⟩ = _
  refine (congrArg (sq'.lift.app d') (Subtype.ext (NatTrans.naturality_apply m θ x).symm :
    _ = b.app d' ⟨M.map θ x, hx⟩)).trans ?_
  refine (congrArg (fun φ : (M' : SSet.{u}) ⟶ P => φ.app d' ⟨M.map θ x, hx⟩) sq'.fac_left).trans ?_
  exact (val_eq_of_eq q (NatTrans.naturality_apply top θ x) rfl _).trans
    ((top.app d x).2.val_congr (Category.comp_id θ) _)

end InfinityCat.LeftStraighten
