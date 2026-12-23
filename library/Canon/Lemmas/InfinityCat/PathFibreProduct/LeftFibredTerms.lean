import Canon.Lemmas.InfinityCat.PathFibreProduct.MapTerms

/-!
# Maps of fibre products by paths along left fibrations

Let `c : V ⟶ V'` be a left fibration and `U` the strict fibre product of `U'` and `V` over `V'`.  A
path in `V'` from the image of a point of `V` has a lift to `V`, unique up to a contractible choice,
and its end determines a point of `U`.  So the fibre product by paths of `X` and `U` over `V` is the
base change to `X` of the fibre product by paths of `X'` and `U'` over `V'`.

## Main result

* `InfinityCat.pathFibreProduct.rlp_monomorphisms_of_isPullback`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {X U V X' U' V' : Over B} {f : X ⟶ V} {g : U ⟶ V} {f' : X' ⟶ V'}
  {g' : U' ⟶ V'}

/-- **Base change along a left fibration.**  If `c` is a left fibration and `U` the strict fibre
product of `U'` and `V`, the fibre product by paths of `X` and `U` is trivially fibred over the base
change to `X` of the fibre product by paths of `X'` and `U'`. -/
theorem rlp_monomorphisms_of_isPullback (a : X ⟶ X') (b : U ⟶ U') (c : V ⟶ V')
    (ha : f ≫ c = a ≫ f') (hb : g ≫ c = b ≫ g') (hc : leftFibrations c.left)
    (sq : IsPullback b.left g.left g'.left c.left) {D : SSet.{u}} {p : D ⟶ X.left}
    {q : D ⟶ (pathFibreProduct f' g').left}
    (sqD : IsPullback p q a.left (fst f' g').left) (m : (pathFibreProduct f g).left ⟶ D)
    (hp : m ≫ p = (fst f g).left) (hq : m ≫ q = (mapTerms a b c ha hb).left) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp m := by
  rintro M N i (_ : Mono i)
  refine ⟨fun {top bot} w => ?_⟩
  obtain ⟨x, hbx⟩ : ∃ x, bot ≫ p = x := ⟨_, rfl⟩
  obtain ⟨y, hby⟩ : ∃ y, bot ≫ q = y := ⟨_, rfl⟩
  have ha' : f.left ≫ c.left = a.left ≫ f'.left := congrArg CommaMorphism.left ha
  have hx : x ≫ a.left = y ≫ (fst f' g').left := by
    rw [← hbx, ← hby, Category.assoc, sqD.w, Category.assoc]
  have hix : top ≫ (fst f g).left = i ≫ x := by rw [← hp, ← hbx, reassoc_of% w.w]
  have hiy : top ≫ (mapTerms a b c ha hb).left = i ≫ y := by rw [← hq, ← hby, reassoc_of% w.w]
  -- the lift of the path
  obtain ⟨L, hL, hL₁, hL₀⟩ := hc.exists_homotopy_lift i (y ▷ Δ[1] ≫ homotopy f' g')
    (top ▷ Δ[1] ≫ homotopy f g) (x ≫ f.left)
    (by
      rw [Category.assoc, ← mapTerms_homotopy a b c ha hb, ← comp_whiskerRight_assoc, hiy,
        comp_whiskerRight_assoc])
    (by rw [ι₀_comp_assoc, ι₀_homotopy, Category.assoc, ha', reassoc_of% hx])
    (by rw [ι₀_comp_assoc, ι₀_homotopy, reassoc_of% hix])
  have hend : (y ≫ (snd f' g').left) ≫ g'.left = (ι₁ ≫ L) ≫ c.left := by
    rw [Category.assoc, Category.assoc ι₁, hL, ι₁_comp_assoc, ι₁_homotopy]
  let t := sq.lift (y ≫ (snd f' g').left) (ι₁ ≫ L) hend
  let T : Over B := Over.mk (x ≫ X.hom)
  have hy : x ≫ X.hom = y ≫ (pathFibreProduct f' g').hom := by
    rw [← Over.w a, reassoc_of% hx, Over.w (fst f' g')]
  have ht : t ≫ U.hom = x ≫ X.hom := by
    rw [← Over.w b, ← Category.assoc, sq.lift_fst, Category.assoc, Over.w (snd f' g'), hy]
  have hLB : L ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫ T.hom := by
    rw [← Over.w c, reassoc_of% hL, homotopy_hom, whiskerRight_fst_assoc]
    exact congrArg (_ ≫ ·) hy.symm
  let l := ofPath (f := f) (g := g) (T := T) (Over.homMk x) (Over.homMk t ht) L hLB hL₀
    (sq.lift_snd _ _ _).symm
  have l₁ : l.left ≫ (fst f g).left = x := congrArg CommaMorphism.left (ofPath_fst ..)
  have l₂ : l.left ≫ (snd f g).left = t := congrArg CommaMorphism.left (ofPath_snd ..)
  have l₃ : l.left ▷ Δ[1] ≫ homotopy f g = L := ofPath_homotopy ..
  have m₁ : (mapTerms a b c ha hb).left ≫ (fst f' g').left = (fst f g).left ≫ a.left :=
    congrArg CommaMorphism.left (mapTerms_fst ..)
  have m₂ : (mapTerms a b c ha hb).left ≫ (snd f' g').left = (snd f g).left ≫ b.left :=
    congrArg CommaMorphism.left (mapTerms_snd ..)
  refine ⟨⟨⟨l.left, hom_ext ?_ (sq.hom_ext ?_ ?_) ?_, sqD.hom_ext ?_ (hom_ext ?_ ?_ ?_)⟩⟩⟩
  · rw [Category.assoc, l₁, hix]
  · rw [Category.assoc i, l₂, Category.assoc, sq.lift_fst, Category.assoc, ← m₂, reassoc_of% hiy]
  · rw [Category.assoc i, l₂, Category.assoc, sq.lift_snd, Category.assoc, ← ι₁_homotopy]
    exact (ι₁_comp_assoc i L).symm.trans ((congrArg (ι₁ ≫ ·) hL₁).trans (ι₁_comp_assoc top _))
  · rw [comp_whiskerRight_assoc, l₃, hL₁]
  · rw [Category.assoc, hp, l₁, hbx]
  · rw [Category.assoc l.left, hq, Category.assoc, m₁, reassoc_of% l₁, hx, hby]
  · rw [Category.assoc l.left, hq, Category.assoc, m₂, reassoc_of% l₂, sq.lift_fst, hby]
  · rw [Category.assoc, hq, comp_whiskerRight_assoc, mapTerms_homotopy, reassoc_of% l₃, hL, hby]

end InfinityCat.pathFibreProduct

end
