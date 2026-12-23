import Canon.Lemmas.CategoryTheory.Triangulated.UniversalArrowDescent
import Canon.Lemmas.LanglandsSpectral.SL.AdjointSwap

/-!
# Universal arrows pushed along a square, from generation by left adjoints

In a square `e : G ⋙ v ≅ u ⋙ G'` of exact functors the universal arrows for `G` are pushed to
universal arrows for `G'` as soon as this holds out of the values of left adjoints of a jointly
conservative family of exact functors out of the source.  With the swap of a left adjoint and a
right adjoint on tensor products this shows that left adjoints of pullback commute with
pushforward, as soon as the tensor products `q' H ⊗ p' P` generate.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.isUniversalArrowTo_map_of_leftAdjoints`: the criterion.
* `LanglandsSpectral.isUniversalArrowTo_rightAdjoint_of_generation`: the commutation.
-/

universe w

namespace LanglandsSpectral

open CategoryTheory Limits Pretriangulated Triangulated MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [HasShift C ℤ] [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [CategoryTheory.IsTriangulated C]
  [HasShift D ℤ] [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]
  [HasShift C' ℤ] [HasZeroObject C'] [Preadditive C'] [∀ n : ℤ, (shiftFunctor C' n).Additive]
  [Pretriangulated C']
  [HasShift D' ℤ] [HasZeroObject D'] [Preadditive D'] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D']
  [HasCoproducts.{w} C]
  {A : Type w} {B : A → Type*} [∀ a, Category (B a)]
  [∀ a, Preadditive (B a)] [∀ a, HasZeroObject (B a)] [∀ a, HasShift (B a) ℤ]
  [∀ a (n : ℤ), (shiftFunctor (B a) n).Additive] [∀ a, Pretriangulated (B a)]

/-- **Universal arrows are pushed as soon as they are out of generating values.**  Let the `R a`
be jointly conservative exact right adjoints out of the source which preserve coproducts.  If a
square pushes universal arrows out of the values of their left adjoints to universal arrows, it
pushes all of them. -/
theorem isUniversalArrowTo_map_of_leftAdjoints {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G)
    {L' : C' ⥤ D'} {G' : D' ⥤ C'} (adj' : L' ⊣ G')
    [G.CommShift ℤ] [G.IsTriangulated] [G'.CommShift ℤ] [G'.IsTriangulated]
    {v : C ⥤ C'} {u : D ⥤ D'} [v.CommShift ℤ] [v.IsTriangulated] [u.CommShift ℤ]
    [u.IsTriangulated] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) v]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) u] (e : G ⋙ v ≅ u ⋙ G')
    {LR : ∀ a, B a ⥤ C} {R : ∀ a, C ⥤ B a} (adjR : ∀ a, LR a ⊣ R a)
    [∀ a, (R a).CommShift ℤ] [∀ a, (R a).IsTriangulated]
    [∀ a, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (R a)]
    (hR : ∀ X : C, (∀ a, IsZero ((R a).obj X)) → IsZero X)
    (hgen : ∀ a (Y : B a) (N : D) (η : (LR a).obj Y ⟶ G.obj N), G.IsUniversalArrowTo η →
      G'.IsUniversalArrowTo (v.map η ≫ e.hom.app N))
    {M : C} {N : D} {η : M ⟶ G.obj N} (hη : G.IsUniversalArrowTo η) :
    G'.IsUniversalArrowTo (v.map η ≫ e.hom.app N) := by
  let := adj.leftAdjointCommShift ℤ
  let := adj'.leftAdjointCommShift ℤ
  let := fun a => (adjR a).leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj'.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have := adj'.isTriangulated_leftAdjoint
  have := adj.isLeftAdjoint
  have := adj'.isLeftAdjoint
  let τ : v ⋙ L' ⟶ L ⋙ u := ((mateEquiv adj adj').symm (TwoSquare.mk _ _ _ _ e.hom)).natTrans
  have := fun J : Type w => τ.isClosedUnderColimitsOfShape_shiftInvertible (Discrete J)
  have h := CompactLocalizing.prop_of_conservative R τ.shiftInvertible adjR hR
    (fun a X n => (NatTrans.isIso_app_iff_of_iso τ (((LR a).commShiftIso n).app _)).1
      ((adj.isIso_mate_app_iff adj' e _).2 fun N η hη => hgen a _ N η hη))
    M 0
  exact (adj.isIso_mate_app_iff adj' e M).1
    ((NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorZero C ℤ).app M)).1 h) N η hη

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory C'] [MonoidalCategory D']
  {q : D' ⥤ D} {p : D' ⥤ C'} {q' : C' ⥤ C} {p' : D ⥤ C}
  [q.Monoidal] [p.Monoidal] [q'.Monoidal] [p'.Monoidal]
  [p'.CommShift ℤ] [p'.IsTriangulated] [p.CommShift ℤ] [p.IsTriangulated]

/-- **Left adjoints of pullback commute with pushforward.**  In a square `p ⋙ q' ≅ q ⋙ p'` of
strong monoidal functors let `p` and `p'` have left adjoints with the left projection formula and
compatible with `q` and `q'`, and let `q` and `q'` have right adjoints `R` and `R'` with base
change and the projection formula at the objects `P a`.  If the functors right adjoint to
`H ↦ q' H ⊗ p' (P a)` jointly detect zero, `R'` carries universal arrows for `p'` to universal
arrows for `p`. -/
theorem isUniversalArrowTo_rightAdjoint_of_generation
    (α : p ⋙ q' ≅ q ⋙ p') [NatTrans.IsMonoidal α.hom]
    [p'.IsRightAdjoint] [p.IsRightAdjoint]
    {R : D ⥤ D'} (adj : q ⊣ R) {R' : C ⥤ C'} (adj' : q' ⊣ R')
    [R.CommShift ℤ] [R.IsTriangulated] [R'.CommShift ℤ] [R'.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R']
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R]
    (e : p' ⋙ R' ≅ R ⋙ p)
    (he : ∀ X, q'.map (e.inv.app X) ≫ adj'.counit.app (p'.obj X) =
      α.hom.app (R.obj X) ≫ p'.map (adj.counit.app X))
    (P : A → D) {LR : A → C' ⥤ C} {Q : A → C ⥤ C'} (adjQ : ∀ a, LR a ⊣ Q a)
    (hLR : ∀ a H, Nonempty ((LR a).obj H ≅ q'.obj H ⊗ p'.obj (P a)))
    [∀ a, (Q a).CommShift ℤ] [∀ a, (Q a).IsTriangulated]
    [∀ a, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (Q a)]
    (hQ : ∀ X : C, (∀ a, IsZero ((Q a).obj X)) → IsZero X)
    (hkept : ∀ {H : C'} {N : D'} (η : H ⟶ p.obj N), p.IsUniversalArrowTo η →
      p'.IsUniversalArrowTo (q'.map η ≫ α.hom.app N))
    (hleft : ∀ {H : C'} {N : D'} (η : H ⟶ p.obj N), p.IsUniversalArrowTo η →
      ∀ b, p.IsUniversalArrowTo (η ▷ p.obj b ≫ μ p N b))
    (hleft' : ∀ {H : C} {N : D} (η : H ⟶ p'.obj N), p'.IsUniversalArrowTo η →
      ∀ a, p'.IsUniversalArrowTo (η ▷ p'.obj (P a) ≫ μ p' N (P a)))
    (hπ : ∀ a N, ∃ π : N ⊗ R.obj (P a) ⟶ R.obj (q.obj N ⊗ P a), IsIso π ∧
      q.map π ≫ adj.counit.app _ = δ q N (R.obj (P a)) ≫ q.obj N ◁ adj.counit.app (P a))
    (hπ' : ∀ a H, ∃ π : H ⊗ R'.obj (p'.obj (P a)) ⟶ R'.obj (q'.obj H ⊗ p'.obj (P a)), IsIso π ∧
      q'.map π ≫ adj'.counit.app _ =
        δ q' H (R'.obj (p'.obj (P a))) ≫ q'.obj H ◁ adj'.counit.app (p'.obj (P a)))
    {M : C} {N : D} {η : M ⟶ p'.obj N} (hη : p'.IsUniversalArrowTo η) :
    p.IsUniversalArrowTo (R'.map η ≫ e.hom.app N) := by
  refine isUniversalArrowTo_map_of_leftAdjoints.{w} (Adjunction.ofIsRightAdjoint p')
    (Adjunction.ofIsRightAdjoint p) e adjQ hQ (fun a H N₁ η₁ hη₁ => ?_) hη
  obtain ⟨i⟩ := hLR a H
  have hp := Adjunction.ofIsRightAdjoint p
  obtain ⟨N₀, η₀, hη₀⟩ : ∃ (N₀ : D') (η₀ : H ⟶ p.obj N₀), p.IsUniversalArrowTo η₀ :=
    ⟨_, _, hp.isUniversalArrowTo_unit H⟩
  let η₂ : (LR a).obj H ⟶ p'.obj (q.obj N₀ ⊗ P a) :=
    i.hom ≫ (q'.map η₀ ≫ α.hom.app N₀) ▷ p'.obj (P a) ≫ μ p' (q.obj N₀) (P a)
  have hη₂ : p'.IsUniversalArrowTo η₂ :=
    (Functor.IsUniversalArrowTo.precomp_iff i.hom _).2 (hleft' _ (hkept η₀ hη₀) a)
  obtain ⟨j, hj⟩ := (hη₂ N₁).2 η₁
  obtain ⟨j', hj'⟩ := (hη₁ (q.obj N₀ ⊗ P a)).2 η₂
  dsimp only at hj hj'
  have : IsIso j := ⟨j', (hη₂ _).1 (by simp [reassoc_of% hj, hj']),
    (hη₁ _).1 (by simp [reassoc_of% hj', hj])⟩
  have hn := e.hom.naturality j
  dsimp at hn
  rw [← hj, Functor.map_comp, Category.assoc, hn, ← Category.assoc,
    Functor.IsUniversalArrowTo.postcomp_iff, Functor.map_comp, Category.assoc,
    Functor.IsUniversalArrowTo.precomp_iff]
  obtain ⟨π, _, hπe⟩ := hπ a N₀
  obtain ⟨π', _, hπe'⟩ := hπ' a H
  have := isUniversalArrowTo_rightAdjoint_tensor α adj adj' (fun X => e.inv.app X) he π hπe π'
    hπe' η₀ (hleft η₀ hη₀ _)
  simpa using this

end LanglandsSpectral
