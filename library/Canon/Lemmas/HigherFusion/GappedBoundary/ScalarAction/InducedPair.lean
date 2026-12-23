/-
Bimodule functors induced on composites by pairs, as a functor of the pair.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.HomTranspose
import Canon.TensorCat.TC.Subcategory

/-!
# Induced bimodule functors as a functor of the pair

For two presented composites the bimodule functors induced by pairs of bimodule functors form a
functor on pairs, which is a diagram induced by the two projections and is linear in each
3-morphism.

* `HigherFusion.exists_inducedPairFunctor`: the functor.
-/

noncomputable section

open CategoryTheory TensorCat TensorCat.FinBimodCat
open scoped CategoryTheory.Prod

namespace HigherFusion

universe w

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, w, w + 1} k}
  {M M' : FinBimodCat k A B} {N N' : FinBimodCat k B C} {Q Q' : FinBimodCat k A C}

/-- **Induced functors as a functor of the pair.** -/
theorem exists_inducedPairFunctor (c : Composite M N Q) (c' : Composite M' N' Q') :
    ∃ Φ : (M ⟶ M') × (N ⟶ N') ⥤ (Q ⟶ Q'),
      SubThreeCat.IsInducedDiagram c c' (CategoryTheory.Prod.fst _ _)
          (CategoryTheory.Prod.snd _ _) Φ ∧
        (∀ {F F' : M ⟶ M'} {G G' : N ⟶ N'} (α α' : F ⟶ F') (β : G ⟶ G'),
          Φ.map (Prod.mkHom (α + α') β) = Φ.map (Prod.mkHom α β) + Φ.map (Prod.mkHom α' β)) ∧
        (∀ {F F' : M ⟶ M'} {G G' : N ⟶ N'} (α : F ⟶ F') (β β' : G ⟶ G'),
          Φ.map (Prod.mkHom α (β + β')) = Φ.map (Prod.mkHom α β) + Φ.map (Prod.mkHom α β')) ∧
        (∀ {F F' : M ⟶ M'} {G G' : N ⟶ N'} (r : k) (α : F ⟶ F') (β : G ⟶ G'),
          Φ.map (Prod.mkHom (r • α) β) = r • Φ.map (Prod.mkHom α β)) ∧
        (∀ {F F' : M ⟶ M'} {G G' : N ⟶ N'} (r : k) (α : F ⟶ F') (β : G ⟶ G'),
          Φ.map (Prod.mkHom α (r • β)) = r • Φ.map (Prod.mkHom α β)) ∧
        ∀ {F : M ⟶ M'} {G G' : N ⟶ N'} (β : G ⟶ G'), Φ.map (Prod.mkHom (𝟙 F) β) = 0 →
          ∀ m n, (c'.functor.functor.obj (F.toFunctor.obj m)).map (β.1.app n) = 0 := by
  choose H e he using fun p : (M ⟶ M') × (N ⟶ N') ↦
    c.isRelativeDeligneProduct.exists_isInducedFunctor
      Q'.isFiniteAbelian.abelian c.isBimoduleBalanced c'.isBimoduleBalanced
      (fun a ↦ Q.leftAction_bilinear.1 a) (fun x ↦ Q.rightAction_bilinear.1 x)
      (fun a ↦ Q'.leftAction_bilinear.1 a) (fun x ↦ Q'.rightAction_bilinear.1 x) p.1 p.2
  choose γ hγ using fun (p q : (M ⟶ M') × (N ⟶ N')) (s : p ⟶ q) ↦
    Composite.IsInducedIso.exists_hom (c := c) (c' := c') (he p) (he q) s.1 s.2
  let T : ∀ {p q : (M ⟶ M') × (N ⟶ N')} (_ : p.1 ⟶ q.1) (_ : p.2 ⟶ q.2) (m : M.carrier)
      (n : N.carrier), (c'.functor.functor.obj (p.1.toFunctor.obj m)).obj (p.2.toFunctor.obj n) ⟶
        (c'.functor.functor.obj (q.1.toFunctor.obj m)).obj (q.2.toFunctor.obj n) :=
    fun {p q} α β m n ↦ (c'.functor.functor.map (α.1.app m)).app (p.2.toFunctor.obj n) ≫
      (c'.functor.functor.obj (q.1.toFunctor.obj m)).map (β.1.app n)
  let at' : ∀ {p q : (M ⟶ M') × (N ⟶ N')} (_ : H p ⟶ H q) (m : M.carrier) (n : N.carrier),
      (H p).toFunctor.obj ((c.functor.functor.obj m).obj n) ⟶
        (H q).toFunctor.obj ((c.functor.functor.obj m).obj n) :=
    fun x m n ↦ x.1.app ((c.functor.functor.obj m).obj n)
  have hv : ∀ {p q : (M ⟶ M') × (N ⟶ N')} (s : p ⟶ q) (m : M.carrier) (n : N.carrier),
      at' (γ p q s) m n ≫ (e q m n).hom = (e p m n).hom ≫ T s.1 s.2 m n :=
    fun s m n ↦ hγ _ _ s m n
  have hext : ∀ {p q : (M ⟶ M') × (N ⟶ N')} {x y : H p ⟶ H q},
      (∀ m n, at' x m n ≫ (e q m n).hom = at' y m n ≫ (e q m n).hom) → x = y :=
    fun {p q x y} h ↦
      BimoduleFunctor.hom_ext (c.isRelativeDeligneProduct.natTrans_ext Q'.isFiniteAbelian.abelian
        (H p).isRightExactLinear (H q).isRightExactLinear
        fun m n ↦ (cancel_mono (e q m n).hom).1 (h m n))
  have hadd : ∀ m : M'.carrier, (c'.functor.functor.obj m).Additive := fun m ↦
    (c'.functor.isRightExactBilinear.1 m).1
  have hfl : ∀ n : N'.carrier, (c'.functor.functor.flip.obj n).Additive ∧
      (c'.functor.functor.flip.obj n).Linear k := fun n ↦
    ⟨(c'.functor.isRightExactBilinear.2 n).1, (c'.functor.isRightExactBilinear.2 n).2.1⟩
  let Φ : (M ⟶ M') × (N ⟶ N') ⥤ (Q ⟶ Q') :=
    { obj := H
      map := fun {p q} s ↦ γ p q s
      map_id := fun p ↦ hext fun m n ↦ by
        rw [hv]
        change _ ≫ (c'.functor.functor.map (𝟙 _)).app _ ≫ (c'.functor.functor.obj _).map (𝟙 _) =
          𝟙 _ ≫ _
        simp
      map_comp := fun {p q r} s t ↦ hext fun m n ↦ by
        rw [hv]
        change _ = (at' (γ p q s) m n ≫ at' (γ q r t) m n) ≫ _
        rw [Category.assoc, hv t, reassoc_of% (hv s m n)]
        refine congrArg ((e p m n).hom ≫ ·) ?_
        change (c'.functor.functor.map (s.1.1.app m ≫ t.1.1.app m)).app _ ≫
          (c'.functor.functor.obj _).map (s.2.1.app n ≫ t.2.1.app n) = _
        simp only [T, Functor.map_comp, NatTrans.comp_app, Category.assoc]
        rw [← NatTrans.naturality_assoc] }
  have hlin : ∀ m : M'.carrier, (c'.functor.functor.obj m).Linear k := fun m ↦
    (c'.functor.isRightExactBilinear.1 m).2.1
  refine ⟨Φ, ⟨e, fun s ↦ ⟨he _, he _, hv s⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro F F' G G' α α' β
    refine hext fun m n ↦ ?_
    change _ = (at' (γ _ _ _) m n + at' (γ _ _ _) m n) ≫ _
    rw [Preadditive.add_comp, hv, hv, hv, ← Preadditive.comp_add]
    refine congrArg _ ((congrArg (· ≫ _) ?_).trans (Preadditive.add_comp _ _ _ _ _ _))
    exact (hfl _).1.map_add
  · intro F F' G G' α β β'
    refine hext fun m n ↦ ?_
    change _ = (at' (γ _ _ _) m n + at' (γ _ _ _) m n) ≫ _
    rw [Preadditive.add_comp, hv, hv, hv, ← Preadditive.comp_add]
    exact congrArg _ ((congrArg (_ ≫ ·) (hadd _).map_add).trans (Preadditive.comp_add _ _ _ _ _ _))
  · intro F F' G G' r α β
    refine hext fun m n ↦ ?_
    change _ = (r • at' (γ _ _ _) m n) ≫ _
    rw [Linear.smul_comp, hv, hv, ← Linear.comp_smul]
    refine congrArg _ ((congrArg (· ≫ _) ?_).trans (Linear.smul_comp _ _ _ _ _ _))
    exact (hfl _).2.map_smul _ _
  · intro F F' G G' r α β
    refine hext fun m n ↦ ?_
    change _ = (r • at' (γ _ _ _) m n) ≫ _
    rw [Linear.smul_comp, hv, hv, ← Linear.comp_smul]
    exact congrArg _ ((congrArg (_ ≫ ·) ((hlin _).map_smul _ _)).trans
      (Linear.comp_smul _ _ _ _ _ _))
  · intro F G G' β h m n
    have h₁ := hv (p := (F, G)) (q := (F, G')) (Prod.mkHom (𝟙 F) β) m n
    have h₀ : at' (γ (F, G) (F, G') (Prod.mkHom (𝟙 F) β)) m n = 0 :=
      congrArg (fun x : Φ.obj (F, G) ⟶ Φ.obj (F, G') => x.1.app _) h
    rw [h₀, Limits.zero_comp, ← Limits.comp_zero (f := (e (F, G) m n).hom), cancel_epi] at h₁
    simpa [T] using h₁.symm

end HigherFusion
