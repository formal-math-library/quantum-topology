import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.ArrowFunctor

/-!
# The homotopy of a natural transformation of shapes

For a functor `Ψ : Fin 2 × E ⥤ E'`, that is, two functors `Ψ₀`, `Ψ₁` from `E` to `E'` and a
natural transformation between them, a homotopy coherent natural transformation from `F` to `G`
on `E'` can be restricted to `E` along either end and then composed with the arrow in the target
or in the source.  The two results are homotopic: over a chain of `E` and a simplex of the prism
over it, the homotopy evaluates the transformation on the chain of `E'` under that simplex.

## Main definitions and results

* `HigherCat.CoherentFamily.prism Ψ h u`: the family over a prism coordinate `u`.
* `HigherCat.coherentNat.homotopyClass_prism Ψ F G`: the two restrictions are homotopic.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {E E' : Type} [SmallCategory E] [SmallCategory E'] (Ψ : Fin 2 × E ⥤ E')
  {F G : E' ⥤ SSet.{u}} {K : SSet.{u}}

/-- The functor at one end of a family of functors over the arrow. -/
abbrev prismEnd (i : Fin 2) : E ⥤ E' :=
  Prod.sectR i E ⋙ Ψ

/-- The arrow between the two ends of a family of functors over the arrow. -/
def prismArrow : prismEnd Ψ 0 ⟶ prismEnd Ψ 1 where
  app d := Ψ.map (Prod.mkHom (homOfLE (Fin.zero_le 1)) (𝟙 d))
  naturality d d' f := by
    refine (Ψ.map_comp _ _).symm.trans ((congrArg Ψ.map ?_).trans (Ψ.map_comp _ _))
    refine CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) ?_
    exact (Category.comp_id f).trans (Category.id_comp f).symm

/-- The chain of `E'` under a simplex `(t, s)` of the prism over a chain of `E`. -/
def prismChain {p n : ℕ} (σ : ComposableArrows E n) (t : ⦋p⦌ ⟶ ⦋n⦌) (s : ⦋p⦌ ⟶ ⦋1⦌) :
    ComposableArrows E' p :=
  Functor.prod' s.toOrderHom.monotone.functor (t.toOrderHom.monotone.functor ⋙ σ) ⋙ Ψ

/-- The arrow into the first object of the chain under a simplex of the prism. -/
def prismFirst {p n : ℕ} (σ : ComposableArrows E n) (t : ⦋p⦌ ⟶ ⦋n⦌) (s : ⦋p⦌ ⟶ ⦋1⦌) :
    (prismEnd Ψ 0).obj σ.left ⟶ (prismChain Ψ σ t s).left :=
  Ψ.map (Prod.mkHom (homOfLE (Fin.zero_le _)) (σ.map (homOfLE (Fin.zero_le (t.toOrderHom 0)))))

/-- The arrow out of the last object of the chain under a simplex of the prism. -/
def prismLast {p n : ℕ} (σ : ComposableArrows E n) (t : ⦋p⦌ ⟶ ⦋n⦌) (s : ⦋p⦌ ⟶ ⦋1⦌) :
    (prismChain Ψ σ t s).right ⟶ (prismEnd Ψ 1).obj σ.right :=
  Ψ.map (Prod.mkHom (homOfLE (Fin.le_last _))
    (σ.map (homOfLE (Fin.le_last (t.toOrderHom (Fin.last p))))))

/-- The value of a family on the prism over a chain: on a simplex of the prism it is the value on
the chain under it, at the generic simplex. -/
def CoherentFamily.prismValue (φ : CoherentFamily F G K) (u : K ⟶ Δ[1]) {n : ℕ}
    (σ : ComposableArrows E n) (q : SimplexCategory)
    (a : (F.obj ((prismEnd Ψ 0).obj σ.left) ⊗ Δ[n] ⊗ K).obj (op q)) :
    (G.obj ((prismEnd Ψ 1).obj σ.right)).obj (op q) :=
  (G.map (prismLast Ψ σ (SSet.stdSimplex.objEquiv a.2.1)
      (SSet.stdSimplex.objEquiv (u.app _ a.2.2)))).app _
    ((φ q.len (prismChain Ψ σ (SSet.stdSimplex.objEquiv a.2.1)
        (SSet.stdSimplex.objEquiv (u.app _ a.2.2)))).app (op q)
      ⟨(F.map (prismFirst Ψ σ (SSet.stdSimplex.objEquiv a.2.1)
          (SSet.stdSimplex.objEquiv (u.app _ a.2.2)))).app _ a.1,
        SSet.stdSimplex.objEquiv.symm (𝟙 q), a.2.2⟩)

/-- The coherence of a family at a simplex. -/
theorem CoherentFamily.IsCoherent.apply {φ : CoherentFamily F G K} (h : φ.IsCoherent) {k n : ℕ}
    (θ : ⦋k⦌ ⟶ ⦋n⦌) (σ : ComposableArrows E' n) (Δ : SimplexCategoryᵒᵖ)
    (a : (F.obj σ.left ⊗ Δ[k] ⊗ K).obj Δ) :
    (G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))).app Δ
        ((φ k ((nerve E').map θ.op σ)).app Δ
          ⟨(F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app Δ a.1, a.2⟩) =
      (φ n σ).app Δ ⟨a.1, (SSet.stdSimplex.map θ).app Δ a.2.1, a.2.2⟩ :=
  congrArg (fun g => g a) (congrArg ConcreteCategory.hom
    (congrArg (fun g => g.app Δ) (h k n θ σ)))

/-- The value on the prism commutes with simplicial operators. -/
theorem CoherentFamily.IsCoherent.prismValue_map {φ : CoherentFamily F G K} (h : φ.IsCoherent)
    (u : K ⟶ Δ[1]) {n : ℕ} (σ : ComposableArrows E n) {q q' : SimplexCategory} (θ : q' ⟶ q)
    (a : (F.obj ((prismEnd Ψ 0).obj σ.left) ⊗ Δ[n] ⊗ K).obj (op q)) :
    φ.prismValue Ψ u σ q'
        ((F.obj ((prismEnd Ψ 0).obj σ.left) ⊗ Δ[n] ⊗ K).map θ.op a) =
      (G.obj ((prismEnd Ψ 1).obj σ.right)).map θ.op (φ.prismValue Ψ u σ q a) := by
  obtain ⟨x, t₀, κ⟩ := a
  obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t₀
  have hu : SSet.stdSimplex.objEquiv (u.app _ (K.map θ.op κ)) =
      θ ≫ SSet.stdSimplex.objEquiv (u.app _ κ) := by
    rw [NatTrans.naturality_apply u θ.op κ]
    rfl
  unfold CoherentFamily.prismValue
  change (G.map (prismLast Ψ σ (θ ≫ t) (SSet.stdSimplex.objEquiv (u.app _ (K.map θ.op κ))))).app _
      ((φ q'.len (prismChain Ψ σ (θ ≫ t)
        (SSet.stdSimplex.objEquiv (u.app _ (K.map θ.op κ))))).app _
        ⟨(F.map (prismFirst Ψ σ (θ ≫ t)
            (SSet.stdSimplex.objEquiv (u.app _ (K.map θ.op κ))))).app _
          ((F.obj ((prismEnd Ψ 0).obj σ.left)).map θ.op x),
          SSet.stdSimplex.objEquiv.symm (𝟙 q'), K.map θ.op κ⟩) = _
  rw [hu]
  generalize hs : SSet.stdSimplex.objEquiv (u.app _ κ) = s
  have hfirst : prismFirst Ψ σ (θ ≫ t) (θ ≫ s) = prismFirst Ψ σ t s ≫
      (prismChain Ψ σ t s).map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) := by
    refine Eq.trans ?_ (Ψ.map_comp _ _)
    exact congrArg Ψ.map (CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _)
      ((congrArg σ.map (Subsingleton.elim _ _)).trans (σ.map_comp _ _)))
  have hlast : prismLast Ψ σ (θ ≫ t) (θ ≫ s) =
      (prismChain Ψ σ t s).map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last q'.len)))) ≫
        prismLast Ψ σ t s := by
    refine Eq.trans ?_ (Ψ.map_comp _ _)
    exact congrArg Ψ.map (CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _)
      ((congrArg σ.map (Subsingleton.elim _ _)).trans (σ.map_comp _ _)))
  have key := h.apply θ (prismChain Ψ σ t s) (op q')
    ⟨(F.map (prismFirst Ψ σ t s)).app _ ((F.obj ((prismEnd Ψ 0).obj σ.left)).map θ.op x),
      SSet.stdSimplex.objEquiv.symm (𝟙 q'), K.map θ.op κ⟩
  have nat := NatTrans.naturality_apply (φ q.len (prismChain Ψ σ t s)) θ.op
    ⟨(F.map (prismFirst Ψ σ t s)).app _ x, SSet.stdSimplex.objEquiv.symm (𝟙 q), κ⟩
  rw [hlast, hfirst]
  erw [F.map_comp, G.map_comp]
  change (G.map (prismLast Ψ σ t s)).app _ _ = _
  refine Eq.trans (congrArg ((G.map (prismLast Ψ σ t s)).app (op q')) key) ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply (G.map (prismLast Ψ σ t s)) θ.op _)
  refine congrArg _ (Eq.trans ?_ nat)
  refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact NatTrans.naturality_apply (F.map (prismFirst Ψ σ t s)) θ.op x
  · exact SSet.stdSimplex.objEquiv.injective ((Category.id_comp θ).trans (Category.comp_id θ).symm)

/-- The family over a prism coordinate `u`. -/
def CoherentFamily.prism {φ : CoherentFamily F G K} (h : φ.IsCoherent) (u : K ⟶ Δ[1]) :
    CoherentFamily (prismEnd Ψ 0 ⋙ F) (prismEnd Ψ 1 ⋙ G) K :=
  fun _ σ =>
    { app := fun Δ => ↾fun a => φ.prismValue Ψ u σ Δ.unop a
      naturality := fun Δ Δ' f => by
        refine ConcreteCategory.hom_ext _ _ fun a => ?_
        exact h.prismValue_map Ψ u σ f.unop a }

/-- The family over a prism coordinate is coherent. -/
theorem CoherentFamily.IsCoherent.prism {φ : CoherentFamily F G K} (h : φ.IsCoherent)
    (u : K ⟶ Δ[1]) : (CoherentFamily.prism Ψ h u).IsCoherent := by
  intro k n θ σ
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨x, t₀, κ⟩ => ?_
  obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t₀
  change (G.map ((prismEnd Ψ 1).map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))))).app
      Δ (φ.prismValue Ψ u ((nerve E).map θ.op σ) Δ.unop
        ⟨(F.map ((prismEnd Ψ 0).map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))))).app Δ x,
          SSet.stdSimplex.objEquiv.symm t, κ⟩) =
    φ.prismValue Ψ u σ Δ.unop ⟨x, SSet.stdSimplex.objEquiv.symm (t ≫ θ), κ⟩
  unfold CoherentFamily.prismValue
  generalize SSet.stdSimplex.objEquiv (u.app _ κ) = s
  have hfirst : prismFirst Ψ σ (t ≫ θ) s =
      (prismEnd Ψ 0).map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ≫
        prismFirst Ψ ((nerve E).map θ.op σ) t s := by
    refine Eq.trans ?_ (Ψ.map_comp _ _)
    exact congrArg Ψ.map (CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _)
      ((congrArg σ.map (Subsingleton.elim _ _)).trans (σ.map_comp _ _)))
  have hlast : prismLast Ψ σ (t ≫ θ) s = prismLast Ψ ((nerve E).map θ.op σ) t s ≫
      (prismEnd Ψ 1).map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))) := by
    refine Eq.trans ?_ (Ψ.map_comp _ _)
    exact congrArg Ψ.map (CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _)
      ((congrArg σ.map (Subsingleton.elim _ _)).trans (σ.map_comp _ _)))
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hlast, hfirst, F.map_comp, G.map_comp]
  rfl

/-- The family over a prism coordinate is natural in the parameter. -/
theorem CoherentFamily.prism_comap {K' : SSet.{u}} (κ : K' ⟶ K) {φ : CoherentFamily F G K}
    (h : φ.IsCoherent) (u : K ⟶ Δ[1]) :
    (CoherentFamily.prism Ψ h u).comap κ =
      CoherentFamily.prism Ψ (h.comap κ) (κ ≫ u) := by
  funext n σ
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun a => ?_
  rfl

/-- At the end `0` the family is the restriction along the first end followed by the arrow in the
target. -/
theorem CoherentFamily.prism_const_zero {φ : CoherentFamily F G K} (h : φ.IsCoherent) :
    CoherentFamily.prism Ψ h (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) =
      (φ.reindex (prismEnd Ψ 0)).postcomp (Functor.whiskerRight (prismArrow Ψ) G) := by
  funext n σ
  refine SSet.hom_ext fun ⟨q⟩ => ConcreteCategory.hom_ext _ _ fun ⟨x, t₀, κ⟩ => ?_
  obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t₀
  have key := h.apply t (σ ⋙ prismEnd Ψ 0) (op q)
    ⟨x, SSet.stdSimplex.objEquiv.symm (𝟙 q), κ⟩
  have hlast : prismLast Ψ σ t (SimplexCategory.const q ⦋1⦌ 0) =
      (σ ⋙ prismEnd Ψ 0).map (homOfLE (Fin.le_last (t.toOrderHom (Fin.last q.len)))) ≫
        (prismArrow Ψ).app σ.right := by
    refine Eq.trans ?_ (Ψ.map_comp _ _)
    exact congrArg Ψ.map (CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _)
      (Category.comp_id _).symm)
  change (G.map (prismLast Ψ σ t (SimplexCategory.const q ⦋1⦌ 0))).app _ _ = _
  rw [hlast]
  erw [G.map_comp]
  refine congrArg ((G.map ((prismArrow Ψ).app σ.right)).app (op q)) (key.trans ?_)
  exact congrArg (fun t' => (φ n (σ ⋙ prismEnd Ψ 0)).app (op q) ⟨x, t', κ⟩)
    (SSet.stdSimplex.objEquiv.injective (Category.id_comp t))

/-- At the end `1` the family is the restriction along the second end preceded by the arrow in
the source. -/
theorem CoherentFamily.prism_const_one {φ : CoherentFamily F G K} (h : φ.IsCoherent) :
    CoherentFamily.prism Ψ h (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) =
      (φ.reindex (prismEnd Ψ 1)).precomp (Functor.whiskerRight (prismArrow Ψ) F) := by
  funext n σ
  refine SSet.hom_ext fun ⟨q⟩ => ConcreteCategory.hom_ext _ _ fun ⟨x, t₀, κ⟩ => ?_
  obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t₀
  have key := h.apply t (σ ⋙ prismEnd Ψ 1) (op q)
    ⟨(F.map ((prismArrow Ψ).app σ.left)).app _ x, SSet.stdSimplex.objEquiv.symm (𝟙 q), κ⟩
  have hfirst : prismFirst Ψ σ t (SimplexCategory.const q ⦋1⦌ 1) =
      (prismArrow Ψ).app σ.left ≫
        (σ ⋙ prismEnd Ψ 1).map (homOfLE (Fin.zero_le (t.toOrderHom 0))) := by
    refine Eq.trans ?_ (Ψ.map_comp _ _)
    exact congrArg Ψ.map (CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _)
      (Category.id_comp _).symm)
  change (G.map (prismLast Ψ σ t (SimplexCategory.const q ⦋1⦌ 1))).app _
    ((φ q.len _).app _ ⟨(F.map (prismFirst Ψ σ t (SimplexCategory.const q ⦋1⦌ 1))).app _ x, _⟩) = _
  rw [hfirst]
  erw [F.map_comp]
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · exact congrArg (fun t' => (φ n (σ ⋙ prismEnd Ψ 1)).app (op q)
      ⟨(F.map ((prismArrow Ψ).app σ.left)).app _ x, t', κ⟩)
      (SSet.stdSimplex.objEquiv.injective (Category.id_comp t))

/-- The homotopy of the prism, as a map from the cylinder. -/
def coherentNat.prism (F G : E' ⥤ SSet.{u}) :
    coherentNat F G ⊗ Δ[1] ⟶ coherentNat (prismEnd Ψ 0 ⋙ F) (prismEnd Ψ 1 ⋙ G) where
  app Δ := ↾fun a =>
    ⟨CoherentFamily.prism Ψ a.1.2 (SSet.yonedaEquiv.symm a.2), a.1.2.prism Ψ _⟩
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun a => Subtype.ext ?_
    change CoherentFamily.prism Ψ (a.1.2.comap (SSet.stdSimplex.map f.unop))
        (SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map f a.2)) =
      (CoherentFamily.prism Ψ a.1.2 (SSet.yonedaEquiv.symm a.2)).comap
        (SSet.stdSimplex.map f.unop)
    rw [CoherentFamily.prism_comap, SSet.yonedaEquiv_symm_naturality_left]
    rfl

/-- Restriction along the first end followed by the arrow in the target is homotopic to
restriction along the second end preceded by the arrow in the source. -/
theorem coherentNat.homotopyClass_prism (F G : E' ⥤ SSet.{u}) :
    HomotopyClass.mk (coherentNat.reindex (prismEnd Ψ 0) F G ≫
        coherentNat.postcomp _ (Functor.whiskerRight (prismArrow Ψ) G)) =
      HomotopyClass.mk (coherentNat.reindex (prismEnd Ψ 1) F G ≫
        coherentNat.precomp (Functor.whiskerRight (prismArrow Ψ) F) _) :=
  HomotopyClass.mk_eq_of_homotopy
    { h := coherentNat.prism Ψ F G
      h₀ := by
        ext Δ φ
        refine Subtype.ext ?_
        change CoherentFamily.prism Ψ φ.2 (SSet.yonedaEquiv.symm
          ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)).app Δ φ)) = _
        rw [yonedaEquiv_symm_const_app, CoherentFamily.prism_const_zero]
        rfl
      h₁ := by
        ext Δ φ
        refine Subtype.ext ?_
        change CoherentFamily.prism Ψ φ.2 (SSet.yonedaEquiv.symm
          ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)).app Δ φ)) = _
        rw [yonedaEquiv_symm_const_app, CoherentFamily.prism_const_one]
        rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

end HigherCat
