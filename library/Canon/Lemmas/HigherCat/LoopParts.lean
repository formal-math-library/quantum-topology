import Canon.HigherCat.LoopGamma

/-!
# The parts of an arrow with paths from its ends

A vertex of the space of arrows from an object `b` to itself is an arrow with two paths from its
ends to `b`.  Maps of uple simplicial spaces that agree on these three parts induce maps of spaces
of arrows that agree on the vertex.

## Main results

* `HigherCat.NUpleSimplicialSpace.exists_homSpace_parts`: the three parts.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.NUpleSimplicialSpace

/-- Two maps of homotopy fibre products agree at a point where their components do. -/
theorem comp_hoPullback_map_eq {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
    {g' : Y' ⟶ Z'} (y : Δ[0] ⟶ hoPullback f g) (P : Δ[1] ⟶ Z)
    (hP : pathSpace.ofHom P = y ≫ hoPullback.path f g) {α α' : X ⟶ X'} {β β' : Y ⟶ Y'}
    {γ γ' : Z ⟶ Z'} (h : f ≫ γ = α ≫ f') (h' : g ≫ γ = β ≫ g') (k : f ≫ γ' = α' ≫ f')
    (k' : g ≫ γ' = β' ≫ g') (h₁ : (y ≫ hoPullback.fst f g) ≫ α = (y ≫ hoPullback.fst f g) ≫ α')
    (h₂ : (y ≫ hoPullback.snd f g) ≫ β = (y ≫ hoPullback.snd f g) ≫ β') (h₃ : P ≫ γ = P ≫ γ') :
    y ≫ hoPullback.map α β γ h h' = y ≫ hoPullback.map α' β' γ' k k' := by
  have e : ∀ δ : Z ⟶ Z', (y ≫ hoPullback.path f g) ≫ (ihom Δ[1]).map δ =
      pathSpace.ofHom (P ≫ δ) := fun δ => by
    rw [← hP, pathSpace.ofHom, pathSpace.ofHom, ← MonoidalClosed.curry_natural_right,
      Category.assoc]
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simpa using h₁
  · simpa using h₂
  · have := (e γ).trans ((congrArg _ h₃).trans (e γ').symm)
    simpa using this

/-- The end of a path, followed by a map. -/
theorem map_δ_yonedaEquiv {Q Z W : SSet.{u}} (P : Δ[1] ⟶ Z) (w : Z ⟶ W) (i : Fin 2)
    (q : Δ[0] ⟶ Q) (t : Q ⟶ Z) (h : SSet.stdSimplex.δ i ≫ P = q ≫ t) :
    W.map (SimplexCategory.δ i).op (SSet.yonedaEquiv (P ≫ w)) =
      w.app _ (t.app _ (SSet.yonedaEquiv q)) :=
  (SSet.yonedaEquiv_naturality (SimplexCategory.δ i) (P ≫ w)).trans
    (congrArg (fun k : Δ[0] ⟶ Z => w.app _ (SSet.yonedaEquiv k)) h)

/-- A vertex `x` of a level `K` of the space of arrows from `b` to itself is an arrow `c` with two
paths `s 0` and `s 1`, from the source and from the target of `c` to `b`; two maps that agree on
`c`, `s 0` and `s 1` induce maps that agree on `x`. -/
theorem exists_homSpace_parts {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (b : X.Obj)
    (K : Fin n → SimplexCategory) (x : ((X.homSpace b b).obj (op K)) _⦋0⦌) :
    ∃ (c : ((X.curry _⦋1⦌).obj (op K)) _⦋0⦌) (s : Fin 2 → ((X.curry _⦋0⦌).obj (op K)) _⦋1⦌),
      c = ((hoPullback.fst _ _).app (op ⦋0⦌) x : ((X.curry _⦋1⦌).obj (op K)) _⦋0⦌) ∧
      (∀ j, ((X.curry _⦋0⦌).obj (op K)).map (SimplexCategory.δ (1 : Fin 2)).op (s j) =
        ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op K)).app (op ⦋0⦌) c) ∧
      (∀ j, ((X.curry _⦋0⦌).obj (op K)).map (SimplexCategory.δ (0 : Fin 2)).op (s j) =
        ((X.objPoint b).app (op K)).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) ∧
      ∀ {Y : NUpleSimplicialSpace.{u} (n + 1)} (f g : X ⟶ Y) {b' : Y.Obj} (hf : objMap f b = b')
        (hg : objMap g b = b'),
        (((curryMap f).app (op ⦋1⦌)).app (op K)).app (op ⦋0⦌) c =
          (((curryMap g).app (op ⦋1⦌)).app (op K)).app (op ⦋0⦌) c →
        (∀ j, (((curryMap f).app (op ⦋0⦌)).app (op K)).app (op ⦋1⦌) (s j) =
          (((curryMap g).app (op ⦋0⦌)).app (op K)).app (op ⦋1⦌) (s j)) →
        ((homSpaceMapOfEq f hf hf).app (op K)).app (op ⦋0⦌) x =
          ((homSpaceMapOfEq g hg hg).app (op K)).app (op ⦋0⦌) x := by
  let y : Δ[0] ⟶ (X.homSpace b b).obj (op K) := SSet.yonedaEquiv.symm x
  obtain ⟨P, hP⟩ := pathSpace.exists_ofHom_eq (y ≫ hoPullback.path _ _)
  have h₁ : SSet.stdSimplex.δ 0 ≫ P =
      (y ≫ hoPullback.snd _ _) ≫ (CartesianMonoidalCategory.lift (X.objPoint b)
        (X.objPoint b)).app (op K) := by
    rw [SSet.stdSimplex.δ_zero_eq_const]
    exact (pathSpace.ofHom_ev P 1).symm.trans ((congrArg (· ≫ pathSpace.ev _ 1) hP).trans
      ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (hoPullback.condition₁ _ _).symm).trans
        (Category.assoc _ _ _).symm)))
  have h₀ : SSet.stdSimplex.δ 1 ≫ P =
      (y ≫ hoPullback.fst _ _) ≫ (CartesianMonoidalCategory.lift
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op K) := by
    rw [SSet.stdSimplex.δ_one_eq_const]
    exact (pathSpace.ofHom_ev P 0).symm.trans ((congrArg (· ≫ pathSpace.ev _ 0) hP).trans
      ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (hoPullback.condition₀ _ _).symm).trans
        (Category.assoc _ _ _).symm)))
  have hx : SSet.yonedaEquiv y = x := Equiv.apply_symm_apply _ _
  have hpt : ∀ q : (Δ[0] : SSet.{u}) _⦋0⦌, ((X.objPoint b).app (op K)).app (op ⦋0⦌) q =
      ((X.objPoint b).app (op K)).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) :=
    fun q => congrArg _ (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  refine ⟨SSet.yonedaEquiv (y ≫ hoPullback.fst _ _),
    ![SSet.yonedaEquiv (P ≫ CartesianMonoidalCategory.fst _ _),
      SSet.yonedaEquiv (P ≫ CartesianMonoidalCategory.snd _ _)],
    (SSet.yonedaEquiv_comp _ _).trans (congrArg _ hx),
    Fin.forall_fin_two.2 ⟨map_δ_yonedaEquiv P (CartesianMonoidalCategory.fst _ _) 1 _ _ h₀,
      map_δ_yonedaEquiv P (CartesianMonoidalCategory.snd _ _) 1 _ _ h₀⟩,
    Fin.forall_fin_two.2 ⟨(map_δ_yonedaEquiv P (CartesianMonoidalCategory.fst _ _) 0 _ _ h₁).trans
      (hpt (SSet.yonedaEquiv (y ≫ hoPullback.snd _ _))),
      (map_δ_yonedaEquiv P (CartesianMonoidalCategory.snd _ _) 0 _ _ h₁).trans
        (hpt (SSet.yonedaEquiv (y ≫ hoPullback.snd _ _)))⟩, fun {Y} f g b' hf hg hc hs => ?_⟩
  have key : ∀ {W : SSet.{u}} (N N' : (X.homSpace b b).obj (op K) ⟶ W),
      y ≫ N = y ≫ N' → N.app (op ⦋0⦌) x = N'.app (op ⦋0⦌) x := fun N N' e =>
    (congrArg (N.app (op ⦋0⦌)) hx).symm.trans ((congrArg SSet.yonedaEquiv e).trans
      (congrArg (N'.app (op ⦋0⦌)) hx))
  have w : ∀ k : X ⟶ Y, CartesianMonoidalCategory.lift
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
      MonoidalCategory.tensorHom ((curryMap k).app (op ⦋0⦌)) ((curryMap k).app (op ⦋0⦌)) =
      (curryMap k).app (op ⦋1⦌) ≫ CartesianMonoidalCategory.lift
        (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := fun k => by ext : 1 <;> simp
  have w' : ∀ k : X ⟶ Y, objMap k b = b' →
      CartesianMonoidalCategory.lift (X.objPoint b) (X.objPoint b) ≫
        MonoidalCategory.tensorHom ((curryMap k).app (op ⦋0⦌)) ((curryMap k).app (op ⦋0⦌)) =
      𝟙 _ ≫ CartesianMonoidalCategory.lift (Y.objPoint b') (Y.objPoint b') := fun k hk => by
    subst hk
    ext : 1 <;> simp [objPoint_comp_curryMap]
  refine key _ _ (comp_hoPullback_map_eq y P hP (NatTrans.congr_app (w f) _)
    (NatTrans.congr_app (w' f hf) _) (NatTrans.congr_app (w g) _) (NatTrans.congr_app (w' g hg) _)
    (SSet.yonedaEquiv.injective hc) rfl
    (CartesianMonoidalCategory.hom_ext _ _ (SSet.yonedaEquiv.injective (hs 0))
      (SSet.yonedaEquiv.injective (hs 1))))

end HigherCat.NUpleSimplicialSpace
