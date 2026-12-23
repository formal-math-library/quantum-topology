import Canon.Lemmas.ComplementaryLemmas.SimplicialHomotopical.FunctionComplex
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.HigherCat.TargetInvariance

/-!
# Coherent transformations into homotopy fibre products

The homotopy coherent natural transformations into a levelwise homotopy fibre product of diagrams
form the homotopy fibre product of those into its sides.  So a square of diagrams of Kan complexes
that is a homotopy pullback at every object gives a homotopy pullback of spaces of transformations.

## Main results

* `HigherCat.coherentNat.isHomotopyPullback_postcomp`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open ComplementaryLemmas

universe u

noncomputable section

namespace HigherCat.coherentNat

variable {D : Type} [SmallCategory D] {S W X Y Z : D ⥤ SSet.{u}} {K : SSet.{u}}

/-- An end of a family of paths, for coherent families. -/
theorem familyCurry_comp_ev (φ : CoherentFamily S Z (Δ[1] ⊗ K)) (i : Fin 2) (n : ℕ)
    (σ : ComposableArrows D n) : familyCurry Δ[1] φ n σ ≫ pathSpace.ev (Z.obj σ.right) i =
      φ.comap (pathSpace.incl K i) n σ := by
  refine (pathSpace.comp_ev _ i).trans ((congrArg _ (uncurry_curry _)).trans ?_)
  rfl

variable (S) in
/-- The ends of the paths in a space of coherent transformations are those of the paths of
values. -/
theorem functionComplexIso_hom_ev (f : K ⟶ coherentNat S (Z ⋙ ihom Δ[1])) (i : Fin 2) (n : ℕ)
    (σ : ComposableArrows D n) :
    (universal S (Z ⋙ ihom Δ[1])).comap f n σ ≫ pathSpace.ev (Z.obj σ.right) i =
      (universal S Z).comap
        (f ≫ (functionComplexIso S Z Δ[1]).inv ≫ pathSpace.ev (coherentNat S Z) i) n σ := by
  have h : f = (f ≫ (functionComplexIso S Z Δ[1]).inv) ≫ (functionComplexIso S Z Δ[1]).hom := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  conv_lhs => rw [h, comap_comp_functionComplexIso]
  rw [familyCurry_comp_ev, ← Category.assoc, pathSpace.comp_ev, CoherentFamily.comap_comp]

variable (S Z) in
/-- The constant paths in a space of coherent transformations are the constant paths of values. -/
theorem postcomp_const : postcomp S
      { app := fun d => pathSpace.const (Z.obj d)
        naturality := fun _ _ φ => (pathSpace.const_map (Z.map φ)).symm } =
      pathSpace.const (coherentNat S Z) ≫ (functionComplexIso S Z Δ[1]).hom := by
  refine hom_ext_universal (Eq.trans ?_ (comap_comp_functionComplexIso _).symm)
  rw [pathSpace.const, uncurry_curry]
  funext n σ
  refine (curry_natural_left (universal S Z n σ) (snd Δ[1] (Z.obj σ.right))).symm.trans
    (congrArg curry ((whiskerLeft_snd _ _).trans ?_))
  rfl

variable (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The paths of the points of a levelwise homotopy fibre product. -/
def pathPart : hoPullbackFunctor f g ⟶ Z ⋙ ihom Δ[1] where
  app d := hoPullback.path (f.app d) (g.app d)
  naturality _ _ φ := hoPullback.map_path _ _ _ (f.naturality φ).symm (g.naturality φ).symm

/-- The second points of the points of a levelwise homotopy fibre product. -/
def sndPart : hoPullbackFunctor f g ⟶ Y where
  app d := hoPullback.snd (f.app d) (g.app d)
  naturality _ _ φ := hoPullback.map_snd _ _ _ (f.naturality φ).symm (g.naturality φ).symm

/-- Coherent families of points of a levelwise homotopy fibre product from their parts. -/
theorem exists_family {a : CoherentFamily S X K} {b : CoherentFamily S Y K}
    {p : CoherentFamily S (Z ⋙ ihom Δ[1]) K} (ha : a.IsCoherent) (hb : b.IsCoherent)
    (hp : p.IsCoherent) (h₀ : ∀ n σ, a n σ ≫ f.app σ.right = p n σ ≫ pathSpace.ev _ 0)
    (h₁ : ∀ n σ, b n σ ≫ g.app σ.right = p n σ ≫ pathSpace.ev _ 1) :
    ∃ φ : CoherentFamily S (hoPullbackFunctor f g) K, φ.IsCoherent ∧
      φ.postcomp (hoPullbackFunctor.fst f g) = a ∧ φ.postcomp (sndPart f g) = b ∧
        φ.postcomp (pathPart f g) = p := by
  let φ : CoherentFamily S (hoPullbackFunctor f g) K :=
    fun n σ => hoPullback.mk (a n σ) (b n σ) (p n σ) (h₀ n σ) (h₁ n σ)
  have e₁ : φ.postcomp (hoPullbackFunctor.fst f g) = a :=
    funext fun n => funext fun σ => hoPullback.mk_fst _ _ _ _ _
  have e₂ : φ.postcomp (sndPart f g) = b :=
    funext fun n => funext fun σ => hoPullback.mk_snd _ _ _ _ _
  have e₃ : φ.postcomp (pathPart f g) = p :=
    funext fun n => funext fun σ => hoPullback.mk_path _ _ _ _ _
  have key {G : D ⥤ SSet.{u}} (β : hoPullbackFunctor f g ⟶ G) (h : (φ.postcomp β).IsCoherent)
      (k n : ℕ) (θ : ⦋k⦌ ⟶ ⦋n⦌) (σ : ComposableArrows D n) :
      (S.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ▷ (Δ[k] ⊗ K) ≫
        φ k ((nerve D).map θ.op σ) ≫ (hoPullbackFunctor f g).map
          (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))) ≫ β.app σ.right =
        (S.obj σ.left ◁ (SSet.stdSimplex.map θ ▷ K) ≫ φ n σ) ≫ β.app σ.right := by
    refine Eq.trans ?_ ((h k n θ σ).trans (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
      ((congrArg _ (β.naturality _)).trans (Category.assoc _ _ _).symm)))
  exact ⟨φ, fun k n θ σ => hoPullback.hom_ext (key (hoPullbackFunctor.fst f g) (e₁ ▸ ha) k n θ σ)
    (key (sndPart f g) (e₂ ▸ hb) k n θ σ) (key (pathPart f g) (e₃ ▸ hp) k n θ σ), e₁, e₂, e₃⟩

/-- Maps to the coherent transformations into a levelwise homotopy fibre product agree if their
parts do. -/
theorem hom_ext_parts {u v : K ⟶ coherentNat S (hoPullbackFunctor f g)}
    (h₁ : u ≫ postcomp S (hoPullbackFunctor.fst f g) = v ≫ postcomp S (hoPullbackFunctor.fst f g))
    (h₂ : u ≫ postcomp S (sndPart f g) = v ≫ postcomp S (sndPart f g))
    (h₃ : u ≫ postcomp S (pathPart f g) = v ≫ postcomp S (pathPart f g)) : u = v := by
  have key {G : D ⥤ SSet.{u}} {β : hoPullbackFunctor f g ⟶ G}
      (h : u ≫ postcomp S β = v ≫ postcomp S β) (n : ℕ) (σ : ComposableArrows D n) :=
    congrFun (congrFun ((comap_universal_postcomp u β).symm.trans
      ((congrArg (fun t => (universal S G).comap t) h).trans (comap_universal_postcomp v β))) n) σ
  exact hom_ext_universal (funext fun n => funext fun σ =>
    hoPullback.hom_ext (key h₁ n σ) (key h₂ n σ) (key h₃ n σ))

variable (S) in
/-- The ends of the paths in a levelwise homotopy fibre product are the images of its points. -/
theorem postcomp_pathPart : postcomp S (hoPullbackFunctor.fst f g) ≫ postcomp S f =
      (postcomp S (pathPart f g) ≫ (functionComplexIso S Z Δ[1]).inv) ≫ pathSpace.ev _ 0 ∧
    postcomp S (sndPart f g) ≫ postcomp S g =
      (postcomp S (pathPart f g) ≫ (functionComplexIso S Z Δ[1]).inv) ≫ pathSpace.ev _ 1 := by
  let U := universal S (hoPullbackFunctor f g)
  have key {G : D ⥤ SSet.{u}} (β : hoPullbackFunctor f g ⟶ G) :
      (universal S G).comap (postcomp S β) = U.postcomp β := rfl
  constructor <;> refine hom_ext_universal (funext fun n => funext fun σ => ?_) <;>
    rw [Category.assoc, ← functionComplexIso_hom_ev, comap_universal_postcomp, key, key]
  · exact (Category.assoc _ _ _).trans ((congrArg (U n σ ≫ ·) (hoPullback.condition₀ _ _)).trans
      (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (U n σ ≫ ·) (hoPullback.condition₁ _ _)).trans
      (Category.assoc _ _ _).symm)

variable (S) in
/-- The coherent transformations into a levelwise homotopy fibre product, as points of the homotopy
fibre product of the transformations into its sides. -/
def toHoPullback :
    coherentNat S (hoPullbackFunctor f g) ⟶ hoPullback (postcomp S f) (postcomp S g) :=
  hoPullback.mk (postcomp S (hoPullbackFunctor.fst f g)) (postcomp S (sndPart f g))
    (postcomp S (pathPart f g) ≫ (functionComplexIso S Z Δ[1]).inv) (postcomp_pathPart S f g).1
    (postcomp_pathPart S f g).2

variable (S) in
/-- The coherent transformations into a levelwise homotopy fibre product form the homotopy fibre
product of the transformations into its sides. -/
instance : IsIso (toHoPullback S f g) := by
  let Q := hoPullback (postcomp S f) (postcomp S g)
  let a : Q ⟶ _ := hoPullback.fst _ _
  let b : Q ⟶ _ := hoPullback.snd _ _
  let p : Q ⟶ _ := hoPullback.path _ _ ≫ (functionComplexIso S Z Δ[1]).hom
  have hp : p ≫ (functionComplexIso S Z Δ[1]).inv = hoPullback.path _ _ := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨φ, hφ, h₁, h₂, h₃⟩ := exists_family f g ((universal_isCoherent S X).comap a)
    ((universal_isCoherent S Y).comap b) ((universal_isCoherent S (Z ⋙ ihom Δ[1])).comap p)
    (fun n σ => by
      rw [functionComplexIso_hom_ev, ← Category.assoc, hp, ← hoPullback.condition₀,
        comap_universal_postcomp]
      rfl)
    (fun n σ => by
      rw [functionComplexIso_hom_ev, ← Category.assoc, hp, ← hoPullback.condition₁,
        comap_universal_postcomp]
      rfl)
  have hψ : (universal S (hoPullbackFunctor f g)).comap (ofFamily φ hφ) = φ :=
    congrArg Subtype.val ((coherentHomEquiv S (hoPullbackFunctor f g) Q).apply_symm_apply ⟨φ, hφ⟩)
  have key {G : D ⥤ SSet.{u}} (β : hoPullbackFunctor f g ⟶ G) {c : Q ⟶ coherentNat S G}
      (h : φ.postcomp β = (universal S G).comap c) : ofFamily φ hφ ≫ postcomp S β = c :=
    hom_ext_universal ((comap_universal_postcomp _ β).trans
      ((congrArg (CoherentFamily.postcomp β) hψ).trans h))
  refine ⟨ofFamily φ hφ, hom_ext_parts f g ?_ ?_ ?_, hoPullback.hom_ext ?_ ?_ ?_⟩
  · rw [Category.assoc, key _ h₁, Category.id_comp]
    exact hoPullback.mk_fst _ _ _ _ _
  · rw [Category.assoc, key _ h₂, Category.id_comp]
    exact hoPullback.mk_snd _ _ _ _ _
  · rw [Category.assoc, key _ h₃, Category.id_comp, ← Category.assoc]
    refine (congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _)).trans ?_
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rw [Category.assoc, Category.id_comp]
    exact (congrArg _ (hoPullback.mk_fst _ _ _ _ _)).trans (key _ h₁)
  · rw [Category.assoc, Category.id_comp]
    exact (congrArg _ (hoPullback.mk_snd _ _ _ _ _)).trans (key _ h₂)
  · rw [Category.assoc, Category.id_comp]
    refine (congrArg _ (hoPullback.mk_path _ _ _ _ _)).trans ?_
    rw [← Category.assoc, key _ h₃, hp]

variable {f g} {a : W ⟶ X} {b : W ⟶ Y}

/-- **Coherent transformations keep homotopy pullbacks of targets**, if these are diagrams of Kan
complexes. -/
theorem isHomotopyPullback_postcomp (S : D ⥤ SSet.{u}) (hW : ∀ d, SSet.KanComplex (W.obj d))
    (hX : ∀ d, SSet.KanComplex (X.obj d)) (hY : ∀ d, SSet.KanComplex (Y.obj d))
    (hZ : ∀ d, SSet.KanComplex (Z.obj d))
    (h : ∀ d, IsHomotopyPullback (a.app d) (b.app d) (f.app d) (g.app d)) :
    IsHomotopyPullback (postcomp S a) (postcomp S b) (postcomp S f) (postcomp S g) := by
  have kX := kanComplex_of_kanComplex (F := S) hX
  have kY := kanComplex_of_kanComplex (F := S) hY
  have kZ := kanComplex_of_kanComplex (F := S) hZ
  have w : a ≫ f = b ≫ g := NatTrans.ext (funext fun d => (h d).w)
  have w' : postcomp S a ≫ postcomp S f = postcomp S b ≫ postcomp S g := by
    rw [← postcomp_comp, w, postcomp_comp]
  refine .of_isWeakEquivalence_lift w' ?_
  have e : hoPullback.lift w' = postcomp S (hoPullbackFunctor.lift w) ≫ toHoPullback S f g := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [hoPullback.lift_fst, Category.assoc]
      refine Eq.trans ?_ (congrArg _ (hoPullback.mk_fst _ _ _ _ _)).symm
      rw [← postcomp_comp]
      exact congrArg _ (NatTrans.ext (funext fun d => (hoPullback.lift_fst (h d).w).symm))
    · rw [hoPullback.lift_snd, Category.assoc]
      refine Eq.trans ?_ (congrArg _ (hoPullback.mk_snd _ _ _ _ _)).symm
      rw [← postcomp_comp]
      exact congrArg _ (NatTrans.ext (funext fun d => (hoPullback.lift_snd (h d).w).symm))
    · rw [hoPullback.lift_path, Category.assoc]
      refine Eq.trans ?_ (congrArg _ (hoPullback.mk_path _ _ _ _ _)).symm
      rw [← Category.assoc, ← Category.assoc, Iso.eq_comp_inv, Category.assoc, ← postcomp_const,
        ← postcomp_comp, ← postcomp_comp, ← postcomp_comp]
      exact congrArg _ (NatTrans.ext (funext fun d => (Category.assoc _ _ _).trans
        (hoPullback.lift_path (h d).w).symm))
  rw [e]
  refine (isWeakEquivalence_postcomp S _ (fun d => ?_) hW fun d => ?_).comp
    (isWeakEquivalence_of_isIso _)
  · have := hX d
    have := hY d
    have := hZ d
    exact (h d).isWeakEquivalence_lift
  · have := hX d
    have := hY d
    have := hZ d
    exact kanComplex_hoPullback _ _

end HigherCat.coherentNat

end
