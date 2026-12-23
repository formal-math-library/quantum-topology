import Canon.HigherCat.Extension
import Canon.HigherFusion.GappedBoundary.BarShape
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.ExtensionFoldSegal
import Canon.TensorCat.TC.Presentation

/-!
# A symmetric monoidal 3-category in which a monad has a nontrivial product

The double delooping of the integers has one object, one arrow and the integers as its
2-morphisms. The walking adjunction and the walking monad with two modules map to it by sending
a 2-morphism of words to the change in their lengths: the unit of the monad goes to `1`, its
product, the counit and the actions to `-1`.

## Main definitions

* `FurtherTheory.GappedBoundary.WordLength.gamma`: the functor from Segal's category.
* `FurtherTheory.GappedBoundary.WordLength.adjunctionTrans`: the map out of the walking adjunction.
* `FurtherTheory.GappedBoundary.WordLength.moduleTrans`: the map out of the walking modules.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

noncomputable section

namespace FurtherTheory.GappedBoundary.WordLength

/-- The functor from Segal's category of the double delooping of the integers. -/
def gamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  (barGamma 2).obj (AddCommMonCat.of ℤ) ⋙ extensionFunctor 2

/-- The functor is a symmetric monoidal 3-fold Segal space. -/
theorem isSymmetricMonoidal_gamma : IsSymmetricMonoidal gamma :=
  ⟨fun m => isNFoldSegal_extension (fun _ => discrete_kanComplex _)
      ((isSymmetricMonoidal_barGamma (k := 2) ℤ).1 m),
    fun m k => (isSymmetricMonoidal_barGamma (k := 2) ℤ).2 m (op ((initFunctor 2).obj k.unop))⟩

/-- The levels are discrete, so Kan complexes. -/
theorem kanComplex_gamma (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((gamma.obj m).obj K) :=
  discrete_kanComplex _

/-- The 3-uple simplicial space. -/
abbrev space : NUpleSimplicialSpace.{0} 3 := gamma.obj (1 : ℕ)

section Boxes

variable {m : Fin 2 → SimplexCategory}
  (len : Fin ((m 1).len + 1) → ∀ i j : Fin ((m 0).len + 1), i ≤ j → ℤ)

/-- The change of length from one row of words to another over a segment. -/
def lengthChange (p q : GridVertex m) : ℤ :=
  if h : p 0 ≤ q 0 ∧ p 1 ≤ q 1 then len (q 1) (p 0) (q 0) h.1 - len (p 1) (p 0) (q 0) h.1 else 0

/-- The changes of length form a box function when they add up along segments. -/
theorem isBoxFunction_lengthChange
    (hself : ∀ r s i, len r i i le_rfl = len s i i le_rfl)
    (hadd : ∀ r s i j l (h : i ≤ j) (h' : j ≤ l),
      len r i l (h.trans h') - len s i l (h.trans h') =
        (len r i j h - len s i j h) + (len r j l h' - len s j l h')) :
    IsBoxFunction ℤ (lengthChange len) := by
  refine ⟨fun p q ⟨t, ht⟩ => ?_, fun t p q y hp hq => ?_⟩
  · unfold lengthChange
    split_ifs with h
    · fin_cases t
      · obtain e : p 0 = q 0 := le_antisymm h.1 ht
        simp only [e]
        exact sub_eq_zero.2 (hself _ _ _)
      · obtain e : p 1 = q 1 := le_antisymm h.2 ht
        simp only [e]
        exact sub_self _
    · rfl
  · unfold lengthChange
    fin_cases t
    · by_cases h₁ : p 1 ≤ q 1
      · rw [dif_pos ⟨le_trans hp hq, h₁⟩, dif_pos (by simpa using ⟨hp, h₁⟩),
          dif_pos (by simpa using ⟨hq, h₁⟩)]
        simpa using hadd (q 1) (p 1) (p 0) y (q 0) hp hq
      · rw [dif_neg fun h => h₁ h.2, dif_neg (by simp [h₁]), dif_neg (by simp [h₁]), add_zero]
    · by_cases h₀ : p 0 ≤ q 0
      · rw [dif_pos ⟨h₀, le_trans hp hq⟩, dif_pos (by simpa using ⟨h₀, hp⟩),
          dif_pos (by simpa using ⟨h₀, hq⟩)]
        simp
      · rw [dif_neg fun h => h₀ h.1, dif_neg (by simp [h₀]), dif_neg (by simp [h₀]), add_zero]

/-- Changes of length are compatible with restriction along maps of multi-indices. -/
theorem lengthChange_map (hself : ∀ r s i, len r i i le_rfl = len s i i le_rfl)
    {m' : Fin 2 → SimplexCategory} (θ : m' ⟶ m) (p q : GridVertex m') :
    lengthChange (fun r i j h => len ((θ 1).toOrderHom r) ((θ 0).toOrderHom i)
        ((θ 0).toOrderHom j) ((θ 0).toOrderHom.monotone h)) p q =
      lengthChange len (GridVertex.map θ p) (GridVertex.map θ q) := by
  unfold lengthChange
  split_ifs with h h' h'
  · rfl
  · exact absurd ⟨(θ 0).toOrderHom.monotone h.1, (θ 1).toOrderHom.monotone h.2⟩ h'
  · refine (sub_eq_zero.2 ?_).symm
    rcases not_and_or.1 h with e | e
    · obtain e' : GridVertex.map θ p 0 = GridVertex.map θ q 0 :=
        le_antisymm h'.1 ((θ 0).toOrderHom.monotone (le_of_not_ge e))
      simp only [e']
      exact hself _ _ _
    · obtain e' : GridVertex.map θ p 1 = GridVertex.map θ q 1 :=
        le_antisymm h'.2 ((θ 1).toOrderHom.monotone (le_of_not_ge e))
      simp only [e']
  · rfl

end Boxes

/-- The box function of a cell of the walking monad with two modules. -/
def moduleBox {m : Fin 2 → SimplexCategory} (w : MonadModulesCell (m 0).len (m 1).len) :
    boxSubmonoid ℤ m :=
  ⟨lengthChange fun r i j h => (w.len r i j h : ℤ), isBoxFunction_lengthChange _
    (fun r s i => by rw [w.len_self, w.len_self])
    fun r s i j l h h' => by
      have := w.len_add r i j l h h'
      have := w.len_add s i j l h h'
      omega⟩

/-- The box function of a cell of the walking adjunction. -/
def adjunctionBox {m : Fin 2 → SimplexCategory} (w : FreeAdjunctionCell (m 0).len (m 1).len) :
    boxSubmonoid ℤ m :=
  ⟨lengthChange fun r i j h => (w.len r i j h : ℤ), isBoxFunction_lengthChange _
    (fun r s i => by rw [w.len_self, w.len_self])
    fun r s i j l h h' => by
      have := w.len_add r i j l h h'
      have := w.len_add s i j l h h'
      omega⟩

/-- The map out of the walking monad with two modules. -/
def moduleTrans : moduleShape ⟶ space where
  app K := discrete.map (↾fun (w : (moduleCells Set.univ).obj K) =>
    (fun _ => moduleBox (m := (initFunctor 2).obj K.unop) w.1 :
      Fin 1 → boxSubmonoid ℤ ((initFunctor 2).obj K.unop)))
  naturality K K' f := by
    ext Δ w
    refine funext fun _ => Subtype.ext (funext fun p => funext fun q => ?_)
    let v : MonadModulesCell (K.unop 0).len (K.unop 1).len :=
      (show (moduleCells Set.univ).obj K from w).1
    exact lengthChange_map (m := (initFunctor 2).obj K.unop)
      (fun r i j h => (v.len r i j h : ℤ))
      (fun r s i => congrArg Nat.cast ((v.len_self r i).trans (v.len_self s i).symm))
      ((initFunctor 2).map f.unop) p q

/-- The map out of the walking adjunction. -/
def adjunctionTrans : adjunctionShape ⟶ space where
  app K := discrete.map (↾fun (w : adjunctionCells.obj K) =>
    (fun _ => adjunctionBox (m := (initFunctor 2).obj K.unop) w :
      Fin 1 → boxSubmonoid ℤ ((initFunctor 2).obj K.unop)))
  naturality K K' f := by
    ext Δ w
    refine funext fun _ => Subtype.ext (funext fun p => funext fun q => ?_)
    let v : FreeAdjunctionCell (K.unop 0).len (K.unop 1).len := w
    exact lengthChange_map (m := (initFunctor 2).obj K.unop)
      (fun r i j h => (v.len r i j h : ℤ))
      (fun r s i => congrArg Nat.cast ((v.len_self r i).trans (v.len_self s i).symm))
      ((initFunctor 2).map f.unop) p q

/-- The label of a vertex of the space at a square, the change over the whole square. -/
def label {K : (Fin 3 → SimplexCategory)ᵒᵖ} (c : (space.obj K) _⦋0⦌) : ℤ :=
  ((show Fin 1 → boxSubmonoid ℤ ((initFunctor 2).obj K.unop) from c) 0).1
    (GridVertex.low _) (GridVertex.high _)

/-- The label of the image of a cell of the walking modules is the change of length of its whole
word. -/
theorem label_moduleTrans (K : (Fin 3 → SimplexCategory)ᵒᵖ)
    (w : (moduleCells Set.univ).obj K) :
    label ((moduleTrans.app K).app (op ⦋0⦌) w) =
      (w.1.len (Fin.last _) 0 (Fin.last _) (Fin.zero_le _) : ℤ) -
        w.1.len 0 0 (Fin.last _) (Fin.zero_le _) := by
  change lengthChange (m := (initFunctor 2).obj K.unop) (fun r i j h => (w.1.len r i j h : ℤ))
    (GridVertex.low _) (GridVertex.high _) = _
  exact dif_pos ⟨Fin.zero_le _, Fin.zero_le _⟩

/-- The label of the image of a cell of the walking adjunction is the change of length of its
whole word. -/
theorem label_adjunctionTrans (K : (Fin 3 → SimplexCategory)ᵒᵖ) (w : adjunctionCells.obj K) :
    label ((adjunctionTrans.app K).app (op ⦋0⦌) w) =
      (w.len (Fin.last _) 0 (Fin.last _) (Fin.zero_le _) : ℤ) -
        w.len 0 0 (Fin.last _) (Fin.zero_le _) := by
  change lengthChange (m := (initFunctor 2).obj K.unop) (fun r i j h => (w.len r i j h : ℤ))
    (GridVertex.low _) (GridVertex.high _) = _
  exact dif_pos ⟨Fin.zero_le _, Fin.zero_le _⟩

/-- The map out of the walking monad with two modules restricts to that of the adjunction on
the monad. -/
theorem monad_comp_moduleTrans :
    moduleSubShapeIncl (Set.subset_univ {1}) ≫ moduleTrans = monadToAdjunction ≫ adjunctionTrans :=
  rfl

/-- Vertices in one path component have the same label. -/
theorem label_eq_of_π₀_eq {K : (Fin 3 → SimplexCategory)ᵒᵖ} {c c' : (space.obj K) _⦋0⦌}
    (h : SSet.π₀.mk c = SSet.π₀.mk c') : label c = label c' :=
  congrArg label
    (congrArg (π₀DiscreteEquiv (Fin 1 → boxSubmonoid ℤ ((initFunctor 2).obj K.unop))) h)

/-- Where one of the first two indices is `0` there is one cell. -/
theorem eq_of_len_eq_zero {m : ℕ} {K : (Fin 3 → SimplexCategory)ᵒᵖ} (i : Fin 2)
    (h : ((initFunctor 2).obj K.unop i).len = 0) (c c' : ((gamma.obj m).obj K) _⦋0⦌) : c = c' :=
  funext fun j => (boxSubmonoid.eq_zero_of_len_eq_zero h
    ((show Fin m → boxSubmonoid ℤ ((initFunctor 2).obj K.unop) from c) j)).trans
      (boxSubmonoid.eq_zero_of_len_eq_zero h
        ((show Fin m → boxSubmonoid ℤ ((initFunctor 2).obj K.unop) from c') j)).symm

/-- The 3-category has one object. -/
theorem subsingleton_obj : Subsingleton space.Obj :=
  ⟨fun c c' => eq_of_len_eq_zero (m := 1) 0 rfl c c'⟩

/-- The fold map adds labels. -/
theorem label_fold {K : (Fin 3 → SimplexCategory)ᵒᵖ} (c : ((gamma.obj (2 : ℕ)).obj K) _⦋0⦌) :
    label (((gamma.map TensorCat.foldMorphism).app K).app (op ⦋0⦌) c) =
      label (((gamma.map (SegalGamma.segalMorphism 2 0)).app K).app (op ⦋0⦌) c) +
        label (((gamma.map (SegalGamma.segalMorphism 2 1)).app K).app (op ⦋0⦌) c) := by
  let x : Fin 2 → boxSubmonoid ℤ ((initFunctor 2).obj K.unop) := c
  have hs : ∀ β, ((gamma.map (SegalGamma.segalMorphism 2 β)).app K).app (op ⦋0⦌) c =
      fun _ => x β := fun β => funext (gammaPush_segalMorphism 2 β x)
  have hf : ((gamma.map TensorCat.foldMorphism).app K).app (op ⦋0⦌) c =
      fun _ => x 0 + x 1 := funext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    change gammaPush _ x 0 = _
    simp [gammaPush, Fin.sum_univ_two, TensorCat.foldMorphism]
  rw [hs, hs, hf]
  rfl

end FurtherTheory.GappedBoundary.WordLength
