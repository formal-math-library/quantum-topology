import Canon.HigherCat.Duals
import Canon.Lemmas.HigherCat.BaseChange
import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.Lemmas.HigherCat.GammaPartition
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal
import Canon.Lemmas.HigherCat.UnderlyingSegalTwo

/-!
# The bar construction of a symmetric monoidal fold Segal space is a fold Segal space

Let `B` be a symmetric monoidal n-fold Segal space, a functor out of Segal's category `Γ`,
whose levels are Kan complexes. Its bar construction `HigherCat.deloopingSpace B`, the
(n+1)-uple simplicial space with levels `B⟨l⟩_κ`, is an (n+1)-fold Segal space. In the new
direction the Segal squares are squares over the weakly contractible space `B⟨0⟩_κ`, so they
are homotopy pullback squares as soon as `B⟨m + l⟩_κ` is the product of `B⟨m⟩_κ` and `B⟨l⟩_κ`
up to weak homotopy equivalence, which holds because the two interval inclusions split `⟨m + l⟩`
into `⟨m⟩` and `⟨l⟩`. In the other directions the conditions are those of the values of `B`.

## Main results

* `HigherCat.IsHomotopyPullback.of_isWeakEquivalence_lift_tensor`: over a weakly contractible
  base, a square whose corner is the product of its sides is a homotopy pullback square.
* `HigherCat.ofSimplex_map_subinterval_comp_segalMorphism`: Segal's functor sends interval
  inclusions to maps that split off the corresponding Segal morphisms.
* `HigherCat.IsSymmetricMonoidal.isSegalSpace_ofSimplex_comp_evaluation`: the Segal condition
  in the new direction.
* `HigherCat.isNFoldSegal_joinFirst`: a simplicial object in n-fold Segal spaces that is a Segal
  space in every level and essentially constant at `0` is an (n+1)-fold Segal space.
* `HigherCat.IsSymmetricMonoidal.isNFoldSegal_deloopingSpace`: the bar construction is an
  (n+1)-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

/-! ### Squares over a weakly contractible base -/

section Product

variable {W X Y Z : SSet.{u}}

/-- Over a weakly contractible base, the homotopy fibre product is the product up to weak
homotopy equivalence: for maps `f` and `g` of Kan complexes into a Kan complex whose map to the
point is a weak homotopy equivalence, the map from the homotopy fibre product of `f` and `g` to
the product of their sources, which forgets the path, is a weak homotopy equivalence. -/
theorem isWeakEquivalence_lift_hoPullback_fst_snd [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] (hZ : IsWeakEquivalence (toUnit Z)) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsWeakEquivalence (lift (hoPullback.fst f g) (hoPullback.snd f g)) := by
  have : SSet.KanComplex (𝟙_ SSet.{u}) := kanComplex_of_isTerminal isTerminalTensorUnit
  have h₁ := isWeakEquivalence_hoPullback_map_base hZ (f := f) (g := g) (f' := f ≫ toUnit Z)
    (g' := g ≫ toUnit Z) (Category.id_comp _).symm (Category.id_comp _).symm
  have e : lift (hoPullback.fst f g) (hoPullback.snd f g) =
      hoPullback.map (f := f) (g := g) (f' := f ≫ toUnit Z) (g' := g ≫ toUnit Z) (𝟙 X) (𝟙 Y)
          (toUnit Z) (Category.id_comp _).symm (Category.id_comp _).symm ≫
        (hoPullbackIsoTensor isTerminalTensorUnit (f ≫ toUnit Z) (g ≫ toUnit Z)).hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc]
      exact ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        ((hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _))).symm
    · rw [lift_snd, Category.assoc]
      exact ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
        ((hoPullback.map_snd _ _ _ _ _).trans (Category.comp_id _))).symm
  rw [e]
  exact h₁.comp (isWeakEquivalence_of_isIso _)

/-- A commuting square of Kan complexes over a weakly contractible base is a homotopy pullback
square as soon as the map from its corner to the product of its two sides is a weak homotopy
equivalence. -/
theorem IsHomotopyPullback.of_isWeakEquivalence_lift_tensor [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] (hZ : IsWeakEquivalence (toUnit Z)) {a : W ⟶ X}
    {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (w : a ≫ f = b ≫ g)
    (h : IsWeakEquivalence (lift a b)) : IsHomotopyPullback a b f g := by
  refine .of_isWeakEquivalence_lift w
    (IsWeakEquivalence.of_comp_right (isWeakEquivalence_lift_hoPullback_fst_snd hZ f g) ?_)
  have e : hoPullback.lift w ≫ lift (hoPullback.fst f g) (hoPullback.snd f g) = lift a b := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_fst, hoPullback.lift_fst]
    · rw [Category.assoc, lift_snd, lift_snd, hoPullback.lift_snd]
  rwa [e]

/-- A map into a product of two simplicial sets indexed by the truth values is a weak homotopy
equivalence only if the map into their binary product with the same two components is. -/
theorem isWeakEquivalence_lift_of_pi_lift_bool (F : Bool → SSet.{u}) (φ : ∀ b, W ⟶ F b)
    (h : IsWeakEquivalence (Pi.lift φ)) : IsWeakEquivalence (lift (φ false) (φ true)) := by
  have hiso : IsIso (lift (Pi.π F false) (Pi.π F true)) :=
    ⟨Pi.lift fun b => match b with
        | false => fst _ _
        | true => snd _ _,
      Limits.Pi.hom_ext _ _ fun b => by
        cases b
        · simp
        · simp,
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)⟩
  have e : lift (φ false) (φ true) = Pi.lift φ ≫ lift (Pi.π F false) (Pi.π F true) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [e]
  exact h.comp (isWeakEquivalence_of_isIso _)

end Product

/-! ### Segal's functor on interval inclusions -/

/-- For the inclusion of the interval of `l` steps starting at the vertex `j` of `⦋N⦌`, the
induced pointed map sends an element `s` of `⟨N⟩` to the element `α + 1` of `⟨l⟩` exactly when
`s` is `j + α + 1`. -/
theorem cutIndex_subinterval_val_eq_iff {N : ℕ} (j l : ℕ) (hjl : j + l ≤ N) (α : Fin l)
    (s : Fin (N + 1)) :
    ((cutIndex (SimplexCategory.subinterval (n := N) j l hjl).toOrderHom s : Fin (l + 1)) : ℕ) =
        α + 1 ↔ (s : ℕ) = j + α + 1 := by
  let f : Fin (l + 1) →o Fin (N + 1) := (SimplexCategory.subinterval (n := N) j l hjl).toOrderHom
  have hf : ∀ i : Fin (l + 1), ((f i : Fin (N + 1)) : ℕ) = i + j := fun i => rfl
  set c := (Finset.univ.filter fun i => f i < s).card with hc
  have hc1 : c ≤ l + 1 := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (l + 1))) fun i => f i < s
  have key : ∀ i : Fin (l + 1), (i : ℕ) + j < s ↔ (i : ℕ) < c := fun i => by
    rw [← lt_iff_val_lt_card f s i, Fin.lt_def, hf]
  have hcut : ((cutIndex f s : Fin (l + 1)) : ℕ) = c % (l + 1) := rfl
  show ((cutIndex f s : Fin (l + 1)) : ℕ) = α + 1 ↔ (s : ℕ) = j + α + 1
  rw [hcut]
  have h1 := key ⟨α, by omega⟩
  have h2 := key ⟨α + 1, by omega⟩
  simp only at h1 h2
  constructor
  · intro h
    have hc2 : c = α + 1 := by
      rcases Nat.lt_or_ge c (l + 1) with h' | h'
      · rwa [Nat.mod_eq_of_lt h'] at h
      · have : c = l + 1 := le_antisymm hc1 h'
        rw [this, Nat.mod_self] at h
        omega
    omega
  · intro h
    have hc2 : c = α + 1 := by omega
    rw [hc2, Nat.mod_eq_of_lt (by omega)]

/-- The pointed map that Segal's functor assigns to the inclusion of the interval of `l` steps
starting at the vertex `j` of `⦋N⦌` sends the step `j + α + 1` of `⦋N⦌` to the step `α + 1` of
`⦋l⦌` and every other step to the base point: followed by the Segal morphism `γ_α` of `⟨l⟩`, it
is the Segal morphism `γ_{j + α}` of `⟨N⟩`. -/
theorem ofSimplex_map_subinterval_comp_segalMorphism {N : ℕ} (j l : ℕ) (hjl : j + l ≤ N)
    (α : Fin l) :
    SegalGamma.ofSimplex.map (SimplexCategory.subinterval (n := N) j l hjl).op ≫
        SegalGamma.segalMorphism l α =
      SegalGamma.segalMorphism N ⟨j + α, by omega⟩ := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext s
  have key : ∀ s : Fin (N + 1),
      (if ((cutIndex (SimplexCategory.subinterval (n := N) j l hjl).toOrderHom s :
          Fin (l + 1)) : ℕ) = α.succ.val then (1 : Fin 2) else 0) =
        if (s : ℕ) = (Fin.succ (⟨j + α, by omega⟩ : Fin N)).val then (1 : Fin 2) else 0 := by
    intro s
    have hiff := cutIndex_subinterval_val_eq_iff j l hjl α s
    by_cases h : (s : ℕ) = j + α + 1
    · exact (if_pos (hiff.2 h)).trans (if_pos h).symm
    · exact (if_neg fun h' => h (hiff.1 h')).trans (if_neg h).symm
  exact key s

/-- The bijection from the disjoint union of `{0, …, m - 1}` and `{0, …, l - 1}`, indexed by
the truth values, to `{0, …, m + l - 1}`: the first set is put in front of the second. -/
def sigmaBoolFinEquiv (m l : ℕ) : (Σ b : Bool, Fin (cond b l m)) ≃ Fin (m + l) :=
  ({ toFun := fun x => match x with
        | ⟨false, α⟩ => Sum.inl α
        | ⟨true, α⟩ => Sum.inr α
     invFun := Sum.elim (fun α => ⟨false, α⟩) (fun α => ⟨true, α⟩)
     left_inv := by rintro ⟨_ | _, α⟩ <;> rfl
     right_inv := by rintro (α | α) <;> rfl } :
    (Σ b : Bool, Fin (cond b l m)) ≃ Fin m ⊕ Fin l).trans finSumFinEquiv

/-- The bijection puts the first set at the places `0, …, m - 1`. -/
theorem sigmaBoolFinEquiv_false (m l : ℕ) (α : Fin m) :
    sigmaBoolFinEquiv m l ⟨false, α⟩ = ⟨0 + α, by omega⟩ :=
  Fin.ext (Nat.zero_add _).symm

/-- The bijection puts the second set at the places `m, …, m + l - 1`. -/
theorem sigmaBoolFinEquiv_true (m l : ℕ) (α : Fin l) :
    sigmaBoolFinEquiv m l ⟨true, α⟩ = ⟨m + α, by omega⟩ :=
  rfl

/-! ### The Segal condition in the new direction -/

section Segal

variable {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The value at `⟨0⟩` of a symmetric monoidal n-fold Segal space is weakly contractible in
every level: its map to the point is a weak homotopy equivalence. -/
theorem IsSymmetricMonoidal.isWeakEquivalence_toUnit_obj_zero (hB : IsSymmetricMonoidal B)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((B.obj (0 : ℕ)).obj K)) := by
  have h := hB.2 0 K
  have hiso : IsIso (toUnit (∏ᶜ fun _ : Fin 0 => (B.obj (1 : ℕ)).obj K)) :=
    ⟨Pi.lift fun i => i.elim0, Limits.Pi.hom_ext _ _ fun i => i.elim0, toUnit_unique _ _⟩
  rw [toUnit_unique (toUnit ((B.obj (0 : ℕ)).obj K))
    (Pi.lift (fun β : Fin 0 => (B.map (SegalGamma.segalMorphism 0 β)).app K) ≫ toUnit _)]
  exact h.comp (isWeakEquivalence_of_isIso _)

/-- The value at `⟨0⟩` of a symmetric monoidal n-fold Segal space is essentially constant: all
its levels are weakly contractible. -/
theorem IsSymmetricMonoidal.isEssentiallyConstant_obj_zero (hB : IsSymmetricMonoidal B) :
    IsEssentiallyConstant (B.obj (0 : ℕ)) := fun k => by
  refine IsWeakEquivalence.of_comp_right (hB.isWeakEquivalence_toUnit_obj_zero (op k)) ?_
  rw [toUnit_unique ((B.obj (0 : ℕ)).map (toZero k).op ≫ toUnit _) (toUnit _)]
  exact hB.isWeakEquivalence_toUnit_obj_zero _

/-- The bar construction of a symmetric monoidal n-fold Segal space `B` with Kan levels
satisfies the Segal condition in its new direction: for every multi-index `κ`, the simplicial
space with levels `B⟨l⟩_κ`, obtained by restricting `B` along Segal's functor, is a Segal
space. Its level `0` is weakly contractible and its level `m + l` is the product of the levels
`m` and `l` up to weak homotopy equivalence. -/
theorem IsSymmetricMonoidal.isSegalSpace_ofSimplex_comp_evaluation (hB : IsSymmetricMonoidal B)
    (kB : ∀ (m : SegalGamma) K, SSet.KanComplex ((B.obj m).obj K))
    (κ : Fin n → SimplexCategory) :
    IsSegalSpace ((SegalGamma.ofSimplex ⋙ B) ⋙ (evaluation _ _).obj (op κ)) := by
  refine ⟨fun l => kB _ _, fun m l => ?_⟩
  have k₁ : SSet.KanComplex
      (((SegalGamma.ofSimplex ⋙ B) ⋙ (evaluation _ _).obj (op κ)) _⦋m⦌) := kB _ _
  have k₂ : SSet.KanComplex
      (((SegalGamma.ofSimplex ⋙ B) ⋙ (evaluation _ _).obj (op κ)) _⦋l⦌) := kB _ _
  have k₀ : SSet.KanComplex
      (((SegalGamma.ofSimplex ⋙ B) ⋙ (evaluation _ _).obj (op κ)) _⦋0⦌) := kB _ _
  refine IsHomotopyPullback.of_isWeakEquivalence_lift_tensor
    (hB.isWeakEquivalence_toUnit_obj_zero (op κ)) (map_subinterval_comp_map_const _ m l) ?_
  let φ : ∀ b : Bool, @Quiver.Hom SegalGamma _ ((m + l : ℕ)) ((cond b l m : ℕ)) := fun b =>
    match b with
    | false =>
      SegalGamma.ofSimplex.map (SimplexCategory.subinterval (n := m + l) 0 m (by omega)).op
    | true => SegalGamma.ofSimplex.map (SimplexCategory.subinterval (n := m + l) m l le_rfl).op
  have hφ : ∀ b γ, φ b ≫ SegalGamma.segalMorphism (cond b l m) γ =
      SegalGamma.segalMorphism (m + l) (sigmaBoolFinEquiv m l ⟨b, γ⟩) := by
    rintro (_ | _) γ
    · exact (ofSimplex_map_subinterval_comp_segalMorphism 0 m _ γ).trans
        (congrArg _ (sigmaBoolFinEquiv_false m l γ).symm)
    · exact (ofSimplex_map_subinterval_comp_segalMorphism m l _ γ).trans
        (congrArg _ (sigmaBoolFinEquiv_true m l γ).symm)
  exact isWeakEquivalence_lift_of_pi_lift_bool
    (fun b => (B.obj ((cond b l m : ℕ) : SegalGamma)).obj (op κ))
    (fun b => (B.map (φ b)).app (op κ))
    (hB.isWeakEquivalence_pi_lift_map_app kB (fun b => cond b l m) φ (sigmaBoolFinEquiv m l) hφ
      (op κ))

end Segal

/-! ### The bar construction is a fold Segal space -/

section Fold

variable {n : ℕ}

/-- Let `V` be a simplicial object in n-uple simplicial spaces all of whose levels are n-fold
Segal spaces, such that `V_0` is essentially constant and, for every multi-index `κ`, the
simplicial space with levels `(V_l)_κ` is a Segal space. Then the (n+1)-uple simplicial space
with levels `(V_l)_κ` is an (n+1)-fold Segal space. -/
theorem isNFoldSegal_joinFirst (V : SimplicialObject (NUpleSimplicialSpace.{u} n))
    (h₁ : ∀ κ : Fin n → SimplexCategory, IsSegalSpace (V ⋙ (evaluation _ _).obj (op κ)))
    (h₂ : ∀ a : SimplexCategory, IsNFoldSegal (V.obj (op a)))
    (h₃ : IsEssentiallyConstant (V.obj (op ⦋0⦌))) : IsNFoldSegal ((joinFirst n).obj V) := by
  refine ⟨fun i K => ?_, fun i K => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact isSegalSpace_slice_zero_joinFirst V K (h₁ _)
    · exact isSegalSpace_slice_succ_joinFirst V j K ((h₂ _).1 j _)
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact isEssentiallyConstant_freezeFunctor_zero_joinFirst V K h₃
    · exact isEssentiallyConstant_freezeFunctor_succ_joinFirst V j K ((h₂ _).2 j _)

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The bar construction of a functor out of `Γ` is its restriction along Segal's functor, with
the simplicial index put in front. -/
theorem deloopingSpace_eq_joinFirst (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    deloopingSpace B = (joinFirst n).obj (SegalGamma.ofSimplex ⋙ B) :=
  rfl

/-- The bar construction of a symmetric monoidal n-fold Segal space whose levels are Kan
complexes is an (n+1)-fold Segal space. -/
theorem IsSymmetricMonoidal.isNFoldSegal_deloopingSpace (hB : IsSymmetricMonoidal B)
    (kB : ∀ (m : SegalGamma) K, SSet.KanComplex ((B.obj m).obj K)) :
    IsNFoldSegal (deloopingSpace B) :=
  isNFoldSegal_joinFirst (SegalGamma.ofSimplex ⋙ B)
    (hB.isSegalSpace_ofSimplex_comp_evaluation kB) (fun _ => hB.1 _)
    hB.isEssentiallyConstant_obj_zero

end Fold

end HigherCat
