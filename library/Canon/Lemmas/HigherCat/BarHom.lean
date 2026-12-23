import Canon.HigherCat.ArrowSpace
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.SegalSpaceIso

/-!
# The spaces of arrows of the bar construction

A labelling of a grid of shape `(1, K)` by elements of a commutative monoid `A` is a labelling of
the grid of shape `K`: the multi-simplices of the (n+1)-fold bar construction with first index
`1` are those of the n-fold bar construction. As the bar construction has a single object, this
identifies its space of arrows, in every level and compatibly with all simplicial operators,
with the n-fold bar construction: the space of arrows of the (n+1)-fold delooping of `A` is the
n-fold delooping of `A`.

## Main definitions and results

* `HigherCat.barSet.suspEquiv A K`: the bijection between the labellings of the grids of shapes
  `(1, K)` and `K`.
* `HigherCat.barHomIso A x y`: the isomorphism between the space of arrows of the (n+1)-fold bar
  construction and the n-fold bar construction.
* `HigherCat.bar_homSpace_isNFoldSegal`: the space of arrows is an n-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {n : ℕ} (A : Type u) [AddCommMonoid A]

/-- A grid vertex of shape `(1, K)` from one of the two vertices of the first direction and a
grid vertex of shape `K`. -/
def GridVertex.cons (K : Fin n → SimplexCategory) (a : Fin 2) (p : GridVertex K) :
    GridVertex ((consFunctor n).obj (⦋1⦌, K)) :=
  Fin.cons (α := fun i => Fin (((consFunctor n).obj (⦋1⦌, K) i).len + 1)) a p

/-- The grid vertex of shape `K` under a grid vertex of shape `(1, K)`. -/
def GridVertex.tail (K : Fin n → SimplexCategory)
    (P : GridVertex ((consFunctor n).obj (⦋1⦌, K))) : GridVertex K :=
  fun j => P j.succ

variable {A} in
/-- The first coordinate of a grid vertex of shape `(1, K)`, one of the two vertices of the
first direction. -/
def GridVertex.head (K : Fin n → SimplexCategory)
    (P : GridVertex ((consFunctor n).obj (⦋1⦌, K))) : Fin 2 :=
  P 0

theorem GridVertex.tail_cons (K : Fin n → SimplexCategory) (a : Fin 2) (p : GridVertex K) :
    GridVertex.tail K (GridVertex.cons K a p) = p :=
  rfl

theorem GridVertex.head_cons (K : Fin n → SimplexCategory) (a : Fin 2) (p : GridVertex K) :
    GridVertex.head K (GridVertex.cons K a p) = a :=
  rfl

theorem GridVertex.cons_head_tail (K : Fin n → SimplexCategory)
    (P : GridVertex ((consFunctor n).obj (⦋1⦌, K))) :
    GridVertex.cons K (GridVertex.head K P) (GridVertex.tail K P) = P :=
  Fin.cons_self_tail (α := fun i => Fin (((consFunctor n).obj (⦋1⦌, K) i).len + 1)) P

theorem GridVertex.cons_update (K : Fin n → SimplexCategory) (a : Fin 2) (p : GridVertex K)
    (i : Fin n) (y : Fin ((K i).len + 1)) :
    Function.update (GridVertex.cons K a p) i.succ y =
      GridVertex.cons K a (Function.update p i y) :=
  (Fin.cons_update (α := fun i => Fin (((consFunctor n).obj (⦋1⦌, K) i).len + 1)) a p i y).symm

theorem GridVertex.tail_update_succ (K : Fin n → SimplexCategory)
    (P : GridVertex ((consFunctor n).obj (⦋1⦌, K))) (i : Fin n) (y : Fin ((K i).len + 1)) :
    GridVertex.tail K (Function.update P i.succ y) = Function.update (GridVertex.tail K P) i y :=
  Fin.tail_update_succ (α := fun i => Fin (((consFunctor n).obj (⦋1⦌, K) i).len + 1)) P i y

theorem GridVertex.head_update_succ (K : Fin n → SimplexCategory)
    (P : GridVertex ((consFunctor n).obj (⦋1⦌, K))) (i : Fin n) (y : Fin ((K i).len + 1)) :
    GridVertex.head K (Function.update P i.succ y) = GridVertex.head K P :=
  Function.update_of_ne (Fin.succ_ne_zero i).symm _ _

theorem GridVertex.tail_update_zero (K : Fin n → SimplexCategory)
    (P : GridVertex ((consFunctor n).obj (⦋1⦌, K))) (y : Fin 2) :
    GridVertex.tail K (Function.update P 0 y) = GridVertex.tail K P :=
  Fin.tail_update_zero (α := fun i => Fin (((consFunctor n).obj (⦋1⦌, K) i).len + 1)) P y

theorem GridVertex.head_update_zero (K : Fin n → SimplexCategory)
    (P : GridVertex ((consFunctor n).obj (⦋1⦌, K))) (y : Fin 2) :
    GridVertex.head K (Function.update P 0 y) = y :=
  Function.update_self _ _ _

variable {A} in
/-- A step of the interval `{0, 1}` from `a` to `b` through `y` is made in exactly one of its two
halves. -/
theorem ite_lt_eq_add (a b y : Fin 2) (ha : a ≤ y) (hb : y ≤ b) (c : A) :
    (if a < b then c else 0) = (if a < y then c else 0) + if y < b then c else 0 := by
  by_cases h₁ : a < y
  · have h₂ : ¬ y < b := by
      intro h₂
      have := b.2
      have h₁' : (a : ℕ) < y := h₁
      have h₂' : (y : ℕ) < b := h₂
      omega
    rw [if_pos h₁, if_neg h₂, if_pos (lt_of_lt_of_le h₁ hb), add_zero]
  · by_cases h₂ : y < b
    · rw [if_neg h₁, if_pos h₂, if_pos (lt_of_le_of_lt ha h₂), zero_add]
    · rw [if_neg h₁, if_neg h₂, if_neg fun h₃ => h₁ (lt_of_lt_of_le h₃ (not_lt.1 h₂)), add_zero]

variable {A} in
/-- A box function on the grid of shape `(1, K)` restricts to a box function on the grid of
shape `K`, its values on the boxes that span the single step of the first direction. -/
theorem IsBoxFunction.tail (K : Fin n → SimplexCategory)
    {f : GridVertex ((consFunctor n).obj (⦋1⦌, K)) →
      GridVertex ((consFunctor n).obj (⦋1⦌, K)) → A} (hf : IsBoxFunction A f) :
    IsBoxFunction A fun p q : GridVertex K =>
      f (GridVertex.cons K 0 p) (GridVertex.cons K 1 q) := by
  refine ⟨fun p q ⟨i, hi⟩ => hf.1 _ _ ⟨i.succ, hi⟩, fun i p q y hp hq => ?_⟩
  have h := hf.2 i.succ (GridVertex.cons K 0 p) (GridVertex.cons K 1 q) y hp hq
  rw [GridVertex.cons_update, GridVertex.cons_update] at h
  exact h

variable {A} in
/-- A box function on the grid of shape `K` extends to a box function on the grid of shape
`(1, K)`, which vanishes on the boxes that do not span the single step of the first direction. -/
theorem IsBoxFunction.cons (K : Fin n → SimplexCategory)
    {g : GridVertex K → GridVertex K → A} (hg : IsBoxFunction A g) :
    IsBoxFunction A fun P Q : GridVertex ((consFunctor n).obj (⦋1⦌, K)) =>
      if GridVertex.head K P < GridVertex.head K Q then
        g (GridVertex.tail K P) (GridVertex.tail K Q) else 0 := by
  refine ⟨fun P Q ⟨i, hi⟩ => ?_, fun i P Q y hP hQ => ?_⟩
  · refine Fin.cases (fun hi => ?_) (fun j hi => ?_) i hi
    · exact if_neg (not_lt.2 hi)
    · beta_reduce
      split
      · exact hg.1 _ _ ⟨j, hi⟩
      · rfl
  · revert y hP hQ
    refine Fin.cases (fun y hP hQ => ?_) (fun j y hP hQ => ?_) i
    · beta_reduce
      rw [GridVertex.tail_update_zero K Q y, GridVertex.tail_update_zero K P y,
        GridVertex.head_update_zero K Q y, GridVertex.head_update_zero K P y]
      exact ite_lt_eq_add (GridVertex.head K P) (GridVertex.head K Q) y hP hQ _
    · beta_reduce
      rw [GridVertex.tail_update_succ K Q j y, GridVertex.tail_update_succ K P j y,
        GridVertex.head_update_succ K Q j y, GridVertex.head_update_succ K P j y]
      split
      · exact hg.2 j _ _ y hP hQ
      · exact (add_zero 0).symm

/-- The bijection between the labellings of the grid of shape `(1, K)` and those of the grid of
shape `K`: a box function on the grid `(1, K)` is determined by its values on the boxes that
span the single step of the first direction. -/
def barSet.suspEquiv (K : Fin n → SimplexCategory) :
    (barSet (n + 1) A).obj (op ((consFunctor n).obj (⦋1⦌, K))) ≃ (barSet n A).obj (op K) where
  toFun f := ⟨_, IsBoxFunction.tail K f.2⟩
  invFun g := ⟨_, IsBoxFunction.cons K g.2⟩
  left_inv f := by
    apply Subtype.ext
    funext P Q
    show (if GridVertex.head K P < GridVertex.head K Q then
      f.1 (GridVertex.cons K 0 (GridVertex.tail K P)) (GridVertex.cons K 1 (GridVertex.tail K Q))
      else 0) = f.1 P Q
    split
    · rename_i h
      have hQ2 := (GridVertex.head K Q).2
      have h' : (GridVertex.head K P : ℕ) < GridVertex.head K Q := h
      have hP0 : GridVertex.head K P = 0 := Fin.ext (by
        show (GridVertex.head K P : ℕ) = 0
        omega)
      have hQ1 : GridVertex.head K Q = 1 := Fin.ext (by
        show (GridVertex.head K Q : ℕ) = 1
        omega)
      rw [← hP0, ← hQ1, GridVertex.cons_head_tail, GridVertex.cons_head_tail]
    · rename_i h
      exact (f.2.1 P Q ⟨0, not_lt.1 h⟩).symm
  right_inv g := by
    apply Subtype.ext
    funext p q
    show (if GridVertex.head K (GridVertex.cons K 0 p) < GridVertex.head K (GridVertex.cons K 1 q)
      then g.1 (GridVertex.tail K (GridVertex.cons K 0 p))
        (GridVertex.tail K (GridVertex.cons K 1 q)) else 0) = g.1 p q
    rw [GridVertex.head_cons, GridVertex.head_cons, GridVertex.tail_cons, GridVertex.tail_cons]
    exact if_pos (by decide)

/-- Substituting along a morphism of the form `(𝟙, θ)` acts on the tail of a grid vertex of
shape `(1, K)`. -/
theorem GridVertex.map_cons {K K' : Fin n → SimplexCategory} (θ : K' ⟶ K) (a : Fin 2)
    (p : GridVertex K') :
    GridVertex.map ((consFunctor n).map ((𝟙 ⦋1⦌, θ) :
        ((⦋1⦌, K') : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, K)))
      (GridVertex.cons K' a p) = GridVertex.cons K a (GridVertex.map θ p) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

/-- The bijection between the labellings of the grids of shapes `(1, K)` and `K` is compatible
with the simplicial operators in `K`. -/
theorem barSet.suspEquiv_map {K K' : Fin n → SimplexCategory} (θ : K' ⟶ K)
    (e : (barSet (n + 1) A).obj (op ((consFunctor n).obj (⦋1⦌, K)))) :
    barSet.suspEquiv A K' ((barSet (n + 1) A).map ((consFunctor n).map ((𝟙 ⦋1⦌, θ) :
        ((⦋1⦌, K') : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, K))).op e) =
      (barSet n A).map θ.op (barSet.suspEquiv A K e) := by
  apply Subtype.ext
  funext p q
  exact congrArg₂ e.1 (GridVertex.map_cons θ 0 p) (GridVertex.map_cons θ 1 q)

/-! ### The space of arrows -/

section Hom

open NUpleSimplicialSpace

variable (x y : (bar (n + 1) A).Obj)

/-- The map sending the labellings of the grid of shape `(1, K)` to their restrictions to the two
ends of the first direction, between discrete simplicial sets: the map whose homotopy fibres
are the levels of the space of arrows of the bar construction. -/
noncomputable abbrev barEndsMap (K : (Fin n → SimplexCategory)ᵒᵖ) :
    discrete.obj ((barSet (n + 1) A).obj (op ((consFunctor n).obj (⦋1⦌, K.unop)))) ⟶
      discrete.obj ((barSet (n + 1) A).obj (op ((consFunctor n).obj (⦋0⦌, K.unop)))) ⊗
        discrete.obj ((barSet (n + 1) A).obj (op ((consFunctor n).obj (⦋0⦌, K.unop)))) :=
  (lift ((bar (n + 1) A).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    ((bar (n + 1) A).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K

/-- The map from the point picking the degenerate images of two objects in the level `K`. -/
noncomputable abbrev barEndsPoint (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Δ[0] ⟶ discrete.obj ((barSet (n + 1) A).obj (op ((consFunctor n).obj (⦋0⦌, K.unop)))) ⊗
      discrete.obj ((barSet (n + 1) A).obj (op ((consFunctor n).obj (⦋0⦌, K.unop)))) :=
  (lift ((bar (n + 1) A).objPoint x) ((bar (n + 1) A).objPoint y)).app K

/-- Every labelling of the grid of shape `(1, K)` lies in the fibre of the restriction to the two
ends, as the grids of shape `(0, K)` carry a single labelling; so the fibre is the set of
labellings of the grid of shape `K`. -/
noncomputable def barFibreEquiv (K : (Fin n → SimplexCategory)ᵒᵖ) :
    discreteFibre (barEndsMap A K) (barEndsPoint A x y K) ≃ (barSet n A).obj K :=
  (Equiv.subtypeUnivEquiv fun e => by
    have hs : Subsingleton ((barSet (n + 1) A).obj (op ((consFunctor n).obj (⦋0⦌, K.unop)))) :=
      ⟨fun a b => (barSet.eq_zero_of_len_eq_zero (i := 0) rfl a).trans
        (barSet.eq_zero_of_len_eq_zero (i := 0) rfl b).symm⟩
    exact Prod.ext (hs.elim _ _) (hs.elim _ _)).trans (barSet.suspEquiv A K.unop)

/-- The isomorphism between the level `K` of the space of arrows of the (n+1)-fold bar
construction and the level `K` of the n-fold bar construction. -/
noncomputable def barHomLevelIso (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((bar (n + 1) A).homSpace x y).obj K ≅ (bar n A).obj K :=
  discreteFibreIso (discreteSpace.hasConstantPaths₂ _ _) (barEndsMap A K)
      (barEndsPoint A x y K) ≪≫
    discrete.mapIso (Equiv.toIso (barFibreEquiv A x y K))

/-- On vertices the isomorphism of levels sends an arrow to the labelling of the grid of shape
`K` that corresponds to the labelling of the grid `(1, K)` under it. -/
theorem barHomLevelIso_hom_app (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((bar (n + 1) A).homSpace x y).obj K) _⦋0⦌) :
    (barHomLevelIso A x y K).hom.app (op ⦋0⦌) p =
      barSet.suspEquiv A K.unop
        ((hoPullback.fst (barEndsMap A K) (barEndsPoint A x y K)).app (op ⦋0⦌) p) :=
  congrArg (barSet.suspEquiv A K.unop)
    (discreteFibre.proj_app_val (barEndsMap A K) (barEndsPoint A x y K)
      (discreteSpace.hasConstantPaths₂ _ _) p)

/-- The space of arrows between two objects of the (n+1)-fold bar construction of a commutative
monoid is the n-fold bar construction: in every level, and compatibly with all the simplicial
operators. -/
noncomputable def barHomIso : (bar (n + 1) A).homSpace x y ≅ bar n A :=
  NatIso.ofComponents (barHomLevelIso A x y) (fun {K K'} φ => by
    apply discrete_hom_ext
    intro p
    have h₁ : ((bar (n + 1) A).homSpace x y).map φ ≫ hoPullback.fst (barEndsMap A K')
        (barEndsPoint A x y K') =
        hoPullback.fst (barEndsMap A K) (barEndsPoint A x y K) ≫
          ((bar (n + 1) A).curry _⦋1⦌).map φ :=
      hoPullback.map_fst _ _ _ (NatTrans.naturality _ φ).symm (NatTrans.naturality _ φ).symm
    have h₂ := congrArg (fun ψ : hoPullback (barEndsMap A K) (barEndsPoint A x y K) ⟶
      ((bar (n + 1) A).curry _⦋1⦌).obj K' => ψ.app (op ⦋0⦌) p) h₁
    refine (barHomLevelIso_hom_app A x y K' _).trans ?_
    refine (congrArg (barSet.suspEquiv A K'.unop) h₂).trans ?_
    refine (barSet.suspEquiv_map A φ.unop _).trans ?_
    exact congrArg ((barSet n A).map φ) (barHomLevelIso_hom_app A x y K p).symm)

end Hom

/-- The space of arrows between two objects of the (n+1)-fold bar construction is an n-fold Segal
space, as it is isomorphic to the n-fold bar construction. -/
theorem bar_homSpace_isNFoldSegal (x y : (bar (n + 1) A).Obj) :
    IsNFoldSegal ((bar (n + 1) A).homSpace x y) := by
  have h := bar_isNFoldSegal (k := n) A
  have e := (barHomIso A x y).symm
  refine ⟨fun i m => (h.1 i m).of_iso (Functor.isoWhiskerLeft (sliceFunctor i m).op e),
    fun i m k => ?_⟩
  have e' : ((freezeFunctor i m).op ⋙ (bar (n + 1) A).homSpace x y).map (toZero k).op =
      e.inv.app _ ≫ ((freezeFunctor i m).op ⋙ bar n A).map (toZero k).op ≫ e.hom.app _ := by
    simp
  rw [e']
  exact (isWeakEquivalence_of_isIso _).comp ((h.2 i m k).comp (isWeakEquivalence_of_isIso _))

end HigherCat
