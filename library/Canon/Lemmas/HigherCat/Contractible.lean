import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.DiscretePullback
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Weakly contractible levels of n-uple simplicial spaces

A simplicial set is weakly contractible when its map to the point is a weak homotopy
equivalence. This file collects the transfer principles for weak contractibility that the tests
of connectivity conditions on n-uple simplicial spaces use: along weak equivalences, to
retracts, and from a level of an n-uple simplicial space to a level at a multi-index obtained
by replacing some entries by `0`. It also shows that a homotopy pullback square over a base
isomorphic to the discrete point is a product up to weak equivalence, and that each level in the
first direction of an (n+1)-fold Segal space is an n-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

/-- Weak contractibility passes along weak homotopy equivalences, in both directions. -/
theorem isWeakEquivalence_toUnit_iff {A B : SSet.{u}} {f : A ⟶ B} (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (toUnit A) ↔ IsWeakEquivalence (toUnit B) := by
  have e : toUnit A = f ≫ toUnit B := toUnit_unique _ _
  rw [e]
  exact ⟨fun h => hf.of_comp_left h, fun h => hf.comp h⟩

/-- A retract of a weakly contractible simplicial set is weakly contractible. -/
theorem isWeakEquivalence_toUnit_of_retract {A B : SSet.{u}} (s : A ⟶ B) (r : B ⟶ A)
    (h : s ≫ r = 𝟙 A) (hB : IsWeakEquivalence (toUnit B)) : IsWeakEquivalence (toUnit A) := by
  intro W _
  have e₁ : toUnit A = s ≫ toUnit B := toUnit_unique _ _
  have e₂ : toUnit B = r ≫ toUnit A := toUnit_unique _ _
  have hsr : HomotopyClass.precomp s W ∘ HomotopyClass.precomp r W = id := by
    rw [← HomotopyClass.precomp_comp, h, HomotopyClass.precomp_id]
  constructor
  · have hinj := (hB W).1
    rw [e₂, HomotopyClass.precomp_comp] at hinj
    exact hinj.of_comp
  · rw [e₁, HomotopyClass.precomp_comp]
    refine Function.Surjective.comp ?_ (hB W).2
    exact Function.RightInverse.surjective (congrFun hsr)

variable {n : ℕ}

/-- The entries of a frozen multi-index: those of `k` before the place `i`, a `0` at the place
`i`, and the entries of the argument after it. -/
theorem freezeFunctor_obj_apply (i : Fin n) (k x : Fin n → SimplexCategory) (j : Fin n) :
    (freezeFunctor i k).obj x j = if j < i then k j else if j = i then ⦋0⦌ else x j := by
  show (if j < i then (Functor.const (Fin n → SimplexCategory)).obj (k j)
    else if j = i then (Functor.const (Fin n → SimplexCategory)).obj ⦋0⦌
    else Pi.eval (fun _ : Fin n => SimplexCategory) j).obj x = _
  split
  · rfl
  · split <;> rfl

/-- If the multi-index `p` is obtained from `q` by replacing some entries by `0`, then `p` is a
retract of `q` in the category of multi-indices. -/
theorem exists_retract_index {p q : Fin n → SimplexCategory} (h : ∀ a, p a = q a ∨ p a = ⦋0⦌) :
    ∃ (s : q ⟶ p) (d : p ⟶ q), d ≫ s = 𝟙 p := by
  classical
  refine ⟨fun a => if e : p a = q a then eqToHom e.symm else (q a).const (p a) 0,
    fun a => if e : p a = q a then eqToHom e else (p a).const (q a) 0, ?_⟩
  funext a
  show (if e : p a = q a then eqToHom e else (p a).const (q a) 0) ≫
    (if e : p a = q a then eqToHom e.symm else (q a).const (p a) 0) = 𝟙 (p a)
  by_cases e : p a = q a
  · rw [dif_pos e, dif_pos e, eqToHom_trans, eqToHom_refl]
  · rw [dif_neg e, dif_neg e]
    have hp : p a = ⦋0⦌ := (h a).resolve_left e
    generalize p a = x at hp ⊢
    subst hp
    ext j
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

/-- In an n-uple simplicial space, if the level at `q` is weakly contractible then so is the
level at every multi-index obtained from `q` by replacing some entries by `0`. -/
theorem isWeakEquivalence_toUnit_of_index_retract (X : NUpleSimplicialSpace.{u} n)
    {p q : Fin n → SimplexCategory} (h : ∀ a, p a = q a ∨ p a = ⦋0⦌)
    (hq : IsWeakEquivalence (toUnit (X.obj (op q)))) :
    IsWeakEquivalence (toUnit (X.obj (op p))) := by
  obtain ⟨s, d, hds⟩ := exists_retract_index h
  refine isWeakEquivalence_toUnit_of_retract (X.map s.op) (X.map d.op) ?_ hq
  rw [← X.map_comp, ← op_comp, hds, op_id, X.map_id]

/-! ### Squares over a point -/

/-- A simplicial set isomorphic to a discrete one has only constant paths. -/
theorem hasConstantPaths_of_iso {Z : SSet.{u}} {S : Type u} (e : Z ≅ discrete.obj S) :
    HasConstantPaths Z := by
  intro K Φ
  have h := hasConstantPaths_discrete S K (Φ ≫ e.hom)
  rw [← cancel_mono e.hom]
  simpa only [Category.assoc] using h

/-- Any two maps into a simplicial set isomorphic to the discrete point agree. -/
theorem hom_ext_of_iso_point {Z K : SSet.{u}} (e : Z ≅ discrete.obj PUnit.{u + 1})
    (φ ψ : K ⟶ Z) : φ = ψ := by
  rw [← cancel_mono e.hom]
  ext m x
  exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

/-- In a homotopy pullback square of Kan complexes over a base isomorphic to the discrete
point, the map from the corner to the product of the two sides is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_lift_of_isHomotopyPullback_of_kanComplex {W A B Z : SSet.{u}}
    [SSet.KanComplex A] [SSet.KanComplex B] (e : Z ≅ discrete.obj PUnit.{u + 1}) {a : W ⟶ A}
    {b : W ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z} (h : IsHomotopyPullback a b f g) :
    IsWeakEquivalence (lift a b) := by
  have : SSet.KanComplex Z := kanComplex_of_isIso e.hom
  have w := h.w
  have hw := h.isWeakEquivalence_lift
  have hZ := hasConstantPaths_of_iso e
  have h1 := (hZ.isWeakEquivalence_hoPullback_lift_iff f g w).1 hw
  have hw' : fst A B ≫ f = snd A B ≫ g := hom_ext_of_iso_point e _ _
  let φ : pullback f g ⟶ A ⊗ B := lift (pullback.fst f g) (pullback.snd f g)
  let ψ : A ⊗ B ⟶ pullback f g := pullback.lift (fst A B) (snd A B) hw'
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      exact lift_fst _ _
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      exact lift_snd _ _
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.id_comp]
      exact (congrArg (ψ ≫ ·) (lift_fst _ _)).trans (pullback.lift_fst _ _ hw')
    · rw [Category.assoc, Category.id_comp]
      exact (congrArg (ψ ≫ ·) (lift_snd _ _)).trans (pullback.lift_snd _ _ hw')
  have hiso : IsIso φ := ⟨ψ, hφψ, hψφ⟩
  have e2 : lift a b = pullback.lift a b w ≫ φ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc]
      exact ((congrArg (pullback.lift a b w ≫ ·) (lift_fst _ _)).trans
        (pullback.lift_fst _ _ w)).symm
    · rw [lift_snd, Category.assoc]
      exact ((congrArg (pullback.lift a b w ≫ ·) (lift_snd _ _)).trans
        (pullback.lift_snd _ _ w)).symm
  rw [e2]
  exact h1.comp (isWeakEquivalence_of_isIso φ)

/-- In a homotopy pullback square over a base isomorphic to the discrete point, the map from
the corner to the product of the two sides is a weak homotopy equivalence. -/
theorem isWeakEquivalence_lift_of_isHomotopyPullback {W A B Z : SSet.{u}}
    (e : Z ≅ discrete.obj PUnit.{u + 1}) {a : W ⟶ A} {b : W ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}
    (h : IsHomotopyPullback a b f g) : IsWeakEquivalence (lift a b) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_anodyneExtensions_kanComplex.{u}
  have := hR A
  have := hR B
  let ιA : A ⟶ R.obj A := η.app A
  let ιB : B ⟶ R.obj B := η.app B
  have hιA : SSet.anodyneExtensions ιA := hη A
  have hιB : SSet.anodyneExtensions ιB := hη B
  let f' : R.obj A ⟶ Z := SSet.const (e.inv.app (op ⦋0⦌) PUnit.unit)
  let g' : R.obj B ⟶ Z := SSet.const (e.inv.app (op ⦋0⦌) PUnit.unit)
  have h' : IsHomotopyPullback (a ≫ ιA) (b ≫ ιB) f' g' :=
    (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id W)
      (IsWeakEquivalence.of_anodyneExtensions hιA) (IsWeakEquivalence.of_anodyneExtensions hιB)
      (isWeakEquivalence_id Z) (Category.id_comp _).symm (Category.id_comp _).symm
      (hom_ext_of_iso_point e _ _) (hom_ext_of_iso_point e _ _) h.w
      (hom_ext_of_iso_point e _ _)).1 h
  have h₁ := isWeakEquivalence_lift_of_isHomotopyPullback_of_kanComplex e h'
  have e₁ : lift (a ≫ ιA) (b ≫ ιB) = lift a b ≫ (ιA ⊗ₘ ιB) := (lift_map a b ιA ιB).symm
  rw [e₁] at h₁
  exact IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_tensorHom_of_anodyneExtensions hιA hιB) h₁

/-! ### Fixing the first index -/

/-- The functor putting the fixed simplex `a` in front of a multi-index. -/
def consAt (n : ℕ) (a : SimplexCategory) :
    (Fin n → SimplexCategory) ⥤ (Fin (n + 1) → SimplexCategory) :=
  Prod.sectR a _ ⋙ consFunctor n

/-- The level of an (n+1)-uple simplicial space at the first index `a`, as a diagram in the
remaining indices, is the restriction along the functor putting `a` in front. -/
theorem NUpleSimplicialSpace.curry_obj (X : NUpleSimplicialSpace.{u} (n + 1))
    (a : SimplexCategory) : X.curry.obj (op a) = (consAt n a).op ⋙ X :=
  rfl

/-- Putting `0` in front of the zero multi-index gives the zero multi-index. -/
theorem consAt_zeroIndex : (consAt n ⦋0⦌).obj (zeroIndex n) = zeroIndex (n + 1) :=
  funext (Fin.cases rfl fun _ => rfl)

/-- Inserting a simplex at place `i` and then putting `a` in front is inserting it at place
`i + 1` of the multi-index with `a` in front. -/
theorem sliceFunctor_comp_consAt (i : Fin n) (y : Fin n → SimplexCategory)
    (a : SimplexCategory) :
    sliceFunctor i y ⋙ consAt n a = sliceFunctor i.succ ((consAt n a).obj y) := by
  refine Functor.pi_ext _ _ fun j => ?_
  induction j using Fin.cases with
  | zero =>
    show (Functor.const SimplexCategory).obj a =
      if (0 : Fin (n + 1)) = i.succ then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj a
    rw [if_neg (Fin.succ_ne_zero i).symm]
  | succ j =>
    show (if j = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (y j)) =
      if j.succ = i.succ then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (y j)
    simp only [Fin.succ_inj]

/-- Freezing at place `i` and then putting `a` in front is putting any simplex `b` in front
and then freezing at place `i + 1` with `a` in front. -/
theorem freezeFunctor_comp_consAt (i : Fin n) (k : Fin n → SimplexCategory)
    (a b : SimplexCategory) :
    freezeFunctor i k ⋙ consAt n a =
      consAt n b ⋙ freezeFunctor i.succ ((consAt n a).obj k) := by
  refine Functor.pi_ext _ _ fun j => ?_
  induction j using Fin.cases with
  | zero =>
    show (Functor.const (Fin n → SimplexCategory)).obj a =
      consAt n b ⋙ (if (0 : Fin (n + 1)) < i.succ then (Functor.const _).obj a
        else if (0 : Fin (n + 1)) = i.succ then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0)
    rw [if_pos (Fin.succ_pos i)]
    rfl
  | succ j =>
    show (if j < i then (Functor.const (Fin n → SimplexCategory)).obj (k j)
        else if j = i then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin n => SimplexCategory) j) =
      consAt n b ⋙ (if j.succ < i.succ then (Functor.const _).obj (k j)
        else if j.succ = i.succ then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.succ)
    by_cases h : j < i
    · rw [if_pos h, if_pos (Fin.succ_lt_succ_iff.2 h)]
      rfl
    · rw [if_neg h, if_neg (fun h' => h (Fin.succ_lt_succ_iff.1 h'))]
      by_cases h' : j = i
      · rw [if_pos h', if_pos (congrArg Fin.succ h')]
        rfl
      · rw [if_neg h', if_neg (fun h'' => h' (Fin.succ_inj.1 h''))]
        rfl

/-- Putting `a` in front commutes with replacing the entries after a place by `0`. -/
theorem zeroAfter_succ_consAt (i : Fin n) (k : Fin n → SimplexCategory) (a : SimplexCategory) :
    zeroAfter i.succ ((consAt n a).obj k) = (consAt n a).obj (zeroAfter i k) := by
  funext j
  induction j using Fin.cases with
  | zero =>
    show (if i.succ < 0 then ⦋0⦌ else a) = a
    rw [if_neg (Fin.not_lt_zero _)]
  | succ j =>
    show (if i.succ < j.succ then ⦋0⦌ else k j) = if i < j then ⦋0⦌ else k j
    simp only [Fin.succ_lt_succ_iff]

/-- In an essentially constant diagram, every map induced by a morphism into a multi-index
with all entries `0` is a weak homotopy equivalence. -/
theorem IsEssentiallyConstant.isWeakEquivalence_map {W : NUpleSimplicialSpace.{u} n}
    (h : IsEssentiallyConstant W) {y z : Fin n → SimplexCategory} (hz : z = zeroIndex n)
    (f : y ⟶ z) : IsWeakEquivalence (W.map f.op) := by
  subst hz
  obtain rfl : f = toZero y := funext fun i => Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
  exact h y

/-- The slices of a level in the first direction are slices of the whole diagram. -/
theorem NUpleSimplicialSpace.slice_curry_obj (X : NUpleSimplicialSpace.{u} (n + 1))
    (a : SimplexCategory) (i : Fin n) (y : Fin n → SimplexCategory) :
    (X.curry.obj (op a)).slice i y = X.slice i.succ ((consAt n a).obj y) := by
  show (sliceFunctor i y ⋙ consAt n a).op ⋙ X = _
  rw [sliceFunctor_comp_consAt]
  rfl

/-- Behind a `0`, a level in the first direction is a restriction of the whole diagram behind
the same `0`. -/
theorem NUpleSimplicialSpace.freeze_curry_obj (X : NUpleSimplicialSpace.{u} (n + 1))
    (a : SimplexCategory) (i : Fin n) (k : Fin n → SimplexCategory) :
    (freezeFunctor i k).op ⋙ X.curry.obj (op a) =
      (consAt n ⦋0⦌).op ⋙ (freezeFunctor i.succ ((consAt n a).obj k)).op ⋙ X := by
  show (freezeFunctor i k ⋙ consAt n a).op ⋙ X = _
  rw [freezeFunctor_comp_consAt i k a ⦋0⦌]
  rfl

variable {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- Each level in the first direction of an (n+1)-fold Segal space is an n-fold Segal space. -/
theorem IsNFoldSegal.curry_obj (h : IsNFoldSegal X) (a : SimplexCategory) :
    IsNFoldSegal (X.curry.obj (op a)) := by
  refine ⟨fun i y => ?_, fun i k => ?_⟩
  · rw [NUpleSimplicialSpace.slice_curry_obj]
    exact h.1 _ _
  · rw [NUpleSimplicialSpace.freeze_curry_obj]
    intro y
    exact (h.2 i.succ ((consAt n a).obj k)).isWeakEquivalence_map consAt_zeroIndex
      ((consAt n ⦋0⦌).map (toZero y))

/-- The completeness condition at place `i + 1` gives the completeness condition at place `i`
of each level in the first direction. -/
theorem SatisfiesCSS.curry_obj {i : Fin n} (h : SatisfiesCSS X i.succ) (a : SimplexCategory) :
    SatisfiesCSS (X.curry.obj (op a)) i := by
  intro k
  rw [NUpleSimplicialSpace.slice_curry_obj, ← zeroAfter_succ_consAt]
  exact h _

end HigherCat
