/-
The notions of a k-tuply monoidal n-category agree.
-/
import Canon.Bridge.Proofs.HigherCat.Cells.Iterated
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherCat.KTuplyMonoidalNCategory
import Canon.HigherFusion.Condensation.Proofs.Truncation.TruncatedMap
import Canon.Lemmas.HigherCat.PointedPair
import Canon.Lemmas.HigherCat.PrependIndex
import Canon.Lemmas.Links2.Proofs.HigherCat.KTuplyMonoidal
import Canon.Other.Proofs.HigherCategory.SegalSpace.Truncated
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement

/-!
# k-tuply monoidal n-categories

The older k-tuply monoidal n-categories are the injectively fibrant k-tuply monoidal
`(∞, n)`-categories that have no higher morphisms: after taking morphisms `k + n` times every space
is a set up to homotopy.  They are the injectively fibrant diagrams with a levelwise weak
equivalence to the delooping of an official one, for which the condition is put on the n-category
that is delooped, and being injectively fibrant is no restriction up to weak homotopy equivalence.

## Main results

* `Published2.Links.HigherCat.exists_kTuplyMonoidalNCategory_iff`: the deloopings of the official
  ones up to weak equivalence.
* `Published2.Links.HigherCat.isTopTruncated_iff_isNCategory`: the two conditions on the morphisms.
* `Published2.Links.HigherCat.isKTuplyMonoidalNCategory_iff`: the two notions.
* `Published2.Links.HigherCat.exists_isKTuplyMonoidalNCategory`: every official one is equivalent to
  one in the older sense.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace Published2.Links.HigherCat

open _root_.HigherCat _root_.HigherCat.Bridge _root_.HigherCat.NUpleSimplicialSpace
open HigherFusion.Condensation

/-- A weakly contractible space has a point. -/
theorem nonempty_of_isWeakEquivalence_toUnit {K : SSet.{u}}
    (hK : IsWeakEquivalence (toUnit K)) : Nonempty (K _⦋0⦌) := by
  obtain ⟨c, -⟩ := hK.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv (toUnit _)))
  exact ⟨(SSet.π₀.mk_surjective c).choose⟩

/-- Having no higher morphisms, that is a truncated identity, is invariant under isomorphisms. -/
theorem isTruncatedMap_id_iff_of_iso {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (e : X ≅ Y)
    (hX : ∀ K, SSet.KanComplex (X.obj K)) (hY : ∀ K, SSet.KanComplex (Y.obj K)) :
    IsTruncatedMap (𝟙 X) ↔ IsTruncatedMap (𝟙 Y) :=
  ⟨isTruncatedMap_id_of_levelwise e.inv hY hX fun K =>
      isWeakEquivalence_of_isIso (e.inv.app K),
    isTruncatedMap_id_of_levelwise e.hom hX hY fun K =>
      isWeakEquivalence_of_isIso (e.hom.app K)⟩

/-- Let the levels of an N-uple simplicial space `X` with a `0` at one of the first `k` places be
weakly contractible. Then `X` has no higher morphisms exactly when the n-uple simplicial space of
the levels with a `1` at each of these places has none. -/
theorem isTruncatedMap_id_iff_comp (k : ℕ) {n N : ℕ} (h : N = k + n)
    (X : NUpleSimplicialSpace.{u} N) (hX : ∀ K, SSet.KanComplex (X.obj K))
    (hc : ∀ (i : Fin N) (x : Fin N → SimplexCategory), i.1 < k → x i = ⦋0⦌ →
      IsWeakEquivalence (toUnit (X.obj (op x))))
    (G : (Fin n → SimplexCategory) ⥤ (Fin N → SimplexCategory))
    (hG : ∀ i : Fin N, i.1 < k → Nonempty (G ⋙ Pi.eval _ i ≅ (Functor.const _).obj ⦋1⦌))
    (hG' : ∀ (i : Fin N) (j : Fin n), i.1 = k + j.1 → Nonempty (G ⋙ Pi.eval _ i ≅ Pi.eval _ j)) :
    IsTruncatedMap (𝟙 X) ↔ IsTruncatedMap (𝟙 (G.op ⋙ X)) := by
  induction k generalizing N with
  | zero =>
    obtain rfl : N = n := by omega
    exact isTruncatedMap_id_iff_of_iso ((Functor.leftUnitor X).symm ≪≫
      Functor.isoWhiskerRight (NatIso.op (NatIso.pi' fun i =>
        (hG' i i (Nat.zero_add _).symm).some : G ≅ 𝟭 _)) X) hX fun K => hX _
  | succ k ih =>
    obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨k + n, by omega⟩
    let Y : NUpleSimplicialSpace.{u} N := X.curry.obj (op ⦋1⦌)
    have hY : ∀ K, SSet.KanComplex (Y.obj K) := fun K => hX _
    -- the arrows of `X` between two objects are all the arrows
    have hp (x y : X.Obj) : IsTruncatedMap (𝟙 (X.homSpace x y)) ↔ IsTruncatedMap (𝟙 Y) := by
      have kH := kanComplex_homSpace_obj hX x y
      have hw (K : (Fin N → SimplexCategory)ᵒᵖ) : IsWeakEquivalence
          ((hoPullbackFunctor.fst (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
            (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
            (lift (X.objPoint x) (X.objPoint y)) : X.homSpace x y ⟶ Y).app K) := by
        have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := hX _
        have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := hX _
        have := kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
        have h₀ : IsWeakEquivalence (toUnit ((X.curry _⦋0⦌).obj K)) :=
          hc 0 _ (Nat.succ_pos k) rfl
        exact isWeakEquivalence_hoPullback_fst_of_toUnit
          ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mp
            ((isWeakEquivalence_tensorHom_of_kanComplex h₀ h₀).comp
              (isWeakEquivalence_of_isIso (λ_ (𝟙_ (SSet.{u}))).hom))) _ _
      exact ⟨isTruncatedMap_id_map_of_levelwise _ kH hY hw,
        isTruncatedMap_id_of_levelwise _ kH hY hw⟩
    have hne : Nonempty X.Obj := nonempty_of_isWeakEquivalence_toUnit
      (hc 0 (zeroIndex _) (Nat.succ_pos k) rfl)
    let G' : (Fin n → SimplexCategory) ⥤ (Fin N → SimplexCategory) :=
      Functor.pi' fun i => G ⋙ Pi.eval _ i.succ
    let e : G.op ⋙ X ≅ G'.op ⋙ Y :=
      Functor.isoWhiskerRight (NatIso.op (NatIso.pi' (Fin.cases (hG 0 (Nat.succ_pos k)).some.symm
        fun i => Iso.refl _) :
          G' ⋙ ((Functor.const _).obj ⦋1⦌).prod' (𝟭 _) ⋙ consFunctor N ≅ G)) X
    refine Iff.trans ?_ ((ih (by omega) Y hY (fun i x hi hx =>
      hc i.succ ((consFunctor N).obj (⦋1⦌, x)) (Nat.succ_lt_succ hi) hx) G'
        (fun i hi => hG i.succ (Nat.succ_lt_succ hi)) fun i j hij => hG' i.succ j (by
          rw [Fin.val_succ, hij]; omega)).trans
        (isTruncatedMap_id_iff_of_iso e.symm (fun K => hY _) fun K => hX _))
    constructor
    · intro h'
      have := h' hne.some hne.some
      rw [homSpaceMap_id] at this
      exact (hp _ _).1 this
    · intro h' x y
      rw [homSpaceMap_id]
      exact (hp _ _).2 h'

/-- Homotopically discrete spaces are the same in both senses. -/
theorem isHomotopyDiscrete_iff (K : SSet.{0}) :
    Canon.IsHomotopyDiscrete K ↔ IsHomotopicallyDiscrete K :=
  (exists_congr fun _ => exists_congr fun f => isWeakEquivalence_iff f).trans
    (isWeakEquivalence_toComponents_iff_exists K).symm

/-- For an injectively fibrant space the strict spaces of morphisms between two objects are
homotopy discrete in the end exactly when the homotopy fibres are. -/
theorem isTopTruncated_iff {n : ℕ} {X : NUpleSimplicialSpace.{0} n}
    (hX : Canon.IsInjectivelyFibrant X) :
    Canon.MultiSimplicialSpace.IsTopTruncated X ↔ IsTruncatedMap (𝟙 X) := by
  induction n with
  | zero =>
    have := kanComplex_of_isInjectivelyFibrant hX (op (zeroIndex 0))
    exact (isHomotopyDiscrete_iff _).trans (isTruncatedMap_id_iff_isHomotopicallyDiscrete X).symm
  | succ n ih =>
    have kX := kanComplex_of_isInjectivelyFibrant hX
    have key (x y : X.Obj) : Canon.MultiSimplicialSpace.IsTopTruncated
        (Canon.MultiSimplicialSpace.Hom x y) ↔ IsTruncatedMap (homSpaceMap (𝟙 X) x y) := by
      have hH := Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom x y hX
      have kH := kanComplex_of_isInjectivelyFibrant hH
      rw [homSpaceMap_id]
      exact (ih hH).trans
        ⟨isTruncatedMap_id_map_of_levelwise _ kH (kanComplex_homSpace_obj kX _ _)
            (isWeakEquivalence_homTo hX x y),
          isTruncatedMap_id_of_levelwise _ kH (kanComplex_homSpace_obj kX _ _)
            (isWeakEquivalence_homTo hX x y)⟩
    exact forall₂_congr key

variable {k n : ℕ}

/-- Being an n-category is invariant under levelwise weak equivalences of complete n-fold Segal
spaces. -/
theorem isNCategory_iff_of_levelwise {X Y : NUpleSimplicialSpace.{u} n} (φ : X ⟶ Y)
    (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y)
    (hφ : ∀ K, IsWeakEquivalence (φ.app K)) : IsNCategory X ↔ IsNCategory Y := by
  rw [← isTruncatedMap_id_iff_isNCategory hX, ← isTruncatedMap_id_iff_isNCategory hY]
  exact ⟨isTruncatedMap_id_map_of_levelwise φ (fun _ => hX.2.1 _) (fun _ => hY.2.1 _) hφ,
    isTruncatedMap_id_of_levelwise φ (fun _ => hX.2.1 _) (fun _ => hY.2.1 _) hφ⟩

/-- **The official k-tuply monoidal n-categories are the k-tuply monoidal `(∞, n)`-categories in the
older sense whose underlying `(∞, n)`-category is an n-category**, together with a base object, up
to levelwise weak equivalences of their deloopings. -/
theorem exists_kTuplyMonoidalNCategory_iff {X : NUpleSimplicialSpace.{u} (k + n)}
    (kX : ∀ K, SSet.KanComplex (X.obj K)) :
    (∃ (C : KTuplyMonoidalNCategory k n) (φ : X ⟶ C.monoidal.delooping),
      ∀ K, IsWeakEquivalence (φ.app K)) ↔
      Canon.MultiSimplicialSpace.IsKTuplyMonoidal (k := k) (n := n) X ∧
        IsNCategory (Canon.MultiSimplicialSpace.innerPart (k := k) (n := n) X fun _ => ⦋1⦌) ∧
          Nonempty X.Obj := by
  have key {Y : NUpleSimplicialSpace.{u} (k + n)} (φ : X ⟶ Y)
      (hφ : ∀ K, IsWeakEquivalence (φ.app K)) (hY : IsKMonoidal k 0 Y) :
      IsNCategory (Canon.MultiSimplicialSpace.innerPart (k := k) (n := n) X fun _ => ⦋1⦌) ↔
        IsNCategory (Canon.MultiSimplicialSpace.innerPart (k := k) (n := n) Y fun _ => ⦋1⦌) :=
    isNCategory_iff_of_levelwise
      (Functor.whiskerLeft (Canon.MultiSimplex.innerIncl fun _ => ⦋1⦌).op φ)
      (isCompleteNFoldSegalSpace_iff.1
        ((isKTuplyMonoidal_iff_exists_isKMonoidal.2 ⟨kX, Y, φ, hφ, hY⟩).isComplete _))
      (isCompleteNFoldSegalSpace_iff.1
        ((isKTuplyMonoidal_iff_isHybrid.2 hY).isComplete _))
      fun _ => hφ _
  constructor
  · rintro ⟨C, φ, hφ⟩
    have hC := C.monoidal.isKMonoidal
    obtain ⟨c, -⟩ := (hφ (op (zeroIndex _))).bijective_mapπ₀.2 (SSet.π₀.mk C.base)
    exact ⟨isKTuplyMonoidal_iff_exists_isKMonoidal.2 ⟨kX, _, φ, hφ, hC⟩, (key φ hφ hC).2
      (isNCategory_of_iso C.monoidal.shiftIso.symm C.isNCategory),
        ⟨(SSet.π₀.mk_surjective c).choose⟩⟩
  · rintro ⟨h, hN, ⟨x⟩⟩
    obtain ⟨-, Y, φ, hφ, hY⟩ := isKTuplyMonoidal_iff_exists_isKMonoidal.1 h
    exact ⟨⟨_, (key φ hφ hY).1 hN, ⟨Y, hY, Iso.refl _⟩, objMap φ x⟩, φ, hφ⟩

/-- An injectively fibrant k-tuply monoidal `(∞, n)`-category has no higher morphisms exactly when
the `(∞, n)`-category that carries the structure is an n-category. -/
theorem isTopTruncated_iff_isNCategory {X : NUpleSimplicialSpace.{0} (k + n)}
    (hX : Canon.IsInjectivelyFibrant X)
    (h : Canon.MultiSimplicialSpace.IsKTuplyMonoidal (k := k) (n := n) X) :
    Canon.MultiSimplicialSpace.IsTopTruncated X ↔
      IsNCategory (Canon.MultiSimplicialSpace.innerPart (k := k) (n := n) X fun _ => ⦋1⦌) := by
  refine (isTopTruncated_iff hX).trans ((isTruncatedMap_id_iff_comp k rfl X
    (kanComplex_of_isInjectivelyFibrant hX) (fun i x hi hx => ?_)
      (Canon.MultiSimplex.innerIncl fun _ => ⦋1⦌) (fun i hi => ⟨eqToIso ?_⟩)
        fun i j hij => ⟨eqToIso ?_⟩).trans
    (isTruncatedMap_id_iff_isNCategory
      (isCompleteNFoldSegalSpace_iff.1 (h.isComplete fun _ => ⦋1⦌))))
  · exact (isWeakEquivalence_terminal_from_iff _).1 (h.contractible ⟨i, hi⟩ x hx)
  · obtain ⟨i, rfl⟩ : ∃ l : Fin k, i = Fin.castAdd n l := ⟨⟨i, hi⟩, rfl⟩
    exact (Functor.pi'_eval _ _).trans (Fin.addCases_left i)
  · obtain rfl : i = Fin.natAdd k j := Fin.ext hij
    exact (Functor.pi'_eval _ _).trans (Fin.addCases_right j)

/-- **The k-tuply monoidal n-categories in the older sense are the injectively fibrant diagrams with
a levelwise weak equivalence to the delooping of an official one.** For `k = 0` the official notion
has an object as further datum. -/
theorem isKTuplyMonoidalNCategory_iff {X : NUpleSimplicialSpace.{0} (k + n)}
    (hk : k = 0 → Nonempty X.Obj) :
    Canon.MultiSimplicialSpace.IsKTuplyMonoidalNCategory (k := k) (n := n) X ↔
      Canon.IsInjectivelyFibrant X ∧ ∃ (C : KTuplyMonoidalNCategory k n)
        (φ : X ⟶ C.monoidal.delooping), ∀ K, IsWeakEquivalence (φ.app K) := by
  constructor
  · rintro ⟨h, hX, ht⟩
    refine ⟨hX, (exists_kTuplyMonoidalNCategory_iff (kanComplex_of_isInjectivelyFibrant hX)).2
      ⟨h, (isTopTruncated_iff_isNCategory hX h).1 ht, ?_⟩⟩
    rcases k with _ | k
    · exact hk rfl
    · exact nonempty_of_isWeakEquivalence_toUnit ((isWeakEquivalence_terminal_from_iff _).1
        (h.contractible 0 (zeroIndex _) rfl))
  · rintro ⟨hX, hC⟩
    obtain ⟨h, hN, -⟩ :=
      (exists_kTuplyMonoidalNCategory_iff (kanComplex_of_isInjectivelyFibrant hX)).1 hC
    exact ⟨h, hX, (isTopTruncated_iff_isNCategory hX h).2 hN⟩

/-- Being injectively fibrant is no restriction: every official k-tuply monoidal n-category is,
up to a weak homotopy equivalence of all levels, one in the older sense. -/
theorem exists_isKTuplyMonoidalNCategory (C : KTuplyMonoidalNCategory.{0} k n) :
    ∃ (X : NUpleSimplicialSpace.{0} (k + n)) (η : C.monoidal.delooping ⟶ X),
      (∀ K, IsWeakEquivalence (η.app K)) ∧
        Canon.MultiSimplicialSpace.IsKTuplyMonoidalNCategory (k := k) (n := n) X := by
  have kC (K) : SSet.KanComplex (C.monoidal.delooping.obj K) :=
    C.monoidal.isKMonoidal.1.2.1 K.unop
  obtain ⟨h, hN, -⟩ := (exists_kTuplyMonoidalNCategory_iff kC).1
    ⟨C, 𝟙 _, fun _ => isWeakEquivalence_of_isIso _⟩
  rw [isKTuplyMonoidal_iff_isIteratedMonoid] at h
  obtain ⟨X, η, -, hX, hη⟩ := Canon.InjectiveReplacement.exists_replacement kC
  have kX := kanComplex_of_isInjectivelyFibrant hX
  have hη' (K) : IsWeakEquivalence (η.app K) := (isWeakEquivalence_iff _).1 (hη K)
  have h' : Canon.MultiSimplicialSpace.IsKTuplyMonoidal (k := k) (n := n) X :=
    isKTuplyMonoidal_iff_isIteratedMonoid.2 ⟨fun a =>
      (isCompleteNFoldSegal_iff_of_levelwise (Functor.whiskerLeft (prependIndexFunctor a n).op η)
        (fun _ => kC _) (fun _ => kX _) fun _ => hη' _).1 (h.1 a),
      fun i x hx => (hη' (op x)).of_comp_left
        ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mp (h.2.1 i x hx)),
      fun i x => (isSegalSpace_iff_of_levelwise
        (Functor.whiskerLeft (sliceFunctor (Fin.castAdd n i) x).op η) (fun _ => kC _)
          (fun _ => kX _) fun _ => hη' _).1 (h.2.2 i x)⟩
  refine ⟨X, η, hη', h', hX, (isTopTruncated_iff_isNCategory hX h').2 ?_⟩
  rw [← isTruncatedMap_id_iff_isNCategory
    (isCompleteNFoldSegalSpace_iff.1 (h'.isComplete fun _ => ⦋1⦌))]
  exact isTruncatedMap_id_map_of_levelwise
    (Functor.whiskerLeft (Canon.MultiSimplex.innerIncl fun _ => ⦋1⦌).op η) (fun _ => kC _)
    (fun _ => kX _) (fun _ => hη' _) ((isTruncatedMap_id_iff_isNCategory (h.1 _)).2 hN)

end Published2.Links.HigherCat
