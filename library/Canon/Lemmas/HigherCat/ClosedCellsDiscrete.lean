/-
Closed cells of multi-simplicial spaces with only constant paths, and the closed cells of the
iterated bar construction of a commutative monoid.
-/
import Canon.Lemmas.HigherCat.BarParallelPairs
import Canon.Lemmas.HigherCat.ClosedCells

/-!
# Closed cells of spaces with only constant paths

The cell under a closed cell is natural for commuting squares. When the levels of the source
and of the target have only constant paths and the levels of the source have one vertex, a
closed cell is determined by the cell under it, and every cell whose faces lie in levels with
one vertex is the cell under a closed cell. For the `k`-fold bar construction of a commutative
monoid `M` this identifies the closed cells of dimension `k` with the elements of `M`, and the
map of closed cells induced by a homomorphism of monoids with the homomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- Two vertices of the sides of a cospan of simplicial sets with the same image are the
components of a vertex of the homotopy fibre product. -/
theorem hoPullback.exists_app_fst_eq_and_app_snd_eq {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (x : X _⦋0⦌) (y : Y _⦋0⦌) (h : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) y) :
    ∃ p : (hoPullback f g) _⦋0⦌, (hoPullback.fst f g).app (op ⦋0⦌) p = x ∧
      (hoPullback.snd f g).app (op ⦋0⦌) p = y := by
  have w : (SSet.const x : Δ[0] ⟶ X) ≫ f = (SSet.const y : Δ[0] ⟶ Y) ≫ g := by
    rw [SSet.const_comp, SSet.const_comp, h]
  refine ⟨SSet.yonedaEquiv (hoPullback.lift w), ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hoPullback.lift_fst, SSet.yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, hoPullback.lift_snd, SSet.yonedaEquiv_const]

namespace NUpleSimplicialSpace

/-- The cell under a closed cell is natural for commuting squares. -/
theorem relLoopingMap_app_toCell :
    ∀ (k : ℕ) {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{u} (n + k)} {u : U ⟶ X}
      {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u')
      (K : Fin n → SimplexCategory),
      (relLoopingMap k a b h).app (op K) ≫ relLooping.toCell k u' K =
        relLooping.toCell k u K ≫ b.app (op (loopIndex k K))
  | 0, _, _, _, _, _, _, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | k + 1, _, _, _, _, _, u, _, a, b, h, K => by
      have ih := relLoopingMap_app_toCell k ((curryMap a).app (op ⦋1⦌)) (relHomMap a b h)
        (relUnit_comp_relHomMap a b h) K
      have h' : (relHomMap a b h).app (op (loopIndex k K)) ≫ hoPullback.fst _ _ =
          hoPullback.fst _ _ ≫ b.app (op (loopIndex (k + 1) K)) := by
        dsimp only [relHomMap, hoPullbackFunctor.map]
        exact hoPullback.map_fst _ _ _ _ _
      exact ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ hoPullback.fst _ _) ih).trans (Category.assoc _ _ _))).trans
        ((congrArg (relLooping.toCell k (relUnit u) K ≫ ·) h').trans
          (Category.assoc _ _ _).symm)

section RelHom

variable {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The levels of the arrows with ends in the source have only constant paths when the levels
of the source and of the target do. -/
theorem hasConstantPaths_relHom_obj (u : U ⟶ X) (cU : ∀ M, HasConstantPaths (U.obj M))
    (cX : ∀ M, HasConstantPaths (X.obj M)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HasConstantPaths ((relHom u).obj K) :=
  HasConstantPaths.hoPullback (cX _) ((cU _).tensor (cU _)) ((cX _).tensor (cX _)) _ _

/-- A level of the arrows with ends in the source has at most one vertex when the levels of
the target have only constant paths and the levels of the arrows of the target and of the
objects of the source over it have at most one vertex. -/
theorem subsingleton_relHom_obj (u : U ⟶ X) (cX : ∀ M, HasConstantPaths (X.obj M))
    (K : (Fin n → SimplexCategory)ᵒᵖ)
    (h₁ : Subsingleton ((X.obj (op ((consFunctor n).obj (⦋1⦌, K.unop)))) _⦋0⦌))
    (h₀ : Subsingleton ((U.obj (op ((consFunctor n).obj (⦋0⦌, K.unop)))) _⦋0⦌)) :
    Subsingleton (((relHom u).obj K) _⦋0⦌) :=
  ⟨fun _ _ => hoPullback.vertex_ext_of_hasConstantPaths ((cX _).tensor (cX _)) (h₁.elim _ _)
    (Prod.ext (h₀.elim _ _) (h₀.elim _ _))⟩

end RelHom

/-- If the levels of the source and of the target have only constant paths and the levels of
the source have at most one vertex, a closed cell is determined by the cell under it. -/
theorem relLooping.toCell_app_injective :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X),
      (∀ M, HasConstantPaths (U.obj M)) → (∀ M, Subsingleton ((U.obj M) _⦋0⦌)) →
      (∀ M, HasConstantPaths (X.obj M)) →
      ∀ K : Fin n → SimplexCategory,
        Function.Injective ((relLooping.toCell k u K).app (op ⦋0⦌))
  | 0, _, _, _, _, _, _, _, _ => fun _ _ h => h
  | k + 1, _, _, _, u, cU, sU, cX, K => by
      intro p q h
      refine relLooping.toCell_app_injective k (relUnit u) (fun _ => cU _) (fun _ => sU _)
        (fun M => hasConstantPaths_relHom_obj u cU cX M) K ?_
      exact hoPullback.vertex_ext_of_hasConstantPaths ((cX _).tensor (cX _)) h
        (Prod.ext ((sU _).elim _ _) ((sU _).elim _ _))

/-- If the levels of the source and of the target have only constant paths, the levels of the
source have exactly one vertex, and the levels of the target at the multi-indices with a `0`
at one of the first `k` places have at most one vertex, every cell of multi-index
`(1, …, 1, K)` is the cell under a closed cell of dimension `k`. -/
theorem relLooping.toCell_app_surjective :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X),
      (∀ M, HasConstantPaths (U.obj M)) → (∀ M, Subsingleton ((U.obj M) _⦋0⦌)) →
      (∀ M, Nonempty ((U.obj M) _⦋0⦌)) → (∀ M, HasConstantPaths (X.obj M)) →
      (∀ (L : Fin (n + k) → SimplexCategory) (i : Fin (n + k)), (i : ℕ) < k → L i = ⦋0⦌ →
        Subsingleton ((X.obj (op L)) _⦋0⦌)) →
      ∀ K : Fin n → SimplexCategory,
        Function.Surjective ((relLooping.toCell k u K).app (op ⦋0⦌))
  | 0, _, _, _, _, _, _, _, _, _, _ => fun x => ⟨x, rfl⟩
  | k + 1, n, U, X, u, cU, sU, nU, cX, sX, K => by
      intro p
      obtain ⟨e⟩ := nU (op ((consFunctor (n + k)).obj (⦋0⦌, loopIndex k K)))
      have hs : Subsingleton
          ((X.obj (op ((consFunctor (n + k)).obj (⦋0⦌, loopIndex k K)))) _⦋0⦌) :=
        sX _ 0 (Nat.succ_pos k) rfl
      obtain ⟨p', hp', -⟩ := hoPullback.exists_app_fst_eq_and_app_snd_eq
        (X.ends.app (op (loopIndex k K)))
        (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op (loopIndex k K)))
        p ((e, e) : (U.obj (op ((consFunctor (n + k)).obj (⦋0⦌, loopIndex k K)))) _⦋0⦌ ×
          (U.obj (op ((consFunctor (n + k)).obj (⦋0⦌, loopIndex k K)))) _⦋0⦌)
        (Prod.ext (hs.elim _ _) (hs.elim _ _))
      obtain ⟨c, hc⟩ := relLooping.toCell_app_surjective k (relUnit u) (fun _ => cU _)
        (fun _ => sU _) (fun _ => nU _) (fun M => hasConstantPaths_relHom_obj u cU cX M)
        (fun L i hi h0 => subsingleton_relHom_obj u cX (op L)
          (sX _ i.succ (Nat.succ_lt_succ hi) h0) (sU _)) K p'
      exact ⟨c, (congrArg ((hoPullback.fst _ _).app (op ⦋0⦌)) hc).trans hp'⟩

end NUpleSimplicialSpace

open NUpleSimplicialSpace

/-- The cell under the image of a closed cell under a map of functors out of Segal's category
is the image of the cell under it. -/
theorem closedCellsMap_app_toCell {n : ℕ} (k : ℕ)
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (α : A ⟶ A')
    (K : Fin n → SimplexCategory) :
    (closedCellsMap k α).app (op K) ≫ closedCells.toCell k A' K =
      closedCells.toCell k A K ≫ (α.app (1 : ℕ)).app (op (loopIndex k K)) :=
  relLoopingMap_app_toCell k _ _ _ K

namespace barGamma

variable (k : ℕ) (M : Type u) [AddCommMonoid M]

/-- A closed cell of dimension `k` of the `k`-fold bar construction of a commutative monoid
is determined by the cell under it, and every cell of the shape `(1, …, 1)` is the cell under
a closed cell. -/
theorem closedCells_toCell_app_bijective :
    Function.Bijective
      ((closedCells.toCell k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of M))
        (zeroIndex 0)).app (op ⦋0⦌)) := by
  have sU : ∀ K : (Fin (0 + k) → SimplexCategory)ᵒᵖ, Subsingleton
      ((((barGamma (0 + k)).obj (AddCommMonCat.of M)).obj (0 : ℕ)).obj K _⦋0⦌) :=
    fun K => ⟨fun a b => by
      funext j
      exact j.elim0⟩
  have nU : ∀ K : (Fin (0 + k) → SimplexCategory)ᵒᵖ, Nonempty
      ((((barGamma (0 + k)).obj (AddCommMonCat.of M)).obj (0 : ℕ)).obj K _⦋0⦌) :=
    fun K => ⟨(fun j => j.elim0 : Fin 0 → boxSubmonoid M K.unop)⟩
  refine ⟨relLooping.toCell_app_injective k _ (fun K => hasConstantPaths_obj M 0 K) sU
    (fun K => hasConstantPaths_obj M 1 K) (zeroIndex 0),
    relLooping.toCell_app_surjective k _ (fun K => hasConstantPaths_obj M 0 K) sU nU
      (fun K => hasConstantPaths_obj M 1 K) (fun L i _ h0 => ⟨fun c c' => ?_⟩) (zeroIndex 0)⟩
  exact cell_eq_of_len_eq_zero (i := i) (by rw [h0]) c c'

/-- The scalar of a closed cell of dimension `k` of the `k`-fold bar construction of a
commutative monoid `M`: the element of `M` that the cell under it assigns to the pair of
opposite corners of the cube. -/
noncomputable def closedScalar
    (c : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of M))).Obj) : M :=
  boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _)
    ((show Fin 1 → boxSubmonoid M (loopIndex k (zeroIndex 0)) from
      (closedCells.toCell k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of M))
        (zeroIndex 0)).app (op ⦋0⦌) c) 0)

/-- The closed cells of dimension `k` of the `k`-fold bar construction of a commutative
monoid `M` are the elements of `M`: the scalar is a bijection. -/
theorem closedScalar_bijective : Function.Bijective (closedScalar k M) := by
  have h₁ := closedCells_toCell_app_bijective k M
  have h₂ := boxSubmonoid.eval_corner_bijective (A := M) (loopIndex_zeroIndex k)
  have h₃ : Function.Bijective
      (fun c : Fin 1 → boxSubmonoid M (loopIndex k (zeroIndex 0)) => c 0) :=
    ⟨fun c c' h => funext fun j => by rw [Subsingleton.elim j 0]; exact h,
      fun b => ⟨fun _ => b, rfl⟩⟩
  exact h₂.comp (h₃.comp h₁)

variable {M} {N : Type u} [AddCommMonoid N]

/-- The map of closed cells induced by a homomorphism of commutative monoids acts on scalars
by the homomorphism. -/
theorem closedScalar_closedCellsMap (φ : M →+ N)
    (c : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of M))).Obj) :
    closedScalar k N
        (objMap (closedCellsMap k ((barGamma (0 + k)).map (AddCommMonCat.ofHom φ))) c) =
      φ (closedScalar k M c) := by
  have h := congrArg (fun t => t.app (op ⦋0⦌) c) (closedCellsMap_app_toCell k
    ((barGamma (0 + k)).map (AddCommMonCat.ofHom φ)) (zeroIndex 0))
  exact congrArg (fun t : Fin 1 → boxSubmonoid N (loopIndex k (zeroIndex 0)) =>
    boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _) (t 0)) h

variable (M)

/-- Two closed cells of dimension `k` of the `k`-fold bar construction of a commutative
monoid lie in one path component if and only if they have the same scalar. -/
theorem π₀_mk_closedCells_eq_iff
    (c c' : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of M))).Obj) :
    SSet.π₀.mk c = SSet.π₀.mk c' ↔ closedScalar k M c = closedScalar k M c' := by
  constructor
  · intro h
    have h' := congrArg (SSet.mapπ₀ (closedCells.toCell k (n := 0)
      ((barGamma (0 + k)).obj (AddCommMonCat.of M)) (zeroIndex 0))) h
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
    have h'' := π₀_mk_injective M 1 (op (loopIndex k (zeroIndex 0))) h'
    unfold closedScalar
    rw [h'']
  · intro h
    rw [(closedScalar_bijective k M).1 h]

end barGamma

end HigherCat
