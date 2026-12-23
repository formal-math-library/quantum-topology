import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.TruthValuesPullback

/-!
# The truth values with `n` compatible tensor products

The pullback of the symmetric monoidal infinity-category of truth values, with disjunction as
tensor product, along the nerve of the cut functor from the opposite of `Δⁿ` to pointed finite
sets is an infinity-category with `n` compatible tensor products, all of them disjunction.

## Main results

* `PropFam.isDeltaMonoidal_of_isPullback`: the Segal condition over `Δⁿ` for a pullback of the
  truth values.
* `PropFam.deltaProj`, `PropFam.isPullback_deltaProj`, `PropFam.isDeltaMonoidal_deltaProj`: the
  truth values with `n` compatible tensor products.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

namespace DeltaN

variable {n : ℕ}

/-- The cut functor keeps the cell `c` of the target of `f`, that is, does not send it to the
base point, exactly when some cell `d` of the source covers it. -/
theorem cut_map_isSome_iff {X Y : DeltaN.{u} n} (f : X ⟶ Y) (c : Cell Y.shape) :
    ((cut n).map f.op (cellEquiv Y.shape c)).isSome ↔
      ∃ d : Cell X.shape, ∀ k, (f k).toOrderHom (d k).castSucc ≤ (c k).castSucc ∧
        (c k).succ ≤ (f k).toOrderHom (d k).succ := by
  rw [← Option.ne_none_iff_isSome, Ne, cut_map_eq_none_iff, not_forall]
  exact exists_congr fun d => not_not

/-- The cut functor sends the morphism from the corolla that picks out the cell `c₀` of `I` to
a map that keeps exactly the cell `c₀`. -/
theorem cut_map_cellHom_isSome_iff (I : Fin n → SimplexCategory) (c₀ : Cell I)
    (a : Fin (numCells I)) :
    ((cut.{u} n).map (cellHom I c₀).op a).isSome ↔ a = cellEquiv I c₀ := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨j, hj⟩ => (cut_map_cellHom_eq_some_iff I c₀ a j).1 hj,
    fun h => ⟨_, h ▸ cut_map_cellHom_self I c₀⟩⟩

end DeltaN

namespace PropFam

variable {n : ℕ} {Φ : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u}} {C : SSet.{u}}
  {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}

/-- A pullback of the truth values along the nerve of a functor `Φ` from the opposite of `Δⁿ`
to pointed finite sets is an infinity-category with `n` compatible tensor products as soon as
`Φ` sends the corolla to `⟨1⟩` and, for every object `I`, the points of `Φ I` are in bijection
with the cells of `I` in such a way that the map of a cell keeps exactly the point of this
cell. -/
theorem isDeltaMonoidal_of_isPullback (sq : IsPullback t p proj.{u} (baseMap Φ))
    (h₀ : (Φ.obj (op (DeltaN.corolla n))).card = 1)
    (hΦ : ∀ I : Fin n → SimplexCategory,
      ∃ e : DeltaN.Cell I ≃ Fin (Φ.obj (op (DeltaN.of I))).card,
        ∀ c a, (Φ.map (DeltaN.cellHom I c).op a).isSome ↔ a = e c) :
    IsDeltaMonoidal n p where
  isCoCartesianFibration := isCoCartesianFibration_snd sq
  segal I := by
    obtain ⟨e, he⟩ := hΦ I
    exact exists_isAssociatedFunctor_snd sq (op (DeltaN.of I)) (op (DeltaN.corolla n)) h₀ e
      (fun c => (DeltaN.cellHom I c).op) he

/-! ### The truth values with `n` compatible tensor products -/

/-- The infinity-category of truth values with `n` compatible tensor products, all of them
disjunction: the pullback of the symmetric monoidal infinity-category of truth values along
the nerve of the cut functor, with its projection to the nerve of the opposite of `Δⁿ`. -/
noncomputable abbrev deltaProj (n : ℕ) :
    pullback proj.{u} (NDelta.cut.{u} n) ⟶ NDelta.{u} n :=
  pullback.snd _ _

/-- The projection from the truth values with `n` compatible tensor products to the symmetric
monoidal infinity-category of truth values. -/
noncomputable abbrev deltaFst (n : ℕ) :
    pullback proj.{u} (NDelta.cut.{u} n) ⟶ nerve PropFam.{u} :=
  pullback.fst _ _

/-- The square defining the truth values with `n` compatible tensor products is a pullback
square. -/
theorem isPullback_deltaProj (n : ℕ) :
    IsPullback (deltaFst.{u} n) (deltaProj.{u} n) proj.{u} (NDelta.cut.{u} n) :=
  IsPullback.of_hasPullback _ _

/-- The truth values with `n` compatible tensor products are an infinity-category with `n`
compatible tensor products. -/
theorem isDeltaMonoidal_deltaProj (n : ℕ) : IsDeltaMonoidal n (deltaProj.{u} n) :=
  isDeltaMonoidal_of_isPullback (Φ := DeltaN.cut n) (isPullback_deltaProj n)
    (DeltaN.numCells_corolla.{u} n)
    fun I => ⟨DeltaN.cellEquiv I, fun c a => DeltaN.cut_map_cellHom_isSome_iff I c a⟩

end PropFam

end InfinityCat
