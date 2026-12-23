import Canon.HigherCat.RowsAmbient
import Canon.InfinityCat.AlgebraUnit
import Canon.Lemmas.HigherCat.AlgUpleNerve

/-!
# Points of the maps into the powers of a family of rows

A map from the nerve of the opposite of `Δⁿ_{/I}` to a row gives a constant chain of maps into each
power of the row, with constant families as its values.

## Main definitions and results

* `HigherCat.rowsAmbient.point k a`: the point given by a map `a` to a row.
* `HigherCat.rowsAmbient.map_point`, `HigherCat.rowsAmbient.map_app_point`: the maps of the
  `Γ`-object of all maps into the powers of the rows, at these points.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat.rowsAmbient

open InfinityCat

section Chains

variable {A O O' G G' V V' N : SSet.{u}}

variable (A G) in
/-- The constant chain of a map `a` to `V`, read as a map to the constant families. -/
noncomputable def constChain (a : O ⟶ V) (π : O ⟶ N) :
    ((ihom A).obj ((ihom O).obj ((ihom G).obj V ⊗ N))) _⦋0⦌ :=
  homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _ (lift (a ≫ MonoidalClosed.curry (snd G V)) π)))

/-- The map `a` is read off from its constant chain. -/
theorem lift_const_comp_uncurry_constChain (a : O ⟶ V) (π : O ⟶ N) (t : A _⦋0⦌) (i : G _⦋0⦌) :
    lift (SSet.const i) (𝟙 O) ≫ MonoidalClosed.uncurry ((homVertexEquiv _ _).symm
      (((homVertexEquiv _ _).symm (constChain A G a π)).app _ t) ≫ fst _ _) = a := by
  rw [constChain, Equiv.symm_apply_apply, const_app_zero, Equiv.symm_apply_apply, lift_fst,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd,
    lift_snd_assoc, Category.id_comp]

/-- Maps to the constant families, followed by a map between the families. -/
theorem comp_lift_curry_snd_map (f : O' ⟶ O) (a : O ⟶ V) (π : O ⟶ N) (v : V ⟶ V') :
    f ≫ lift (a ≫ MonoidalClosed.curry (snd G V)) π ≫ (ihom G).map v ▷ N =
      lift ((f ≫ a ≫ v) ≫ MonoidalClosed.curry (snd G V')) (f ≫ π) := by
  rw [lift_whiskerRight, comp_lift, Category.assoc, Category.assoc, Category.assoc,
    curry_snd_comp_map]

/-- Maps to the constant families, followed by a restriction of the families. -/
theorem lift_curry_snd_pre (a : O ⟶ V) (π : O ⟶ N) (h : G' ⟶ G) :
    lift (a ≫ MonoidalClosed.curry (snd G V)) π ≫ (MonoidalClosed.pre h).app V ▷ N =
      lift (a ≫ MonoidalClosed.curry (snd G' V)) π := by
  rw [lift_whiskerRight, Category.assoc, MonoidalClosed.curry_pre_app, whiskerRight_snd]

end Chains

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {K K' : Fin (n + 1 + m) → SimplexCategory} {k k' : SegalGamma}
  (a : NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)) ⟶
    𝒱.obj (op ((dropFunctor (n + 1) m).obj K)))

variable (k) in
/-- The constant chain of a map to a row, read as a map to the constant families in a power of the
row. -/
noncomputable def point : (((rowsAmbient 𝒱 n).obj k).obj (op K)) _⦋0⦌ :=
  constChain _ _ a (NDelta.overProj _)

/-- The point given by a map to a row, at another multi-index. -/
theorem map_point (g : K' ⟶ K) :
    (((rowsAmbient 𝒱 n).obj k).map g.op).app _ (point k a) =
      point k ((NDelta.overFunctor n).map ((initFunctor n).map ((takeFunctor (n + 1) m).map g)) ≫
        a ≫ 𝒱.map ((dropFunctor (n + 1) m).map g).op) :=
  congrArg (fun b => homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _ b)))
    (comp_lift_curry_snd_map ((NDelta.overFunctor n).map ((initFunctor n).map
      ((takeFunctor (n + 1) m).map g))) a (NDelta.overProj _) _)

/-- The point given by a map to a row, at another object of `Γ`. -/
theorem map_app_point (φ : k ⟶ k') :
    (((rowsAmbient 𝒱 n).map φ).app (op K)).app _ (point k a) = point k' a :=
  congrArg (fun b => homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _ b)))
    (lift_curry_snd_pre a (NDelta.overProj _) (gammaUnder.{u}.map φ.op))

end HigherCat.rowsAmbient
