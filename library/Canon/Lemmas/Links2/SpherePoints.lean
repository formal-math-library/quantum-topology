import Canon.Lemmas.CobordismProgram.Assembly.SphereCoordinates
import Canon.Lemmas.Links2.SpectrumFamilies

/-!
# The points of the simplicial spheres in the smash products of a spectrum with spheres

An element `i` of degree `k` of the simplicial sphere `S^n`, other than the base point, is a tuple
`(e_1, …, e_n)` of simplices of the interval.  It makes of a point `x` of a spectrum `E` and a point
`t` of the topological simplex of dimension `k` the point `[[…[x, e_1(t)], …], e_n(t)]` of `E ∧ S^n`.

* `Published2.SpherePoints.point E n i`: this map from `E` to the families of points of `E ∧ S^n`.
* `Published2.SpherePoints.points E n k`: the maps of all elements of degree `k` together.
* `Published2.SpherePoints.oneCopy E`: the identification of `E` with `E ∧ ⟨1⟩`.
-/

open CategoryTheory Limits HigherCat CobordismProgram SequentialSpectrum
open CobordismProgram.Assembly Published2.SpectrumFamilies Published2.Spectrum
open scoped unitInterval

namespace Published2.SpherePoints

variable (E : SequentialSpectrum.{0})

/-- The map `x ↦ (t ↦ [[…[x, e_1(t)], …], e_n(t)])` of the element `(e_1, …, e_n)` of degree `k` of the
sphere `S^n`. -/
noncomputable def point : ∀ (n : ℕ) {k : SimplexCategoryᵒᵖ},
    Fin (show ℕ from (sphereIndex n).obj k) → (E ⟶ families (Simplex k) ((sphereSmash n).obj E))
  | 0, _, _ => constant E
  | n + 1, k, i =>
    let p := finProdFinEquiv.symm (show Fin ((show ℕ from (sphereIndex n).obj k) * k.unop.len) from i)
    point n p.1 ≫ slide _ (indexTime p.2.succ)

/-- The point of `E ∧ S^n` that an element of `S^n`, the base point included, makes of a point of `E`
and a point of the simplex. -/
noncomputable def pointAt (n : ℕ) {k : SimplexCategoryᵒᵖ}
    (a : Fin ((show ℕ from (sphereIndex n).obj k) + 1)) (t : Simplex k) {q : ℕ} (x : E.space q) :
    ((sphereSmash n).obj E).space q :=
  value (Simplex k) _ q (wedgeValue (point E n) q (x, a), t)

/-- A point `[x, s]` of a suspension is the base point if `x` is the base point or `s` is an end of the
interval. -/
theorem suspensionMk_eq_base (F : SequentialSpectrum.{0}) {q : ℕ} {x : F.space q} {s : I}
    (h : x = F.base q ∨ IsEnd s) : F.suspensionMk q (x, s) = F.suspension.base q :=
  F.smashSpace_eq_base 0 h

variable {E} {n : ℕ} {k : SimplexCategoryᵒᵖ} {t : Simplex k} {q : ℕ} {x : E.space q}

/-- The point of an element of `S^{n+1}`, from its two components. -/
theorem pointAt_succ (a : Fin ((show ℕ from (sphereIndex n).obj k) * k.unop.len + 1)) :
    pointAt E (n + 1) (k := k) a t x = ((sphereSmash n).obj E).suspensionMk q
      (pointAt E n (indexPair a).1 t x, indexTime (indexPair a).2 t) := by
  induction a using Fin.cases with
  | zero => exact (suspensionMk_eq_base _ (Or.inl rfl)).symm
  | succ i => rfl

/-- The point of an element of `S^{n+1}` whose components are known. -/
theorem pointAt_succ_of_indexPair {a : Fin ((show ℕ from (sphereIndex n).obj k) * k.unop.len + 1)}
    {b : Fin ((show ℕ from (sphereIndex n).obj k) + 1)} {c : Fin (k.unop.len + 1)} {s : I}
    (h : indexPair a = if b = 0 ∨ c = 0 then (0, 0) else (b, c))
    (hs : indexTime c t = s ∨ IsEnd (indexTime c t) ∧ IsEnd s) :
    pointAt E (n + 1) (k := k) a t x =
      ((sphereSmash n).obj E).suspensionMk q (pointAt E n b t x, s) := by
  rw [pointAt_succ, h]
  split_ifs with h₀
  · refine (suspensionMk_eq_base _ (Or.inl rfl)).trans (suspensionMk_eq_base _ ?_).symm
    rcases h₀ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (hs.elim (fun h => Or.inr (h.symm.trans (indexTime_zero t))) And.right)
  · rcases hs with hs | hs
    · rw [hs]
    · exact (suspensionMk_eq_base _ (Or.inr hs.1)).trans (suspensionMk_eq_base _ (Or.inr hs.2)).symm

/-- The points are natural in the simplex. -/
theorem pointAt_map {l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (t : Simplex l) (x : E.space q) :
    ∀ (n : ℕ) (a : Fin ((show ℕ from (sphereIndex n).obj k) + 1)),
      pointAt E n (((sphereIndex n).map θ).hom.toFun a) t x = pointAt E n a (stdSimplex.map θ.unop t) x
  | 0, a => by induction a using Fin.cases <;> rfl
  | n + 1, a => by
    let a : Fin ((show ℕ from (sphereIndex n).obj k) * k.unop.len + 1) := a
    refine Eq.trans ?_ (pointAt_succ a).symm
    rw [← pointAt_map θ t x n]
    exact pointAt_succ_of_indexPair
      (indexPair_smash_map ((sphereIndex n).map θ) (SegalGamma.ofSimplex.map θ) a)
      (indexTime_map θ (indexPair a).2 t)

/-- The inclusion of a slice adds the coordinate of the slice. -/
theorem pointAt_sliceMap (e : (SSet.stdSimplex.{0}.obj (.mk 1)).obj k)
    (a : Fin ((show ℕ from (sphereIndex n).obj k) + 1)) :
    pointAt E (n + 1) ((sliceMap n e).hom.toFun a) t x =
      ((sphereSmash n).obj E).suspensionMk q (pointAt E n a t x, intervalWeight e t) :=
  pointAt_succ_of_indexPair (indexPair_sliceMap n e a) (indexSimplex_cutIndex e t)

variable (E n)

/-- The map from the wedge `E ∧ ⟨m⟩`, where `⟨m⟩` is the set of the elements of degree `k` of `S^n`, to
the families of points of `E ∧ S^n` with parameters in the topological simplex: it sends the class
`[x, (e_1, …, e_n)]` to the family `t ↦ [[…[x, e_1(t)], …], e_n(t)]`. -/
noncomputable def points (k : SimplexCategoryᵒᵖ) : (smashFiniteSet E).obj ((sphereIndex n).obj k) ⟶
    families (Simplex k) ((sphereSmash n).obj E) :=
  wedgeDesc (point E n)

variable {E n}

/-- The map to the families is natural in the simplex. -/
theorem map_points {l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
    (smashFiniteSet E).map ((sphereIndex n).map θ) ≫ points E n l =
      points E n k ≫ familiesComap ⟨stdSimplex.map θ.unop, stdSimplex.continuous_map _⟩ _ :=
  hom_ext fun _ => Quot.ind fun (x, a) => ContinuousMap.ext fun t => pointAt_map θ t x n a

/-- The map to the families and the slices. -/
theorem sliceMap_points (e : (SSet.stdSimplex.{0}.obj (.mk 1)).obj k) :
    (smashFiniteSet E).map (sliceMap n e) ≫ points E (n + 1) k =
      points E n k ≫ slide _ (intervalWeight e) :=
  hom_ext fun _ => Quot.ind fun (_, a) => ContinuousMap.ext fun _ => pointAt_sliceMap e a

/-- The map of infinite loop spaces of a composite. -/
theorem infiniteLoop_map_map {F F' F'' : SequentialSpectrum.{0}} (f : F ⟶ F') (g : F' ⟶ F'')
    (a : (infiniteLoop.obj F).obj k) : (infiniteLoop.map g).app k ((infiniteLoop.map f).app k a) =
      (infiniteLoop.map (f ≫ g)).app k a := by
  rw [Functor.map_comp]
  rfl

variable (E) in
/-- The identification of a spectrum `E` with the wedge `E ∧ ⟨1⟩` of one copy of `E`. -/
def oneCopy : E ⟶ (smashFiniteSet E).obj ((1 : ℕ) : SegalGamma) where
  app q := (E.smashMk (Fin 2) 0 q).comp ((ContinuousMap.id _).prodMk (.const _ 1))
  app_base _ := E.smashSpace_eq_base 0 (Or.inl rfl)
  app_structMap _ _ _ := rfl

/-- The simplices that come from `⟨0⟩` go to the base point. -/
theorem diagonal_map_points_fromZero
    (a : ((infiniteLoopGamma E).obj ((0 : ℕ) : SegalGamma)).obj k) :
    diagonal _ k ((infiniteLoop.map (points E n k)).app k
        (((infiniteLoopGamma E).map (fromZero _)).app k a)) =
      ((sphereLevels.obj E).base n).app k PUnit.unit := by
  obtain ⟨q, γ, rfl⟩ := exists_eq_ι_infiniteLoop a
  let F := fun m => (sphereSmash m).obj E
  refine Eq.trans ?_ (congrArg (fun f => f.app k PUnit.unit)
    ((LoopLevels.ι F (fun _ => 𝟙 _) q).base n))
  refine (congrArg (diagonal _ k) ((infiniteLoop_map_map _ _ _).trans (infiniteLoop_map_ι _ γ))).trans
    ((diagonal_ι _ _ _).trans (congrArg ((colimit.ι (loopSystem (F n)) q).app k) ?_))
  have key (t : Simplex k) : ∀ y, value (Simplex k) (F n) q
      (Hom.app ((smashFiniteSet E).map (fromZero _) ≫ points E n k) q y, t) = (F n).base q :=
    Quot.ind fun (x, i) => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
  exact (TopCat.toSSetObjEquiv _ k).injective
    (ContinuousMap.ext fun t => GenLoop.ext _ _ fun s => key t _)

/-- The simplices of `Ω^∞ (E ∧ S^n)` given by those of `Ω^∞ (E ∧ ⟨m⟩)` are natural. -/
theorem diagonal_map_points_map {l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (a : ((infiniteLoopGamma E).obj ((sphereIndex n).obj k)).obj k) :
    diagonal _ l ((infiniteLoop.map (points E n l)).app l
        (((infiniteLoopGamma E).obj ((sphereIndex n).obj l)).map θ
          (((infiniteLoopGamma E).map ((sphereIndex n).map θ)).app k a))) =
      ((sphereLevels.obj E).X n).map θ (diagonal _ k ((infiniteLoop.map (points E n k)).app k a)) := by
  refine Eq.trans (congrArg (diagonal _ l) ?_) (map_diagonal θ _).symm
  refine (NatTrans.naturality_apply (infiniteLoop.map (points E n l)) θ _).trans (Eq.trans
    (congrArg _ ?_) (NatTrans.naturality_apply (infiniteLoop.map (familiesComap _ _)) θ _).symm)
  exact (infiniteLoop_map_map _ _ _).trans ((congrArg (fun f => (infiniteLoop.map f).app k a)
    (map_points θ)).trans (infiniteLoop_map_map _ _ _).symm)

/-- The simplices of `Ω^∞ (E ∧ S^n)` given by those of `Ω^∞ (E ∧ ⟨m⟩)`, and the structure maps. -/
theorem diagonal_map_points_sliceMap (e : (SSet.stdSimplex.{0}.obj (.mk 1)).obj k)
    (a : ((infiniteLoopGamma E).obj ((sphereIndex n).obj k)).obj k) :
    diagonal _ k ((infiniteLoop.map (points E (n + 1) k)).app k
        (((infiniteLoopGamma E).map (sliceMap n e)).app k a)) =
      ((sphereLevels.obj E).σ n).app k
        (diagonal _ k ((infiniteLoop.map (points E n k)).app k a), e) := by
  refine Eq.trans (congrArg (diagonal _ k) ?_) (sphereLevels_σ_diagonal E n _ e).symm
  exact (infiniteLoop_map_map _ _ _).trans ((congrArg (fun f => (infiniteLoop.map f).app k a)
    (sliceMap_points e)).trans (infiniteLoop_map_map _ _ _).symm)

end Published2.SpherePoints
