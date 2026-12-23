import Canon.FurtherTheory.LoopingMorphism
import Canon.Lemmas.FurtherTheory.BordismLooping.HeightEquivalence
import Canon.Lemmas.FurtherTheory.BordismLooping.InducedStructure

/-!
# The looping morphism on bordisms

The morphism from bordisms to looped bordisms holds bordisms at height `0` in the new directions.
For one direction, a functor on homotopy categories that is induced along the completion by such a
map of bordisms is that of the morphism.

## Main results

* `FurtherTheory.isLoopingMorphism_iff`: the morphism is the extension, along the completion, of
  every equivalence that holds bordisms at height `0`.
* `FurtherTheory.isHeightEquivalence_heightLooping`
* `FurtherTheory.exists_isLoopingMorphism_isHomotopyFunctor`
-/

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace HigherBord

namespace FurtherTheory

/-- The levels of the loopings of a bordism `(∞, n)`-category are Kan complexes. -/
theorem kanComplex_loopGamma_obj {n d k : ℕ} (B : BordGamma n (d + k)) (b : (B.obj.obj (0 : ℕ)).Obj)
    (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((loopGamma k B.obj b).obj m).obj K) := by
  obtain ⟨_, _, _, -, -, hc⟩ := B.isCompletion
  exact kanComplex_iteratedLooping_obj k (fun M => (hc m).2.1.2.1 M.unop) _ K

/-- A symmetric monoidal functor `Φ`, to a `Γ`-object `T` with Kan levels, extends a map `c` of
looped bordisms along forgetting intervals followed by `i` if and only if it extends `s ≫ c` along
`i`, for any equivalence `s` that holds bordisms at height `0`. -/
theorem isExtensionAlong_forgetIntervals_iff {n d k : ℕ}
    {A T : SegalGamma ⥤ NUpleSimplicialSpace.{0} d} {s : PBordGamma n d ⟶
      loopGamma k (PBordGamma n (d + k)) (PBordGamma.empty n (d + k) 0)}
    (hs : IsHeightEquivalence s) (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K))
    (i : PBordGamma n d ⟶ A) (c : loopGamma k _ _ ⟶ T) (Φ : SymmMonoidalFunctor A T) :
    IsExtensionAlong (forgetIntervals n d k ≫ i) c Φ ↔ IsExtensionAlong i (s ≫ c) Φ := by
  have h₁ := hs.π₀_mk_precomp_forgetIntervals kT (objMap (symmMonoidalFun.precomp i T) Φ)
  have h₂ := congrArg (SSet.π₀.mk (X := (symmMonoidalFun (PBordGamma n d) T).core))
    (objMap_precomp_ofNatTrans s c)
  have hb := (isWeakEquivalence_precomp_app s (fun m K => (hs m K.unop).1) kT
    (op (zeroIndex d))).bijective_mapπ₀.1
  exact ⟨fun h => h₁.symm.trans ((congrArg (SSet.mapπ₀ ((symmMonoidalFun.precomp s T).app
    (op (zeroIndex d)))) h).trans h₂), fun h => hb (h₁.trans (h.trans h₂.symm))⟩

/-- The morphism from bordisms to looped bordisms is, on bordisms, any equivalence `s` that holds
them at height `0`, followed by the looping of the completion. -/
theorem isLoopingMorphism_iff {d k : ℕ} {A : BordGamma (d + k) d} {B : BordGamma (d + k) (d + k)}
    {b : (B.obj.obj (0 : ℕ)).Obj} {hb : emptyObj B = b} {s : PBordGamma (d + k) d ⟶
      loopGamma k (PBordGamma (d + k) (d + k)) (PBordGamma.empty (d + k) (d + k) 0)}
    (hs : IsHeightEquivalence s) {Φ : SymmMonoidalFunctor A.obj (loopGamma k B.obj b)} :
    IsLoopingMorphism A B hb Φ ↔ IsExtensionAlong A.incl (s ≫ loopGammaMap k B.incl hb) Φ :=
  isExtensionAlong_forgetIntervals_iff hs (kanComplex_loopGamma_obj B b) A.incl _ Φ

/-- With one direction, points are held at height `0` by `heightInf`. -/
theorem atHeightZero_eq_heightInf (k l : ℕ) :
    (atHeightZero k : TotalInf 1 l → TotalInf (1 + k) l) = heightInf k := by
  funext x
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  by_cases hi : (i : ℕ) < k
  · exact (atHeightZero_of_lt x hi).trans (if_pos hi).symm
  · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
    rw [atHeightZero_addNat, Subsingleton.elim j 0]
    exact (if_neg (lastDir_not_lt k)).symm

/-- Holding bordisms cut along one direction at height `0` in the new directions is an equivalence
with the looping. -/
theorem isHeightEquivalence_heightLooping (k : ℕ) :
    IsHeightEquivalence (n := 1 + k) (d := 1) (heightLooping k) := by
  refine isHeightEquivalence_iff.2 fun m K L p => (toCell_cellLooping (n := 1 + k) (d := 1)
    (PBordGamma.heightTuple (op K) L p)).symm.subst (motive := IsAtHeightZero p)
      ⟨fun β => ?_, fun i j j' h => ?_⟩
  · rw [atHeightZero_eq_heightInf]
    rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : castHom (len_loopIndex_lastDir k K) j' = j := Fin.ext h
    have e := heightIntervals_lastDir (k := k) K (PBordGamma.intervals p 0)
    exact ⟨congrArg (IntSimplex.a · j') e, congrArg (IntSimplex.b · j') e⟩

/-- A functor on homotopy categories that a map of `Γ`-objects induces along the completion, for
bordisms held at height `0`, is that of the morphism to the looping. -/
theorem exists_isLoopingMorphism_isHomotopyFunctor {k : ℕ} {A : BordGamma (1 + k) (1 + 0)}
    {a : (A.obj.obj (0 : ℕ)).Obj} {ha : emptyObj A = a} {B : BordGamma (1 + k) (1 + k)}
    {b : (B.obj.obj (0 : ℕ)).Obj} {hb : emptyObj B = b}
    {G : hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)) ⥤ hoCat ((loopGamma k B.obj b).obj (1 : ℕ))}
    (h : IsInducedBySymmetricMonoidalMap (loopGammaMap 0 A.incl ha)
      (heightLooping k ≫ loopGammaMap k B.incl hb) G) :
    ∃ Φ, IsLoopingMorphism (d := 1) A B hb Φ ∧ IsHomotopyFunctor Φ G := by
  obtain ⟨T', w, Z, β, hT', hw, hβ₀, hβ₁, ⟨γ⟩⟩ := h
  obtain ⟨Φ, hΦ, hZ⟩ := exists_symmMonoidalFunctor_of_map (kanComplex_loopGamma_obj (d := 1) B b)
    (fun m K => (hT'.1 m).1.kanComplex_obj 0 K.unop) w hw Z β hβ₀ hβ₁
  exact ⟨Φ, (isLoopingMorphism_iff (isHeightEquivalence_heightLooping k)).2 hΦ,
    isHomotopyFunctor_of_comp_iso hT' hw hZ γ⟩

end FurtherTheory
