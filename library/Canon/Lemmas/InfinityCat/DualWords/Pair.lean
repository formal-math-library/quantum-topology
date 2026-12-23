import Canon.Lemmas.InfinityCat.DualWords.CutMaps

/-!
# The dual pair of words of a duality datum

An evaluation and a coevaluation in a category of operators between objects that come from `𝒜`
over `[1]` give a dual pair of words: the unit is the coevaluation on the empty word, read in the
word of two letters through the tensor product, and the counit is the evaluation.

## Main definitions and results

* `InfinityCat.DualWords.DualData`: the data.
* `InfinityCat.DualWords.DualData.pair`: the dual pair of words.
* `InfinityCat.DualWords.exists_dualData`: it exists when one object is a dual of the other.
-/

universe u v w w'

open CategoryTheory Simplicial Opposite
open CategoryTheory.SegalAction
open InfinityCat.HomotopyAction (ordinal vertexHom IsLastVertex)

namespace InfinityCat.DualWords

variable {𝒜 : Type w} [Category.{v} 𝒜] {q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ}
  {E : Type w'} [Category.{v} E] (P : E ⥤ FinPtd.{u}) (Φ : 𝒜 ⥤ E)

/-- A coevaluation and an evaluation between two objects that come from `𝒜` over `[1]`, with
the objects in which they are written. -/
structure DualData (q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ) (a b : 𝒜) where
  /-- The first object lies over `[1]`. -/
  obj_a : q.obj a = ordinal 1
  /-- The second object lies over `[1]`. -/
  obj_b : q.obj b = ordinal 1
  /-- The empty word. -/
  z : 𝒜
  /-- It lies over `[0]`. -/
  obj_z : q.obj z = ordinal 0
  /-- The unit. -/
  u : 𝒜
  /-- It lies over `[1]`. -/
  obj_u : q.obj u = ordinal 1
  /-- The tensor product. -/
  t : 𝒜
  /-- It lies over `[1]`. -/
  obj_t : q.obj t = ordinal 1
  /-- The pair `(a, b)`. -/
  ab : 𝒜
  /-- It lies over `[2]`. -/
  obj_ab : q.obj ab = ordinal 2
  /-- The pair `(b, a)`. -/
  ba : 𝒜
  /-- It lies over `[2]`. -/
  obj_ba : q.obj ba = ordinal 2
  /-- The projections of `(a, b)`. -/
  π : ∀ i : Fin 2, Φ.obj ab ⟶ ![Φ.obj a, Φ.obj b] i
  /-- The projections of `(b, a)`. -/
  κ : ∀ i : Fin 2, Φ.obj ba ⟶ ![Φ.obj b, Φ.obj a] i
  /-- The projections make tuples. -/
  tuple_π : IsOperatorTuple P π
  /-- The projections make tuples. -/
  tuple_κ : IsOperatorTuple P κ
  /-- The unit object. -/
  h : Φ.obj z ⟶ Φ.obj u
  /-- It is coCartesian. -/
  cocartesian_h : P.IsStronglyCocartesian (FinPtd.fold.{u} 0) h
  /-- The tensor product. -/
  c : Φ.obj ab ⟶ Φ.obj t
  /-- It is coCartesian. -/
  cocartesian_c : P.IsStronglyCocartesian (FinPtd.fold.{u} 2) c
  /-- The coevaluation. -/
  η : Φ.obj z ⟶ Φ.obj t
  /-- It is an operation of no variables. -/
  lift_η : P.IsHomLift (FinPtd.fold.{u} 0) η
  /-- The evaluation. -/
  ε : Φ.obj ba ⟶ Φ.obj u
  /-- It is an operation of two variables. -/
  lift_ε : P.IsHomLift (FinPtd.fold.{u} 2) ε

variable {P Φ} (hΦ : IsPullbackFunctor Φ q (DeltaN.cut.{u} 1) P) {a b : 𝒜}

/-- The selection of a point of `{*, 1, 2}` is coCartesian over the cut of its interval. -/
theorem cocartesian_tuple_two {p x y : E} {π : ∀ i : Fin 2, p ⟶ ![x, y] i}
    (hπ : IsOperatorTuple P π) (i : Fin 2) :
    P.IsStronglyCocartesian ((DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.mkOfSucc i)))
      (π i) := by
  rw [cut_interval_two i]
  exact hπ i

/-- The selection of a point of `{*, 1, 2, 3}` is coCartesian over the cut of its interval. -/
theorem cocartesian_tuple_three {p x y z : E} {π : ∀ i : Fin 3, p ⟶ ![x, y, z] i}
    (hπ : IsOperatorTuple P π) (i : Fin 3) :
    P.IsStronglyCocartesian ((DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.mkOfSucc i)))
      (π i) := by
  rw [cut_interval_three i]
  exact hπ i

namespace DualData

variable (D : DualData P Φ q a b)

include D in
theorem isHomLift_c :
    P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.δ (1 : Fin 3)))) D.c := by
  rw [cut_merge_two]
  exact D.cocartesian_c.toIsHomLift

include D in
theorem isHomLift_h :
    P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.σ (0 : Fin 1)))) D.h := by
  rw [cut_fold_zero]
  exact D.cocartesian_h.toIsHomLift

/-- The cut of the pair `(a, b)`. -/
noncomputable def cutAB :
    Cut (word D.ab D.obj_ab) (word a D.obj_a) (word b D.obj_b) :=
  wordCut D.obj_ab D.obj_a D.obj_b (SimplexCategory.mkOfSucc 0) (SimplexCategory.mkOfSucc 1)
    (lift hΦ D.obj_ab D.obj_a _ (D.π 0) (cocartesian_tuple_two D.tuple_π 0).toIsHomLift)
    (lift hΦ D.obj_ab D.obj_b _ (D.π 1) (cocartesian_tuple_two D.tuple_π 1).toIsHomLift)
    (isStronglyCocartesian_lift hΦ _ _ _ _ _ (cocartesian_tuple_two D.tuple_π 0))
    (isStronglyCocartesian_lift hΦ _ _ _ _ _ (cocartesian_tuple_two D.tuple_π 1)) rfl rfl rfl

/-- The cut of the pair `(b, a)`. -/
noncomputable def cutBA :
    Cut (word D.ba D.obj_ba) (word b D.obj_b) (word a D.obj_a) :=
  wordCut D.obj_ba D.obj_b D.obj_a (SimplexCategory.mkOfSucc 0) (SimplexCategory.mkOfSucc 1)
    (lift hΦ D.obj_ba D.obj_b _ (D.κ 0) (cocartesian_tuple_two D.tuple_κ 0).toIsHomLift)
    (lift hΦ D.obj_ba D.obj_a _ (D.κ 1) (cocartesian_tuple_two D.tuple_κ 1).toIsHomLift)
    (isStronglyCocartesian_lift hΦ _ _ _ _ _ (cocartesian_tuple_two D.tuple_κ 0))
    (isStronglyCocartesian_lift hΦ _ _ _ _ _ (cocartesian_tuple_two D.tuple_κ 1)) rfl rfl rfl

/-- The dual pair of words of a duality datum. -/
noncomputable def pair :
    DualPair q (ordinal 0) IsLastVertex (word a D.obj_a) (word b D.obj_b) where
  E := word D.z D.obj_z
  empty := rfl
  AB := word D.ab D.obj_ab
  cAB := D.cutAB hΦ
  BA := word D.ba D.obj_ba
  cBA := D.cutBA hΦ
  U := word D.t D.obj_t
  κ := wordHom D.obj_z D.obj_t (SimplexCategory.σ (0 : Fin 1))
    (lift hΦ D.obj_z D.obj_t _ D.η (by rw [cut_fold_zero]; exact D.lift_η)) rfl rfl
  μ := wordHom D.obj_ab D.obj_t (SimplexCategory.δ (1 : Fin 3))
    (lift hΦ D.obj_ab D.obj_t _ D.c D.isHomLift_c) rfl rfl
  cocartesian_μ :=
    haveI := isStronglyCocartesian_lift hΦ D.obj_ab D.obj_t _ D.c D.isHomLift_c
      (by rw [cut_merge_two]; exact D.cocartesian_c)
    isStronglyCocartesian_map_self (ordHom (SimplexCategory.δ (1 : Fin 3)))
      (lift hΦ D.obj_ab D.obj_t _ D.c D.isHomLift_c)
  V := word D.u D.obj_u
  ν := wordHom D.obj_ba D.obj_u (SimplexCategory.δ (1 : Fin 3))
    (lift hΦ D.obj_ba D.obj_u _ D.ε (by rw [cut_merge_two]; exact D.lift_ε)) rfl rfl
  υ := wordHom D.obj_z D.obj_u (SimplexCategory.σ (0 : Fin 1))
    (lift hΦ D.obj_z D.obj_u _ D.h D.isHomLift_h) rfl rfl
  cocartesian_υ :=
    haveI := isStronglyCocartesian_lift hΦ D.obj_z D.obj_u _ D.h D.isHomLift_h
      (by rw [cut_fold_zero]; exact D.cocartesian_h)
    isStronglyCocartesian_map_self (ordHom (SimplexCategory.σ (0 : Fin 1)))
      (lift hΦ D.obj_z D.obj_u _ D.h D.isHomLift_h)

end DualData

include hΦ in
/-- An object with a dual gives a duality datum with the two triangle identities and the
symmetry of the pairs in which they are written. -/
theorem exists_dualData (ha : q.obj a = ordinal 1) (hb : q.obj b = ordinal 1)
    (hab : IsDualPair P (Φ.obj a) (Φ.obj b)) :
    ∃ (D : DualData P Φ q a b) (s : Φ.obj D.ab ⟶ Φ.obj D.ba) (s' : Φ.obj D.ba ⟶ Φ.obj D.ab),
      (s ≫ D.κ 0 = D.π 1 ∧ s ≫ D.κ 1 = D.π 0) ∧
      (s' ≫ D.π 0 = D.κ 1 ∧ s' ≫ D.π 1 = D.κ 0) ∧
      IsZigzag P D.h D.π D.κ D.c D.η D.ε ∧ IsZigzag P D.h D.κ D.π (s' ≫ D.c) D.η (s ≫ D.ε) := by
  obtain ⟨-, -, z, u, q₀, h, κ, ε, t, p, π, c, η, s, s', ⟨hπ, hκ⟩, hh, hc, hη, hε,
    ⟨-, hs⟩, ⟨-, hs'⟩, hz₁, hz₂⟩ := hab
  have lh : P.IsHomLift (FinPtd.fold.{u} 0) h := hh.toIsHomLift
  have lc : P.IsHomLift (FinPtd.fold.{u} 2) c := hc.toIsHomLift
  have lκ : P.IsHomLift (FinPtd.rho.{u} 2 0) (κ 0) := (hκ 0).toIsHomLift
  have ez := IsHomLift.domain_eq P (FinPtd.fold.{u} 0) h
  have eu := IsHomLift.codomain_eq P (FinPtd.fold.{u} 0) h
  have et := IsHomLift.codomain_eq P (FinPtd.fold.{u} 2) c
  have ep := IsHomLift.domain_eq P (FinPtd.fold.{u} 2) c
  have eq₀ := IsHomLift.domain_eq P (FinPtd.rho.{u} 2 0) (κ 0)
  obtain ⟨z, hz, rfl⟩ := hΦ.exists_obj (ordinal 0) z ez
  obtain ⟨u, hu, rfl⟩ := hΦ.exists_obj (ordinal 1) u eu
  obtain ⟨t, ht, rfl⟩ := hΦ.exists_obj (ordinal 1) t et
  obtain ⟨p, hp, rfl⟩ := hΦ.exists_obj (ordinal 2) p ep
  obtain ⟨q₀, hq₀, rfl⟩ := hΦ.exists_obj (ordinal 2) q₀ eq₀
  exact ⟨⟨ha, hb, z, hz, u, hu, t, ht, p, hp, q₀, hq₀, π, κ, hπ, hκ, h, hh, c, hc, η, hη, ε, hε⟩,
    s, s', hs, hs', hz₁, hz₂⟩

end InfinityCat.DualWords
