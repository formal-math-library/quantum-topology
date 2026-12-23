/-
Semi-simplicial smooth projective varieties with given ones as summands.
-/
import Canon.FurtherTheory.CompactSupportWeights
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Basic
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Sum

/-!
# Extensions of semi-simplicial varieties

An extension of a truncated semi-simplicial smooth projective variety `R` adds new points to each
level, whose faces are new points or points of `R`.  So `R` is a summand of each level of the whole.
A map from `R` to `Q` turns an extension of `R` into one of `Q` with the same new points.

## Main definitions

* `FurtherNotions.WeightFiltration.sumElim`, `FurtherNotions.WeightFiltration.sumMap`: maps on a disjoint
  union.
* `FurtherNotions.WeightFiltration.Extension R`: the extensions of `R`.
* `FurtherNotions.WeightFiltration.Extension.total`: the whole, which contains `R`.
* `FurtherNotions.WeightFiltration.Extension.map`: the extension along a map from `R`.
-/

open FurtherTheory Module Module.Grassmannian Topology

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

section Sum

variable {N S S' : SmoothProjectiveVariety}

/-- The inclusion of the first part of a disjoint union. -/
def sumInl (N S : SmoothProjectiveVariety) (x : N.points) : (sum N S).points :=
  sumHomeo N S (Sum.inl x)

/-- The inclusion of the second part of a disjoint union. -/
def sumInr (N S : SmoothProjectiveVariety) (y : S.points) : (sum N S).points :=
  sumHomeo N S (Sum.inr y)

/-- A map on a disjoint union. -/
def sumElim {T : Type*} (f : N.points → T) (g : S.points → T) (x : (sum N S).points) : T :=
  Sum.elim f g ((sumHomeo N S).symm x)

/-- On the first part a map on a disjoint union is its first part. -/
@[simp]
theorem sumElim_inl {T : Type*} (f : N.points → T) (g : S.points → T) (x : N.points) :
    sumElim f g (sumInl N S x) = f x := by
  simp [sumElim, sumInl]

/-- On the second part a map on a disjoint union is its second part. -/
@[simp]
theorem sumElim_inr {T : Type*} (f : N.points → T) (g : S.points → T) (y : S.points) :
    sumElim f g (sumInr N S y) = g y := by
  simp [sumElim, sumInr]

/-- The points of a disjoint union. -/
theorem sum_cases (x : (sum N S).points) : (∃ y, sumInl N S y = x) ∨ ∃ y, sumInr N S y = x := by
  obtain ⟨x | x, rfl⟩ := (sumHomeo N S).surjective x
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨x, rfl⟩

/-- No point of the second part of a disjoint union lies in the first. -/
theorem sumInr_ne_sumInl {x : N.points} {y : S.points} : sumInr N S y ≠ sumInl N S x := fun h =>
  Sum.inr_ne_inl ((sumHomeo N S).injective h)

/-- The inclusion of the first part of a disjoint union is injective. -/
theorem sumInl_injective : Function.Injective (sumInl N S) :=
  (sumHomeo N S).injective.comp Sum.inl_injective

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {T : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}

/-- A map on a disjoint union is regular when its two parts are. -/
theorem isRegularPairMap_sumElim {f : N.points → T} {g : S.points → T}
    (hf : IsRegularPairMap _ _ f) (hg : IsRegularPairMap _ _ g) :
    IsRegularPairMap _ _ (sumElim f g) := by
  rw [isRegularPairMap_sum_iff]
  exact ⟨by simpa [sumElim] using hf, by simpa [sumElim] using hg⟩

/-- A map on a disjoint union is continuous when its two parts are. -/
theorem continuous_sumElim {T : Type*} [TopologicalSpace T] {f : N.points → T} {g : S.points → T}
    (hf : Continuous f) (hg : Continuous g) : Continuous (sumElim f g) :=
  (hf.sumElim hg).comp (sumHomeo N S).symm.continuous

/-- The map of disjoint unions with the same first part. -/
def sumMap (N : SmoothProjectiveVariety) (f : S.points → S'.points) :
    (sum N S).points → (sum N S').points :=
  sumElim (sumInl N S') fun y => sumInr N S' (f y)

/-- The map of disjoint unions is regular when the map of the second parts is. -/
theorem isRegularPairMap_sumMap {f : S.points → S'.points} (hf : IsRegularPairMap _ _ f) :
    IsRegularPairMap _ _ (sumMap N f) :=
  isRegularPairMap_sumElim (isRegularPairMap_sumHomeo_inl N S')
    (isRegularPairMap_comp (isRegularPairMap_sumHomeo_inr N S') hf)

/-- The map of disjoint unions keeps the points of the first part. -/
@[simp]
theorem sumMap_inl (f : S.points → S'.points) (x : N.points) :
    sumMap N f (sumInl N S x) = sumInl N S' x :=
  sumElim_inl _ _ x

/-- On the second part the map of disjoint unions is the given map. -/
@[simp]
theorem sumMap_inr (f : S.points → S'.points) (y : S.points) :
    sumMap N f (sumInr N S y) = sumInr N S' (f y) :=
  sumElim_inr _ _ y

end Sum

/-- The subspace of codimension zero of the space `0`. -/
def zeroPoint : Grassmannian ℂ (Fin 0 → ℂ) 0 :=
  ⟨⊤, inferInstance, inferInstance, fun p => by rw [rankAtStalk_eq_zero_of_subsingleton]; rfl⟩

/-- The **point** of the variety of one point. -/
def point : pointPair := ⟨⟨zeroPoint, zeroPoint⟩, trivial⟩

instance : Subsingleton pointPair where
  allEq _ _ := Subtype.ext (Prod.ext (Grassmannian.ext (Subsingleton.elim _ _))
    (Grassmannian.ext (Subsingleton.elim _ _)))

/-- Every map to the variety of one point is regular. -/
theorem isRegularPairMap_pointPair {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
    {T : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (f : T → pointPair) :
    IsRegularPairMap _ _ f := fun _ =>
  ⟨fun _ => 1, fun _ => 1, fun _ _ _ _ => ⟨⟨Fin.elim0, by simp⟩, Fin.elim0, by simp⟩,
    fun _ _ _ _ _ _ _ _ _ => ⟨fun v v' => by rw [Subsingleton.elim v v'],
      fun v v' => by rw [Subsingleton.elim v v']⟩⟩

variable {m : ℕ}

/-- An **extension** of a truncated semi-simplicial smooth projective variety by new points. -/
structure Extension (R : SmoothTruncation pointPair m) where
  /-- The new points. -/
  obj : ∀ p, p < m → SmoothProjectiveVariety
  /-- The faces of the new points. -/
  face : ∀ (p : ℕ) (hp : p + 1 < m), Fin (p + 2) → (obj (p + 1) hp).points →
    (sum (obj p (Nat.lt_of_succ_lt hp)) (R.obj ⟨p, Nat.lt_of_succ_lt hp⟩)).points
  isRegular_face : ∀ p hp i, IsRegularPairMap _ _ (face p hp i)
  face_face : ∀ (p : ℕ) (hp : p + 2 < m) (i j : Fin (p + 2)), i ≤ j → ∀ x,
    sumElim (face p (Nat.lt_of_succ_lt hp) i)
        (fun y => sumInr _ _ (R.face p (Nat.lt_of_succ_lt hp) i y)) (face (p + 1) hp j.succ x) =
      sumElim (face p (Nat.lt_of_succ_lt hp) j)
        (fun y => sumInr _ _ (R.face p (Nat.lt_of_succ_lt hp) j y)) (face (p + 1) hp i.castSucc x)

namespace Extension

variable {R : SmoothTruncation pointPair m} (E : Extension R)

/-- The faces of the points of the whole. -/
def totalFace (p : ℕ) (hp : p + 1 < m) (i : Fin (p + 2)) :
    (sum (E.obj (p + 1) hp) (R.obj ⟨p + 1, hp⟩)).points →
      (sum (E.obj p (Nat.lt_of_succ_lt hp)) (R.obj ⟨p, Nat.lt_of_succ_lt hp⟩)).points :=
  sumElim (E.face p hp i) fun y => sumInr _ _ (R.face p hp i y)

/-- The faces of the whole are regular. -/
theorem isRegularPairMap_totalFace (p : ℕ) (hp : p + 1 < m) (i : Fin (p + 2)) :
    IsRegularPairMap _ _ (E.totalFace p hp i) :=
  isRegularPairMap_sumElim (E.isRegular_face p hp i)
    (isRegularPairMap_comp (isRegularPairMap_sumHomeo_inr _ _) (R.isRegular_face p hp i))

/-- The **whole** of an extension: its levels are the disjoint unions of the new points and the
levels of `R`. -/
def total : SmoothTruncation pointPair m where
  obj p := sum (E.obj p.1 p.2) (R.obj p)
  face := E.totalFace
  isRegular_face := E.isRegularPairMap_totalFace
  continuous_face p hp i :=
    FurtherTheory.continuous_of_isRegularPairMap (E.isRegularPairMap_totalFace p hp i)
  face_face p hp i j hij x := by
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := sum_cases x
    · simp only [totalFace, sumElim_inl]
      exact E.face_face p hp i j hij x
    · simp only [totalFace, sumElim_inr]
      rw [R.face_face p hp i j hij]
  toBase _ _ := point
  isRegular_toBase _ := isRegularPairMap_pointPair _
  continuous_toBase _ := continuous_const
  toBase_face _ _ _ _ := rfl

/-- The inclusion of `R` into the whole. -/
def incl : TruncationHom le_rfl R E.total where
  toFun _ _ := sumInr _ _
  isRegular _ _ := isRegularPairMap_sumHomeo_inr _ _
  continuous _ _ := (sumHomeo _ _).continuous.comp continuous_inr
  face_toFun _ _ _ x := sumElim_inr _ _ x
  toBase_toFun _ _ _ := Subsingleton.elim _ _

variable {Q : SmoothTruncation pointPair m} (ψ : TruncationHom le_rfl R Q)

/-- The map from the points of the whole to the new points and those of `Q`. -/
def totalMap (p : ℕ) (hp : p < m) :
    (sum (E.obj p hp) (R.obj ⟨p, hp⟩)).points → (sum (E.obj p hp) (Q.obj ⟨p, hp⟩)).points :=
  sumMap _ (ψ.toFun p hp)

/-- The map of the whole keeps the new points. -/
@[simp]
theorem totalMap_inl (p : ℕ) (hp : p < m) (x : (E.obj p hp).points) :
    E.totalMap ψ p hp (sumInl _ _ x) = sumInl _ _ x :=
  sumMap_inl _ x

/-- On the points of `R` the map of the whole is the given map. -/
@[simp]
theorem totalMap_inr (p : ℕ) (hp : p < m) (y : (R.obj ⟨p, hp⟩).points) :
    E.totalMap ψ p hp (sumInr _ _ y) = sumInr _ _ (ψ.toFun p hp y) :=
  sumMap_inr _ y

/-- The map of the whole takes faces to faces. -/
theorem totalMap_totalFace (p : ℕ) (hp : p + 1 < m) (i : Fin (p + 2))
    (x : (sum (E.obj (p + 1) hp) (R.obj ⟨p + 1, hp⟩)).points) :
    E.totalMap ψ p (Nat.lt_of_succ_lt hp) (E.totalFace p hp i x) =
      sumElim (fun x => E.totalMap ψ p (Nat.lt_of_succ_lt hp) (E.face p hp i x))
        (fun y => sumInr _ _ (Q.face p hp i y)) (E.totalMap ψ (p + 1) hp x) := by
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := sum_cases x
  · simp [totalFace]
  · simp [totalFace, ψ.face_toFun]

/-- The **extension along a map** from `R` to `Q`, with the same new points. -/
def map : Extension Q where
  obj := E.obj
  face p hp i x := E.totalMap ψ p (Nat.lt_of_succ_lt hp) (E.face p hp i x)
  isRegular_face p hp i :=
    isRegularPairMap_comp (isRegularPairMap_sumMap (ψ.isRegular p _)) (E.isRegular_face p hp i)
  face_face p hp i j hij x := by
    rw [← totalMap_totalFace, ← totalMap_totalFace]
    exact congrArg _ (E.face_face p hp i j hij x)

/-- The map from the whole of an extension to that of the extension along a map. -/
def mapHom : TruncationHom le_rfl E.total (E.map ψ).total where
  toFun := E.totalMap ψ
  isRegular p hp := isRegularPairMap_sumMap (ψ.isRegular p hp)
  continuous p hp :=
    FurtherTheory.continuous_of_isRegularPairMap (isRegularPairMap_sumMap (ψ.isRegular p hp))
  face_toFun p hp i x := (E.totalMap_totalFace ψ p hp i x).symm
  toBase_toFun _ _ _ := Subsingleton.elim _ _

end Extension

end FurtherNotions.WeightFiltration
