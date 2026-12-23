/-
Hypercoverings of a projective variety by smooth projective varieties.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.TruncationMap
import Canon.Lemmas.Grassmannian.Coframe

/-!
# Hypercoverings

A semi-simplicial smooth projective variety over `Z` with `m` levels is a hypercovering when its
level `0` maps onto `Z` and every family of points that fits together like the faces of a simplex is
the family of the faces of a point.

## Main definitions

* `FurtherNotions.WeightFiltration.IsMatching X p hp y`: the points `y` of the level `p` fit together
  like the faces of a point of the level `p + 1`.
* `FurtherNotions.WeightFiltration.IsHypercovering X`.
* `FurtherNotions.WeightFiltration.TruncationHomOver g h D E`: the maps over `g : Z' → Z` from `D` to
  the first levels of `E`, with the map of realisations `TruncationHomOver.realisation`.
* `FurtherNotions.WeightFiltration.TruncationHom h D E`: the maps over `Z`.
* `FurtherNotions.WeightFiltration.firstLevels X h`: the first `r` levels of `X`, with their inclusion
  `FurtherNotions.WeightFiltration.firstLevelsHom X h`.
-/

open Module Module.Grassmannian Topology

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {m r r' r'' : ℕ}

/-- The points `y 0, …, y (p + 1)` of the level `p` fit together like the faces of a point of the
level `p + 1`: for `p = 0` they lie over the same point of `Z`, for `p > 0` their faces agree. -/
def IsMatching (X : SmoothTruncation Z m) :
    ∀ (p : ℕ) (hp : p < m), (Fin (p + 2) → (X.obj ⟨p, hp⟩).points) → Prop
  | 0, hp, y => X.toBase ⟨0, hp⟩ (y 0) = X.toBase ⟨0, hp⟩ (y 1)
  | p + 1, hp, y => ∀ i j : Fin (p + 2), i ≤ j →
      X.face p hp i (y j.succ) = X.face p hp j (y i.castSucc)

/-- The semi-simplicial smooth projective variety `X` over `Z` with `m` levels is a
**hypercovering**: its level `0` maps onto `Z`, and points that fit together like the faces of a
simplex are the faces of a point. -/
structure IsHypercovering (X : SmoothTruncation Z m) : Prop where
  surjective_toBase : ∀ h : 0 < m, Function.Surjective (X.toBase ⟨0, h⟩)
  exists_face_eq : ∀ (p : ℕ) (hp : p + 1 < m)
    (y : Fin (p + 2) → (X.obj ⟨p, Nat.lt_of_succ_lt hp⟩).points),
    IsMatching X p (Nat.lt_of_succ_lt hp) y → ∃ x, ∀ i, X.face p hp i x = y i

/-- Points that fit together lie over the same point of `Z`. -/
theorem IsMatching.toBase_eq {X : SmoothTruncation Z m} {p : ℕ} {hp : p < m}
    {y : Fin (p + 2) → (X.obj ⟨p, hp⟩).points} (hy : IsMatching X p hp y) (i j : Fin (p + 2)) :
    X.toBase ⟨p, hp⟩ (y i) = X.toBase ⟨p, hp⟩ (y j) := by
  suffices h : ∀ i, X.toBase ⟨p, hp⟩ (y i) = X.toBase ⟨p, hp⟩ (y 0) from (h i).trans (h j).symm
  intro i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · rfl
  cases p with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact hy.symm
  | succ p =>
    rw [← X.toBase_face p hp 0, hy 0 i (Fin.zero_le _), X.toBase_face]
    rfl

section

variable {V' : Type} [AddCommGroup V'] [Module ℂ V'] {a' b' : ℕ}
  {Z' : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')}

/-- A **map of semi-simplicial smooth projective varieties over a map `g : Z' → Z`** from `D`, with
`r` levels, to the first levels of `E`: regular maps of the levels that commute with the faces, and
with `g` on the bases. -/
structure TruncationHomOver (g : Z' → Z) (h : r ≤ r') (D : SmoothTruncation Z' r)
    (E : SmoothTruncation Z r') where
  /-- The maps of the levels. -/
  toFun : ∀ (p : ℕ) (hp : p < r), (D.obj ⟨p, hp⟩).points → (E.obj ⟨p, hp.trans_le h⟩).points
  isRegular : ∀ p hp, IsRegularPairMap _ _ (toFun p hp)
  continuous : ∀ p hp, Continuous (toFun p hp)
  face_toFun : ∀ p hp i x, E.face p (hp.trans_le h) i (toFun (p + 1) hp x) =
    toFun p (Nat.lt_of_succ_lt hp) (D.face p hp i x)
  toBase_toFun : ∀ p hp x, E.toBase ⟨p, hp.trans_le h⟩ (toFun p hp x) = g (D.toBase ⟨p, hp⟩ x)

namespace TruncationHomOver

variable {h : r ≤ r'} {D : SmoothTruncation Z' r} {E : SmoothTruncation Z r'}

/-- The map of the realisations. -/
def realisation {g : Z' → Z} (f : TruncationHomOver g h D E) : C(D.Realisation, E.Realisation) where
  toFun := Quot.map (fun u => ⟨⟨u.1.1, u.1.2.trans_le h⟩, f.toFun u.1.1 u.1.2 u.2.1, u.2.2⟩) <| by
    rintro _ _ ⟨p, hp, i, x, t, rfl, rfl⟩
    exact ⟨p, hp.trans_le h, i, f.toFun (p + 1) hp x, t, rfl, by rw [f.face_toFun]⟩
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp (continuous_sigma fun p => (continuous_sigmaMk
      (σ := fun p : Fin r' => (E.obj p).points × stdSimplex ℝ (Fin (p.1 + 1)))
      (i := ⟨p.1, p.2.trans_le h⟩)).comp
        (((f.continuous p.1 p.2).comp continuous_fst).prodMk continuous_snd)))

/-- The map of the realisations is a map over `g`. -/
theorem realisationMap_comp_realisation {g : C(Z', Z)} (f : TruncationHomOver g h D E) :
    E.realisationMap.comp f.realisation = g.comp D.realisationMap := by
  ext u : 1
  exact Quot.inductionOn u fun u => f.toBase_toFun u.1.1 u.1.2 u.2.1

end TruncationHomOver

end

/-- The **maps of semi-simplicial smooth projective varieties over `Z`**. -/
abbrev TruncationHom (h : r ≤ r') (D : SmoothTruncation Z r) (E : SmoothTruncation Z r') : Type :=
  TruncationHomOver (id : Z → Z) h D E

namespace TruncationHom

variable {h : r ≤ r'} {D : SmoothTruncation Z r} {E : SmoothTruncation Z r'}
  (f : TruncationHom h D E)

/-- A map over `Z` is compatible with the maps of the levels to `Z`. -/
theorem toBase_toFun (p : ℕ) (hp : p < r) (x : (D.obj ⟨p, hp⟩).points) :
    E.toBase ⟨p, hp.trans_le h⟩ (f.toFun p hp x) = D.toBase ⟨p, hp⟩ x :=
  TruncationHomOver.toBase_toFun f p hp x

/-- The map of the realisations is a map over `Z`. -/
theorem realisationMap_comp_realisation : E.realisationMap.comp f.realisation = D.realisationMap :=
  TruncationHomOver.realisationMap_comp_realisation (g := .id Z) f

end TruncationHom

/-- The first `r` levels of a semi-simplicial smooth projective variety. -/
def firstLevels (X : SmoothTruncation Z m) (h : r ≤ m) : SmoothTruncation Z r where
  obj p := X.obj ⟨p.1, p.2.trans_le h⟩
  face p hp := X.face p (hp.trans_le h)
  isRegular_face p hp := X.isRegular_face p (hp.trans_le h)
  continuous_face p hp := X.continuous_face p (hp.trans_le h)
  face_face p hp := X.face_face p (hp.trans_le h)
  toBase p := X.toBase ⟨p.1, p.2.trans_le h⟩
  isRegular_toBase p := X.isRegular_toBase ⟨p.1, p.2.trans_le h⟩
  continuous_toBase p := X.continuous_toBase ⟨p.1, p.2.trans_le h⟩
  toBase_face p hp := X.toBase_face p (hp.trans_le h)

/-- The first levels of a hypercovering are a hypercovering. -/
theorem IsHypercovering.firstLevels {X : SmoothTruncation Z m} (hX : IsHypercovering X)
    (h : r ≤ m) : IsHypercovering (firstLevels X h) where
  surjective_toBase h0 := hX.surjective_toBase (h0.trans_le h)
  exists_face_eq p hp y hy := hX.exists_face_eq p (hp.trans_le h) y <| by
    cases p with
    | zero => exact hy
    | succ p => exact hy

/-- The inclusion of the first levels. -/
def firstLevelsHom (X : SmoothTruncation Z m) (h : r ≤ m) :
    TruncationHom h (firstLevels X h) X where
  toFun _ _ := id
  isRegular _ _ := isRegularPairMap_of_comap id .id (fun _ => (Submodule.comap_id _).symm)
    fun _ => (Submodule.comap_id _).symm
  continuous _ _ := continuous_id
  face_toFun _ _ _ _ := rfl
  toBase_toFun _ _ _ := rfl

namespace TruncationHom

/-- A map from a truncation with few levels, as a map to the first levels of the target. -/
def toFirstLevels {D : SmoothTruncation Z r'} {X : SmoothTruncation Z m} {h' : r' ≤ m}
    (f : TruncationHom h' D X) (h : r ≤ m) (hr : r' ≤ r) :
    TruncationHom hr D (WeightFiltration.firstLevels X h) where
  toFun := f.toFun
  isRegular := f.isRegular
  continuous := f.continuous
  face_toFun := f.face_toFun
  toBase_toFun := f.toBase_toFun

/-- The restriction of a map to the first levels. -/
def firstLevels {Y X : SmoothTruncation Z m} (f : TruncationHom le_rfl Y X) (h : r ≤ m) :
    TruncationHom le_rfl (WeightFiltration.firstLevels Y h) (WeightFiltration.firstLevels X h) where
  toFun p hp := f.toFun p (hp.trans_le h)
  isRegular p hp := f.isRegular p (hp.trans_le h)
  continuous p hp := f.continuous p (hp.trans_le h)
  face_toFun p hp := f.face_toFun p (hp.trans_le h)
  toBase_toFun p hp := f.toBase_toFun p (hp.trans_le h)

end TruncationHom

end FurtherNotions.WeightFiltration
