/-
The double complex of the cochains of a truncated semi-simplicial object.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Strict
import Mathlib.Algebra.BigOperators.Fin

/-!
# The double complex of a semi-cosimplicial cochain complex

Cochains on the levels of a semi-simplicial object with `m` levels are cochain complexes with face
maps from each level to the next one.  They form a double complex with `m` columns, whose horizontal
differential is the alternating sum of the face maps.

## Main definitions

* `FurtherNotions.WeightFiltration.CochainLevels k m`: semi-cosimplicial cochain complexes with `m`
  levels.
* `FurtherNotions.WeightFiltration.CochainLevels.doubleComplex`: their double complexes.
* `FurtherNotions.WeightFiltration.CochainLevels.Hom h K L`: the maps from the first levels of `K` to
  `L`, with the maps `FurtherNotions.WeightFiltration.CochainLevels.Hom.doubleHom` of double complexes.
-/

namespace FurtherNotions.WeightFiltration

universe u v v'

/-- A double alternating sum vanishes if its terms cancel in pairs. -/
theorem sum_sum_eq_zero {W : Type v} [AddCommGroup W] {n : ℕ} (g : Fin (n + 2) → Fin (n + 1) → W)
    (hg : ∀ i j : Fin (n + 1), i ≤ j → g j.succ i + g i.castSucc j = 0) :
    ∑ j, ∑ i, g j i = 0 := by
  have split (i : Fin (n + 1)) : ∑ j, g j i =
      (∑ j : Fin (n + 1), if i ≤ j then g j.succ i else 0) +
        ∑ j : Fin (n + 1), if j ≤ i then g j.castSucc i else 0 := by
    have h j : g j i = (if i.castSucc < j then g j i else 0) +
        if j ≤ i.castSucc then g j i else 0 := by
      rcases lt_or_ge i.castSucc j with h | h
      · rw [if_pos h, if_neg h.not_ge, add_zero]
      · rw [if_neg h.not_gt, if_pos h, zero_add]
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Fin.sum_univ_succ,
      Fin.sum_univ_castSucc (fun j => if j ≤ i.castSucc then g j i else 0)]
    simp [Fin.castSucc_lt_succ_iff, (Fin.castSucc_lt_last i).not_ge]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib,
    Finset.sum_comm (f := fun i j => if j ≤ i then g j.castSucc i else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exact hg i j h
  · exact add_zero 0

/-- A **semi-cosimplicial cochain complex** with `m` levels: a cochain complex for each level and
face maps from each level to the next one. -/
structure CochainLevels (k : Type u) [CommRing k] (m : ℕ) where
  /-- The cochains of degree `q` on the level `p`. -/
  X : Fin m → ℕ → Type v
  /-- The addition of cochains. -/
  [addCommGroup : ∀ p q, AddCommGroup (X p q)]
  /-- The scalar multiplication of cochains. -/
  [module : ∀ p q, Module k (X p q)]
  /-- The differentials of the levels. -/
  d : ∀ p q, X p q →ₗ[k] X p (q + 1)
  /-- The pull-backs along the face maps. -/
  face : ∀ (p : ℕ) (hp : p + 1 < m), Fin (p + 2) → ∀ q,
    X ⟨p, Nat.lt_of_succ_lt hp⟩ q →ₗ[k] X ⟨p + 1, hp⟩ q
  d_d : ∀ p q x, d p (q + 1) (d p q x) = 0
  face_d : ∀ p hp i q x, face p hp i (q + 1) (d _ q x) = d _ q (face p hp i q x)
  face_face : ∀ (p : ℕ) (hp : p + 1 + 1 < m) (i j : Fin (p + 2)), i ≤ j → ∀ q x,
    face (p + 1) hp j.succ q (face p (Nat.lt_of_succ_lt hp) i q x) =
      face (p + 1) hp i.castSucc q (face p (Nat.lt_of_succ_lt hp) j q x)

namespace CochainLevels

variable {k : Type u} [CommRing k] {m r : ℕ}

instance (K : CochainLevels.{u, v} k m) (p : Fin m) (q : ℕ) : AddCommGroup (K.X p q) :=
  K.addCommGroup p q

instance (K : CochainLevels.{u, v} k m) (p : Fin m) (q : ℕ) : Module k (K.X p q) := K.module p q

section

variable (K : CochainLevels.{u, v} k m)

/-- The alternating sum of the face maps. -/
def faceSum (p : ℕ) (hp : p + 1 < m) (q : ℕ) :
    K.X ⟨p, Nat.lt_of_succ_lt hp⟩ q →ₗ[k] K.X ⟨p + 1, hp⟩ q :=
  ∑ i : Fin (p + 2), (-1 : k) ^ (i : ℕ) • K.face p hp i q

/-- The horizontal differential is the alternating sum of the faces. -/
theorem faceSum_apply (p : ℕ) (hp : p + 1 < m) (q : ℕ) (x : K.X ⟨p, Nat.lt_of_succ_lt hp⟩ q) :
    K.faceSum p hp q x = ∑ i : Fin (p + 2), (-1 : k) ^ (i : ℕ) • K.face p hp i q x := by
  simp [faceSum]

/-- Two horizontal differentials in a row are zero. -/
theorem faceSum_faceSum (p : ℕ) (hp : p + 1 + 1 < m) (q : ℕ)
    (x : K.X ⟨p, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hp)⟩ q) :
    K.faceSum (p + 1) hp q (K.faceSum p (Nat.lt_of_succ_lt hp) q x) = 0 := by
  simp only [faceSum_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine sum_sum_eq_zero (fun j i => ((-1 : k) ^ (i : ℕ) * (-1) ^ (j : ℕ)) •
    K.face (p + 1) hp j q (K.face p (Nat.lt_of_succ_lt hp) i q x)) fun i j h => ?_
  rw [K.face_face p hp i j h, ← add_smul]
  simp [pow_succ, mul_comm]

/-- The horizontal differential commutes with the vertical one. -/
theorem faceSum_d (p : ℕ) (hp : p + 1 < m) (q : ℕ) (x : K.X ⟨p, Nat.lt_of_succ_lt hp⟩ q) :
    K.faceSum p hp (q + 1) (K.d _ q x) = K.d _ q (K.faceSum p hp q x) := by
  simp only [faceSum_apply, map_sum, map_smul, face_d]

/-- The **double complex** of a semi-cosimplicial cochain complex: its columns are the levels. -/
def doubleComplex : DoubleComplex.{u, v} k where
  X p q := ∀ h : PLift (p < m), K.X ⟨p, h.down⟩ q
  d p q := LinearMap.piMap fun h => K.d ⟨p, h.down⟩ q
  δ p q := LinearMap.pi fun h => K.faceSum p h.down q ∘ₗ LinearMap.proj ⟨Nat.lt_of_succ_lt h.down⟩
  d_d _ q _ := funext fun _ => K.d_d _ q _
  δ_δ p q _ := funext fun h => K.faceSum_faceSum p h.down q _
  δ_d p q _ := funext fun h => K.faceSum_d p h.down q _

end

/-- A **map of semi-cosimplicial cochain complexes** from the first levels of `K` to the levels of
`L`. -/
structure Hom (h : r ≤ m) (K : CochainLevels.{u, v} k m) (L : CochainLevels.{u, v'} k r) where
  /-- The maps of the levels. -/
  f : ∀ (p : ℕ) (hp : p < r) (q : ℕ), K.X ⟨p, hp.trans_le h⟩ q →ₗ[k] L.X ⟨p, hp⟩ q
  f_d : ∀ p hp q x, f p hp (q + 1) (K.d _ q x) = L.d _ q (f p hp q x)
  f_face : ∀ (p : ℕ) (hp : p + 1 < r) i q x,
    f (p + 1) hp q (K.face p (hp.trans_le h) i q x) =
      L.face p hp i q (f p (Nat.lt_of_succ_lt hp) q x)

namespace Hom

variable {h : r ≤ m} {K : CochainLevels.{u, v} k m} {L : CochainLevels.{u, v'} k r}

/-- The map of the double complexes. -/
def doubleHom (φ : Hom h K L) : DoubleComplex.Hom K.doubleComplex L.doubleComplex where
  f p q := LinearMap.pi fun i => φ.f p i.down q ∘ₗ LinearMap.proj ⟨i.down.trans_le h⟩
  f_d p q _ := funext fun i => φ.f_d p i.down q _
  f_δ p q x := funext fun i => by
    change φ.f (p + 1) i.down q (K.faceSum p (i.down.trans_le h) q _) = L.faceSum p i.down q _
    simp only [faceSum_apply, map_sum, map_smul, φ.f_face]
    rfl

/-- If each map of the levels is a quasi-isomorphism, so is the map of the double complexes. -/
theorem isQuasiIso_doubleHom {L : CochainLevels.{u, v'} k m} (φ : Hom le_rfl K L)
    (hφ : ∀ p hp, IsQuasiIso (K.d ⟨p, hp⟩) (L.d ⟨p, hp⟩) (φ.f p hp)) : φ.doubleHom.IsQuasiIso :=
  fun p => IsQuasiIso.pi fun i : PLift (p < m) => hφ p i.down

/-- If the maps of the levels below `r` are bijective, the map of the double complexes forgets the
columns from `r` on. -/
theorem isTruncation_doubleHom (φ : Hom h K L) (hφ : ∀ p hp q, Function.Bijective (φ.f p hp q)) :
    φ.doubleHom.IsTruncation r where
  bijective p hp q := by
    refine ⟨fun x y hxy => funext fun i => ?_, fun y => ?_⟩
    · exact (hφ p hp q).1 (congrFun hxy ⟨hp⟩)
    · obtain ⟨x, hx⟩ := (hφ p hp q).2 (y ⟨hp⟩)
      exact ⟨fun _ => x, funext fun _ => hx⟩
  eq_zero _ hp _ _ := funext fun i => absurd i.down hp.not_gt

end Hom

end CochainLevels

end FurtherNotions.WeightFiltration
