/-
Truncated semi-simplicial spaces with an augmentation.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.Augmentation
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.AugmentedCochains

/-!
# Augmented truncated spaces

A map from the lowest level of a truncated semi-simplicial space `D` to a space `Z` that agrees on
the two faces of each point of the next level gives an augmented semi-simplicial space: below the
levels of `D` there is `Z`, and above them there are empty spaces.  If the cochains of the augmented
space are exact, the cohomology of `Z` is that of the total complex of the levels of `D`.

## Main definitions

* `FurtherNotions.WeightFiltration.TruncatedSpace.Augmentation D Z`
* `FurtherNotions.WeightFiltration.TruncatedSpace.Augmentation.level`,
  `FurtherNotions.WeightFiltration.TruncatedSpace.Augmentation.face`: the augmented space.
* `FurtherNotions.WeightFiltration.TruncatedSpace.Augmentation.cohomologyMap`: the map from the
  cohomology of `Z` to that of the total complex.

## Main result

* `FurtherNotions.WeightFiltration.TruncatedSpace.Augmentation.cohomologyMap_bijective_of`
-/

open AlgebraicTopology

namespace FurtherNotions.WeightFiltration.TruncatedSpace

noncomputable section

universe u v w

variable {m : ℕ}

/-- An **augmentation** of a truncated semi-simplicial space. -/
@[ext]
structure Augmentation (D : TruncatedSpace.{u} m) (Z : Type u) [TopologicalSpace Z] where
  /-- The map from the lowest level. -/
  toFun : ∀ h : 0 < m, C(D.obj ⟨0, h⟩, Z)
  toFun_face : ∀ (h : 0 + 1 < m) x,
    toFun (Nat.lt_of_succ_lt h) (D.face 0 h 0 x) = toFun (Nat.lt_of_succ_lt h) (D.face 0 h 1 x)

namespace Augmentation

variable {D : TruncatedSpace.{u} m} {Z : Type u} [TopologicalSpace Z] (ε : D.Augmentation Z)

/-- The levels of the augmented space: `Z`, the levels of `D`, and empty spaces. -/
def level (_ : D.Augmentation Z) : ℕ → Type u
  | 0 => Z
  | p + 1 => Σ h : PLift (p < m), D.obj ⟨p, h.down⟩

/-- The topologies of the levels. -/
instance : ∀ p, TopologicalSpace (ε.level p)
  | 0 => inferInstanceAs (TopologicalSpace Z)
  | p + 1 => inferInstanceAs (TopologicalSpace (Σ h : PLift (p < m), D.obj ⟨p, h.down⟩))

/-- The inclusion of a level of `D`. -/
def incl (p : ℕ) (h : p < m) : C(D.obj ⟨p, h⟩, ε.level (p + 1)) :=
  ⟨fun x => (⟨⟨h⟩, x⟩ : Σ h : PLift (p < m), D.obj ⟨p, h.down⟩),
    continuous_sigmaMk (σ := fun h : PLift (p < m) => D.obj ⟨p, h.down⟩)⟩

/-- A level of the augmented space is a level of `D`. -/
def proj (p : ℕ) (h : p < m) : C(ε.level (p + 1), D.obj ⟨p, h⟩) :=
  ⟨fun x => x.2, continuous_sigma fun _ => continuous_id⟩

/-- A level of the augmented space is homeomorphic to the level of `D`. -/
def levelHomeo (p : ℕ) (h : p < m) : ε.level (p + 1) ≃ₜ D.obj ⟨p, h⟩ where
  toFun := ε.proj p h
  invFun := ε.incl p h
  continuous_toFun := (ε.proj p h).continuous
  continuous_invFun := (ε.incl p h).continuous

/-- The faces of the augmented space. -/
def face : ∀ p, Fin (p + 1) → C(ε.level (p + 1), ε.level p)
  | 0, _ => ⟨fun x => ε.toFun x.1.down x.2, continuous_sigma fun h => (ε.toFun h.down).continuous⟩
  | p + 1, i => ⟨fun x => ε.incl p (Nat.lt_of_succ_lt x.1.down) (D.face p x.1.down i x.2),
      continuous_sigma fun h => ((ε.incl p _).comp (D.face p h.down i)).continuous⟩

/-- The faces satisfy the semi-simplicial identities. -/
theorem face_face : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
    ε.face p i (ε.face (p + 1) j.succ x) = ε.face p j (ε.face (p + 1) i.castSucc x)
  | 0, i, j, _, x => by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact (ε.toFun_face x.1.down x.2).symm
  | p + 1, i, j, hij, x => congrArg (ε.incl p _) (D.face_face p x.1.down i j hij x.2)

section Shift

variable (k : Type w) [CommRing k] (A : Type v) [AddCommGroup A] [Module k A]

/-- The cochains of `D` are those of the augmented space without the first column. -/
def shift : DoubleComplex.Shift (augmentedCochains ε.face_face k A)
    (D.cochains k A).doubleComplex where
  f p q := LinearMap.pi fun h => singularCochainMap k A q (ε.incl p h.down)
  bijective p q := by
    constructor
    · intro x y hxy
      funext σ
      have h : p < m := (SingularSimplex.toMap σ (stdSimplex.vertex 0)).1.down
      have h1 (z : singularCochain (ε.level (p + 1)) A q) :
          singularCochainMap k A q (ε.proj p h) (singularCochainMap k A q (ε.incl p h) z) = z := by
        rw [← LinearMap.comp_apply, ← singularCochainMap_comp]
        exact LinearMap.congr_fun (singularCochainMap_id k A q) z
      rw [← h1 x, ← h1 y]
      exact congrFun (congrArg _ (congrFun hxy ⟨h⟩)) σ
    · intro y
      by_cases h : p < m
      · have h1 := singularCochainMap_comp k A q (ε.proj p h) (ε.incl p h)
        exact ⟨singularCochainMap k A q (ε.proj p h) (y ⟨h⟩), funext fun _ =>
          (LinearMap.congr_fun h1 _).symm.trans
            (LinearMap.congr_fun (singularCochainMap_id k A q) (y ⟨h⟩))⟩
      · exact ⟨0, funext fun h' => absurd h'.down h⟩
  f_d p q x := funext fun h => singularCochainMap_singularCoboundary k A q (ε.incl p h.down) x
  f_δ p q x := funext fun h => by
    refine Eq.trans ?_ ((D.cochains k A).faceSum_apply p h.down q
      (singularCochainMap k A q (ε.incl p (Nat.lt_of_succ_lt h.down)) x)).symm
    refine (congrArg (singularCochainMap k A q (ε.incl (p + 1) h.down))
      (LinearMap.sum_apply _ _ x)).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, map_smul]
    rfl

variable {k A}

/-- The augmentation on the lowest level is the pull-back. -/
theorem augment_apply_zero (a : ∀ q, singularCochain Z A q) (q : ℕ) (h : PLift (0 < m)) :
    (ε.shift k A).augment a 0 q h = singularCochainMap k A q (ε.toFun h.down) (a q) := by
  have h0 : (augmentedCochains ε.face_face k A).δ 0 q = singularCochainMap k A q (ε.face 0 0) := by
    simp
  exact congrArg (singularCochainMap k A q (ε.incl 0 h.down)) (LinearMap.congr_fun h0 (a q))

variable (k) in
/-- The pull-back of a cochain of `Z` to the lowest level. -/
def pullback (n : ℕ) : singularCochain Z A n →ₗ[k] (D.cochains k A).doubleComplex.Total :=
  (ε.shift k A).augment ∘ₗ LinearMap.single k (fun q => singularCochain Z A q) n

variable (k)

/-- The coboundary of a cochain of `Z`, in the first column. -/
theorem columnD_single {n : ℕ} (φ : singularCochain Z A n) :
    (augmentedCochains ε.face_face k A).columnD 0 (Pi.single n φ) =
      Pi.single (n + 1) (singularCoboundary k Z A n φ) := by
  funext q
  rcases q with _ | q
  · rfl
  · change singularCoboundary k Z A q (Pi.single n φ q) = _
    by_cases h : q = n
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (by omega), map_zero]

/-- The pull-back is a map of complexes. -/
theorem totalD_pullback {n : ℕ} (φ : singularCochain Z A n) :
    (D.cochains k A).doubleComplex.totalD (ε.pullback k n φ) =
      ε.pullback k (n + 1) (singularCoboundary k Z A n φ) :=
  ((ε.shift k A).totalD_augment _).trans (congrArg _ (ε.columnD_single k φ))

/-- The pull-back of a cochain of degree `n` has degree `n`. -/
theorem pullback_mem_homogeneous {n : ℕ} (φ : singularCochain Z A n) :
    ε.pullback k n φ ∈ (D.cochains k A).doubleComplex.homogeneous n :=
  (ε.shift k A).augment_mem_homogeneous fun _ hq => Pi.single_eq_of_ne hq φ

/-- The pull-back of a cocycle is a cocycle. -/
theorem pullback_mem_cocycles {n : ℕ} {φ : singularCochain Z A n}
    (hφ : φ ∈ singularCocyclesB k Z A n) :
    ε.pullback k n φ ∈ (D.cochains k A).doubleComplex.cocycles n := by
  refine ⟨ε.pullback_mem_homogeneous k φ, (ε.totalD_pullback k φ).trans ?_⟩
  rw [mem_singularCocycles_iff.1 hφ, map_zero]

/-- The pull-back of a coboundary is a coboundary. -/
theorem pullback_mem_coboundaries {n : ℕ} {φ : singularCochain Z A n}
    (hφ : φ ∈ singularCoboundariesB k Z A n) :
    ε.pullback k n φ ∈ (D.cochains k A).doubleComplex.coboundaries n := by
  refine DoubleComplex.mem_coboundaries_of_eq (ε.pullback_mem_homogeneous k φ) ?_
  rcases n with _ | n
  · rw [mem_singularCoboundaries_zero_iff.1 hφ, map_zero]
    exact ⟨0, map_zero _⟩
  · obtain ⟨η, rfl⟩ := hφ
    exact ⟨_, ε.totalD_pullback k η⟩

variable (A) in
/-- The **pull-back** from the cohomology of `Z` to that of the total complex of the levels. -/
def cohomologyMap (n : ℕ) :
    singularCohomologyB k Z A n →ₗ[k] (D.cochains k A).doubleComplex.Cohomology n :=
  Submodule.mapQ _ _ ((ε.pullback k n).restrict fun _ hφ => ε.pullback_mem_cocycles k hφ)
    fun _ hφ => ε.pullback_mem_coboundaries k hφ

/-- If the augmented complex is exact in the degrees `n` and `n + 1`, the pull-back is bijective in
degree `n`. -/
theorem cohomologyMap_bijective_of {n : ℕ}
    (h0 : ∀ x ∈ (augmentedCochains ε.face_face k A).cocycles n,
      ∃ y, (augmentedCochains ε.face_face k A).totalD y = x)
    (h1 : ∀ x ∈ (augmentedCochains ε.face_face k A).cocycles (n + 1),
      ∃ y, (augmentedCochains ε.face_face k A).totalD y = x) :
    Function.Bijective (ε.cohomologyMap k A n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨y, -, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change φ.1 ∈ singularCoboundariesB k Z A n
    obtain ⟨b, hb⟩ := (ε.shift k A).exists_columnD_eq h0 (a := Pi.single n φ.1)
      (fun q hq => Pi.single_eq_of_ne hq _) (by
        rw [columnD_single, mem_singularCocycles_iff.1 φ.2]
        exact Pi.single_zero _) ⟨y, hy⟩
    rw [← (congrFun hb n).trans (Pi.single_eq_same n φ.1)]
    rcases n with _ | n
    · exact Submodule.zero_mem _
    · exact ⟨b n, rfl⟩
  · intro c
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨a, ha, hda, y, hy⟩ := (ε.shift k A).exists_augment_eq h1 x.2
    have ha' : Pi.single n (a n) = a := by
      funext q
      by_cases hq : q = n
      · subst hq
        exact Pi.single_eq_same q _
      · rw [ha q hq, Pi.single_eq_of_ne hq]
    refine ⟨Submodule.Quotient.mk ⟨a n, congrFun hda (n + 1)⟩,
      ((Submodule.Quotient.eq _).2 ?_).symm⟩
    have h2 : ε.pullback k n (a n) = (ε.shift k A).augment a :=
      congrArg (ε.shift k A).augment ha'
    exact DoubleComplex.mem_coboundaries_of_eq
      (Submodule.sub_mem _ x.2.1 (ε.pullback_mem_homogeneous k (a n)))
      ⟨y, eq_sub_of_add_eq ((congrArg (_ + ·) h2).trans hy)⟩

end Shift

end Augmentation

end

end FurtherNotions.WeightFiltration.TruncatedSpace
