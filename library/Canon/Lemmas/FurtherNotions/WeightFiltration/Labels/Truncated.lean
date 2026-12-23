/-
Labelled cycles of truncated semi-simplicial spaces.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.AugmentedSpace
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.Labelling

/-!
# Labelled cycles of truncated spaces

The labelled cycles of a truncated semi-simplicial space are those of an augmented space with these
levels.

## Main results

* `FurtherNotions.WeightFiltration.IsTruncatedCycle.extend`,
  `FurtherNotions.WeightFiltration.IsLabelledCycle.restrict`.
-/

open AlgebraicTopology CategoryTheory Finsupp Simplicial Set

noncomputable section

namespace FurtherNotions.WeightFiltration

section

variable {S T S' T' : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace S']
  [TopologicalSpace T'] {b q n : ℕ}

/-- The images of labelled simplices. -/
def labelledMap (e : C(S, T)) (b q : ℕ) : LabelledChain S b q →ₗ[ℤ] LabelledChain T b q :=
  lmapDomain ℤ ℤ (Prod.map (e ∘ ·) (singularSimplexMap q e))

/-- The boundary of an image. -/
theorem simplexBoundary_labelledMap (e : C(S, T)) (z : LabelledChain S b (q + 1)) :
    simplexBoundary T b q (labelledMap e b (q + 1) z) =
      labelledMap e b q (simplexBoundary S b q z) := by
  unfold simplexBoundary labelledMap
  refine (lmapDomain_alternatingSum ?_ z).symm
  exact fun j u => Prod.ext rfl (δ_singularSimplexMap q e j u.2).symm

/-- Leaving out a label of an image. -/
theorem labelBoundary_labelledMap (e : C(S, T)) (z : LabelledChain S (b + 1) q) :
    labelBoundary T b q (labelledMap e (b + 1) q z) =
      labelledMap e b q (labelBoundary S b q z) := by
  unfold labelBoundary labelledMap
  refine (lmapDomain_alternatingSum ?_ z).symm
  exact fun _ _ => rfl

/-- The alternating sum of the images of an image. -/
theorem faceBoundary_labelledMap {e : Fin n → C(S, T)} {e' : Fin n → C(S', T')} {f : C(S, S')}
    {g : C(T, T')} (h : ∀ j x, e' j (f x) = g (e j x)) (z : LabelledChain S b q) :
    faceBoundary e' (labelledMap f b q z) = labelledMap g b q (faceBoundary e z) := by
  unfold faceBoundary labelledMap
  refine (lmapDomain_alternatingSum ?_ z).symm
  exact fun j u => Prod.ext (funext fun k => (h j (u.1 k)).symm)
    (SingularSimplex.ext_toMap fun _ => (h j _).symm)

/-- The images of simplices in the neighbourhoods of their labels. -/
theorem labelledMap_mem_near {e : C(S, T)} {N : S → Set S} {M : T → Set T}
    (h : ∀ x, MapsTo e (N x) (M (e x))) {z : LabelledChain S b q}
    (hz : z ∈ supported ℤ ℤ (near N b q)) :
    labelledMap e b q z ∈ supported ℤ ℤ (near M b q) := by
  refine lmapDomain_mem_supported (s := near N b q) ?_ hz
  exact fun u hu t j => h (u.1 j) (hu t j)

end

variable {m : ℕ} {D : TruncatedSpace.{0} m}

/-- The combinations `z p b q` of labelled simplices of the levels of a truncated semi-simplicial
space form a **labelled cycle**. -/
def IsTruncatedCycle (D : TruncatedSpace.{0} m) (z : ∀ p b q, LabelledChain (D.obj p) b q) : Prop :=
  ∀ (p : ℕ) (hp : p + 1 < m) (b q : ℕ),
    simplexBoundary _ b q (z ⟨p, Nat.lt_of_succ_lt hp⟩ b (q + 1)) =
      labelBoundary _ b q (z ⟨p, Nat.lt_of_succ_lt hp⟩ (b + 1) q) +
        (-1 : ℤ) ^ b • faceBoundary (D.face p hp) (z ⟨p + 1, hp⟩ b q)

variable {M : Type} [TopologicalSpace M] (ε : D.Augmentation M)

/-- The combinations of labelled simplices of the levels of `D`, as those of the augmented space. -/
def extend (z : ∀ p b q, LabelledChain (D.obj p) b q) (p b q : ℕ) :
    LabelledChain (ε.level (p + 1)) b q :=
  if h : p < m then labelledMap (ε.incl p h) b q (z ⟨p, h⟩ b q) else 0

/-- A labelled cycle of `D` without simplices of the last level is one of the augmented space. -/
theorem IsTruncatedCycle.extend {z : ∀ p b q, LabelledChain (D.obj p) b q}
    (hz : IsTruncatedCycle D z) (h0 : ∀ (p : Fin m) b q, p.1 + 1 = m → z p b q = 0) :
    IsLabelledCycle ε.face (WeightFiltration.extend ε z) := by
  intro p b q
  by_cases hp : p + 1 < m
  · have hp' := Nat.lt_of_succ_lt hp
    have h := congrArg (labelledMap (ε.incl p hp') b q) (hz p hp b q)
    have he := faceBoundary_labelledMap (e := D.face p hp) (e' := ε.face (p + 1))
      (f := ε.incl (p + 1) hp) (g := ε.incl p hp') (fun _ _ => rfl) (z ⟨p + 1, hp⟩ b q)
    rw [map_add, map_zsmul, ← simplexBoundary_labelledMap, ← labelBoundary_labelledMap, ← he] at h
    simp only [WeightFiltration.extend, dif_pos hp, dif_pos hp']
    exact h
  · have h (b q) : WeightFiltration.extend ε z p b q = 0 := by
      by_cases h : p < m
      · rw [WeightFiltration.extend, dif_pos h, h0 ⟨p, h⟩ b q (by simp; omega), map_zero]
      · exact dif_neg h
    rw [h, h, WeightFiltration.extend, dif_neg hp]
    simp

/-- The combinations of labelled simplices of the levels of `D` that those of the augmented space
give. -/
theorem labelledMap_proj_extend (z : ∀ p b q, LabelledChain (D.obj p) b q) (p : Fin m) (b q : ℕ) :
    labelledMap (ε.proj p p.2) b q (extend ε z p b q) = z p b q := by
  rw [extend, dif_pos p.2, labelledMap, labelledMap, lmapDomain_apply, lmapDomain_apply,
    ← mapDomain_comp]
  exact mapDomain_id

/-- The value of a cochain on the image of labelled simplices of the lowest level. -/
theorem linearCombination_faceSum_snd (h : 0 < m) {b q : ℕ} (a : singularCochain M ℚ q)
    (z : LabelledChain (ε.level 1) b q) :
    linearCombination ℤ a (faceSum ε.face 0 q (lmapDomain ℤ ℤ Prod.snd z)) =
      linearCombination ℤ (fun u => a (singularSimplexMap q (ε.toFun h) u.2))
        (labelledMap (ε.proj 0 h) b q z) := by
  have h' : faceSum ε.face 0 q = lmapDomain ℤ ℤ (singularSimplexMap q (ε.face 0 0)) := by
    simp [alternatingSum]
  have ha (u : LabelledSimplex (ε.level 1) b q) : a (singularSimplexMap q (ε.face 0 0) u.2) =
    a (singularSimplexMap q (ε.toFun h) (singularSimplexMap q (ε.proj 0 h) u.2)) := rfl
  rw [h', lmapDomain_apply, lmapDomain_apply, ← mapDomain_comp]
  refine (linearCombination_mapDomain ℤ _ z).trans ?_
  rw [labelledMap, lmapDomain_apply, linearCombination_mapDomain]
  exact congrArg (fun f => linearCombination ℤ f z) (funext ha)

/-- The simplices of the augmented space in the neighbourhoods of their labels. -/
theorem extend_mem_near {N : ∀ p, ε.level (p + 1) → Set (ε.level (p + 1))}
    {z : ∀ p b q, LabelledChain (D.obj p) b q}
    (hz : ∀ (p : Fin m) b q, z p b q ∈ supported ℤ ℤ
      (near (fun x => ε.incl p p.2 ⁻¹' N p (ε.incl p p.2 x)) b q)) (p b q : ℕ) :
    extend ε z p b q ∈ supported ℤ ℤ (near (N p) b q) := by
  by_cases h : p < m
  · rw [extend, dif_pos h]
    exact labelledMap_mem_near (fun x y hy => hy) (hz ⟨p, h⟩ b q)
  · rw [extend, dif_neg h]
    exact Submodule.zero_mem _

/-- A labelled cycle of the augmented space gives one of `D`. -/
theorem IsLabelledCycle.restrict {z : ∀ p b q, LabelledChain (ε.level (p + 1)) b q}
    (hz : IsLabelledCycle ε.face z) :
    IsTruncatedCycle D fun p b q => labelledMap (ε.proj p p.2) b q (z p b q) := by
  intro p hp b q
  have h := congrArg (labelledMap (ε.proj p (Nat.lt_of_succ_lt hp)) b q) (hz p b q)
  rwa [map_add, map_zsmul, ← simplexBoundary_labelledMap, ← labelBoundary_labelledMap,
    ← faceBoundary_labelledMap (e' := D.face p hp) (f := ε.proj (p + 1) hp) fun _ _ => rfl] at h

end FurtherNotions.WeightFiltration
