import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginCoordinates.Decomposables
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Contractions of the indecomposables at a point onto coordinates

Let `ε : R → k` be an augmentation and `g` a finite family of cycles of degree zero. A contraction
onto `g` consists of coordinates, which are derivations over `ε` that kill boundaries and are dual
to `g`, and a map `s` of degree one such that the identity is the projection to the coordinates
plus `ds + sd`, modulo decomposable elements. Over a field such a contraction exists as soon as
the indecomposable cycles without coordinates are indecomposable boundaries.

## Main definitions

* `CommDGAlgCat.PointContraction R ε g`: the contractions.

## Main results

* `CommDGAlgCat.exists_pointContraction`: existence over a field.
-/

universe u v

open DirectSum

namespace CommDGAlgCat

variable {k : Type u} {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- Coordinates dual to `g` and a homotopy from the identity to their projection, modulo the
decomposable elements. -/
structure PointContraction [CommRing k] (R : CommDGAlgCat.{u} k) (ε : R.obj.carrier →ₐ[k] k)
    (g : ι → R.obj.carrier) where
  /-- The coordinates. -/
  coord : ι → R.obj.carrier →ₗ[k] k
  /-- The homotopy. -/
  homotopy : R.obj.carrier →ₗ[k] R.obj.carrier
  coord_gen : ∀ i j, coord i (g j) = if i = j then 1 else 0
  coord_decomposable : ∀ i, ∀ x ∈ pointDecomposables R ε, coord i x = 0
  coord_d : ∀ i x, coord i (R.obj.d x) = 0
  coord_of_ne : ∀ i (m : ℤ), m ≠ 0 → ∀ x ∈ R.obj.deg m, coord i x = 0
  homotopy_mem : ∀ (m : ℤ), ∀ x ∈ R.obj.deg m, homotopy x ∈ R.obj.deg (m + 1)
  homotopy_decomposable : ∀ x ∈ pointDecomposables R ε, homotopy x ∈ pointDecomposables R ε
  sub_mem : ∀ x, x - ∑ i, coord i x • g i - (R.obj.d (homotopy x) + homotopy (R.obj.d x)) ∈
    pointDecomposables R ε

variable [Field k] {R : CommDGAlgCat.{u} k} {ε : R.obj.carrier →ₐ[k] k} {g : ι → R.obj.carrier}

/-- Over a field the differential modulo decomposables has a partial inverse in every degree. -/
theorem exists_partialInverse_d (R : CommDGAlgCat.{u} k) (ε : R.obj.carrier →ₐ[k] k) (m : ℤ) :
    ∃ σ : (R.obj.carrier ⧸ pointDecomposables R ε) →ₗ[k] R.obj.deg (m + 1),
      ∀ y ∈ R.obj.deg (m + 1), (pointDecomposables R ε).mkQ
        (R.obj.d (σ ((pointDecomposables R ε).mkQ (R.obj.d y))).1) =
          (pointDecomposables R ε).mkQ (R.obj.d y) := by
  let L := (pointDecomposables R ε).mkQ ∘ₗ R.obj.d ∘ₗ (R.obj.deg (m + 1)).subtype
  obtain ⟨τ, hτ⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨σ, hσ⟩ := LinearMap.exists_extend τ
  refine ⟨σ, fun y hy => ?_⟩
  have hy' : L ⟨y, hy⟩ ∈ LinearMap.range L := LinearMap.mem_range_self L _
  have h : σ (L ⟨y, hy⟩) = τ ⟨L ⟨y, hy⟩, hy'⟩ := LinearMap.congr_fun hσ ⟨_, hy'⟩
  show L (σ (L ⟨y, hy⟩)) = L ⟨y, hy⟩
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hτ ⟨L ⟨y, hy⟩, hy'⟩)

/-- **Existence of contractions over a field.** -/
theorem exists_pointContraction (hε : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ R.obj.deg n, ε x = 0)
    (hεd : ∀ x, ε (R.obj.d x) = 0) (hneg : ∀ x ∈ R.obj.deg (-1), x = 0)
    (hg : ∀ i, g i ∈ R.obj.deg 0) (hgd : ∀ i, R.obj.d (g i) = 0)
    (c : ι → R.obj.carrier →ₗ[k] k) (hcg : ∀ i j, c i (g j) = if i = j then 1 else 0)
    (hcN : ∀ i, ∀ x ∈ pointDecomposables R ε, c i x = 0) (hcd : ∀ i x, c i (R.obj.d x) = 0)
    (hc₀ : ∀ i (m : ℤ), m ≠ 0 → ∀ x ∈ R.obj.deg m, c i x = 0)
    (hexact : ∀ (m : ℤ), ∀ x ∈ R.obj.deg m, R.obj.d x ∈ pointDecomposables R ε →
      (∀ i, c i x = 0) → ∃ y ∈ R.obj.deg (m + 1), x - R.obj.d y ∈ pointDecomposables R ε) :
    Nonempty (PointContraction R ε g) := by
  classical
  set N := pointDecomposables R ε
  choose σ hσ using exists_partialInverse_d R ε
  have hσ_cast : ∀ {m m' : ℤ}, m' + 1 = m → ∀ q, (σ m' q).1 ∈ R.obj.deg m := fun h q =>
    h ▸ (σ _ q).2
  let P : R.obj.carrier →ₗ[k] R.obj.carrier := ∑ i, (c i).smulRight (g i)
  have hP : ∀ x, P x = ∑ i, c i x • g i := fun x => by simp [P]
  have hPmem : ∀ (m : ℤ), ∀ x ∈ R.obj.deg m, P x ∈ R.obj.deg m := fun m x hx => by
    rw [hP]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases eq_or_ne m 0 with rfl | hm
    · exact Submodule.smul_mem _ _ (hg i)
    · rw [hc₀ i m hm x hx, zero_smul]; exact zero_mem _
  have hcP : ∀ i x, c i (P x) = c i x := fun i x => by
    simp [hP, hcg]
  have hdP : ∀ x, R.obj.d (P x) = 0 := fun x => by simp [hP, hgd]
  -- the element of degree `m` to be written as a boundary
  let e (m : ℤ) : R.obj.carrier →ₗ[k] R.obj.carrier :=
    LinearMap.id - P - (R.obj.deg (m - 1 + 1)).subtype ∘ₗ σ (m - 1) ∘ₗ N.mkQ ∘ₗ R.obj.d
  have he : ∀ m x, e m x = x - P x - (σ (m - 1) (N.mkQ (R.obj.d x))).1 := fun m x => rfl
  let sm (m : ℤ) : R.obj.carrier →ₗ[k] R.obj.carrier :=
    (R.obj.deg (m + 1)).subtype ∘ₗ σ m ∘ₗ N.mkQ ∘ₗ e m
  let s : R.obj.carrier →ₗ[k] R.obj.carrier :=
    (DirectSum.toModule k ℤ R.obj.carrier fun m => sm m ∘ₗ (R.obj.deg m).subtype) ∘ₗ
      (decomposeLinearEquiv R.obj.deg).toLinearMap
  have hs : ∀ m, ∀ x ∈ R.obj.deg m, s x = (σ m (N.mkQ (e m x))).1 := fun m x hx => by
    show DirectSum.toModule k ℤ R.obj.carrier _ (decompose R.obj.deg x) = _
    rw [decompose_of_mem R.obj.deg hx, ← lof_eq_of k, toModule_lof]
    rfl
  have hσd : ∀ m, ∀ x ∈ R.obj.deg m,
      N.mkQ (R.obj.d (σ (m - 1) (N.mkQ (R.obj.d x))).1) = N.mkQ (R.obj.d x) := fun m x hx =>
    hσ (m - 1) x (by rwa [sub_add_cancel])
  have heN : ∀ m, ∀ x ∈ N, N.mkQ (e m x) = 0 := fun m x hx => by
    have h₁ : P x = 0 := by simp [hP, hcN _ x hx]
    have h₂ : N.mkQ (R.obj.d x) = 0 :=
      (Submodule.Quotient.mk_eq_zero N).2 (d_mem_pointDecomposables hε hεd hx)
    rw [he, h₁, h₂, map_zero, Submodule.coe_zero, sub_zero, sub_zero]
    exact (Submodule.Quotient.mk_eq_zero N).2 hx
  refine ⟨{ coord := c, homotopy := s, coord_gen := hcg, coord_decomposable := hcN,
            coord_d := hcd, coord_of_ne := hc₀, homotopy_mem := fun m x hx => ?_,
            homotopy_decomposable := fun x hx => ?_, sub_mem := fun x => ?_ }⟩
  · rw [hs m x hx]; exact (σ m _).2
  · rw [← sum_support_decompose R.obj.deg x, map_sum]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [hs m _ (decompose R.obj.deg x m).2, heN m _ (decompose_mem_pointDecomposables hx m),
      map_zero, Submodule.coe_zero]
    exact zero_mem _
  · induction x using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add x y hx hy =>
      convert add_mem hx hy using 1
      simp only [map_add, add_smul, Finset.sum_add_distrib]
      abel
    | @homogeneous m a =>
      obtain ⟨a, ha⟩ := a
      -- `e` has no coordinates and is a cycle modulo decomposables
      have hmem : e m a ∈ R.obj.deg m := by
        rw [he]
        exact sub_mem (sub_mem ha (hPmem m a ha)) (hσ_cast (sub_add_cancel m 1) _)
      have hde : R.obj.d (e m a) ∈ N := by
        refine (Submodule.Quotient.mk_eq_zero N).1 ?_
        show N.mkQ (R.obj.d (e m a)) = 0
        rw [he]
        simp only [map_sub, hdP, sub_zero]
        rw [hσd m a ha, sub_self]
      have hce : ∀ i, c i (e m a) = 0 := fun i => by
        rw [he, map_sub, map_sub, hcP, sub_self, zero_sub, neg_eq_zero]
        rcases eq_or_ne m 0 with rfl | hm
        · have hda : R.obj.d a = 0 :=
            hneg _ (by simpa using R.obj.d_mem (n := (0 : ℤ)) ha)
          rw [hda]
          simp
        · exact hc₀ i m hm _ (hσ_cast (sub_add_cancel m 1) _)
      obtain ⟨y, hy, hey⟩ := hexact m _ hmem hde hce
      have hq : N.mkQ (e m a) = N.mkQ (R.obj.d y) := (Submodule.Quotient.eq N).2 hey
      have hsa : N.mkQ (R.obj.d (s a)) = N.mkQ (e m a) := by
        rw [hs m a ha, hq]
        exact hσ m y hy
      have hsd : s (R.obj.d a) = (σ (m - 1) (N.mkQ (R.obj.d a))).1 := by
        rw [hs (m - 1) _ (R.obj.d_mem ha), he]
        simp [hP, hcd, R.obj.d_d]
      refine (Submodule.Quotient.mk_eq_zero N).1 ?_
      show N.mkQ (a - ∑ i, c i a • g i - (R.obj.d (s a) + s (R.obj.d a))) = 0
      rw [hsd, map_sub, map_add, hsa, he, ← hP]
      simp only [map_sub]
      abel

end CommDGAlgCat
