/-
Maps from the realisation of a truncated semi-simplicial space that come from its level zero.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Realisation.Comparison

/-!
# Augmentations

A map of all levels of a truncated semi-simplicial space `D` to a space `Y` that is compatible with
the faces gives a map from the realisation to `Y`.  In the cohomology of the total complex of the
levels, the pull-back of a class of `Y` is represented by its pull-back to the level `0`, as long as
the degree is small.

## Main definitions

* `FurtherNotions.WeightFiltration.TruncatedSpace.constant Y m`: the constant semi-simplicial space.

## Main results

* `FurtherNotions.WeightFiltration.TruncatedSpace.comparison_sub_mem_coboundaries`: this fact.
-/

open AlgebraicTopology

universe u v w

namespace FurtherNotions.WeightFiltration.TruncatedSpace

noncomputable section

variable (Y : Type u) [TopologicalSpace Y] (m : ℕ)

/-- The constant semi-simplicial space. -/
@[reducible] def constant : TruncatedSpace.{u} m where
  obj _ := Y
  face _ _ _ := ContinuousMap.id Y
  face_face _ _ _ _ _ _ := rfl

variable {Y m} {k : Type w} [CommRing k] {A : Type v} [AddCommGroup A] [Module k A]

/-- The alternating sum of the faces of the constant semi-simplicial space. -/
theorem faceSum_constant {p : ℕ} (hp : p + 1 < m) {q : ℕ} (φ : singularCochain Y A q) :
    ((constant Y m).cochains k A).faceSum p hp q φ = if Even p then 0 else φ := by
  rw [CochainLevels.faceSum_apply]
  simp only [singularCochainMap_id, LinearMap.id_apply]
  rw [← Finset.sum_smul, Fin.sum_neg_one_pow]
  simp [Nat.even_add, ite_smul]

/-- In the total complex of the constant semi-simplicial space, a cocycle of small degree is, up to
a coboundary, its column `0`. -/
theorem sub_single_mem_coboundaries {n : ℕ} (hn : n + 1 < m)
    {x : ((constant Y m).cochains k A).doubleComplex.Total}
    (hx : x ∈ ((constant Y m).cochains k A).doubleComplex.cocycles n) :
    x - Pi.single 0 (x 0) ∈ ((constant Y m).cochains k A).doubleComplex.coboundaries n := by
  have hD : ∀ p q, ((constant Y m).cochains k A).doubleComplex.totalD x p q = 0 := fun p q => by
    rw [hx.2]
    rfl
  -- the cocycle condition in the even columns
  have h₀ : ∀ p (h : PLift (p + 1 < m)), Even p → x (p + 1) 0 h = 0 := by
    intro p h hp
    by_cases h' : p + 1 + 1 < m
    · have := congrFun (hD (p + 2) 0) ⟨h'⟩
      rw [DoubleComplex.totalD_succ_zero] at this
      have h2 := (faceSum_constant h' (x (p + 1) 0 h)).symm.trans this
      rwa [if_neg (by simpa [Nat.even_add_one] using hp)] at h2
    · have := hx.1 (p + 1) 0 (by omega)
      rw [this]
      rfl
  have h₁ : ∀ p q (h : PLift (p + 1 < m)), Even p → x (p + 1) (q + 1) h =
      if h' : p + 1 + 1 < m then -singularCoboundary k Y A q (x (p + 2) q ⟨h'⟩) else 0 := by
    intro p q h hp
    split_ifs with h'
    · have := congrFun (hD (p + 2) (q + 1)) ⟨h'⟩
      rw [DoubleComplex.totalD_succ_succ] at this
      have h2 : (-1 : k) ^ (p + 2) • singularCoboundary k Y A q (x (p + 2) q ⟨h'⟩) +
          ((constant Y m).cochains k A).faceSum (p + 1) h' (q + 1) (x (p + 1) (q + 1) h) = 0 := this
      rw [faceSum_constant, if_neg (by simpa [Nat.even_add_one] using hp),
        (show Even (p + 2) by simpa [Nat.even_add_one] using hp).neg_one_pow, one_smul] at h2
      exact eq_neg_of_add_eq_zero_right h2
    · have := hx.1 (p + 1) (q + 1) (by omega)
      rw [this]
      rfl
  have hs : ∀ p, (x - Pi.single 0 (x 0) : ((constant Y m).cochains k A).doubleComplex.Total) p =
      if p = 0 then 0 else x p := by
    intro p
    rcases eq_or_ne p 0 with rfl | hp
    · rw [Pi.sub_apply, Pi.single_eq_same, sub_self, if_pos rfl]
    · rw [Pi.sub_apply, Pi.single_eq_of_ne hp, sub_zero, if_neg hp]
  -- the odd columns are those behind them
  obtain ⟨y, hy⟩ : ∃ y : ((constant Y m).cochains k A).doubleComplex.Total, ∀ p q h,
      y p q h = if h' : p + 1 < m then if Even p then 0 else x (p + 1) q ⟨h'⟩ else 0 :=
    ⟨fun p q h => if h' : p + 1 < m then if Even p then 0 else x (p + 1) q ⟨h'⟩ else 0,
      fun _ _ _ => rfl⟩
  refine ⟨y, fun p q hpq => funext fun h => ?_, funext fun p => funext fun q => funext fun h => ?_⟩
  · have := hx.1 (p + 1) q (by omega)
    rw [hy, this]
    split_ifs <;> rfl
  rcases p with _ | p <;> rcases q with _ | q
  · rw [hs, if_pos rfl, DoubleComplex.totalD_zero_zero]
    rfl
  · rw [hs, if_pos rfl, DoubleComplex.totalD_zero_succ]
    change singularCoboundary k Y A q (y 0 q h) = 0
    simp [hy]
  · rw [hs, if_neg p.succ_ne_zero, DoubleComplex.totalD_succ_zero]
    refine (faceSum_constant h.down (y p 0 _)).trans ?_
    rw [hy, dif_pos h.down]
    split_ifs with hp
    · exact (h₀ p h hp).symm
    · rfl
  · rw [hs, if_neg p.succ_ne_zero, DoubleComplex.totalD_succ_succ]
    change (-1 : k) ^ (p + 1) • singularCoboundary k Y A q (y (p + 1) q h) +
      ((constant Y m).cochains k A).faceSum p h.down (q + 1) (y p (q + 1) _) = x (p + 1) (q + 1) h
    rw [faceSum_constant, hy, hy, dif_pos h.down]
    by_cases hp : Even p
    · rw [if_pos hp, add_zero, h₁ p q h hp, hp.add_one.neg_one_pow]
      split_ifs <;> simp_all [Nat.even_add_one]
    · rw [if_neg hp, if_neg hp]
      split_ifs <;> simp_all

variable (Y m) in
/-- The projection of the realisation of the constant semi-simplicial space. -/
def constantProj : C((constant Y m).Realisation, Y) where
  toFun := Quot.lift (fun u => u.2.1) <| by
    rintro _ _ ⟨p, hp, i, x, t, rfl, rfl⟩
    rfl
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun _ => continuous_fst)

/-- The pull-back of a cochain to the realisation of the constant semi-simplicial space is the
cochain itself in the column `0`. -/
theorem comparison_constantProj {n : ℕ} (ψ : singularCochain Y A n) (h : PLift (0 < m)) :
    (constant Y m).comparison k n (singularCochainMap k A n (constantProj Y m) ψ) 0 n h = ψ := by
  rw [comparison_apply (zero_add n), slant_zero, ← LinearMap.comp_apply, ← singularCochainMap_comp]
  exact LinearMap.congr_fun (singularCochainMap_id k A n) ψ

/-- **Augmentations.**  Let a semi-simplicial space `D` be augmented to `Y`.  In the total complex
of the cochains of the levels, the pull-back of a cocycle of `Y` to the realisation is, up to a
coboundary, its pull-back to the level `0`. -/
theorem comparison_sub_mem_coboundaries {D : TruncatedSpace.{u} m}
    (f : Hom le_rfl D (constant Y m)) {n : ℕ} (hn : n + 1 < m) {ψ : singularCochain Y A n}
    (hψ : ψ ∈ singularCocyclesB k Y A n) {x : (D.cochains k A).doubleComplex.Total}
    (hx : ∀ h, x 0 n h = singularCochainMap k A n (f.toFun 0 h.down) ψ)
    (hx' : ∀ p q, ¬(p = 0 ∧ q = n) → x p q = 0) :
    D.comparison k n (singularCochainMap k A n ((constantProj Y m).comp f.realisation) ψ) - x ∈
      (D.cochains k A).doubleComplex.coboundaries n := by
  have h1 : singularCochainMap k A n (constantProj Y m) ψ ∈ singularCocyclesB k _ A n := by
    change singularCoboundary k _ A n _ = 0
    rw [← singularCochainMap_singularCoboundary, show singularCoboundary k Y A n ψ = 0 from hψ,
      map_zero]
  have h2 := (f.cochains k A).doubleHom.total_mem_coboundaries
    (sub_single_mem_coboundaries hn ((constant Y m).comparison_mem_cocycles k h1))
  rw [map_sub, ← comparison_map] at h2
  rw [singularCochainMap_comp, LinearMap.comp_apply]
  convert h2 using 2
  funext p q h
  rw [DoubleComplex.Hom.total_apply]
  by_cases hp : p = 0
  · subst hp
    rw [Pi.single_eq_same]
    by_cases hq : q = n
    · subst hq
      exact (hx h).trans (congrArg (singularCochainMap k A q (f.toFun 0 h.down))
        (comparison_constantProj ψ h).symm)
    · rw [hx' 0 q (by simp [hq]), comparison_apply_of_ne (by simpa using hq), map_zero]
  · rw [hx' p q (by simp [hp]), Pi.single_eq_of_ne hp]
    exact congrFun (map_zero ((f.cochains k A).doubleHom.f p q)).symm h

end

end FurtherNotions.WeightFiltration.TruncatedSpace
