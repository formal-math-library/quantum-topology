/-
Isomorphisms of ladders as isomorphisms of webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.GradedCalculus
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Values
import Canon.Lemmas.FoamCategories.Sl2.Webs.DrawnMovies

/-!
# Isomorphic ladders have isomorphic webs

Combinations of foams between two ladders are combinations of movies when the ladders are drawn in
enough rows.  So isomorphisms between ladders, and decompositions of a ladder as a sum of two shifts
of another one, give the same for the webs.

* `FoamCat.Sl2.DrawnIn`: two ladders drawn in equally many rows of two webs.
* `FoamCat.Sl2.LadderIso.exists_webIso`, `FoamCat.Sl2.SplitsTwo.exists_webSplits`: the results.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ : Labels m}
  {u v : List (Rung m)} {p q : Rows m} {H₀ H : ℤ × ℤ →₀ ℤ} {c c' e : Cell m} {d : ℤ}

/-- Two ladders drawn in equally many rows of two webs that agree elsewhere. -/
structure DrawnIn (ℓ : Labels m) (u v : List (Rung m)) (p q : Rows m) (H₀ H : ℤ × ℤ →₀ ℤ) :
    Prop where
  /-- The first ladder. -/
  reduce_eq : p.reduceOption = u
  /-- The second ladder. -/
  reduce_eq' : q.reduceOption = v
  /-- The ladders have equally many rows. -/
  length_eq : q.length = p.length
  /-- The first web shows the first ladder. -/
  shows : Shows ℓ p H₀
  /-- The second web shows the second ladder. -/
  shows' : Shows ℓ q H
  /-- The webs agree elsewhere. -/
  agree : AgreeOutside m p.length H₀ H

/-- The two ladders may change places. -/
theorem DrawnIn.symm (h : DrawnIn ℓ u v p q H₀ H) : DrawnIn ℓ v u q p H H₀ :=
  ⟨h.2, h.1, h.3.symm, h.5, h.4, fun i j hij => (h.6 i j (by rwa [h.3] at hij)).symm⟩

/-- Combinations of foams of one degree are combinations of movies, given enough rows. -/
theorem exists_cellMatrix_mem (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0)
    (hc : c ∈ cellsDeg (some ℓ) u v d) : ∃ N : ℕ, ∀ p q H₀ H, DrawnIn ℓ u v p q H₀ H →
      N ≤ p.length → cellMatrix φ p q H₀ H c ∈ movieHom φ (ladderBricks m p.length) H₀ H d := by
  obtain ⟨hc, hd⟩ := hc
  have key := proj_of_mem hd d
  rw [if_pos rfl] at key
  rw [← key]
  clear key hd
  induction hc using Submodule.span_induction with
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    obtain ⟨N, hN⟩ := exists_length_le (ℓ := ℓ) u l
    refine ⟨N, fun p q H₀ H h hp => ?_⟩
    obtain ⟨rfl, rfl, hpq, h₀, h₁, ha⟩ := h
    obtain ⟨n, T, hT⟩ := exists_draws hpq.symm h₀ h₁ ha hl fun d₁ d₂ w e hw =>
      (hN d₁ d₂ w e hw).trans hp
    rw [proj_of_mem (prod_mem_homogeneousPart l)]
    split_ifs with hd
    · obtain ⟨M, e, k, hM, hk, he, hMc⟩ := (hT.hasMovie hφ h0).exists_movie
      exact Submodule.subset_span ⟨M, e, n, k, hM, hk, he.trans hd.symm, hMc.symm⟩
    · rw [map_zero]
      exact zero_mem _
  | zero => exact ⟨0, fun _ _ _ _ _ _ => by simp⟩
  | add c c' _ _ h h' =>
    obtain ⟨N, hN⟩ := h
    obtain ⟨N', hN'⟩ := h'
    refine ⟨max N N', fun p q H₀ H h hp => ?_⟩
    rw [map_add, map_add]
    exact add_mem (hN p q H₀ H h ((le_max_left _ _).trans hp))
      (hN' p q H₀ H h ((le_max_right _ _).trans hp))
  | smul a c _ h =>
    obtain ⟨N, hN⟩ := h
    refine ⟨N, fun p q H₀ H h hp => ?_⟩
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ _ (hN p q H₀ H h hp)

variable [FoamRelations m]

/-- The matrices of combinations of foams between two ladders and back have as product the matrix of
any combination congruent to the composite. -/
theorem DrawnIn.mul_eq (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0)
    (h : DrawnIn ℓ u v p q H₀ H) (hc : c ∈ foamCells (some ℓ) u v)
    (hc' : c' ∈ foamCells (some ℓ) v u) (he : c * c' - e ∈ foamIdeal (some ℓ) u u) :
    cellMatrix φ p q H₀ H c * cellMatrix φ q p H H₀ c' = cellMatrix φ p p H₀ H₀ e := by
  obtain ⟨rfl, rfl, hpq, h₀, h₁, ha⟩ := h
  rw [cellMatrix_mul hφ h₀ h₁ hpq ha hc]
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (cellMatrix_eq_zero hφ h0 h₀ ?_ he))
  exact ideal_le_cells _ _ _ he

/-- **Isomorphic ladders have isomorphic webs**, given enough rows. -/
theorem LadderIso.exists_webIso (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0)
    (h : LadderIso (some ℓ) u v) : ∃ N : ℕ, ∀ p q H₀ H, DrawnIn ℓ u v p q H₀ H → N ≤ p.length →
      WebIso φ (ladderBricks m p.length) H₀ H := by
  obtain ⟨α, hα, β, hβ, h₁, h₂⟩ := h
  obtain ⟨N, hN⟩ := exists_cellMatrix_mem hφ h0 hα
  obtain ⟨N', hN'⟩ := exists_cellMatrix_mem hφ h0 hβ
  refine ⟨max N N', fun p q H₀ H h hp => ⟨_, hN p q H₀ H h ((le_max_left _ _).trans hp), _,
    h.length_eq ▸ hN' q p H H₀ h.symm (h.length_eq ▸ (le_max_right _ _).trans hp), ?_, ?_⟩⟩
  · rw [h.mul_eq hφ h0 hα.1 hβ.1 h₁, cellMatrix_one hφ h.shows]
  · rw [h.symm.mul_eq hφ h0 hβ.1 hα.1 h₂, cellMatrix_one hφ h.shows']

/-- **If a ladder is the sum of two shifts of another one, then so are the webs**, given enough
rows. -/
theorem SplitsTwo.exists_webSplits (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0)
    (h : SplitsTwo (some ℓ) u v) : ∃ N : ℕ, ∀ p q H₀ H, DrawnIn ℓ u v p q H₀ H → N ≤ p.length →
      WebSplits φ (ladderBricks m p.length) H₀ H := by
  obtain ⟨a, ha, b, hb, a', ha', b', hb', h₁, h₂, h₃, h₄, h₅⟩ := h
  obtain ⟨N₁, hN₁⟩ := exists_cellMatrix_mem hφ h0 ha
  obtain ⟨N₂, hN₂⟩ := exists_cellMatrix_mem hφ h0 hb
  obtain ⟨N₃, hN₃⟩ := exists_cellMatrix_mem hφ h0 ha'
  obtain ⟨N₄, hN₄⟩ := exists_cellMatrix_mem hφ h0 hb'
  refine ⟨N₁ + N₂ + N₃ + N₄, fun p q H₀ H h hp => ⟨_, hN₁ p q H₀ H h (by omega), _,
    h.length_eq ▸ hN₂ q p H H₀ h.symm (by have := h.length_eq; omega), _,
    hN₃ p q H₀ H h (by omega), _,
    h.length_eq ▸ hN₄ q p H H₀ h.symm (by have := h.length_eq; omega), ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [h.symm.mul_eq hφ h0 hb.1 ha.1 h₁, cellMatrix_one hφ h.shows']
  · rw [h.symm.mul_eq hφ h0 hb'.1 ha'.1 h₂, cellMatrix_one hφ h.shows']
  · rw [h.symm.mul_eq hφ h0 hb.1 ha'.1 (e := 0) (by rwa [sub_zero]), map_zero]
  · rw [h.symm.mul_eq hφ h0 hb'.1 ha.1 (e := 0) (by rwa [sub_zero]), map_zero]
  · rw [h.mul_eq hφ h0 ha.1 hb.1 (e := 1 - a' * b') (by rwa [sub_sub_eq_add_sub]),
      h.mul_eq hφ h0 ha'.1 hb'.1 (e := a' * b') (by rw [sub_self]; exact zero_mem _), ← map_add,
      sub_add_cancel, cellMatrix_one hφ h.shows]

end FoamCat.Sl2
