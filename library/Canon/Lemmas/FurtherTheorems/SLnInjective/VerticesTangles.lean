/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersPut
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowTangles
import Canon.Lemmas.FurtherTheorems.SLnInjective.VerticesBraids
import Canon.Lemmas.FurtherTheorems.SLnInjective.VerticesTop

/-!
# Tangles over a sink next to a source

A framed tangle over a row of vertices in which a sink is next to a source, and the framed tangles
over the row without these two vertices, with nested cups and a braid in their place, have the same
upper part.

## Main results

* `FurtherTheorems.SLnInjective.exists_pairTangles`: the framed tangles.
-/

open scoped Manifold ContDiff
open Set Skein TangleB CategoryTheory MonoidalCategory Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- Moved pairs of tangent vectors. -/
theorem tangentPairMap_add (s : Space) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (fun q => q + s) = shiftPair s := by
  simpa only [sub_neg_eq_add, neg_neg] using tangentPairMap_sub (-s)

/-- A member of a class, for another word. -/
theorem isMember_of_heq {u u' : List Bool} (hu : u = u') {g : FT.of u ⟶ FT.of []}
    {g' : FT.of u' ⟶ FT.of []} (hg : HEq g g') {a c : ℕ} {T : FramedTangleB a c}
    (h : FT.IsMember g T) : FT.IsMember g' T := by
  subst hu
  exact eq_of_heq hg ▸ h

/-- A member of a class between vertical strands, for other words. -/
theorem isMember_put {l l' r r' s t y : List Bool} {K : FT.of [] ⟶ FT.of y} (hl : l = l')
    (hr : r = r') (ht : t = l' ++ [] ++ r') (hs : s = l' ++ y ++ r') {g : FT.of s ⟶ FT.of []}
    {g' : (FT.of l ⊗ FT.of y) ⊗ FT.of r ⟶ FT.of []} (hg : HEq g' g) {a c : ℕ}
    {T : FramedTangleB a c} (h : FT.IsMember (((FT.of l ◁ K) ▷ FT.of r) ≫ g') T) :
    FT.IsMember (put K l' r' ht hs ≫ g) T := by
  subst hl hr hs ht
  obtain rfl := eq_of_heq hg
  have h1 : put K l r rfl rfl = (FT.of l ◁ K) ▷ FT.of r := eq_of_heq (heq_put ..)
  rwa [h1]

/-- The ends of the tangle over a row of vertices, and those over some more vertices. -/
theorem rowPlaces_append (n : ℕ) (w : Fin 3 → List Bool) (P P' : List (ℝ × Bool)) :
    rowPlaces n w (P ++ P') = rowPlaces n w P ++ rowPlaces n (fun _ => []) P' := by
  simp [rowPlaces, endPlaces]

/-- The picture of two neighbouring vertices. -/
theorem rowPicture_pair (n : ℕ) (b : Bool) (c : ℝ) :
    rowPicture n (fun _ => []) [(c + 1, !b), (c - 1, !!b)] =
      oriented b (upFan n (c + 1)) ∪ oriented (!b) (upFan n (c - 1)) := by
  simp [rowPicture, portPicture]

/-- **Tangles over a sink next to a source.**  Let `P₁` and `P₂` be the places of the vertices
beside a sink and a source.  Every class of tangles over the whole row has a member which has the
same upper part as members of the classes in which a braid on nested cups replaces the vertices. -/
theorem exists_pairTangles {n : ℕ} (hn : n = 2 ∨ n = 3) {w : Fin 3 → List Bool} {b : Bool} {c : ℝ}
    {P₁ P₂ : List (ℝ × Bool)} (hP : IsVertexRow (P₁ ++ (c + 1, !b) :: (c - 1, !!b) :: P₂))
    (hc : c ≤ -5) (h₁ : ∀ a ∈ P₁, c + 3 ≤ a.1) (h₂ : ∀ a ∈ P₂, a.1 ≤ c - 3) {v v' : List Bool}
    (hv : P₁.map Prod.snd = v) (hv' : P₂.map Prod.snd = v')
    (g : FT.of (portWord w ++ fans n (v ++ (!b) :: (!!b) :: v')) ⟶ FT.of []) :
    ∃ U : Set (TangentPair (𝓡 3) Space), (∀ y ∈ U, 9 / 8 ≤ y.1 0) ∧
      (∃ (a k : ℕ) (T : FramedTangleB a k), IsPlain T ∧
        IsOver n w (P₁ ++ (c + 1, !b) :: (c - 1, !!b) :: P₂) T ∧ FT.IsMember g T ∧
        facePicture n w (P₁ ++ (c + 1, !b) :: (c - 1, !!b) :: P₂) T =
          {y ∈ rowPicture n w (P₁ ++ (c + 1, !b) :: (c - 1, !!b) :: P₂) | y.1 0 ≤ 9 / 8} ∪ U) ∧
      ∀ σ, ∃ (a k : ℕ) (T : FramedTangleB a k), IsPlain T ∧ IsOver n w (P₁ ++ P₂) T ∧
        FT.IsMember (put (s := portWord w ++ fans n (v ++ v')) (nestedCups (!b) n ≫
          putRight (permBraid (!b) (armPerm n b σ)) (List.replicate n (!!b)))
            (portWord w ++ fans n v) (fans n v') (by simp [fans]) (by simp [fans]) ≫ g) T ∧
        facePicture n w (P₁ ++ P₂) T = {y ∈ rowPicture n w (P₁ ++ P₂) ∪
          tangentPairMap (J' := 𝓡 3) (fun q => q + !₂[1 / 8, c, 0]) '' cupPicture n b σ |
            y.1 0 ≤ 9 / 8} ∪ U := by
  choose a k C hC1 hC2 hC3 hC4 hC5 using exists_cupBraid hn b
  set M : List (ℝ × Bool) := [(c + 1, !b), (c - 1, !!b)] with hM
  set E : List (ℝ × Bool) → List (ℝ × Bool) := rowPlaces n fun _ => [] with hE
  have e1 : rowPlaces n w (P₁ ++ (c + 1, !b) :: (c - 1, !!b) :: P₂) =
      rowPlaces n w P₁ ++ E M ++ E P₂ := by
    rw [← rowPlaces_append, ← rowPlaces_append, List.append_assoc]
    rfl
  have e2 := rowPlaces_append n w P₁ P₂
  have hE' : ∀ P, (E P).map Prod.snd = fans n (P.map Prod.snd) := fun P => map_snd_rowPlaces
  have hD : (E M).map Prod.snd = List.replicate n (!b) ++ List.replicate n (!!b) := by
    simp [hE', fans, hM]
  have e3 : (rowPlaces n w P₁).map Prod.snd ++ (List.replicate n (!b) ++ List.replicate n (!!b)) ++
      (E P₂).map Prod.snd = portWord w ++ fans n (v ++ (!b) :: (!!b) :: v') := by
    rw [map_snd_rowPlaces, hE', hv, hv']
    simp [fans]
  -- the nested cups in the coordinates of the face
  have hC6 : ∀ σ, shiftPair !₂[1 / 8, 3, 0] ''
      (shiftPair (boxCoord (1 - c, 0, 0)) '' tanglePicture (C σ)) =
        {y ∈ tangentPairMap (J' := 𝓡 3) (fun q => q + !₂[1 / 8, c, 0]) '' cupPicture n b σ |
          y.1 0 ≤ 9 / 8} := fun σ => by
    have h2 : ∀ y : TangentPair (𝓡 3) Space, shiftPair !₂[1 / 8, 3, 0]
        (shiftPair (boxCoord (1 - c, 0, 0)) (shiftPair (-!₂[0, 2, 0]) y)) =
          shiftPair !₂[1 / 8, c, 0] y := fun y => tangentPair_ext (by
      show y.1 + -!₂[0, 2, 0] + boxCoord (1 - c, 0, 0) + !₂[1 / 8, 3, 0] = y.1 + !₂[1 / 8, c, 0]
      ext i
      fin_cases i <;> simp [boxCoord_apply]
      ring) rfl rfl
    have h3 : ∀ y : TangentPair (𝓡 3) Space,
      (shiftPair !₂[1 / 8, c, 0] y).1 0 = y.1 0 + 1 / 8 := fun y => rfl
    rw [hC5, tangentPairMap_sub, tangentPairMap_add, image_image, image_image]
    simp only [h2]
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨y, ⟨hy, hy1⟩, rfl⟩
      have hy1' : y.1 0 ≤ 1 := hy1
      refine ⟨mem_image_of_mem _ hy, ?_⟩
      rw [h3]
      linarith
    · rintro ⟨⟨y, hy, rfl⟩, hy1⟩
      rw [h3] at hy1
      exact ⟨y, ⟨hy, show y.1 0 ≤ 1 by linarith⟩, rfl⟩
  have hEm : ∀ {P : List (ℝ × Bool)} {p}, p ∈ E P →
      ∃ a ∈ P, ∃ j : Fin n, (3 - (a.1 + strandPos n j / 4), a.2) = p := fun hp =>
    (mem_rowPlaces.1 hp).resolve_left fun ⟨_, j, _⟩ => j.elim0
  have hj : ∀ {N : ℕ} (j : Fin N), -(1 / 4) ≤ strandPos N j / 4 ∧ strandPos N j / 4 ≤ 1 / 4 :=
    fun j => abs_le.1 (abs_strandPos_div_le j)
  obtain ⟨U, hU, ⟨a', k', T, hT, hgT, hTp⟩, hσ⟩ := exists_tangles hC3 (X := 1 - c) (Y := 5 - c)
    (by linarith) (fun σ => by rw [hC1]; ring) hC2 hC4 hD (e1 ▸ pairwise_rowPlaces hP)
    (R := E P₂) (fun p hp => by
      rcases mem_rowPlaces.1 hp with ⟨k, j, rfl⟩ | ⟨a, ha, j, rfl⟩
      · have h1 := hj j
        have h2 : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
        have h3 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
        simp only [strandPlace, portPlace]
        constructor <;> linarith
      · have h1 := hj j
        have h2 := h₁ a ha
        have h3 := hP.le a (by simp [ha])
        constructor <;> dsimp only <;> linarith) (fun p hp => by
      obtain ⟨a, ha, j, rfl⟩ := hEm hp
      have h1 := hj j
      simp only [hM, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> constructor <;> dsimp only <;> linarith) (fun p hp => by
      obtain ⟨a, ha, j, rfl⟩ := hEm hp
      have h1 := hj j
      have h2 := h₂ a ha
      dsimp only
      linarith) (fun σ z hz => by
      have h1 : (shiftPair !₂[1 / 8, 3, 0] z).1 0 = 9 / 8 := by
        show z.1 0 + 1 / 8 = 9 / 8
        rw [hz]
        norm_num
      have h2 := (bijective_shiftPair !₂[1 / 8, 3, 0]).1
      refine (h2.mem_set_image.symm.trans ?_).trans h2.mem_set_image
      rw [hC6, hE, shiftPair_image_vertPicture_rowPlaces]
      refine and_congr ?_ (iff_of_true h1.le ⟨?_, h1.le⟩)
      · rw [mem_image_cupPicture_iff _ (by rw [h1]; norm_num), hM, rowPicture_pair]
      · rw [h1]
        norm_num) (eqToHom (congrArg FT.of e3) ≫ g)
  rw [← e1] at hTp
  refine ⟨shiftPair !₂[1 / 8, 3, 0] '' U, ?_, ⟨a', k', T, hT, isOver_of_eq hTp fun y hy => ?_,
    isMember_of_heq e3 (eqToHom_comp_heq _ _) hgT, facePicture_eq hTp⟩, fun σ => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have := hU y hy
    show 9 / 8 ≤ y.1 0 + 1 / 8
    linarith
  · linarith [hU y hy]
  obtain ⟨a', k', T, hT, hgT, hTp⟩ := hσ σ
  rw [← e2] at hTp
  refine ⟨a', k', T, hT, isOver_of_eq hTp ?_, isMember_put (map_snd_rowPlaces.trans (by rw [hv]))
    ((hE' P₂).trans (by rw [hv'])) _ _ (eqToHom_comp_heq _ _) hgT,
      (facePicture_eq hTp).trans ?_⟩
  · rintro y (hy | hy)
    · have h1 := (hC6 σ).subset (mem_image_of_mem _ hy)
      rw [tangentPairMap_add] at h1
      obtain ⟨⟨z, hz, he⟩, -⟩ := h1
      have h2 := (bounds_of_mem_cupPicture hz).1
      have h3 : z.1 0 + 1 / 8 = y.1 0 + 1 / 8 :=
        congrArg (fun y : TangentPair (𝓡 3) Space => y.1 0) he
      linarith
    · linarith [hU y hy]
  · rw [image_union, hC6, ← union_assoc, ← sep_union]
    rfl

end FurtherTheorems.SLnInjective
