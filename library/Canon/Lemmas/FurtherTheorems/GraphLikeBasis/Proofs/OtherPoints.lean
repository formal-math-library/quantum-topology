/-
Turnbacks under the linear maps of the Temperley-Lieb category at a banded point.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.IntegralPaths
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Turnbacks

/-!
# Turnbacks under the maps at a banded point

The maps of the Temperley-Lieb category at one banded point have straight lines at the others, so
they keep the turnbacks there.  A turnback at the point itself is killed by the morphisms that the
cap with its cup kills.  The 3-manifold stays the same, so integral morphisms give integral
combinations of its tangles.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_drawnMap_rawMk`: the 3-manifold stays the same.
* `FurtherTheorems.GraphLikeBasis.drawnMap_congr`: the map depends on the matchings only.
* `FurtherTheorems.GraphLikeBasis.stripMap_mem_span_turnsBackAt`: turnbacks at other points.
* `FurtherTheorems.GraphLikeBasis.stripMap_eq_zero_of_turnsBackAt`: turnbacks at the point itself.
* `FurtherTheorems.GraphLikeBasis.stripMap_mem_span_rawMk`: integral morphisms.
-/

noncomputable section

open BordismB CategoryTheory Function Set GilmerMasbaum FurtherNotions.PointAction
open Canon (PlanarMatching TLCat)
open Canon.PlanarMatching (capCup)
open Canon.TL (diagram integralHoms)
open WRT (BandedPoints PointFilling)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

variable {S : ExtendedSurface} {B : BandedPoints S} {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
  (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {c c' : Fin B.count → ℕ}
  {T T' : Fin B.count → Set (ℝ × ℝ)} {V V' : Set (BordismB.cylinder S.surface).carrier}

/-- The map of a drawn tangle takes a 3-manifold with a tangle to the same 3-manifold with another
tangle. -/
theorem exists_drawnMap_rawMk (hV : IsDrawnTangle B c c' T V) (F : PointFilling (B.recolour c')) :
    ∃ (L : Set F.2.1.toBordismB.carrier)
      (hL : (B.recolour c).IsTangle F.2.1.toBordismB.outCollar L),
      drawnMap hp hA hV (rawMk p A F) = rawMk p A (⟨F.1, F.2.1, L, hL⟩ : PointFilling _) := by
  obtain ⟨j₁, j₂, hj, -⟩ := F.exists_isGluing_cylinder_self
  exact ⟨_, hV.isThrough.isTangle hj, throughMap_rawMk hp hA _ _ hj rfl⟩

variable {δ : ℂ} (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ0 : δ ≠ 0)
include hδ hδ0

/-- Drawings of the same matchings with the same numbers of circles have equal maps. -/
theorem drawnMap_congr {D : ∀ l, PlanarMatching (c l) (c' l)} {q : Fin B.count → ℕ}
    (hV : IsDrawnTangle B c c' T V) (hV' : IsDrawnTangle B c c' T' V')
    (h : ∀ l, IsDrawing (D l) (q l) (T l)) (h' : ∀ l, IsDrawing (D l) (q l) (T' l)) :
    drawnMap hp hA hV = drawnMap hp hA hV' := by
  classical
  suffices H : ∀ (s : Finset (Fin B.count)) {U : Set (BordismB.cylinder S.surface).carrier}
      (hU : IsDrawnTangle B c c' (s.piecewise T' T) U), drawnMap hp hA hU = drawnMap hp hA hV by
    have := H Finset.univ (U := V') (by simpa using hV')
    simpa using this.symm
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro U hU
    simp only [Finset.piecewise_empty] at hU
    exact hU.throughMap_eq hp hA (fun l z hz => abs_le.2 ⟨by
      linarith [(tangle_level_mem (h l).isPlanarTangle hz).1], by
      linarith [(tangle_level_mem (h l).isPlanarTangle hz).2]⟩) hV
  | insert i s hi ih =>
    intro U hU
    have hs : ∀ (t : Finset (Fin B.count)) l, IsDrawing (D l) (q l) (t.piecewise T' T l) :=
      fun t l => by
        by_cases hl : l ∈ t
        · rw [Finset.piecewise_eq_of_mem _ _ _ hl]; exact h' l
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hl]; exact h l
    obtain ⟨W, hW⟩ := exists_isDrawnTangle B (hs s)
    rw [← ih hW]
    have hz := sum_smul_drawnMap_eq_zero hp hA i (B := B) (c := c) (c' := c')
      (Finset.univ : Finset Bool) (fun j => bif j then 1 else -1)
      (T := fun j => (bif j then insert i s else s).piecewise T' T)
      (V := fun j => bif j then U else W)
      (by rintro (_ | _); exacts [hW, hU])
      (fun j l z hz => tangle_level_mem (hs _ l).isPlanarTangle hz)
      (by
        have : ∀ l ≠ i, (insert i s).piecewise T' T l = s.piecewise T' T l := fun l hl => by
          rw [Finset.piecewise_insert, update_of_ne hl]
        rintro (_ | _) (_ | _) l hl
        exacts [rfl, (this l hl).symm, this l hl, rfl])
      hδ hδ0 rfl rfl (D := fun _ => D i) (q := fun _ => q i) (fun j => hs _ i) (by simp)
    simp only [Fintype.sum_bool, cond_true, cond_false, one_mul, neg_mul, neg_smul,
      ← sub_eq_add_neg, sub_eq_zero] at hz
    exact smul_right_injective _ (inv_ne_zero (pow_ne_zero (q i) hδ0)) hz

omit hδ hδ0 in
/-- Drawings put on top of straight lines and below them. -/
theorem exists_stack_strandLines {m n : ℕ} (D : PlanarMatching m n) {q : ℕ} {U : Set (ℝ × ℝ)}
    (hU : IsDrawing D q U) :
    IsDrawing D q (stackDrawing n U (strandLines n (Icc (-2) 9))) ∧
      IsDrawing D q (stackDrawing m (strandLines m (Icc (-2) 9)) U) := by
  have h₁ := hU.stack (isDrawing_strandLines n)
  have h₂ := (isDrawing_strandLines m).stack hU
  rw [matching_comp_id, loopCount_id_right, add_zero, add_zero] at h₁
  rw [matching_id_comp, loopCount_id_left, add_zero, zero_add] at h₂
  exact ⟨h₁, h₂⟩

/-- **Turnbacks at a point with straight lines survive.** -/
theorem drawnMap_turnsBackAt (hodd : Odd p) (hV : IsDrawnTangle B c c' T V) {i : Fin B.count}
    (h : ∀ l ≠ i, ∃ (D : PlanarMatching (c l) (c' l)) (q : ℕ), IsDrawing D q (T l))
    (e : c i = c' i) (hi : T i = strandLines (c i) (Icc (-2) 9)) {k k' : Fin (c' i)}
    {l l' : Fin (c i)} (hk : (k : ℕ) + 1 = k') (hl : (l : ℕ) = k) (hl' : (l' : ℕ) = k')
    {F : PointFilling (B.recolour c')} (hF : F.TurnsBackAt i k k') :
    ∃ G : PointFilling (B.recolour c), G.TurnsBackAt i l l' ∧
      drawnMap hp hA hV (rawMk p A F) = δ⁻¹ • rawMk p A G := by
  obtain ⟨U, W, hW, hU, hoff, -, h₁⟩ := exists_capCupMap hp hA hk hδ hδ0 hodd
  obtain ⟨U', W', hW', hU', hoff', h₂, -⟩ := exists_capCupMap (B := B) (c := c) hp hA
    (show (l : ℕ) + 1 = l' by omega) hδ hδ0 hodd
  have hcast : ∀ {a b : ℕ} (_ : a = b) (r : Fin (a - 1)) (r' : Fin (b - 1)), (r : ℕ) = r' →
      ∀ {X Y : Set (ℝ × ℝ)}, IsDrawing (capCup r) 0 X → IsDrawing (capCup r') 0 Y →
      ∃ (D : PlanarMatching a b) (q : ℕ),
        IsDrawing D q (stackDrawing b (strandLines a (Icc (-2) 9)) Y) ∧
          IsDrawing D q (stackDrawing a X (strandLines a (Icc (-2) 9))) := by
    rintro a _ rfl r r' hr X Y hX hY
    obtain rfl := Fin.ext hr
    exact ⟨_, _, (exists_stack_strandLines _ hY).2, (exists_stack_strandLines _ hX).1⟩
  have key : ∀ j, ∃ (D : PlanarMatching (c j) (c' j)) (q : ℕ),
      IsDrawing D q (stackDrawing (c' j) (T j) (U j)) ∧
        IsDrawing D q (stackDrawing (c j) (U' j) (T j)) := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · exact hi ▸ hcast e _ _ hl hU' hU
    · obtain ⟨D, q, hD⟩ := h j hj
      rw [hoff j hj, hoff' j hj]
      exact ⟨D, q, exists_stack_strandLines D hD⟩
  choose D q hD hD' using key
  obtain ⟨X, hX⟩ := exists_isDrawnTangle B hD
  obtain ⟨X', hX'⟩ := exists_isDrawnTangle B hD'
  have hTl : ∀ j, ∀ z ∈ T j, z.2 ∈ Icc (-2 : ℝ) 9 := fun j z hz => by
    rcases eq_or_ne j i with rfl | hj
    · exact (hi ▸ hz).1
    · obtain ⟨D, q, hD⟩ := h j hj
      exact tangle_level_mem hD.isPlanarTangle hz
  have hUl : ∀ j, ∀ z ∈ U j, z.2 ∈ Icc (-2 : ℝ) 9 := fun j z hz => by
    rcases eq_or_ne j i with rfl | hj
    · exact tangle_level_mem hU.isPlanarTangle hz
    · exact (hoff j hj ▸ hz).1
  have hUl' : ∀ j, ∀ z ∈ U' j, z.2 ∈ Icc (-2 : ℝ) 9 := fun j z hz => by
    rcases eq_or_ne j i with rfl | hj
    · exact tangle_level_mem hU'.isPlanarTangle hz
    · exact (hoff' j hj ▸ hz).1
  have hcomm : drawnMap hp hA hV ∘ₗ drawnMap hp hA hW = drawnMap hp hA hW' ∘ₗ drawnMap hp hA hV :=
    (throughMap_stack hp hA hTl hUl hV hW hX).symm.trans
      ((drawnMap_congr hp hA hδ hδ0 hX hX' hD hD').trans
        (throughMap_stack hp hA hUl' hTl hW' hV hX'))
  have h₃ := LinearMap.congr_fun hcomm (rawMk p A F)
  obtain ⟨L, hL, hF'⟩ := exists_drawnMap_rawMk hp hA hV F
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h₁ F hF, map_smul, hF'] at h₃
  obtain ⟨G, hG, hG'⟩ := h₂ ⟨F.1, F.2.1, L, hL⟩
  refine ⟨G, hG, ?_⟩
  rw [hF', ← hG', ← h₃, inv_smul_smul₀ hδ0]

/-- **Turnbacks at the other points survive** the maps of the Temperley-Lieb category at one
point. -/
theorem stripMap_mem_span_turnsBackAt (hodd : Odd p) (i : Fin B.count) {m n : ℕ}
    (x : TLCat.of δ m ⟶ TLCat.of δ n) {j : Fin B.count} (hj : j ≠ i)
    {k k' : Fin (update c i m j)} {l l' : Fin (update c i n j)} (hk : (k : ℕ) + 1 = k')
    (hl : (l : ℕ) = k) (hl' : (l' : ℕ) = k') {F : PointFilling (B.recolour (update c i m))}
    (hF : F.TurnsBackAt j k k') :
    stripMap i c hp hA m n x (rawMk p A F) ∈ Submodule.span ℂ
      {v | ∃ G : PointFilling (B.recolour (update c i n)), G.TurnsBackAt j l l' ∧
        rawMk p A G = v} := by
  induction x using hom_induction with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem hf hg
  | smul r D =>
  rw [map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨T, hT⟩ := exists_isDrawing D.reflect
  obtain ⟨V, hV⟩ := hT.exists_isDrawnTangle i c
  have h := drawnMap_eq i c hp hA hδ hδ0 hT hV
  rw [pow_zero, one_smul] at h
  rw [← h]
  obtain ⟨G, hG, e⟩ := drawnMap_turnsBackAt hp hA hδ hδ0 hodd hV
    (fun l _ => hT.exists_stripDrawings i c l) (by rw [update_of_ne hj, update_of_ne hj])
    (by rw [stripDrawings, update_of_ne hj, update_of_ne hj]) hk hl hl' hF
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨G, hG, rfl⟩)

/-- **Turnbacks at the point itself** are killed by the morphisms that a cap with its cup kills. -/
theorem stripMap_eq_zero_of_turnsBackAt (hodd : Odd p) (i : Fin B.count) {m n : ℕ}
    {x : TLCat.of δ m ⟶ TLCat.of δ n} (r : Fin (m - 1)) (hx : diagram δ (capCup r) ≫ x = 0)
    {k k' : Fin (update c i m i)} (hk : (k : ℕ) = r) (hk' : (k' : ℕ) = r + 1)
    {F : PointFilling (B.recolour (update c i m))} (hF : F.TurnsBackAt i k k') :
    stripMap i c hp hA m n x (rawMk p A F) = 0 := by
  have h := LinearMap.congr_fun (stripMap_comp i c hp hA hδ hδ0 (diagram δ (capCup r)) x)
    (rawMk p A F)
  rw [hx, map_zero, LinearMap.zero_apply, LinearMap.comp_apply,
    (stripMap_capCup hp hA hδ hδ0 hodd r hk hk').2 F hF, map_smul, eq_comm,
    smul_eq_zero_iff_right hδ0] at h
  exact h

/-- **Integral morphisms** give integral combinations of the tangles of the same 3-manifold. -/
theorem stripMap_mem_span_rawMk {R : Subring ℂ} (i : Fin B.count) {m n : ℕ}
    {x : TLCat.of δ m ⟶ TLCat.of δ n} (hx : x ∈ integralHoms R δ m n)
    (F : PointFilling (B.recolour (update c i m))) :
    stripMap i c hp hA m n x (rawMk p A F) ∈ Submodule.span R
      {v | ∃ (L : Set F.2.1.toBordismB.carrier)
        (hL : (B.recolour (update c i n)).IsTangle F.2.1.toBordismB.outCollar L),
          rawMk p A (⟨F.1, F.2.1, L, hL⟩ : PointFilling _) = v} := by
  refine Submodule.span_induction ?_ ?_ (fun y z _ _ hy hz => ?_) (fun a y _ hy => ?_) hx
  · rintro _ ⟨D, rfl⟩
    obtain ⟨T, hT⟩ := exists_isDrawing D.reflect
    obtain ⟨V, hV⟩ := hT.exists_isDrawnTangle i c
    have h := drawnMap_eq i c hp hA hδ hδ0 hT hV
    rw [pow_zero, one_smul] at h
    obtain ⟨L, hL, hF⟩ := exists_drawnMap_rawMk hp hA hV F
    rw [← h, hF]
    exact Submodule.subset_span ⟨L, hL, rfl⟩
  · simp
  · rw [map_add, LinearMap.add_apply]
    exact add_mem hy hz
  · rw [Subring.smul_def, map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ a hy

end FurtherTheorems.GraphLikeBasis
