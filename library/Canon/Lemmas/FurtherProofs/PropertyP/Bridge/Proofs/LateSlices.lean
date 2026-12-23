/-
Copies of a surface in the slices of a cylinder with holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.CyclicFibre
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.Transport
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SlicePlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SubNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TorusInsertion
import Canon.Lemmas.FurtherProofs.PropertyP.Relabel.Number

/-!
# Copies of a surface in different slices

A cylinder with holes over the product of a surface and a circle contains a neck around the surface
in each slice between two holes.  Copies of the surface in these necks are surfaces in the slices of
slabs, and they pass the holes.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsPolar.number_eq`: one neck.
* `FurtherProofs.PropertyP.SurfaceNeck.IsPolar.number_append`: two necks.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The surfaces of a list lie between two of the times. -/
theorem Slab.time_mem_of_mem_places {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {S : Slab X}
    {k : ℕ} {w : List S.angles} {p : Place X} (hp : p ∈ S.places k w) {x : X} (hx : x ∈ p.zeros) :
    S.time x ∈ Ico (slotTime (4 * k)) (slotTime (4 * (k + w.length))) := by
  induction w generalizing k with
  | nil => simp [Slab.places] at hp
  | cons E w ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · have h1 := (Slab.time_mem_of_mem_zeros _ _ hx).2
      exact ⟨h1.1, h1.2.trans_lt (slotTime_lt (by simp; lia))⟩
    · have h1 := ih hp
      exact ⟨(slotTime_lt (by lia)).le.trans h1.1, h1.2.trans_le (by simp [add_assoc, add_comm 1])⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {K : SurfaceNeck} {J : K × ℝ → N} (hJ : IsCircleProduct J) {z : N → ℂ}
  (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I)) {s ε : ℝ}
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b : N → ℂ}
  {L : List (ℝ × (N → ℂ))} {H : IsStack a b L} {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} {X : TwistedSpace}
  {j : (H.cylinder hf).piece → X.toPiece}

include hJ hz

/-- **Copies of a surface in a slice** as surfaces in a slab. -/
theorem SurfaceNeck.IsPolar.number_eq {k : K.piece → (X.relabel swapSigns).toPiece}
    (h : K.IsPolar J (H.cylinder hf).base j k univ s ε) (hj : Piece.IsPart j) (hk : Piece.IsPart k)
    (hX : X.IsConnected) (hε : 0 < ε) (hsε : s - ε < s + ε)
    (hp : ∀ t ∈ Ioo (s - ε) (s + ε), ∀ y, (t, y) ∈ (H.cylinder hf).part) (m : ℕ) :
    number (X.relabel swapSigns) (K.places hk m) =
      number X ((((H.cylinder hf).slab hsε hp).map hj).places 0
        (List.replicate m
          ⟨_, ((H.cylinder hf).isAngle_slab hsε hp (hJ.isCircleMap hz)).map hj⟩)) := by
  let S := ((H.cylinder hf).slab hsε hp).map hj
  let E : S.angles := ⟨_, ((H.cylinder hf).isAngle_slab hsε hp (hJ.isCircleMap hz)).map hj⟩
  have h1 := h.isNeckAngle hJ hz hj hk hε hsε hp
  have h2 := h1.places_eq (E := Slab.relabelAngle swapSigns E) isInvariant_number (hX.relabel _) m 0
    (l := []) .nil (by simp)
  rw [List.append_nil, List.append_nil, ← List.map_replicate] at h2
  refine h2.symm.trans ((congrArg (number _) (Slab.places_relabel swapSigns 0 _)).trans ?_)
  refine number_relabel swapSigns hX ?_
  have h3 := Slab.isSeparated_places (S := S) (k := 0) (w := List.replicate m E) (l := []) .nil
    (by simp [Slab.IsFree])
  rwa [List.append_nil] at h3

/-- **Copies of a surface in two slices** may be put into one of them if they pass the holes between
the slices. -/
theorem SurfaceNeck.IsPolar.number_append {v : N → ℍ[ℝ]} (hj : (H.cylinder hf).IsIn v X j)
    (hX : X.IsConnected) (hL : L.Pairwise fun h h' => h.1 ≠ h'.1) (hε : 0 < ε) {s' : ℝ}
    (hs : s + ε ≤ s' - ε) (hp : ∀ t ∈ Ioo (s - ε) (s + ε), ∀ y, (t, y) ∈ (H.cylinder hf).part)
    (hp' : ∀ t ∈ Ioo (s' - ε) (s' + ε), ∀ y, (t, y) ∈ (H.cylinder hf).part)
    (hLz : ∀ h ∈ L, h.1 ∈ Icc (s + ε) (s' - ε) → H.IsPassed hf h.1 h.2 z)
    {k k' : K.piece → (X.relabel swapSigns).toPiece} (hk : Piece.IsPart k) (hk' : Piece.IsPart k')
    (h : K.IsPolar J (H.cylinder hf).base j k univ s ε)
    (h' : K.IsPolar J (H.cylinder hf).base j k' univ s' ε) (m m' : ℕ) :
    number (X.relabel swapSigns) (K.places hk m ++ K.places hk' m') =
      number (X.relabel swapSigns) (K.places hk' (m' + m)) := by
  have hX' := hX.relabel swapSigns
  have hsε : s - ε < s + ε := by linarith
  have hsε' : s' - ε < s' + ε := by linarith
  let S := ((H.cylinder hf).slab hsε hp).map hj.isPart
  let E : S.angles := ⟨_, ((H.cylinder hf).isAngle_slab hsε hp (hJ.isCircleMap hz)).map hj.isPart⟩
  let S' := ((H.cylinder hf).slab hsε' hp').map hj.isPart
  let E' : S'.angles :=
    ⟨_, ((H.cylinder hf).isAngle_slab hsε' hp' (hJ.isCircleMap hz)).map hj.isPart⟩
  have h1 := h.isNeckAngle hJ hz hj.isPart hk hε hsε hp
  have h1' := h'.isNeckAngle hJ hz hj.isPart hk' hε hsε' hp'
  have hSS' : Disjoint S.region S'.region := by
    refine disjoint_left.2 fun x ⟨y, hy, hyx⟩ ⟨y', hy', hyx'⟩ => ?_
    have h2 := hj.isPart.injective (hyx.trans hyx'.symm)
    subst h2
    exact absurd ((lt_of_lt_of_le hy.2 hs).trans hy'.1) (lt_irrefl _)
  have hkS : range k ⊆ S.region := range_subset_iff.2 h1.mem_region
  have hkS' : range k' ⊆ S'.region := range_subset_iff.2 h1'.mem_region
  have hK {p : Place (X.relabel swapSigns).toPiece} (hp : p ∈ K.places hk' m') :
      p.zeros ⊆ S'.region := (Slab.zeros_subset_of_mem_places hp).trans
    ((image_subset_range _ _).trans hkS')
  have hS {i : ℕ} {w : List (S.relabel swapSigns).angles} {p : Place (X.relabel swapSigns).toPiece}
      (hp : p ∈ (S.relabel swapSigns).places i w) : p.zeros ⊆ S.region :=
    Slab.zeros_subset_of_mem_places hp
  have h4 {p : Place X.toPiece} (hp : p ∈ S'.places 0 (List.replicate m' E')) {x : X.toPiece}
      (hx : x ∈ p.zeros) := Slab.time_mem_of_mem_places hp hx
  rw [List.length_replicate, zero_add] at h4
  have h5 : IsSeparated (S'.places 0 (List.replicate m' E')) := by
    have h6 := Slab.isSeparated_places (S := S') (k := 0) (w := List.replicate m' E') (l := []) .nil
      (by simp [Slab.IsFree])
    rwa [List.append_nil] at h6
  have h6 : S.IsFree (S'.places 0 (List.replicate m' E')) (slotTime (4 * m')) 1 :=
    fun p hp x hx hxS => (disjoint_left.1 hSS' hxS (Slab.zeros_subset_of_mem_places hp hx)).elim
  have h7 : S'.IsFree (S'.places 0 (List.replicate m' E')) (slotTime (4 * m')) 1 :=
    fun p hp x hx _ h => (h4 hp hx).2.not_ge h.1
  have h2 := Slab.isSeparated_places (w := List.replicate m E) h5 h6
  have h3 : IsSeparated ((S.relabel swapSigns).places m'
      (List.replicate m (Slab.relabelAngle swapSigns E)) ++ K.places hk' m') :=
    Slab.isSeparated_places (K.isSeparated_places hk' m') fun p hp x hx hxS =>
      (disjoint_left.1 hSS' hxS (hK hp hx)).elim
  calc number (X.relabel swapSigns) (K.places hk m ++ K.places hk' m')
    _ = number (X.relabel swapSigns) ((S.relabel swapSigns).places m'
          (List.replicate m (Slab.relabelAngle swapSigns E)) ++ K.places hk' m') :=
      (h1.places_eq (E := Slab.relabelAngle swapSigns E) isInvariant_number hX' m m'
        (K.isSeparated_places hk' m') fun p hp => hSS'.symm.mono (hK hp) hkS).symm
    _ = number (X.relabel swapSigns) (K.places hk' m' ++ (S.relabel swapSigns).places m'
          (List.replicate m (Slab.relabelAngle swapSigns E))) :=
      isInvariant_number.perm hX' h3 List.perm_append_comm
    _ = number (X.relabel swapSigns) ((S'.relabel swapSigns).places 0
          (List.replicate m' (Slab.relabelAngle swapSigns E')) ++ (S.relabel swapSigns).places m'
          (List.replicate m (Slab.relabelAngle swapSigns E))) :=
      (h1'.places_eq (E := Slab.relabelAngle swapSigns E') isInvariant_number hX' m' 0
        (List.pairwise_append.1 h3).1 fun p hp => hSS'.mono (hS hp) hkS').symm
    _ = number X (S'.places 0 (List.replicate m' E') ++ S.places m' (List.replicate m E)) := by
      rw [← List.map_replicate, ← List.map_replicate, Slab.places_relabel, Slab.places_relabel]
      exact (congrArg (number _) List.map_append.symm).trans (number_relabel swapSigns hX
        (h2.perm List.perm_append_comm fun h => h.symm))
    _ = number X (S.places m' (List.replicate m E) ++ S'.places 0 (List.replicate m' E')) :=
      (isInvariant_number.perm hX h2 List.perm_append_comm).symm
    _ = number X (S'.places m' (List.replicate m E') ++ S'.places 0 (List.replicate m' E')) := by
      have h8 := H.places_eq_of_isPassed isInvariant_number vanishesOnTori_number hX hj hL hsε hs
        hsε' hp hp' (w := List.replicate m ⟨z, hJ.isCircleMap hz⟩) (fun h hh ht E hE => by
          obtain rfl := List.eq_of_mem_replicate hE
          exact hLz h hh ht) h5 h6 h7 fun p hp c hc => ?_
      · rwa [List.map_replicate, List.map_replicate] at h8
      · filter_upwards [gt_mem_nhds (show c < s' by linarith [hc.2])] with t ht x hx h9
        have h10 : S'.time (j x) = (((H.cylinder hf).base x).1 - (s' - ε)) / (s' + ε - (s' - ε)) :=
          hj.isPart.injective.extend_apply _ _ x
        have h11 := (h4 hp h9).1
        rw [h10, le_div_iff₀ (by linarith), hx, slotTime] at h11
        norm_num at h11
        linarith
    _ = number X (S'.places 0 (List.replicate m' E') ++ S'.places m' (List.replicate m E')) :=
      isInvariant_number.perm hX (Slab.isSeparated_places h5 h7) List.perm_append_comm
    _ = number X (S'.places 0 (List.replicate (m' + m) E')) := by
      rw [List.replicate_add, Slab.places_append, List.length_replicate, zero_add]
    _ = _ := (h'.number_eq hJ hz hj.isPart hk' hX hε hsε' hp' _).symm

end FurtherProofs.PropertyP
