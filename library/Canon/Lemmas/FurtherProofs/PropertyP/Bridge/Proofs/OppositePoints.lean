/-
Fibres of maps to the plane with the opposite orientation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PointLists
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.ConjNeck

/-!
# Fibres with the opposite orientation

Insertions at fibres of the conjugate of a map to the plane count like insertions at fibres of the
map itself, with one sign for each of them.  Both can be moved into a disc of the plane, where they
are the surfaces of opposite maps to the circle.

## Main definitions

* `FurtherProofs.PropertyP.IsPlaneMap.discSlab`: the part over a disc without its centre.

## Main results

* `FurtherProofs.PropertyP.IsInvariant.eq_of_isPoint_of_inter`: fibres over two convex sets.
* `FurtherProofs.PropertyP.IsInvariant.number_conj`: fibres with the opposite orientation.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {c : X → ℂ} {V : Set X} {D : Set ℂ}
  {z₀ : ℂ} {ρ : ℝ}

/-- The conjugate of a map to the plane. -/
theorem IsPlaneMap.conj (hc : IsPlaneMap c V D) :
    IsPlaneMap (fun x => conj (c x)) V {z | conj z ∈ D} where
  isOpen := hc.isOpen
  smul_mem := hc.smul_mem
  apply_smul g x hx := congrArg _ (hc.apply_smul g hx)
  contMDiffOn := Complex.conjCLE.contDiff.contMDiff.comp_contMDiffOn hc.contMDiffOn
  isCompact {C} hC hCD := by
    have h1 : {x | x ∈ V ∧ conj (c x) ∈ C} = {x | x ∈ V ∧ c x ∈ conj '' C} := by
      ext x
      refine and_congr_right fun _ => ⟨fun h => ⟨_, h, Complex.conj_conj _⟩, ?_⟩
      rintro ⟨z, hz, h⟩
      rwa [← h, Complex.conj_conj]
    rw [h1]
    refine hc.isCompact (hC.image Complex.continuous_conj) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hCD hz

/-- The part over a disc without its centre, with the distance to the centre as the time. -/
def IsPlaneMap.discSlab (hc : IsPlaneMap c V D) (hρ : 0 < ρ) (hD : Metric.ball z₀ ρ ⊆ D) :
    Slab X where
  region := {x | x ∈ V ∧ c x ≠ z₀}
  time x := ‖c x - z₀‖ / ρ
  isOpen_region := hc.contMDiffOn.continuousOn.isOpen_inter_preimage hc.isOpen isOpen_ne
  smul_mem g x hx := ⟨hc.smul_mem g hx.1, by rw [hc.apply_smul g hx.1]; exact hx.2⟩
  time_smul g x hx := by rw [hc.apply_smul g hx.1]
  contMDiffOn_time := fun x hx => by
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z - z₀‖ / ρ) (c x) :=
      (ContDiffAt.norm ℝ (contDiffAt_id.sub contDiffAt_const) (sub_ne_zero.2 hx.2)).div_const ρ
    exact (h1.comp_contMDiffAt ((hc.contMDiffOn x hx.1).contMDiffAt
      (hc.isOpen.mem_nhds hx.1))).contMDiffWithinAt
  isCompact {a b} ha hb := by
    have h1 : {x | x ∈ {x | x ∈ V ∧ c x ≠ z₀} ∧ ‖c x - z₀‖ / ρ ∈ Icc a b} =
        {x | x ∈ V ∧ c x ∈ {z | ‖z - z₀‖ ∈ Icc (a * ρ) (b * ρ)}} := by
      ext x
      show (_ ∧ _) ∧ (_ ∧ _) ↔ _ ∧ (_ ∧ _)
      rw [le_div_iff₀ hρ, div_le_iff₀ hρ]
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h0 => ?_⟩, h.2⟩⟩
      have h2 := h.2.1
      rw [h0, sub_self, norm_zero] at h2
      exact (mul_pos ha hρ).not_ge h2
    rw [h1]
    refine hc.isCompact ((isCompact_closedBall z₀ (b * ρ)).of_isClosed_subset
      (isClosed_Icc.preimage (by fun_prop)) fun z hz => mem_closedBall_iff_norm.2 hz.2)
        fun z hz => hD (mem_ball_iff_norm.2 (hz.2.trans_lt ?_))
    exact mul_lt_of_lt_one_left hρ hb

variable (hc : IsPlaneMap c V D) (hρ : 0 < ρ) (hD : Metric.ball z₀ ρ ⊆ D)

/-- The angle around the centre. -/
theorem IsPlaneMap.isAngle_discSlab :
    (hc.discSlab hρ hD).IsAngle fun x => (c x - z₀) / ‖c x - z₀‖ where
  contMDiffOn := fun x hx => by
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => (z - z₀) / ‖z - z₀‖) (c x) := by
      have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => z - z₀) (c x) := contDiffAt_id.sub contDiffAt_const
      have h3 : c x - z₀ ≠ 0 := sub_ne_zero.2 hx.2
      exact h2.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (h2.norm ℝ h3)).inv
        (by simpa using h3))
    exact (h1.contMDiffAt.comp x ((hc.contMDiffOn x hx.1).contMDiffAt
      (hc.isOpen.mem_nhds hx.1))).contMDiffWithinAt
  norm_eq_one x hx := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (sub_ne_zero.2 hx.2))]
  apply_smul g x hx := by rw [hc.apply_smul g hx.1]

/-- Surfaces in the slices are fibres. -/
theorem Slab.exists_isPoint_of_disc {S : Slab X} {E : S.angles} (hρ : 0 < ρ)
    (hS : ∀ x, x ∈ S.region ↔ x ∈ V ∧ c x ≠ z₀) (ht : ∀ x ∈ S.region, S.time x = ‖c x - z₀‖ / ρ)
    (hE : ∀ x ∈ S.region, E.1 x = conj (c x - z₀) / ‖c x - z₀‖) {k m : ℕ} {p : Place X}
    (hp : p ∈ S.places k (List.replicate m E)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, p.IsPoint c V (z₀ - ρ * t) := by
  let κ : ℂ → ℂ := fun u => z₀ - ρ * (u.re * Complex.exp (u.im * Complex.I))
  have hκ0 (t : ℝ) : κ t = z₀ - ρ * t := by simp [κ]
  have hw (x) (hx : x ∈ S.region) : (‖c x - z₀‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 ((hS x).1 hx).2))
  have key := Slab.exists_isPoint_of_mem_places (E := E) (c := c) (V := V) (κ := κ)
    (fun t ht => ?_) (fun x hx _ => ⟨((hS x).1 hx).1, ?_⟩) (fun x hx t ht' hxt => ?_) hp
  · simpa only [hκ0] using key
  · have h1 : HasStrictFDerivAt (fun u : ℂ => (u.re : ℂ)) (Complex.ofRealCLM.comp Complex.reCLM)
        (t : ℂ) := (Complex.ofRealCLM.comp Complex.reCLM).hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun u : ℂ => (u.im : ℂ)) (Complex.ofRealCLM.comp Complex.imCLM)
        (t : ℂ) := (Complex.ofRealCLM.comp Complex.imCLM).hasStrictFDerivAt
    refine ⟨_, ((h1.mul (h2.mul_const Complex.I).cexp).const_mul (ρ : ℂ)).const_sub z₀, ?_⟩
    have h3 : 0 < ρ * ρ * t := mul_pos (mul_pos hρ hρ) ht.1
    simp
    linarith
  · filter_upwards [S.isOpen_region.mem_nhds hx] with y hy
    have h1 := congrArg conj (Complex.norm_mul_exp_arg_mul_I (-E.1 y))
    rw [norm_neg, E.2.norm_eq_one y hy, Complex.ofReal_one, one_mul, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, map_neg] at h1
    have h2 := hw y hy
    have h3 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    have h4 : κ (S.time y - (-E.1 y).arg * Complex.I) =
        z₀ - ρ * (S.time y * Complex.exp ((-E.1 y).arg * -Complex.I)) := by
      simp [κ]
    rw [h4, h1, hE y hy, ht y hy, map_div₀, Complex.conj_conj, Complex.conj_ofReal,
      Complex.ofReal_div]
    field_simp
    ring
  · rw [hκ0] at hxt
    have h1 : c x - z₀ = (-(ρ * t) : ℝ) := by
      rw [hxt]
      push_cast
      ring
    have h2 : 0 < ρ * t := mul_pos hρ ht'.1
    have h3 : ‖c x - z₀‖ = ρ * t := by
      rw [h1, Complex.norm_real, norm_neg, Real.norm_of_nonneg h2.le]
    have h4 : x ∈ S.region := (hS x).2 ⟨hx, fun h => by
      rw [h, sub_self, norm_zero] at h3
      exact h2.ne h3⟩
    refine ⟨h4, by rw [ht x h4, h3, mul_div_cancel_left₀ _ hρ.ne'], ?_⟩
    rw [hE x h4, h3, h1, Complex.conj_ofReal, ← Complex.ofReal_div, neg_div, div_self h2.ne']
    simp

end Piece

/-- Fibres over the points of one convex set may be replaced by others over those of another one
which meets it. -/
theorem IsInvariant.eq_of_isPoint_of_inter {n : Counting} (hn : IsInvariant n) {X : TwistedSpace}
    (hX : X.IsConnected) {c : X.toPiece → ℂ} {V : Set X.toPiece} {D S T : Set ℂ}
    (hc : IsPlaneMap c V D) (hS : Convex ℝ S) (hT : Convex ℝ T) (hST : (S ∩ T).Infinite)
    (hSD : S ⊆ D) (hTD : T ⊆ D) {m m' l : List (Place X.toPiece)} (h : m.length = m'.length)
    (hm : ∀ p ∈ m, ∃ z ∈ S, p.IsPoint c V z) (hm' : ∀ p ∈ m', ∃ z ∈ T, p.IsPoint c V z)
    (hl : IsSeparated (m ++ l)) (hl' : IsSeparated (m' ++ l)) (hlV : ∀ p ∈ l, Disjoint p.zeros V) :
    n X (m ++ l) = n X (m' ++ l) := by
  have hlz {U : Set ℂ} : ∀ p ∈ l, ∀ x ∈ p.zeros, x ∈ V → c x ∉ U :=
    fun p hp x hx hxV => (disjoint_left.1 (hlV p hp) hx hxV).elim
  have := hST.to_subtype
  let e : ℕ ↪ ↥(S ∩ T) := Infinite.natEmbedding _
  let P : List (Place X.toPiece) := (List.range m.length).map fun i => hc.place (hSD (e i).2.1)
  have hP : ∀ p ∈ P, ∃ w ∈ S ∩ T, p.IsPoint c V w := fun p hp => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨e i, (e i).2, hc.isPoint_place _⟩
  have hPl : IsSeparated (P ++ l) := by
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 (List.nodup_range.imp fun hij =>
      (hc.isPoint_place _).disjoint (hc.isPoint_place _) fun h =>
        hij (e.injective (Subtype.ext h))), (List.pairwise_append.1 hl).2.1,
          fun p hp p' hp' => ?_⟩
    obtain ⟨w, -, hw⟩ := hP p hp
    rw [hw.zeros_eq]
    exact (hlV p' hp').symm.mono_left fun x hx => hx.1
  rw [hn.eq_of_isPoint_of_convex hX hc hS (hST.mono inter_subset_left) hSD (by simp [P]) hm
    (fun p hp => (hP p hp).imp fun w hw => ⟨hw.1.1, hw.2⟩) hl hPl hlz,
    hn.eq_of_isPoint_of_convex hX hc hT (hST.mono inter_subset_right) hTD (by simp [P, h])
      (fun p hp => (hP p hp).imp fun w hw => ⟨hw.1.2, hw.2⟩) hm' hPl hl' hlz]

/-- **Fibres with the opposite orientation** count with the opposite sign. -/
theorem IsInvariant.number_conj {n : Counting} (hn : IsInvariant n) {X : TwistedSpace}
    (hX : X.IsConnected) {c : X.toPiece → ℂ} {V : Set X.toPiece} {D S S' : Set ℂ}
    (hc : IsPlaneMap c V D) {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hD : Metric.ball z₀ ρ ⊆ D)
    (hS : Convex ℝ S) (hSD : S ⊆ D) (hSz : (S ∩ Metric.ball z₀ ρ).Infinite) (hS' : Convex ℝ S')
    (hSD' : ∀ z ∈ S', conj z ∈ D) (hSz' : (S' ∩ Metric.ball (conj z₀) ρ).Infinite)
    {m m' l : List (Place X.toPiece)} (h : m'.length = m.length)
    (hm : ∀ p ∈ m, ∃ z ∈ S, p.IsPoint c V z)
    (hm' : ∀ p ∈ m', ∃ z ∈ S', p.IsPoint (fun x => conj (c x)) V z) (hl : IsSeparated (m ++ l))
    (hl' : IsSeparated (m' ++ l)) (hlV : ∀ p ∈ l, Disjoint p.zeros V) :
    n X (m' ++ l) = (-1) ^ m.length * n X (m ++ l) := by
  let P := hc.discSlab hρ hD
  let F : P.angles := ⟨_, hc.isAngle_discSlab hρ hD⟩
  let E : P.angles := ⟨fun x => conj (F.1 x), {
    contMDiffOn := Complex.conjCLE.contDiff.contMDiff.comp_contMDiffOn F.2.contMDiffOn
    norm_eq_one := fun x hx => (Complex.norm_conj _).trans (F.2.norm_eq_one x hx)
    apply_smul := fun g x hx => congrArg conj (F.2.apply_smul g x hx) }⟩
  have hl0 : IsSeparated l := (List.pairwise_append.1 hl).2.1
  have hf : P.IsFree l (slotTime (4 * 0)) 1 := fun p hp x hx hxP =>
    (disjoint_left.1 (hlV p hp) hx hxP.1).elim
  have hsep (w : List P.angles) : IsSeparated (P.places 0 w ++ l) :=
    Slab.isSeparated_places hl0 hf
  have hmem (z : ℂ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : z - ρ * t ∈ Metric.ball z ρ := by
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hρ.le ht.1.le)]
    exact mul_lt_of_lt_one_right hρ ht.2
  rw [hn.eq_of_isPoint_of_inter hX hc hS (convex_ball z₀ ρ) hSz hSD hD
    (m' := P.places 0 (List.replicate m.length E)) (by simp [Slab.length_places]) hm
    (fun p hp => ?_) hl (hsep _) hlV,
    hn.eq_of_isPoint_of_inter hX hc.conj hS' (convex_ball (conj z₀) ρ) hSz' hSD' (fun z hz => ?_)
      (m' := P.places 0 (List.replicate m.length F)) (by simp [Slab.length_places, h]) hm'
      (fun p hp => ?_) hl' (hsep _) hlV]
  · refine hn.places_replicate_inv hX (E := E) (F := F) (fun x hx => ?_) hl0 hf m.length
    show conj (F.1 x) * F.1 x = 1
    rw [Complex.conj_mul', F.2.norm_eq_one x hx]
    simp
  · refine hD (mem_ball_iff_norm.2 ?_)
    rwa [← Complex.norm_conj, map_sub, Complex.conj_conj, ← mem_ball_iff_norm]
  · have a1 (x) : x ∈ P.region ↔ x ∈ V ∧ conj (c x) ≠ conj z₀ :=
      and_congr_right fun _ => (starRingEnd ℂ).injective.ne_iff.symm
    have a2 (x) : conj (c x) - conj z₀ = conj (c x - z₀) := (map_sub _ _ _).symm
    obtain ⟨t, ht, hp⟩ := Slab.exists_isPoint_of_disc (S := P) (E := F)
      (c := fun x => conj (c x)) (V := V) (z₀ := conj z₀) hρ a1
      (fun x _ => by rw [a2, Complex.norm_conj]; rfl)
      (fun x _ => by rw [a2, Complex.norm_conj, Complex.conj_conj]) hp
    exact ⟨_, hmem _ ht, hp⟩
  · obtain ⟨t, ht, hp⟩ := Slab.exists_isPoint_of_disc (S := P) (E := E) (c := c) (V := V)
      (z₀ := z₀) hρ (fun x => Iff.rfl) (fun x _ => rfl) (fun x _ => by
        show conj ((c x - z₀) / ‖c x - z₀‖) = _
        rw [map_div₀, Complex.conj_ofReal]) hp
    exact ⟨_, hmem z₀ ht, hp⟩

end FurtherProofs.PropertyP
