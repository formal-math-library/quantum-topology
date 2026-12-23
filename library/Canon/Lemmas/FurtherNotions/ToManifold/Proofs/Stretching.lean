/-
Truncated tetrahedra stretched into the space glued from whole tetrahedra.
-/
import Canon.Lemmas.FurtherTheory.Ptolemy.TruncatedManifold
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots

/-!
# Stretching glued truncated tetrahedra

The glued truncated tetrahedra are stretched over the part of the space glued from the whole
tetrahedra that lies below a level.

## Main definitions and results

* `FurtherNotions.ToManifold.stretch`: the stretching.
* `FurtherNotions.ToManifold.nonempty_homeomorph_level`: below a level less than one it is a
  homeomorphism.
-/

noncomputable section

open Set Topology FurtherTheory TetrahedralGluing
open scoped unitInterval

namespace FurtherNotions.ToManifold

variable {τ : Type} [Finite τ] (K : TetrahedralGluing τ)

/-- The tetrahedra of a gluing, to be truncated at all corners. -/
abbrev allTruncated : TruncatedTetrahedralGluing :=
  ⟨τ, inferInstance, K, fun _ _ => True, fun _ _ _ => Iff.rfl⟩

/-- The truncated tetrahedra stretched into the whole ones by a factor. -/
def stretch (r : I) : K.truncatedSpace → K.space :=
  slideGlued (allTruncated K) (fun _ _ => trivial) (by linarith [r.2.1]) r.2.2

/-- The stretching is continuous. -/
theorem continuous_stretch (r : I) : Continuous (stretch K r) :=
  continuous_slideGlued _ _ _ _

/-- The factor that undoes a stretching. -/
theorem unstretch_spec (r : I) :
    0 ≤ 3 * (r : ℝ) / (1 + 2 * r) ∧ 3 * (r : ℝ) / (1 + 2 * r) ≤ 1 ∧
      -(3 * (r : ℝ) / (1 + 2 * r) / 3) * (1 + 2 * r) = -r ∧
        r * (1 + 2 * -(3 * (r : ℝ) / (1 + 2 * r) / 3)) = -(-(3 * (r : ℝ) / (1 + 2 * r) / 3)) := by
  have h0 := r.2.1
  have h1 := r.2.2
  have hd : 0 < 1 + 2 * (r : ℝ) := by linarith
  refine ⟨by positivity, (div_le_one hd).2 (by linarith), ?_, ?_⟩ <;> field_simp
  ring

/-- Off the vertices nothing is identified. -/
theorem eq_of_stretch_eq {r : I} {p q : K.truncatedSpace} (hp : stretch K r p ∉ K.idealVertices)
    (h : stretch K r p = stretch K r q) : p = q := by
  have hG : ∀ a k, (allTruncated K).truncated a k := fun _ _ => trivial
  have h0 := r.2.1
  obtain ⟨hs0, hs1, hs, -⟩ := unstretch_spec r
  obtain ⟨p, rfl⟩ := Quot.exists_rep p
  obtain ⟨q, rfl⟩ := Quot.exists_rep q
  let back : IdealPoint τ → K.space := fun z => Quot.mk _
    ⟨z.1.1, slide (-(3 * (r : ℝ) / (1 + 2 * r) / 3)) z.coord, slide_back_mem z.1.2.2 z.2 hs0 hs1⟩
  have hb : ∀ p (hp : stretch K r (Quot.mk _ p) ∉ K.idealVertices),
      back ⟨_, K.ne_one_of_notMem hp⟩ = Quot.mk _ ⟨p.1, p.2.1, p.2.2.1⟩ := fun p hp =>
    congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subtype.ext (slide_slide p.2.2.1
      (piece_ne_one _ hG p) (by linarith) hs (slide_piece_mem _ hG p (by linarith) r.2.2)
      (K.ne_one_of_notMem hp)))))
  refine glued_eq_of_eq (allTruncated K) hG
    ((hb p hp).symm.trans (Eq.trans ?_ (hb q (h ▸ hp))))
  exact K.idealMk_induction (R := fun z w => back z = back w) (fun _ => rfl) (fun _ _ => .symm)
    (fun _ _ _ => .trans) (fun z w ⟨a, ha, ht, hc⟩ => Quot.sound ⟨a, slide_eq_zero ha _, ht,
      fun c => (slide_comp _ _ _ c).symm.trans (congrFun (congrArg (slide _) (funext hc)) c)⟩)
    (Subtype.ext h)

/-- Every point off the vertices and below the level is reached. -/
theorem exists_stretch_eq {r : I} {z : K.space} (hz : z ∉ K.idealVertices)
    (h : K.rootHeight univ z ≤ (r + 2) / 3) : ∃ p, stretch K r p = z := by
  have h0 := r.2.1
  obtain ⟨hs0, hs1, hs, hs'⟩ := unstretch_spec r
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
  have hx1 := K.ne_one_of_notMem hz
  have hx := (K.pieceHeight_le_iff univ ⟨t, x⟩ (by positivity)).1 h
  have hd : 0 < 1 + 2 * (r : ℝ) := by linarith
  have hle : ∀ i, slide (-(3 * (r : ℝ) / (1 + 2 * r) / 3)) x i ≤ 2 / 3 := slide_back_le x.2 hx1
    hs0 hs1 fun k hk => by
      have : x.1 k ≤ (r + 2) / 3 := hx k trivial
      have e : x.1 k - 3 * (r : ℝ) / (1 + 2 * r) / 3 * (2 * x.1 k - 1) =
          (x.1 k + r) / (1 + 2 * r) := by
        field_simp
        ring
      rw [e, div_le_iff₀ hd]
      linarith
  have hm := slide_back_mem x.2 hx1 hs0 hs1
  exact ⟨Quot.mk _ ⟨t, _, hm, fun i _ => hle i⟩, congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
    (Subtype.ext (slide_slide x.2 hx1 (by linarith) hs' hm fun k =>
      ((hle k).trans_lt (by norm_num)).ne))))⟩

/-- Stretched points lie below the level. -/
theorem rootHeight_stretch_le (r : I) (p : K.truncatedSpace) :
    K.rootHeight univ (stretch K r p) ≤ (r + 2) / 3 := by
  have hG : ∀ a k, (allTruncated K).truncated a k := fun _ _ => trivial
  have h0 := r.2.1
  obtain ⟨p, rfl⟩ := Quot.exists_rep p
  refine (K.pieceHeight_le_iff univ _ (by positivity)).2 fun a _ => ?_
  show slide r p.2.1 a ≤ (r + 2) / 3
  by_cases h : ∀ k, p.2.1 k ≤ 1 / 2
  · rw [slide_of_le h]
    linarith [h a]
  obtain ⟨k, hk⟩ := not_forall.1 h
  have hk := not_le.1 hk
  have hc := slide_corner p.2.2.1 hk.le (piece_ne_one _ hG p k) r
  have hle := piece_le _ hG p k
  rcases eq_or_ne a k with rfl | ha
  · rw [hc]
    nlinarith
  · have := add_le_one (slide_piece_mem _ hG p (by linarith) r.2.2) ha
    nlinarith

/-- The glued truncated tetrahedra are compact. -/
instance compactSpace_truncatedSpace : CompactSpace K.truncatedSpace := by
  have : CompactSpace (truncatedTetrahedron fun _ => True) :=
    isCompact_iff_compactSpace.1 <| (isCompact_stdSimplex ℝ (Fin 4)).inter_right <| by
      show IsClosed {x : Fin 4 → ℝ | ∀ k, True → x k ≤ 2 / 3}
      simp only [ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply k) continuous_const
  exact Quot.compactSpace

/-- Below a level less than one the stretching is a homeomorphism. -/
theorem nonempty_homeomorph_level {t : ℝ} (h0 : 2 / 3 ≤ t) (h1 : t < 1) :
    Nonempty (K.truncatedSpace ≃ₜ {z : K.space // K.rootHeight univ z ≤ t}) := by
  let r : I := ⟨3 * t - 2, by linarith, by linarith⟩
  have hr : ((r : ℝ) + 2) / 3 = t := by
    show (3 * t - 2 + 2) / 3 = t
    ring
  have hV : ∀ z, K.rootHeight univ z ≤ t → z ∉ K.idealVertices := by
    rintro _ h ⟨c, rfl⟩
    exact (K.rootHeight_lt_one_iff univ _).1 (h.trans_lt h1) c trivial rfl
  have := K.t2Space_space
  let f : K.truncatedSpace → {z : K.space // K.rootHeight univ z ≤ t} := fun p =>
    ⟨stretch K r p, hr ▸ rootHeight_stretch_le K r p⟩
  have hf : Continuous f := (continuous_stretch K r).subtype_mk _
  have hb : Function.Bijective f := by
    refine ⟨fun p q h => ?_, fun z => ?_⟩
    · exact eq_of_stretch_eq K (hV _ (f p).2) (congrArg Subtype.val h)
    · obtain ⟨p, hp⟩ := exists_stretch_eq K (r := r) (hV _ z.2) (z.2.trans_eq hr.symm)
      exact ⟨p, Subtype.ext hp⟩
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)⟩

end FurtherNotions.ToManifold
