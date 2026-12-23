/-
Dots of pieces moved off the two ends.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Realisations
import Canon.Lemmas.FloerLinks.Reidemeister.StackedPieces

/-!
# Inner dots

A dot of a realised piece lies on a triangle over the disc, and all triangles at it lie in one
facet.  So it may be moved to the centre of such a triangle, which lies strictly between the two
ends: the foams that realise the piece realise the moved one.  Stacks ask for such dots.

## Main definitions

* `FloerLinks.TangleMaps.innerTerm`: the piece with its dots at centres of triangles.

## Main results

* `FloerLinks.TangleMaps.isRealizedBy_innerTerm`: it is realised by the same foams.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set

namespace FloerLinks.TangleMaps

open Trace hiding Space

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)}

/-- The centre of a triangle. -/
def centre (v : Fin 3 → Space) : Space := ∑ i, (1 / 3 : ℝ) • v i

/-- The centre is inside. -/
theorem centre_mem_inner {n : ℕ} (V : Fin n → Fin 3 → Space) (t : Fin n) :
    centre (V t) ∈ inner V t :=
  ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp, rfl⟩

/-- The centre does not depend on where the numbering starts. -/
theorem centre_rotate (v : Fin 3 → Space) (r : Fin 3) : centre (fun i => v (i + r)) = centre v :=
  Fintype.sum_equiv (Equiv.addRight r) _ _ fun _ => rfl

/-- The centre of a triangle over the disc is over its interior and strictly between the ends. -/
theorem centre_mem_interior (hU : StrictConvex ℝ U) (W : FoamBetween Γ Γ')
    {t : Fin W.numTriangles} (ht : ∀ i, (W.vertex t i).1 ∈ U) :
    (centre (W.vertex t)).1 ∈ interior U ∧ (centre (W.vertex t)).2 ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · set p : Fin 3 → ℝ × ℝ := fun i => (W.vertex t i).1
    obtain ⟨a, b, hab⟩ : ∃ a b, p a ≠ p b := by
      by_contra hno
      push Not at hno
      have e : ∀ i, W.vertex t i - W.vertex t 0 = (0, (W.vertex t i).2 - (W.vertex t 0).2) :=
        fun i => Prod.ext (sub_eq_zero.2 (hno i 0)) rfl
      have hz : ((W.vertex t 2).2 - (W.vertex t 0).2) • (W.vertex t 1 - W.vertex t 0) +
          (-((W.vertex t 1).2 - (W.vertex t 0).2)) • (W.vertex t 2 - W.vertex t 0) = 0 := by
        rw [e 1, e 2]
        refine Prod.ext (by simp) ?_
        simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, Prod.snd_zero]
        ring
      have h := OneLine.eq_zero_of_combination (W.embedded.2.1 t) (by decide) (by decide)
        (by decide) hz
      exact absurd (W.vertex_injective t (show W.vertex t 1 = W.vertex t 0 from
        Prod.ext (hno 1 0) (by linarith [h.2]))) (by decide)
    have hmid : (1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b ∈ interior U :=
      hU (ht a) (ht b) hab (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
      fin_cases a <;> fin_cases b <;> decide
    have h := hU.convex.combo_interior_self_mem_interior hmid (ht c) (a := 2 / 3) (b := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num)
    have hne : a ≠ b := fun h => hab (h ▸ rfl)
    have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, c} :=
      (Finset.eq_univ_of_card _ (Finset.card_eq_three.2
        ⟨a, b, c, hne, hca.symm, hcb.symm, rfl⟩)).symm
    convert h using 1
    rw [centre, Prod.fst_sum, huniv, Finset.sum_insert (by simp [hne, hca.symm]),
      Finset.sum_insert (by simp [hcb.symm]), Finset.sum_singleton]
    simp only [Prod.smul_fst, p]
    module
  · obtain ⟨⟨k, hk⟩, l, hl⟩ := OneLine.exists_height_mem (W := W) t
    simp only [centre, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, ← Finset.mul_sum]
    have hb := fun i => W.height_mem t i
    have hlo := Finset.single_le_sum (f := fun i => (W.vertex t i).2) (fun i _ => (hb i).1)
      (Finset.mem_univ k)
    have hhi := Finset.single_le_sum (f := fun i => 1 - (W.vertex t i).2)
      (fun i _ => sub_nonneg.2 (hb i).2) (Finset.mem_univ l)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hhi
    push_cast at hhi
    constructor <;> linarith

open Classical in
/-- The centre of some triangle of the piece at the point, over the interior of the disc and
strictly between the ends, if there is one. -/
def innerPoint (U : Set (ℝ × ℝ)) (P : Set ((Fin 3 → Space) × ℕ)) (p : Space) : Space :=
  if h : ∃ q ∈ P, p ∈ convexHull ℝ (range q.1) ∧ (centre q.1).1 ∈ interior U ∧
      (centre q.1).2 ∈ Ioo (0 : ℝ) 1 then centre h.choose.1
  else (p.1, 1 / 2)

/-- The piece with every dot at the centre of a triangle at it. -/
def innerTerm (U : Set (ℝ × ℝ)) (T : LocalTerm N) : LocalTerm N :=
  (T.coeff, T.pieces, T.dots.map fun d => (innerPoint U T.pieces d.1, d.2))

/-- The coefficient is kept. -/
theorem innerTerm_coeff (T : LocalTerm N) : (innerTerm U T).coeff = T.coeff := rfl

/-- The moved dots lie strictly between the ends. -/
theorem hasInnerDots_innerTerm (U : Set (ℝ × ℝ)) (T : LocalTerm N) :
    HasInnerDots (innerTerm U T) := by
  intro d hd
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hd
  show (innerPoint U T.pieces a.1).2 ∈ Ioo (0 : ℝ) 1
  unfold innerPoint
  split_ifs with h
  · exact h.choose_spec.2.2.2
  · exact ⟨by norm_num, by norm_num⟩

/-- A dot of a realised piece moves to the centre of a triangle over the disc at it. -/
theorem exists_innerPoint_eq (hU : StrictConvex ℝ U) {T : LocalTerm N} {W : FoamBetween Γ Γ'}
    (hW : T.IsRealizedBy U W) {d : Space × ℕ} (hd : d ∈ T.dots) (hp : d.1 ∈ foamSupport W) :
    ∃ t, (∀ i, (W.vertex t i).1 ∈ U) ∧ d.1 ∈ convexHull ℝ (range (W.vertex t)) ∧
      innerPoint U T.pieces d.1 = centre (W.vertex t) := by
  classical
  obtain ⟨t, ht⟩ := mem_iUnion.1 hp
  have hlocal : ∀ i, (W.vertex t i).1 ∈ U := by
    by_contra h
    exact (hW.2.1 t (not_forall.1 h) ht).1.2 (hW.2.2.2.1 _ hd)
  have hex : ∃ q ∈ T.pieces, d.1 ∈ convexHull ℝ (range q.1) ∧ (centre q.1).1 ∈ interior U ∧
      (centre q.1).2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨(W.vertex t, W.thickness (W.toFoam.facet t)),
      by rw [hW.1]; exact ⟨t, 0, hlocal, funext fun i => by rw [add_zero], rfl⟩,
      ht, centre_mem_interior hU W hlocal⟩
  obtain ⟨hmem, hin, -⟩ := hex.choose_spec
  obtain ⟨u, r, hu, he, -⟩ := (Set.ext_iff.1 hW.1 _).1 hmem
  refine ⟨u, hu, convexHull_mono ?_ hin, ?_⟩
  · rw [he]
    exact range_subset_iff.2 fun i => ⟨i + r, rfl⟩
  · rw [innerPoint, dif_pos hex, he, centre_rotate]

/-- **Moving the dots keeps the realisations.** -/
theorem isRealizedBy_innerTerm (hU : StrictConvex ℝ U) {T : LocalTerm N} {W : FoamBetween Γ Γ'}
    (hW : T.IsRealizedBy U W) : (innerTerm U T).IsRealizedBy U W := by
  classical
  obtain ⟨hpieces, hwall, hcov, hdot, site, hsite, hdec⟩ := id hW
  have hlen : (innerTerm U T).dots.length = T.dots.length := List.length_map _
  have hget : ∀ j : Fin (innerTerm U T).dots.length, (innerTerm U T).dots[j] =
      (innerPoint U T.pieces T.dots[Fin.cast hlen j].1, T.dots[Fin.cast hlen j].2) := fun j => List.getElem_map _
  refine ⟨hpieces, hwall, hcov, fun d hd => ?_, fun j => site (Fin.cast hlen j), fun j => ?_,
    fun f => ?_⟩
  · obtain ⟨j, hj⟩ := List.get_of_mem hd
    obtain ⟨t, ht, -, he⟩ := exists_innerPoint_eq hU hW
      (d := T.dots[Fin.cast hlen j]) (List.getElem_mem _)
      (hsite _).1
    rw [← hj, List.get_eq_getElem, show (innerTerm U T).dots[(j : ℕ)] = _ from hget j, he]
    exact (centre_mem_interior hU W ht).1
  · obtain ⟨t, ht, hp, he⟩ := exists_innerPoint_eq hU hW
      (d := T.dots[Fin.cast hlen j]) (List.getElem_mem _)
      (hsite _).1
    rw [hget, he]
    refine ⟨mem_iUnion.2 ⟨t, inner_subset_hull t (centre_mem_inner W.vertex t)⟩, fun t' ht' => ?_⟩
    rw [(IsSpatial.of_isEmbedded W.embedded).inner_inj (centre_mem_inner W.vertex t) ht']
    exact (hsite _).2 t hp
  · rw [hdec f]
    refine Finset.prod_equiv (finCongr hlen.symm) (fun j => ?_) fun j _ => ?_
    · simp
    · rw [hget]
      simp

end FloerLinks.TangleMaps

end
