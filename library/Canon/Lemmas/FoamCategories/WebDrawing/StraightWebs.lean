import Canon.Lemmas.FoamCategories.WebDrawing.Plane
import Canon.LinkPoly.FoamEvaluation.Web

/-!
# Webs drawn with straight segments are drawn webs

A web in the plane that is drawn with straight segments (`GlFoam.PlaneWeb`) is a drawing of a web
without boundary (`FoamCat.MarkedWeb`), whose segments are the straight ones and whose vertices are
their end points.  So it is a plane web in the sense of `FoamCat.MarkedWeb.IsPlaneWeb`.

## Main results

* `GlFoam.PlaneWeb.exists_isDrawing`
* `GlFoam.PlaneWeb.exists_isPlaneWeb`

This file contains lemmas and auxiliary definitions only.
-/

open FoamCat Set Filter Topology

namespace GlFoam.PlaneWeb

/-- A finite set can be listed in the order of the values of an injective function. -/
private theorem exists_list {α : Type*} (S : Finset α) (f : α → ℝ) (hf : Set.InjOn f S) :
    ∃ L : List α, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧ L.Pairwise fun x y => f x < f y := by
  let L := S.toList.insertionSort fun x y => f x ≤ f y
  have hp : L.Perm S.toList := List.perm_insertionSort _ _
  have hn : L.Nodup := hp.nodup_iff.2 S.nodup_toList
  have hm : ∀ x, x ∈ L ↔ x ∈ S := fun x => hp.mem_iff.trans Finset.mem_toList
  refine ⟨L, hn, hm, ?_⟩
  have hs : L.Pairwise fun x y => f x ≤ f y := by
    have : Std.Total fun x y : α => f x ≤ f y := ⟨fun x y => le_total _ _⟩
    have : IsTrans α fun x y => f x ≤ f y := ⟨fun x y z => le_trans⟩
    exact List.pairwise_insertionSort _ _
  refine (hs.and hn).imp_of_mem fun hx hy h => lt_of_le_of_ne h.1 fun h' => h.2 ?_
  exact hf ((hm _).1 hx) ((hm _).1 hy) h'

variable (Γ : PlaneWeb)

/-- The point at which an end of a segment lies. -/
private def pt (d : Fin Γ.numEdges × Bool) : ℝ × ℝ :=
  if d.2 then Γ.tail d.1 else Γ.head d.1

/-- The direction in which a segment leaves one of its end points. -/
private def dir (d : Fin Γ.numEdges × Bool) : ℂ :=
  Complex.equivRealProd.symm (Γ.pt (d.1, !d.2) - Γ.pt d)

private theorem segment_pt (d : Fin Γ.numEdges × Bool) :
    segment ℝ (Γ.tail d.1) (Γ.head d.1) = segment ℝ (Γ.pt d) (Γ.pt (d.1, !d.2)) := by
  obtain ⟨s, _ | _⟩ := d
  · exact segment_symm ..
  · rfl

private theorem pt_ne (d : Fin Γ.numEdges × Bool) : Γ.pt (d.1, !d.2) ≠ Γ.pt d := by
  obtain ⟨s, _ | _⟩ := d
  · exact Γ.tail_ne_head s
  · exact (Γ.tail_ne_head s).symm

private theorem dir_ne_zero (d : Fin Γ.numEdges × Bool) : Γ.dir d ≠ 0 := fun h => by
  exact Γ.pt_ne d (sub_eq_zero.1 (Complex.equivRealProd.symm.injective
    (h.trans (Complex.ext rfl rfl))))

/-- A point inside a segment is none of its end points. -/
private theorem notMem_ends (d : Fin Γ.numEdges × Bool) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Γ.pt d + ε • (Γ.pt (d.1, !d.2) - Γ.pt d) ∉ ({Γ.tail d.1, Γ.head d.1} : Set (ℝ × ℝ)) := by
  intro hx
  have hv : Γ.pt (d.1, !d.2) - Γ.pt d ≠ 0 := sub_ne_zero.2 (Γ.pt_ne d)
  have h3 : Γ.pt d + ε • (Γ.pt (d.1, !d.2) - Γ.pt d) = Γ.pt d ∨
      Γ.pt d + ε • (Γ.pt (d.1, !d.2) - Γ.pt d) = Γ.pt (d.1, !d.2) := by
    obtain ⟨s, _ | _⟩ := d
    · exact hx.symm
    · exact hx
  rcases h3 with h3 | h3
  · exact (smul_ne_zero h0.ne' hv) (add_eq_left.1 h3)
  · refine (smul_ne_zero (sub_ne_zero.2 h1.ne) hv) ?_
    rw [sub_smul, one_smul, sub_eq_zero]
    exact eq_sub_of_add_eq' h3

/-- Two ends at one point leave it in different directions. -/
private theorem arg_dir_injOn {d d' : Fin Γ.numEdges × Bool} (hp : Γ.pt d = Γ.pt d')
    (h : Complex.arg (Γ.dir d) = Complex.arg (Γ.dir d')) : d = d' := by
  rw [Complex.arg_eq_arg_iff (Γ.dir_ne_zero d) (Γ.dir_ne_zero d')] at h
  set c : ℝ := ‖Γ.dir d'‖ / ‖Γ.dir d‖ with hc
  have hc0 : 0 < c := div_pos (norm_pos_iff.2 (Γ.dir_ne_zero d')) (norm_pos_iff.2 (Γ.dir_ne_zero d))
  have hw : Γ.pt (d'.1, !d'.2) - Γ.pt d' = c • (Γ.pt (d.1, !d.2) - Γ.pt d) := by
    refine Complex.equivRealProd.symm.injective (h.symm.trans ?_)
    rw [show (‖Γ.dir d'‖ / ‖Γ.dir d‖ : ℂ) = (c : ℂ) by rw [hc]; push_cast; rfl]
    refine Complex.ext ?_ ?_ <;> simp [dir]
  by_contra hne
  have hs : d.1 ≠ d'.1 := fun hs => by
    obtain ⟨s, b⟩ := d
    obtain ⟨s', b'⟩ := d'
    obtain rfl : s = s' := hs
    have hb : b' = !b := by
      cases b <;> cases b' <;> simp_all
    subst hb
    exact Γ.pt_ne (s, b) hp.symm
  set ε : ℝ := min 1 c / 2 with hε
  have h0 : 0 < ε := by positivity
  have h1 : ε < 1 := by
    have := min_le_left 1 c
    linarith
  have h2 : ε ≤ c := by
    have := min_le_right 1 c
    linarith
  have hx : Γ.pt d + ε • (Γ.pt (d.1, !d.2) - Γ.pt d) ∈
      segment ℝ (Γ.tail d.1) (Γ.head d.1) ∩ segment ℝ (Γ.tail d'.1) (Γ.head d'.1) := by
    rw [Γ.segment_pt d, Γ.segment_pt d', segment_eq_image', segment_eq_image']
    refine ⟨⟨ε, ⟨h0.le, h1.le⟩, rfl⟩, ε / c, ⟨by positivity, (div_le_one hc0).2 h2⟩, ?_⟩
    dsimp only
    rw [hw, smul_smul, div_mul_cancel₀ _ hc0.ne', hp]
  exact Γ.notMem_ends d h0 h1 (Γ.meet _ _ hs hx).1

/-- A segment starts at a point exactly if one stops there. -/
private theorem exists_tail_iff (p : ℝ × ℝ) : (∃ s, Γ.tail s = p) ↔ ∃ s, Γ.head s = p := by
  have h := Γ.flow p
  have key (f : Fin Γ.numEdges → ℝ × ℝ) : (∃ s, f s = p) ↔
      ∑ e ∈ Finset.univ.filter (fun e => f e = p), Γ.thickness e ≠ 0 := by
    rw [Ne, Finset.sum_eq_zero_iff]
    push Not
    exact ⟨fun ⟨s, hs⟩ => ⟨s, by simpa using hs, (Γ.thickness_pos s).ne'⟩,
      fun ⟨s, hs, _⟩ => ⟨s, by simpa using hs⟩⟩
  rw [key, key, h]

/-- One segment starts at a point or one stops there. -/
private theorem subsingleton_or (p : ℝ × ℝ) :
    (∀ s s', Γ.tail s = p → Γ.tail s' = p → s = s') ∨
      ∀ s s', Γ.head s = p → Γ.head s' = p → s = s' := by
  by_contra! h
  obtain ⟨⟨a, b, ha, hb, hab⟩, c, d, hc, hd, hcd⟩ := h
  have h3 : (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p).card ≤ 3 := by
    have := Γ.degree p (Or.inl ⟨a, ha⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega
  have h4 : ({a, b, c, d} : Finset (Fin Γ.numEdges)).card = 4 := by
    have h {s t} (hs : Γ.tail s = p) (ht : Γ.head t = p) : s ≠ t := fun h => by
      subst h
      exact Γ.tail_ne_head s (hs.trans ht.symm)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
    · simp [h hb hc, h hb hd]
    · simp [hab, h ha hc, h ha hd]
  have h5 := Finset.card_le_card (s := {a, b, c, d})
    (t := Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p) fun e he => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp_all
  omega

/-- The directions at a point have angles in one turn such that the segments which start there come
before those which stop. -/
private theorem exists_angle (p : ℝ × ℝ) : ∃ θ : Fin Γ.numEdges × Bool → ℝ,
    (∀ d, θ d = Complex.arg (Γ.dir d) ∨ θ d = Complex.arg (Γ.dir d) + 2 * Real.pi) ∧
      (∀ d d', θ d' < θ d + 2 * Real.pi) ∧
        ∀ s s', Γ.tail s = p → Γ.head s' = p → θ (s, true) < θ (s', false) := by
  have hA (d) := Complex.neg_pi_lt_arg (Γ.dir d)
  have hA' (d) := Complex.arg_le_pi (Γ.dir d)
  have hne {s s'} (hs : Γ.tail s = p) (hs' : Γ.head s' = p) :
      Complex.arg (Γ.dir (s, true)) ≠ Complex.arg (Γ.dir (s', false)) := fun h => by
    have := Γ.arg_dir_injOn (d := (s, true)) (d' := (s', false)) (hs.trans hs'.symm) h
    simp at this
  by_cases h : ∃ s, Γ.tail s = p
  · obtain ⟨i, hi⟩ := (Γ.exists_tail_iff p).1 h
    obtain ⟨o, ho⟩ := h
    rcases Γ.subsingleton_or p with h | h
    · refine ⟨fun d => if Complex.arg (Γ.dir d) < Complex.arg (Γ.dir (o, true)) then
        Complex.arg (Γ.dir d) + 2 * Real.pi else Complex.arg (Γ.dir d), fun d => ?_,
        fun d d' => ?_, fun s s' hs hs' => ?_⟩
      · dsimp only
        split_ifs <;> simp
      · have := hA d
        have := hA' d
        have := hA d'
        have := hA' d'
        have := hA (o, true)
        have := hA' (o, true)
        dsimp only
        split_ifs <;> linarith
      · obtain rfl := h s o hs ho
        have h1 := hne hs hs'
        have := hA (s', false)
        have := hA' (s, true)
        dsimp only
        rw [if_neg (lt_irrefl _)]
        split_ifs with h2
        · linarith
        · exact lt_of_le_of_ne (not_lt.1 h2) h1
    · refine ⟨fun d => if Complex.arg (Γ.dir d) ≤ Complex.arg (Γ.dir (i, false)) then
        Complex.arg (Γ.dir d) + 2 * Real.pi else Complex.arg (Γ.dir d), fun d => ?_,
        fun d d' => ?_, fun s s' hs hs' => ?_⟩
      · dsimp only
        split_ifs <;> simp
      · have := hA d
        have := hA' d
        have := hA d'
        have := hA' d'
        have := hA (i, false)
        have := hA' (i, false)
        dsimp only
        split_ifs <;> linarith
      · obtain rfl := h s' i hs' hi
        have h1 := hne hs hs'
        have := hA' (s, true)
        have := hA (s', false)
        dsimp only
        rw [if_pos le_rfl]
        split_ifs with h2
        · linarith [lt_of_le_of_ne h2 h1]
        · linarith
  · refine ⟨fun d => Complex.arg (Γ.dir d), fun d => Or.inl rfl, fun d d' => ?_,
      fun s s' hs _ => absurd ⟨s, hs⟩ h⟩
    have := hA d
    have := hA' d'
    dsimp only
    linarith

/-- **A web drawn with straight segments is a drawing of a web without boundary**, after scaling it
into the unit disc. -/
theorem exists_isDrawing :
    ∃ (W : MarkedWeb Empty Empty.elim) (i : W.Inner ≃ Fin Γ.numEdges) (θ : W.End → ℝ) (r : ℝ),
      (∀ s, W.colInner s = Γ.thickness (i s)) ∧ 0 < r ∧
        (∀ v, (W.outs v).length + (W.ins v).length ≤ 3) ∧
          W.IsDrawing (Sum.elim Empty.elim fun s t =>
            r * (⟨(1 - t) * (Γ.tail (i s)).1 + t * (Γ.head (i s)).1,
              (1 - t) * (Γ.tail (i s)).2 + t * (Γ.head (i s)).2⟩ : ℂ)) θ := by
  classical
  choose θp h1 h2 h3 using Γ.exists_angle
  let θ (d : Fin Γ.numEdges × Bool) : ℝ := θp (Γ.pt d) d
  have hθ {d d' : Fin Γ.numEdges × Bool} (hp : Γ.pt d = Γ.pt d') (h : θ d = θ d') : d = d' := by
    refine Γ.arg_dir_injOn hp ?_
    have a1 := Complex.neg_pi_lt_arg (Γ.dir d)
    have a2 := Complex.arg_le_pi (Γ.dir d)
    have a3 := Complex.neg_pi_lt_arg (Γ.dir d')
    have a4 := Complex.arg_le_pi (Γ.dir d')
    change θp (Γ.pt d) d = θp (Γ.pt d') d' at h
    rw [← hp] at h
    rcases h1 (Γ.pt d) d with h5 | h5 <;> rcases h1 (Γ.pt d) d' with h6 | h6 <;>
      rw [h5, h6] at h <;> linarith
  choose O hOn hOm hOp using fun p => exists_list (Finset.univ.filter fun s => Γ.tail s = p)
    (fun s => -θ (s, true)) fun s hs s' hs' h => congrArg Prod.fst (hθ (d := (s, true))
      (d' := (s', true)) (by simp_all [pt]) (neg_injective h))
  choose I hIn hIm hIp using fun p => exists_list (Finset.univ.filter fun s => Γ.head s = p)
    (fun s => θ (s, false)) fun s hs s' hs' h => congrArg Prod.fst (hθ (d := (s, false))
      (d' := (s', false)) (by simp_all [pt]) h)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hOm hIm
  let P : Finset (ℝ × ℝ) := Finset.univ.image Γ.pt
  let q (v : Fin P.card) : ℝ × ℝ := (P.equivFin.symm v).1
  have hq : Function.Injective q := Subtype.val_injective.comp (Equiv.injective _)
  have hqs (d) : ∃ v, q v = Γ.pt d :=
    ⟨P.equivFin ⟨Γ.pt d, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, by simp [q]⟩
  have hqt (v) : ∃ s, Γ.tail s = q v := by
    obtain ⟨⟨s, b⟩, -, h⟩ := Finset.mem_image.1 (P.equivFin.symm v).2
    cases b
    · exact (Γ.exists_tail_iff _).2 ⟨s, h⟩
    · exact ⟨s, h⟩
  have hsum (L : List (Fin Γ.numEdges)) (hL : L.Nodup) (f : Fin Γ.numEdges → ℝ × ℝ) (p)
      (hm : ∀ s, s ∈ L ↔ f s = p) : (L.map Γ.thickness).sum =
        ∑ s ∈ Finset.univ.filter (fun s => f s = p), Γ.thickness s := by
    rw [← List.sum_toFinset _ hL]
    congr 1
    ext s
    simp [hm]
  have hfl (L : ℝ × ℝ → List (Fin Γ.numEdges)) (hL : ∀ p, (L p).Nodup)
      (f : Fin Γ.numEdges → ℝ × ℝ) (hm : ∀ p s, s ∈ L p ↔ f s = p) :
      (List.ofFn fun v => (L (q v)).map (Sum.inr (α := Empty))).flatten.Nodup := by
    refine List.nodup_flatten.2 ⟨fun l hl => ?_, List.pairwise_ofFn.2 fun v v' hv => ?_⟩
    · obtain ⟨v, rfl⟩ := (List.mem_ofFn' _ _).1 hl
      exact (hL _).map Sum.inr_injective
    · exact List.disjoint_map Sum.inr_injective fun s hs hs' =>
        hv.ne (hq (((hm _ s).1 hs).symm.trans ((hm _ s).1 hs')))
  let W : MarkedWeb Empty Empty.elim :=
    { Inner := Fin Γ.numEdges
      colInner := Γ.thickness
      numVertices := P.card
      outs := fun v => (O (q v)).map Sum.inr
      ins := fun v => (I (q v)).map Sum.inr
      outs_ne_nil := fun v => by
        obtain ⟨s, hs⟩ := hqt v
        exact List.ne_nil_of_mem (List.mem_map_of_mem ((hOm _ s).2 hs))
      ins_ne_nil := fun v => by
        obtain ⟨s, hs⟩ := (Γ.exists_tail_iff _).1 (hqt v)
        exact List.ne_nil_of_mem (List.mem_map_of_mem ((hIm _ s).2 hs))
      balanced := fun v => by
        simp only [List.map_map, Sum.elim_comp_inr]
        rw [hsum _ (hOn _) _ _ (hOm _), hsum _ (hIn _) _ _ (hIm _), Γ.flow]
      outs_nodup := hfl O hOn _ hOm
      ins_nodup := hfl I hIn _ hIm
      inner_mem := fun s => by
        obtain ⟨v, hv⟩ := hqs (s, true)
        obtain ⟨v', hv'⟩ := hqs (s, false)
        exact ⟨List.mem_flatten.2 ⟨_, (List.mem_ofFn' _ _).2 ⟨v, rfl⟩,
            List.mem_map_of_mem ((hOm _ s).2 hv.symm)⟩,
          List.mem_flatten.2 ⟨_, (List.mem_ofFn' _ _).2 ⟨v', rfl⟩,
            List.mem_map_of_mem ((hIm _ s).2 hv'.symm)⟩⟩
      boundary_mem := fun b => b.elim }
  have hstar (v) (s : Fin Γ.numEdges) (b : Bool) :
      ((Sum.inr s, b) : W.End) ∈ W.star v ↔ Γ.pt (s, b) = q v := by
    rw [W.mem_star]
    cases b
    · simp [W, hIm, pt]
    · simp [W, hOm, pt]
  let c : ℝ × ℝ ≃ ℂ := Complex.equivRealProd.symm
  have hc (d) (t : ℝ) : c (Γ.pt d) + t * Γ.dir d =
      c (Γ.pt d + t • (Γ.pt (d.1, !d.2) - Γ.pt d)) := by
    refine Complex.ext ?_ ?_ <;> simp [c, dir]
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ d, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖c (Γ.pt d) + t * Γ.dir d‖ < R := by
    refine ⟨1 + ∑ d, ‖c (Γ.pt d)‖, add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun _ _ => norm_nonneg _), fun d t ht => ?_⟩
    have h4 (d) : ‖c (Γ.pt d)‖ ≤ ∑ d, ‖c (Γ.pt d)‖ :=
      Finset.single_le_sum (f := fun d => ‖c (Γ.pt d)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ d)
    have h5 : c (Γ.pt d) + t * Γ.dir d =
        ((1 - t : ℝ) : ℂ) * c (Γ.pt d) + (t : ℂ) * c (Γ.pt (d.1, !d.2)) := by
      refine Complex.ext ?_ ?_ <;> simp [c, dir] <;> ring
    have h6 := norm_add_le (((1 - t : ℝ) : ℂ) * c (Γ.pt d)) ((t : ℂ) * c (Γ.pt (d.1, !d.2)))
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (sub_nonneg.2 ht.2),
      Complex.norm_of_nonneg ht.1] at h6
    have h7 := mul_le_mul_of_nonneg_left (h4 d) (sub_nonneg.2 ht.2)
    have h8 := mul_le_mul_of_nonneg_left (h4 (d.1, !d.2)) ht.1
    rw [h5]
    linarith
  refine ⟨W, Equiv.refl _, fun e => θ (e.1.elim Empty.elim id, e.2), R⁻¹, fun s => rfl,
    inv_pos.2 hR0, fun v => ?_, ?_⟩
  · have h4 : (O (q v) ++ I (q v)).Nodup := List.nodup_append'.2 ⟨hOn _, hIn _, fun s hs hs' =>
      Γ.tail_ne_head s (((hOm _ s).1 hs).trans ((hIm _ s).1 hs').symm)⟩
    have h5 := Γ.degree (q v) (Or.inl (hqt v))
    have h6 : (O (q v) ++ I (q v)).toFinset =
        Finset.univ.filter fun e => Γ.tail e = q v ∨ Γ.head e = q v := by
      ext s
      simp [hOm, hIm]
    rw [← h6, List.toFinset_card_of_nodup h4, List.length_append] at h5
    simp only [W, List.length_map]
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5
    omega
  generalize hγ : (Sum.elim Empty.elim fun (s : W.Inner) (t : ℝ) => ((R⁻¹ : ℝ) : ℂ) *
    (⟨(1 - t) * (Γ.tail (Equiv.refl _ s)).1 + t * (Γ.head (Equiv.refl _ s)).1,
      (1 - t) * (Γ.tail (Equiv.refl _ s)).2 + t * (Γ.head (Equiv.refl _ s)).2⟩ : ℂ)) = γ
  have hF (s : Fin Γ.numEdges) (b : Bool) (t : ℝ) : W.fromEnd γ (Sum.inr s, b) t =
      (R⁻¹ : ℝ) * (c (Γ.pt (s, b)) + t * Γ.dir (s, b)) := by
    rw [← hγ]
    refine congrArg (_ * ·) ?_
    cases b <;> refine Complex.ext ?_ ?_ <;> simp [c, dir, pt] <;> ring
  have hr : ((R⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_pos.2 hR0).ne'
  have hn (s b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖W.fromEnd γ (Sum.inr s, b) t‖ < 1 := by
    rw [hF, norm_mul, Complex.norm_of_nonneg (inv_pos.2 hR0).le, inv_mul_lt_iff₀ hR0, mul_one]
    exact hR _ t ht
  have h0 (s b) : W.fromEnd γ (Sum.inr s, b) 0 = (R⁻¹ : ℝ) * c (Γ.pt (s, b)) := by
    rw [hF, Complex.ofReal_zero, zero_mul, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨⟨⟩⟩ | s)
    refine ContinuousOn.congr (f := fun t : ℝ => ((R⁻¹ : ℝ) : ℂ) * (c (Γ.pt (s, true)) +
      t * Γ.dir (s, true))) (by fun_prop) fun t _ => hF s true t
  · rintro (⟨⟨⟩⟩ | s) t ht
    exact hn s true (Ioo_subset_Icc_self ht)
  · rintro (⟨⟨⟩⟩ | s) (⟨⟨⟩⟩ | s') t ht t' ht' h
    have h4 : W.fromEnd γ (Sum.inr s, true) t = W.fromEnd γ (Sum.inr s', true) t' := h
    rw [hF, hF, hc, hc] at h4
    have h5 := c.injective (mul_left_cancel₀ hr h4)
    by_cases hs : s = s'
    · subst hs
      refine ⟨rfl, ?_⟩
      exact (smul_left_injective ℝ (sub_ne_zero.2 (Γ.pt_ne (s, true))) (add_left_cancel h5)).symm
    · refine absurd (Γ.meet s s' hs ⟨?_, ?_⟩).1 (Γ.notMem_ends (s, true) ht.1 ht.2)
      · exact (segment_eq_image' ℝ _ _).ge ⟨t, Ioo_subset_Icc_self ht, rfl⟩
      · rw [h5]
        exact (segment_eq_image' ℝ _ _).ge ⟨t', ht', rfl⟩
  · rintro v ⟨⟨⟨⟩⟩ | s, b⟩ he
    refine ⟨hn s b (left_mem_Icc.2 zero_le_one), ?_⟩
    rintro ⟨⟨⟨⟩⟩ | s', b'⟩
    rw [h0, h0, hstar, ← (hstar v s b).1 he, (mul_right_injective₀ hr).eq_iff, c.injective.eq_iff]
  · rintro ⟨⟨⟨⟩⟩ | s, b⟩ he
    obtain ⟨v, hv⟩ := hqs (s, b)
    exact absurd ((hstar v s b).2 hv.symm) (he v)
  · rintro v ⟨⟨⟨⟩⟩ | s, b⟩ he
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [hF, h0, mul_add, add_sub_cancel_left, norm_mul, norm_mul,
      Complex.norm_of_nonneg (inv_pos.2 hR0).le, Complex.norm_of_nonneg ht'.le]
    have h4 := Complex.norm_mul_exp_arg_mul_I (Γ.dir (s, b))
    have h5 : Complex.exp (θ (s, b) * Complex.I) =
        Complex.exp (Complex.arg (Γ.dir (s, b)) * Complex.I) := by
      rcases h1 (Γ.pt (s, b)) (s, b) with h | h
      · rw [show θ (s, b) = _ from h]
      · rw [show θ (s, b) = _ from h]
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have h6 : (‖Γ.dir (s, b)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Γ.dir_ne_zero _))
    have h7 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht'.ne'
    refine (h5.trans (eq_div_of_mul_eq h6 ((mul_comm _ _).trans h4))).trans ?_
    rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_div_mul_left _ _ hr, mul_div_mul_left _ _ h7]
  · intro v
    have h4 : (W.star v).Pairwise fun e e' => θ (e.1.elim Empty.elim id, e.2) <
        θ (e'.1.elim Empty.elim id, e'.2) := by
      refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_map, List.pairwise_reverse]
        exact List.pairwise_map.2 ((hOp _).imp neg_lt_neg_iff.1)
      · rw [List.pairwise_map]
        exact List.pairwise_map.2 (hIp _)
      · intro e he e' he'
        obtain ⟨_, h5, rfl⟩ := List.mem_map.1 he
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 h5)
        obtain ⟨_, h6, rfl⟩ := List.mem_map.1 he'
        obtain ⟨s', hs', rfl⟩ := List.mem_map.1 h6
        replace h5 := (hOm _ _).1 hs
        replace h6 := (hIm _ _).1 hs'
        have h7 := h3 _ s s' h5 h6
        change θp (Γ.tail s) _ < θp (Γ.head s') _
        rwa [h5, h6]
    refine h4.imp_of_mem fun {e e'} he he' h => ⟨h, ?_⟩
    obtain ⟨⟨⟨⟩⟩ | s, b⟩ := e
    obtain ⟨⟨⟨⟩⟩ | s', b'⟩ := e'
    have h5 := (hstar v s b).1 he
    have h6 := (hstar v s' b').1 he'
    change θp (Γ.pt (s', b')) (s', b') < θp (Γ.pt (s, b)) (s, b) + _
    rw [h5, h6]
    exact h2 _ _ _

/-- **The segments of a web drawn with straight segments are those of a plane web**, with the same
thicknesses. -/
theorem exists_isPlaneWeb :
    ∃ (W : MarkedWeb Empty Empty.elim) (i : W.Inner ≃ Fin Γ.numEdges),
      (∀ s, W.colInner s = Γ.thickness (i s)) ∧ W.IsPlaneWeb := by
  obtain ⟨W, i, θ, r, hc, -, hl, hd⟩ := Γ.exists_isDrawing
  refine ⟨W, i, hc, hd.isPlane, ?_, hl⟩
  rintro (⟨⟨⟩⟩ | s)
  exact (Γ.thickness_pos (i s)).trans_eq (hc s).symm

end GlFoam.PlaneWeb
