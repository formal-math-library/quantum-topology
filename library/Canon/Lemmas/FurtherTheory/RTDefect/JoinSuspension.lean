/-
Joins of spheres as suspensions.
-/
import Canon.Lemmas.DefectTQFT.Bord.ModelFacets
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Signs
import Canon.Lemmas.FurtherTheory.RTDefect.Suspension

/-!
# Joins of spheres are suspensions

The join of the boundary of a simplex, in one stratum, with a transverse sphere is isomorphic to a
suspension of the join one dimension lower: the edge between the last two vertices of the simplex is
cut, and its ends become the apices.

## Main results

* `DefectTQFT.StratifiedComplex.isSuspension_starEdge`: an edge is cut.
* `DefectTQFT.StratifiedComplex.IsSuspension.equivalent_joinSphere`: suspensions of joins.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c k : ℕ} {L : Fin (n + 1) → Type u} {x : Σ i, L i} {o : ℤˣ}
  {S : StratifiedComplex L (x.1 + 1)}

/-- The labels of a join. -/
theorem label_joinSphere (hk : (x.1 : ℕ) + 1 = c + k) (u : Finset ℕ) :
    (joinSphere c x o S).label u = if u = ∅ ∨ ¬ evenPart u ⊂ range (k + 1) then none
      else if oddPart u = ∅ then some x else S.label (oddPart u) := by
  change joinLabel c x S u = _
  rw [joinLabel, show (x.1 : ℕ) + 1 - c + 1 = k + 1 by omega,
    if_congr (or_congr_right (or_iff_left (Nat.not_lt.2 (by omega)))) rfl rfl]

/-- The signs of a join. -/
theorem orient_joinSphere_eq (hk : (x.1 : ℕ) + 1 = c + k) {u : Finset ℕ}
    (hu : (joinSphere c x o S).IsTop u) : (joinSphere c x o S).orient u =
      o * (-1) ^ ((range (k + 1) \ evenPart u).sum id) *
        (if oddPart u = ∅ then 1 else -(S.orient (oddPart u))) *
        shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·)) := by
  rw [orient_joinSphere hu, show (x.1 : ℕ) + 1 - c + 1 = k + 1 by omega]

/-- The link of the last vertex is the join one dimension lower. -/
theorem link_joinSphere (hk : (x.1 : ℕ) + 1 = c + (k + 1)) :
    (joinSphere c x o S).link (2 * (k + 1)) = joinSphere (c + 1) x o S := by
  have hk' : (x.1 : ℕ) + 1 = c + 1 + k := by omega
  have heven : ∀ {u : Finset ℕ}, 2 * (k + 1) ∉ u →
      (evenPart (insert (2 * (k + 1)) u) ⊂ range (k + 1 + 1) ↔ evenPart u ⊂ range (k + 1)) ∧
      range (k + 1 + 1) \ evenPart (insert (2 * (k + 1)) u) = range (k + 1) \ evenPart u := by
    intro u hu
    have h : k + 1 ∉ evenPart u := mt mem_evenPart.1 hu
    rw [evenPart_insert_two_mul, range_add_one (n := k + 1), insert_sdiff_insert,
      sdiff_insert_of_notMem notMem_range_self, ssubset_iff_subset_not_subset,
      ssubset_iff_subset_not_subset, insert_subset_insert_iff h,
      insert_subset_insert_iff notMem_range_self]
    exact ⟨Iff.rfl, rfl⟩
  have hl : ∀ u, ((joinSphere c x o S).link (2 * (k + 1))).label u =
      (joinSphere (c + 1) x o S).label u := fun u => by
    rw [label_joinSphere hk']
    change (if 2 * (k + 1) ∈ u ∨ u = ∅ then none else
      (joinSphere c x o S).label (insert (2 * (k + 1)) u)) = _
    rw [label_joinSphere hk, oddPart_insert_two_mul]
    by_cases hu : 2 * (k + 1) ∈ u
    · have : ¬ evenPart u ⊂ range (k + 1) := fun h => by
        simpa using h.1 (mem_evenPart.2 hu)
      rw [if_pos (Or.inl hu), if_pos (Or.inr this)]
    · simp only [hu, false_or, insert_ne_empty, (heven hu).1]
      split_ifs <;> simp_all
  refine ext_of_isTop hl fun u hu => ?_
  have hu' : (joinSphere (c + 1) x o S).IsTop u := by simpa only [IsTop, hl] using hu
  obtain ⟨hmem, -, -⟩ := mem_faces_link.1 hu.mem_faces
  have hmove : shuffleSign u {2 * (k + 1)} =
      shuffleSign ((oddPart u).image (2 * · + 1)) {2 * (k + 1)} := by
    rw [shuffleSign_singleton_right, shuffleSign_singleton_right, image_oddPart, filter_filter]
    refine congrArg (fun t : Finset ℕ => (-1) ^ t.card)
      (filter_congr fun w hw => (and_iff_right_of_imp fun h => ?_).symm)
    have hE := hu'.mem_faces
    rw [mem_faces, label_joinSphere hk'] at hE
    split_ifs at hE with h1
    · simp at hE
    all_goals
      by_contra hodd
      have := mem_range.1 ((not_not.1 (not_or.1 h1).2).1 (mem_evenPart.2
        (show 2 * (w / 2) ∈ u by rwa [show 2 * (w / 2) = w by omega])))
      omega
  rw [orient_link hu, orient_joinSphere_eq hk ((isTop_link hu.mem_faces).1 hu),
    orient_joinSphere_eq hk' hu', oddPart_insert_two_mul, (heven hmem).2, evenPart_insert_two_mul,
    image_insert, shuffleSign_insert_right fun h => hmem ?_, hmove]
  · simp only [mul_assoc, Int.units_mul_self, mul_one]
  · rw [image_evenPart] at h
    exact (mem_filter.1 h).1

/-- Moving neighbouring even numbers past a set without them differs at the number between. -/
theorem shuffleSign_mul_shuffleSign {u : Finset ℕ} (h : 2 * (k + 1) ∉ u) (h' : 2 * k ∉ u) :
    shuffleSign u {2 * (k + 1)} * shuffleSign u {2 * k} = if 2 * k + 1 ∈ u then -1 else 1 := by
  rw [shuffleSign_singleton_right, shuffleSign_singleton_right, neg_one_pow_card_filter,
    neg_one_pow_card_filter, ← prod_mul_distrib, ← prod_ite_eq' u (2 * k + 1) fun _ => (-1 : ℤˣ)]
  refine prod_congr rfl fun v hv => ?_
  have h1 : v ≠ 2 * (k + 1) := fun e => h (e ▸ hv)
  have h2 : v ≠ 2 * k := fun e => h' (e ▸ hv)
  split_ifs <;> first | rfl | omega

/-- The even and the odd part after an exchange of neighbouring even numbers. -/
theorem parts_image_swap (u : Finset ℕ) :
    evenPart (u.image (Equiv.swap (2 * (k + 1)) (2 * k))) =
        (evenPart u).image (Equiv.swap (k + 1) k) ∧
      oddPart (u.image (Equiv.swap (2 * (k + 1)) (2 * k))) = oddPart u := by
  constructor <;> ext j
  · rw [mem_evenPart, mem_image_swap, mem_image_swap, mem_evenPart, Equiv.swap_apply_def,
      Equiv.swap_apply_def]
    split_ifs <;> first | rfl | omega
  · rw [mem_oddPart, mem_image_swap, mem_oddPart, Equiv.swap_apply_of_ne_of_ne] <;> omega

/-- Exchanging the last two vertices of the sphere of the stratum reverses the orientations. -/
theorem map_swap_joinSphere (hk : (x.1 : ℕ) + 1 = c + (k + 1)) :
    (joinSphere c x o S).map (Equiv.swap (2 * (k + 1)) (2 * k)) = (joinSphere c x o S).reverse := by
  set σ := Equiv.swap (2 * (k + 1)) (2 * k) with hσ
  have hrange : (range (k + 1 + 1)).image (Equiv.swap (k + 1) k) = range (k + 1 + 1) := by
    ext j
    rw [mem_image_swap, Equiv.swap_apply_def, mem_range, mem_range]
    split_ifs <;> omega
  have hl : ∀ s, (joinSphere c x o S).label (s.image σ) = (joinSphere c x o S).label s := by
    intro s
    rw [label_joinSphere hk, label_joinSphere hk, (parts_image_swap s).1, (parts_image_swap s).2]
    refine if_congr (or_congr image_eq_empty (not_congr ?_)) rfl rfl
    conv_lhs => rw [← hrange]
    rw [image_ssubset_image (Equiv.injective _)]
  have htop : ∀ s, (joinSphere c x o S).IsTop (s.image σ) ↔ (joinSphere c x o S).IsTop s :=
    fun s => by simp only [IsTop, hl, card_image_of_injective _ σ.injective]
  refine (eq_map (R := (joinSphere c x o S).reverse) σ.injective.injOn (fun s _ => hl s)
    (fun t ht => ⟨_, mem_faces.2 ((hl t).symm ▸ ht), image_swap_image_swap t⟩)
    fun s hs => ?_).symm
  rw [orient_reverse ((htop s).2 hs)]
  have hsgn : ∀ T : Finset ℕ, 2 * (k + 1) ∉ T → 2 * k ∉ T → relabelSign σ T = 1 := fun T hp hq =>
    (relabelSign_congr (g := id) fun v hv => Equiv.swap_apply_of_ne_of_ne
      (fun h : v = 2 * (k + 1) => hp (h ▸ hv)) fun h : v = 2 * k => hq (h ▸ hv)).trans
        (relabelSign_id T)
  -- the last vertex is replaced by the one before it
  have key : ∀ T : Finset ℕ, 2 * (k + 1) ∉ T → 2 * k ∉ T →
      (joinSphere c x o S).IsTop (insert (2 * (k + 1)) T) →
      (joinSphere c x o S).IsTop (insert (2 * k) T) →
      -(joinSphere c x o S).orient (insert (2 * k) T) =
        (joinSphere c x o S).orient (insert (2 * (k + 1)) T) *
          relabelSign σ (insert (2 * (k + 1)) T) := fun T hp hq h₁ h₂ => by
    have hr := relabelSign_insert hp (f := σ) σ.injective.injOn
    rw [image_swap_of_notMem hp hq, hsgn T hp hq, mul_one, hσ, Equiv.swap_apply_left] at hr
    have hkp : k + 1 ∉ evenPart T := mt mem_evenPart.1 hp
    have hkq : k ∉ evenPart T := mt mem_evenPart.1 hq
    have hE₁ : range (k + 1 + 1) \ insert (k + 1) (evenPart T) =
        insert k (range k \ evenPart T) := by
      rw [range_add_one, insert_sdiff_insert, range_add_one, sdiff_insert_of_notMem (by simp),
        insert_sdiff_of_notMem _ hkq]
    have hE₂ : range (k + 1 + 1) \ insert k (evenPart T) =
        insert (k + 1) (range k \ evenPart T) := by
      rw [range_add_one, insert_sdiff_of_notMem _ (by simpa using hkp), range_add_one,
        insert_sdiff_insert, sdiff_insert_of_notMem notMem_range_self]
    have hp' : 2 * (k + 1) ∉ (evenPart T).image (2 * ·) := by simpa using hkp
    have hq' : 2 * k ∉ (evenPart T).image (2 * ·) := by simpa using hkq
    have he : relabelSign σ (insert (2 * (k + 1)) T) =
        shuffleSign ((oddPart T).image (2 * · + 1)) {2 * (k + 1)} *
          shuffleSign ((oddPart T).image (2 * · + 1)) {2 * k} := by
      rw [shuffleSign_mul_shuffleSign (by simp; omega) (by simp; omega), image_oddPart,
        show relabelSign σ (insert (2 * (k + 1)) T) =
          shuffleSign T {2 * (k + 1)} * shuffleSign T {2 * k} by
            rw [← hr, mul_assoc, Int.units_mul_self, mul_one], shuffleSign_mul_shuffleSign hp hq]
      exact if_congr (by simp [Nat.add_mod]) rfl rfl
    rw [orient_joinSphere_eq hk h₁, orient_joinSphere_eq hk h₂, oddPart_insert_two_mul,
      oddPart_insert_two_mul, evenPart_insert_two_mul, evenPart_insert_two_mul, hE₁, hE₂,
      sum_insert (by simp), sum_insert (by simp), image_insert, image_insert,
      shuffleSign_insert_right hp', shuffleSign_insert_right hq', he, id, id, add_right_comm,
      pow_succ, mul_neg_one]
    simp only [mul_neg, neg_mul, neg_neg]
    rw [mul_assoc _ (_ * _) (_ * _), mul_assoc (shuffleSign _ _), ← mul_assoc (shuffleSign _ {_}),
      Int.units_mul_self, one_mul]
  by_cases hp : 2 * (k + 1) ∈ s <;> by_cases hq : 2 * k ∈ s
  · have hs' : s.image σ = s := by
      ext v
      rw [mem_image_swap, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [hs', relabelSign_swap hp hq (by omega), mul_neg_one]
  · obtain ⟨T, hT, rfl⟩ : ∃ T, 2 * (k + 1) ∉ T ∧ insert (2 * (k + 1)) T = s :=
      ⟨_, notMem_erase _ _, insert_erase hp⟩
    have hq' := fun h => hq (mem_insert_of_mem h)
    have himg : (insert (2 * (k + 1)) T).image σ = insert (2 * k) T := by
      rw [image_insert, image_swap_of_notMem hT hq', hσ, Equiv.swap_apply_left]
    rw [himg]
    exact key T hT hq' hs (himg ▸ (htop _).2 hs)
  · obtain ⟨T, hT, rfl⟩ : ∃ T, 2 * k ∉ T ∧ insert (2 * k) T = s :=
      ⟨_, notMem_erase _ _, insert_erase hq⟩
    have hp' := fun h => hp (mem_insert_of_mem h)
    have himg : (insert (2 * k) T).image σ = insert (2 * (k + 1)) T := by
      rw [image_insert, image_swap_of_notMem hp' hT, hσ, Equiv.swap_apply_right]
    have h := key T hp' hT (himg ▸ (htop _).2 hs) hs
    have hr := relabelSign_comp (f := σ) (g := σ) (s := insert (2 * k) T) σ.injective.injOn
      σ.injective.injOn
    rw [show σ ∘ σ = id from funext (Equiv.swap_apply_self _ _), relabelSign_id, himg] at hr
    rw [himg, ← neg_neg ((joinSphere c x o S).orient (insert (2 * k) T)), h, neg_mul, mul_assoc,
      mul_comm (relabelSign _ _), ← hr, mul_one]
  · exfalso
    obtain ⟨y, hy, hc⟩ := hs
    have hcard : s.card ≤ (evenPart s).card + (oddPart s).card :=
      (card_le_card (subset_of_parts subset_rfl subset_rfl)).trans
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    rw [label_joinSphere hk] at hy
    have hE : evenPart s ⊂ range (k + 1 + 1) → (evenPart s).card ≤ k := fun h => by
      refine (card_le_card fun j hj => ?_).trans_eq (card_range k)
      have h1 := mem_range.1 (h.1 hj)
      have h2 : j ≠ k + 1 := fun e => hp (e ▸ mem_evenPart.1 hj)
      have h3 : j ≠ k := fun e => hq (e ▸ mem_evenPart.1 hj)
      exact mem_range.2 (by omega)
    split_ifs at hy with h h'
    all_goals replace hE := hE (not_not.1 (not_or.1 h).2)
    · obtain rfl := Option.some_inj.1 hy
      rw [h', card_empty] at hcard
      omega
    · have := S.card_le hy
      omega

/-- A top simplex with the new vertex has one end of the cut edge, and the renaming of the new
vertex gives the simplex from which it is cut off. -/
theorem image_starRenaming {K : StratifiedComplex L c} {p q w : ℕ} (hpq : p ≠ q) (hwp : w ≠ p)
    (hwq : w ≠ q) {s : Finset ℕ} (hs : (K.starEdge p q w).IsTop s) (h : w ∈ s) : (q ∈ s ↔ p ∉ s) ∧
      s.image (starRenaming p q w s) = starParent p q w s ∧
      Set.InjOn (starRenaming p q w s) s := by
  have hcard := (isTop_starParent hs).2
  have hnot := (mem_faces_starEdge.1 hs.mem_faces).1
  rw [insert_subset_iff, singleton_subset_iff, not_and] at hnot
  have hone : q ∈ s ↔ p ∉ s := by
    refine ⟨fun hq hp => hnot hp hq, fun hp => by_contra fun hq => ?_⟩
    rw [starParent, if_pos h, card_union_of_disjoint (by simp [hp, hq]), card_pair hpq,
      card_erase_of_mem h] at hcard
    omega
  have himg : s.image (starRenaming p q w s) = starParent p q w s := by
    rw [starParent, if_pos h]
    ext v
    simp only [mem_image, mem_union, mem_erase, mem_insert, mem_singleton, starRenaming]
    constructor
    · rintro ⟨a, ha, rfl⟩
      split_ifs with h1 h2
      · exact .inr (.inr rfl)
      · exact .inr (.inl rfl)
      · exact .inl ⟨h1, ha⟩
    · rintro (⟨hvw, hv⟩ | rfl | rfl)
      · exact ⟨v, hv, if_neg hvw⟩
      · by_cases hp : v ∈ s
        · exact ⟨v, hp, if_neg hwp.symm⟩
        · exact ⟨w, h, by rw [if_pos rfl, if_neg hp]⟩
      · by_cases hp : p ∈ s
        · exact ⟨w, h, by rw [if_pos rfl, if_pos hp]⟩
        · exact ⟨v, hone.2 hp, if_neg hwq.symm⟩
  exact ⟨hone, himg, card_image_iff.1 (by rw [himg, hcard])⟩

/-- A complex that is reversed by exchanging the ends of an edge is a suspension after the edge is
cut, if it is a cone away from them. -/
theorem isSuspension_starEdge {K : StratifiedComplex L c} {p q w : ℕ} (hpq : p ≠ q)
    (hw : w ∉ K.vertices) (hedge : {p, q} ∈ K.faces)
    (hins : ∀ s ∈ K.faces, p ∉ s → q ∉ s → K.label (insert p s) = K.label s)
    (hK : K.map (Equiv.swap p q) = K.reverse) : IsSuspension (K.starEdge p q w) p q := by
  set σ := Equiv.swap p q with hσ
  have hwp : w ≠ p := fun h => hw (h ▸ mem_vertices_of_mem hedge (by simp))
  have hwq : w ≠ q := fun h => hw (h ▸ mem_vertices_of_mem hedge (by simp))
  have hlab : ∀ s, K.label (s.image σ) = K.label s := label_image_swap hK
  have hpair : ∀ s : Finset ℕ, {p, q} ⊆ s.image σ ↔ {p, q} ⊆ s := fun s => by
    simp only [insert_subset_iff, singleton_subset_iff, hσ, mem_image_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    exact and_comm
  have hσw : σ w = w := Equiv.swap_apply_of_ne_of_ne hwp hwq
  have hpar : ∀ s, starParent p q w (s.image σ) = (starParent p q w s).image σ := fun s => by
    have hws : w ∈ s.image σ ↔ w ∈ s := by rw [mem_image_swap, ← hσ, hσw]
    by_cases h : w ∈ s
    · rw [starParent, starParent, if_pos (hws.2 h), if_pos h, image_union, image_insert,
        image_singleton, hσ, Equiv.swap_apply_left, Equiv.swap_apply_right, pair_comm q p, ← hσ,
        image_erase σ.injective, hσw]
    · rw [starParent, starParent, if_neg (mt hws.1 h), if_neg h]
  have hl : ∀ s, (K.starEdge p q w).label (s.image σ) = (K.starEdge p q w).label s := fun s => by
    rw [label_starEdge, label_starEdge, starLabel, starLabel, hpar, hlab]
    exact if_congr (hpair s) rfl rfl
  refine ⟨?_, fun s hs hp hq => ?_, fun s hs hp hq => ?_, ?_⟩
  · rw [mem_faces_starEdge, starParent_of_notMem (by simpa using hwp)]
    exact ⟨fun h => hpq.symm (mem_singleton.1 (h (mem_insert_of_mem (mem_singleton_self q)))),
      K.isSome_of_subset hedge (by simp) (by simp)⟩
  · exact (mem_faces_starEdge.1 hs).1 (by simp [insert_subset_iff, hp, hq])
  · have hnot : ¬ {p, q} ⊆ insert p s := fun h =>
      (mem_insert.1 (h (mem_insert_of_mem (mem_singleton_self q)))).elim hpq.symm hq
    rw [label_starEdge, label_starEdge, starLabel, starLabel, if_neg hnot,
      if_neg (mem_faces_starEdge.1 hs).1]
    by_cases h : w ∈ s
    · rw [starParent, starParent, if_pos h, if_pos (mem_insert_of_mem h),
        erase_insert_of_ne hwp.symm]
      congr 1
      simp
    · rw [starParent_of_notMem h, starParent_of_notMem (by simp [h, hwp])]
      exact hins s (by simpa [starParent_of_notMem h] using (mem_faces_starEdge.1 hs).2) hp hq
  · refine (eq_map (R := (K.starEdge p q w).reverse) σ.injective.injOn (fun s _ => hl s)
      (fun t ht => ⟨_, mem_faces.2 ((hl t).symm ▸ ht), image_swap_image_swap t⟩)
    fun s hs => ?_).symm
    have hs' : (K.starEdge p q w).IsTop (s.image σ) := by
      simpa only [IsTop, hl, card_image_of_injective _ σ.injective] using hs
    rw [orient_reverse hs']
    obtain ⟨hT, hcard⟩ := isTop_starParent hs
    have hws : w ∈ s.image σ ↔ w ∈ s := by rw [mem_image_swap, ← hσ, hσw]
    by_cases h : w ∈ s
    · have hpar' : {p, q} ⊆ starParent p q w s := by
        rw [starParent, if_pos h]
        exact subset_union_right
      rw [insert_subset_iff, singleton_subset_iff] at hpar'
      have hinv : (starParent p q w s).image σ = starParent p q w s := by
        ext v
        rw [mem_image_swap, Equiv.swap_apply_def]
        split_ifs <;> simp_all
      obtain ⟨hone, hren, hinj⟩ := image_starRenaming hpq hwp hwq hs h
      have h₁ := relabelSign_comp (f := σ) σ.injective.injOn
        (image_starRenaming hpq hwp hwq hs' (hws.2 h)).2.2
      have h₂ := relabelSign_comp hinj (g := σ) σ.injective.injOn
      rw [hren, relabelSign_swap hpar'.1 hpar'.2 hpq, relabelSign_congr (g :=
        starRenaming p q w (s.image σ) ∘ σ) fun v hv => ?_, h₁] at h₂
      · rw [orient_starEdge_of_mem hs h, orient_starEdge_of_mem hs' (hws.2 h), hpar, hinv,
          mul_assoc, ← mul_neg]
        congr 1
        rw [mul_neg_one, ← neg_eq_iff_eq_neg] at h₂
        rw [← h₂, neg_mul, mul_assoc, mul_comm (relabelSign (starRenaming _ _ _ _) _), ← mul_assoc,
          Int.units_mul_self, one_mul]
      · have hp : p ∈ s.image σ ↔ q ∈ s := by rw [mem_image_swap, Equiv.swap_apply_left]
        simp only [Function.comp_apply, starRenaming]
        by_cases hvw : v = w
        · rw [hvw, hσw, if_pos rfl, if_pos rfl]
          by_cases hps : p ∈ s
          · rw [if_pos hps, if_neg (mt hp.1 fun h => hone.1 h hps), hσ, Equiv.swap_apply_right]
          · rw [if_neg hps, if_pos (hp.2 (hone.2 hps)), hσ, Equiv.swap_apply_left]
        · rw [if_neg hvw, if_neg fun h => hvw (σ.injective (h.trans hσw.symm))]
    · rw [starParent_of_notMem h] at hT
      have hT' : K.IsTop (s.image σ) := by
        simpa only [IsTop, hlab, card_image_of_injective _ σ.injective] using hT
      rw [orient_starEdge_of_notMem hs h, orient_starEdge_of_notMem hs' (mt hws.1 h),
        ← (orient_map_image σ.injective.injOn hT).2, hK, orient_reverse hT']

/-- The part of a simplex in the sphere of the stratum is a proper subset of all its vertices. -/
theorem evenPart_ssubset (hk : (x.1 : ℕ) + 1 = c + k) {s : Finset ℕ}
    (hs : s ∈ (joinSphere c x o S).faces) : s ≠ ∅ ∧ evenPart s ⊂ range (k + 1) := by
  rw [mem_faces, label_joinSphere hk] at hs
  split_ifs at hs with h
  · simp at hs
  all_goals exact ⟨fun h' => h (.inl h'), by_contra fun h' => h (.inr h')⟩

/-- The simplices of the sphere of the stratum lie in the stratum. -/
theorem label_image_joinSphere (hk : (x.1 : ℕ) + 1 = c + k) {E : Finset ℕ} (hne : E.Nonempty)
    (hE : E ⊂ range (k + 1)) : (joinSphere c x o S).label (E.image (2 * ·)) = some x := by
  have hev : evenPart (E.image (2 * ·)) = E := by
    ext j
    simp [mem_evenPart]
  have hod : oddPart (E.image (2 * ·)) = ∅ := by
    ext j
    simp only [mem_oddPart, mem_image, notMem_empty, iff_false]
    omega
  rw [label_joinSphere hk, hev, hod, if_neg (not_or.2 ⟨(hne.image _).ne_empty, not_not.2 hE⟩),
    if_pos rfl]

/-- The last vertex lies in the stratum. -/
theorem label_joinSphere_last (hk : (x.1 : ℕ) + 1 = c + (k + 1)) :
    (joinSphere c x o S).label {2 * (k + 1)} = some x := by
  refine label_image_joinSphere hk (singleton_nonempty (k + 1)) ⟨by simp, fun h => ?_⟩
  simpa using h (mem_range.2 (by omega : k < k + 1 + 1))

/-- A simplex without the last two vertices of the sphere of the stratum stays one, in the same
stratum, after the last one is added. -/
theorem label_insert_joinSphere (hk : (x.1 : ℕ) + 1 = c + (k + 1)) {s : Finset ℕ}
    (hs : s ∈ (joinSphere c x o S).faces) (hq : 2 * k ∉ s) :
    (joinSphere c x o S).label (insert (2 * (k + 1)) s) = (joinSphere c x o S).label s := by
  obtain ⟨hne, hE⟩ := evenPart_ssubset hk hs
  rw [label_joinSphere hk, label_joinSphere hk, oddPart_insert_two_mul, evenPart_insert_two_mul,
    if_neg (not_or.2 ⟨hne, not_not.2 hE⟩), if_neg (not_or.2 ⟨insert_ne_empty _ _, not_not.2 ?_⟩)]
  refine ⟨insert_subset (by simp) hE.1, fun h => hq ?_⟩
  have := h (mem_range.2 (by omega : k < k + 1 + 1))
  exact mem_evenPart.1 ((mem_insert.1 this).resolve_left (by omega))

/-- The join of two points in the stratum of `x` with a transverse sphere is its suspension. -/
theorem isSuspension_joinSphere (hx : (x.1 : ℕ) = c) (o : ℤˣ) (S : StratifiedComplex L (x.1 + 1)) :
    IsSuspension (joinSphere c x o S) 2 0 ∧ (joinSphere c x o S).label {2} = some x ∧
      (joinSphere c x o S).orient {2} = o := by
  have hk : (x.1 : ℕ) + 1 = c + (0 + 1) := by omega
  have hl := label_joinSphere_last (o := o) (S := S) hk
  have h : IsSuspension (joinSphere c x o S) (2 * (0 + 1)) (2 * 0) := by
    refine ⟨mem_faces.2 (by rw [hl]; rfl), fun s hs h1 h0 => ?_, fun s hs _ h0 =>
      label_insert_joinSphere hk hs h0, map_swap_joinSphere hk⟩
    refine (evenPart_ssubset hk hs).2.2 fun j hj => ?_
    rw [mem_evenPart]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by have := mem_range.1 hj; omega
    exacts [h0, h1]
  refine ⟨h, hl, ?_⟩
  rw [orient_joinSphere_eq hk ⟨x, hl, by simp; omega⟩, show evenPart {2} = {1} by decide,
    show oddPart {2} = ∅ by decide, show range (0 + 1 + 1) \ {1} = {0} by decide]
  simp [shuffleSign]

/-- A join of spheres is isomorphic to a suspension of the join one dimension lower. -/
theorem exists_isSuspension_joinSphere (hc : c ≤ x.1) (o : ℤˣ) (S : StratifiedComplex L (x.1 + 1)) :
    ∃ (K : StratifiedComplex L c) (p q : ℕ), IsSuspension K p q ∧
      Equivalent K (joinSphere c x o S) ∧ Equivalent (K.link p) (joinSphere (c + 1) x o S) ∧
      K.label {p} = some x ∧ ((x.1 : ℕ) = c → K.orient {p} = o) := by
  obtain ⟨k, hk⟩ : ∃ k, (x.1 : ℕ) + 1 = c + (k + 1) := ⟨x.1 - c, by omega⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · obtain ⟨h, hl, ho⟩ := isSuspension_joinSphere (c := c) (by omega) o S
    exact ⟨_, 2, 0, h, equivalence_equivalent.refl _,
      (link_joinSphere (o := o) (S := S) hk) ▸ equivalence_equivalent.refl _, hl, fun _ => ho⟩
  · have hpq : 2 * (k + 1) ≠ 2 * k := by omega
    have hw : 2 * (k + 2) ∉ (joinSphere c x o S).vertices := fun h => by
      have := (evenPart_ssubset hk h).2.1 (mem_evenPart.2 (mem_singleton_self _))
      simp at this
    have hedge : {2 * (k + 1), 2 * k} ∈ (joinSphere c x o S).faces := by
      have h := label_image_joinSphere (o := o) (S := S) hk (insert_nonempty (k + 1) {k})
        ⟨fun j hj => ?_, fun h => ?_⟩
      · rw [image_insert, image_singleton] at h
        exact mem_faces.2 (by rw [h]; rfl)
      · simp only [mem_insert, mem_singleton] at hj
        exact mem_range.2 (by omega)
      · have := h (mem_range.2 (by omega : 0 < k + 1 + 1))
        simp only [mem_insert, mem_singleton] at this
        omega
    refine ⟨(joinSphere c x o S).starEdge (2 * (k + 1)) (2 * k) (2 * (k + 2)), _, _,
      isSuspension_starEdge hpq hw hedge (fun s hs _ => label_insert_joinSphere hk hs)
        (map_swap_joinSphere hk), ⟨(isoStarEdge hpq hw hedge).symm⟩, ?_, ?_, fun h => by omega⟩
    · have hV : ∀ v ∈ ((joinSphere c x o S).link (2 * (k + 1))).vertices, v ≠ 2 * (k + 2) :=
        fun v hv h => hw (h ▸ vertices_link_subset hv)
      rw [link_starEdge_left hpq hw hedge, ← link_joinSphere hk]
      obtain ⟨e, -⟩ := exists_iso_map ((joinSphere c x o S).link (2 * (k + 1)))
        (f := Function.update id (2 * k) (2 * (k + 2))) fun a ha b hb h => by
          simp only [Function.update_apply, id] at h
          split_ifs at h with h1 h2 h2
          exacts [h1.trans h2.symm, absurd h.symm (hV b hb), absurd h (hV a ha), h]
      exact ⟨e.symm⟩
    · rw [label_starEdge, starLabel, if_neg, starParent_of_notMem, label_joinSphere_last hk]
      · simp
      · exact fun h => hpq.symm (mem_singleton.1 (h (mem_insert_of_mem (mem_singleton_self _))))

/-- Without a sphere of the stratum the join is the transverse sphere, moved to odd numbers. -/
theorem joinSphere_eq_map (S : StratifiedComplex L (x.1 + 1)) :
    joinSphere (x.1 + 1) x (-1) S = S.map (2 * · + 1) := by
  have hk : (x.1 : ℕ) + 1 = x.1 + 1 + 0 := rfl
  have hinj : Function.Injective fun v : ℕ => 2 * v + 1 := fun a b h => by simpa using h
  have hpart : ∀ s : Finset ℕ, evenPart (s.image (2 * · + 1)) = ∅ ∧
      oddPart (s.image (2 * · + 1)) = s := fun s => by
    constructor <;> ext j
    · simp only [mem_evenPart, mem_image, notMem_empty, iff_false]
      omega
    · simp [mem_oddPart]
  have hlab : ∀ s ∈ S.faces,
      (joinSphere (x.1 + 1) x (-1) S).label (s.image (2 * · + 1)) = S.label s := fun s hs => by
    have hne := nonempty_of_mem_faces hs
    rw [label_joinSphere hk, (hpart s).1, (hpart s).2, if_neg hne.ne_empty, if_neg]
    simp [hne.ne_empty, ssubset_iff_subset_ne]
  refine eq_map hinj.injOn hlab (fun t ht => ?_) fun s hs => ?_
  · obtain ⟨hne, hsub⟩ := evenPart_ssubset hk ht
    have hE : evenPart t = ∅ := by simpa using hsub
    have ht' : (oddPart t).image (2 * · + 1) = t := by
      rw [image_oddPart]
      refine filter_true_of_mem fun v hv => by_contra fun h => ?_
      have : v / 2 ∈ evenPart t := mem_evenPart.2 (by rwa [show 2 * (v / 2) = v by omega])
      simp [hE] at this
    refine ⟨oddPart t, ?_, ht'⟩
    rw [mem_faces, label_joinSphere hk, if_neg (not_or.2 ⟨hne, not_not.2 hsub⟩),
      if_neg fun h => hne (by rw [← ht', h, image_empty])] at ht
    exact ht
  · have hT : (joinSphere (x.1 + 1) x (-1) S).IsTop (s.image (2 * · + 1)) := by
      obtain ⟨y, hy, hc⟩ := id hs
      exact ⟨y, (hlab s hs.mem_faces).trans hy, by rwa [card_image_of_injective _ hinj]⟩
    rw [orient_joinSphere_eq hk hT, (hpart s).1, (hpart s).2,
      if_neg (nonempty_of_mem_faces hs.mem_faces).ne_empty, relabelSign,
      filter_false_of_mem fun p _ h => by omega]
    simp [shuffleSign]

/-- A suspension in the stratum of `x` of the join one dimension lower is a join of spheres. -/
theorem IsSuspension.equivalent_joinSphere {P : StratifiedComplex L c} {p q : ℕ}
    (h : IsSuspension P p q) (hc : c ≤ x.1) (hl : P.label {p} = some x)
    (ho : (x.1 : ℕ) = c → P.orient {p} = o)
    (e : Equivalent (P.link p) (joinSphere (c + 1) x o S)) : Equivalent P (joinSphere c x o S) := by
  obtain ⟨K, p', q', hK, eK, eL, hlK, hoK⟩ := exists_isSuspension_joinSphere hc o S
  refine equivalence_equivalent.trans (h.equivalent hK (equivalence_equivalent.trans e
    (equivalence_equivalent.symm eL)) (hl.trans hlK.symm) ?_) eK
  by_cases hx : (x.1 : ℕ) = c
  · rw [ho hx, hoK hx]
  · have : ∀ {R : StratifiedComplex L c} {r : ℕ}, R.label {r} = some x → R.orient {r} = 1 :=
      fun {R r} hr => R.orient_eq_one _ fun y hy hyc => hx (by
        rw [hr, Option.some_inj] at hy
        rw [hy]
        simpa [add_comm] using hyc.symm)
    rw [this hl, this hlK]

end DefectTQFT.StratifiedComplex

end
