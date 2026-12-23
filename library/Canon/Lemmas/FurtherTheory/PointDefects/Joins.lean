import Canon.Lemmas.DefectTQFT.Bord.Cofaces
import Canon.Lemmas.DefectTQFT.Bord.LocalLink
import Canon.Lemmas.DefectTQFT.Bord.Push
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Canon.Lemmas.DefectTQFT.Bord.Renaming
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Models
import Canon.Lemmas.FurtherTheory.PointDefects.Cones

/-!
# Joins of spheres modelled on defect data

The link of a vertex of a modelled complex is the join of a sphere of its stratum with the
transverse sphere.  Such a join is the suspension of the one with a sphere of one dimension less,
so it is itself modelled on the data.

* `FurtherTheory.PointDefects.equivalentRel_link_of_isConeAt`: links in a cone.
* `FurtherTheory.PointDefects.exists_iso_link_of_fixes`: the isomorphism of links at a fixed vertex.
* `FurtherTheory.PointDefects.isModelledAt_joinSphere_one`: a join of spheres is modelled on the
  data at all its vertices.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherTheory.PointDefects

section General

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {T : StratifiedComplex L c} {a v : ℕ}

/-- The link of a vertex in the base of a cone is the incoming end cone on its link there. -/
theorem link_eq_of_isConeAt (hT : IsConeAt T a) (hv : v ∈ (T.link a).vertices) :
    T.link v = ((T.link a).endCone v (-1)).map (apexMap a id) := by
  have hav : a ≠ v := fun h => (mem_faces_link.1 hv).1 (mem_singleton.2 h)
  have ho : Set.InjOn (id : ℕ → ℕ) ((T.link a).link v).vertices := Set.injOn_id _
  have hb : ∀ p ∈ ((T.link a).link v).vertices, id p ≠ a := fun p hp h =>
    (mem_faces_link.1 (vertices_link_subset hp)).1 (mem_singleton.2 h.symm)
  have hins : ∀ σ : Finset ℕ, insert a (insert v (σ.erase a)) = insert a (insert v σ) := fun σ => by
    rw [Finset.insert_comm, insert_erase_insert_eq, Finset.insert_comm]
  have hbase : ∀ {σ : Finset ℕ}, σ ∈ (T.link v).faces → σ.erase a ∈ coneBase (T.link a) v :=
    fun {σ} h => by
      obtain ⟨hvσ, hne, hσ⟩ := mem_faces_link.1 h
      refine ⟨fun h => hvσ (mem_of_mem_erase h), mem_faces_link.2
        ⟨fun h => notMem_erase a σ (mem_of_mem_insert_of_ne h hav), insert_nonempty _ _, ?_⟩⟩
      rw [hins]
      exact hT.insert_mem _ hσ
  have hmem : ∀ σ, σ ∈ (T.link v).faces ↔
      σ ∈ (((T.link a).endCone v (-1)).map (apexMap a id)).faces := fun σ => by
    rw [mem_faces_apexCone ho hb]
    refine ⟨fun h => ⟨nonempty_of_mem_faces h, _, hbase h, image_id.symm⟩, ?_⟩
    rintro ⟨hne, t, ⟨hvt, ht⟩, he⟩
    rw [image_id] at he
    subst he
    refine mem_faces_link.2 ⟨fun h => hvt (mem_erase.2 ⟨hav.symm, h⟩), hne, ?_⟩
    have := (mem_faces_link.1 ht).2.2
    rw [hins] at this
    exact T.isSome_of_subset this (subset_insert _ _) (insert_nonempty _ _)
  have hlab : ∀ σ, (T.link v).label σ =
      (((T.link a).endCone v (-1)).map (apexMap a id)).label σ := fun σ => by
    by_cases hσ : σ ∈ (T.link v).faces
    · rw [label_link_of_mem hσ, label_apexCone ho hb ((hmem σ).1 hσ) (hbase hσ) image_id.symm,
        label_link_of_mem (hbase hσ).2, hins]
      exact (hT.label_insert _ (mem_faces_link.1 hσ).2.2 fun h =>
        hav (mem_singleton.1 (h ▸ mem_insert_self v σ)).symm).symm
    · rw [Option.not_isSome_iff_eq_none.1 hσ,
        Option.not_isSome_iff_eq_none.1 fun h => hσ ((hmem σ).2 h)]
  refine ext_of_isTop hlab fun σ hσ => ?_
  have hσ' : (((T.link a).endCone v (-1)).map (apexMap a id)).IsTop σ := by
    obtain ⟨y, hy, hyc⟩ := hσ
    exact ⟨y, (hlab σ).symm.trans hy, hyc⟩
  have ht := hbase hσ.mem_faces
  have haσ := mem_of_isTop_apexCone ho hb hv hσ'
  have haσ' : insert a (insert v σ) = insert v σ := insert_eq_of_mem (mem_insert_of_mem haσ)
  have htop : (T.link a).IsTop (insert v (σ.erase a)) := by
    rw [isTop_link ht.2, hins, haσ']
    exact (isTop_link hσ.mem_faces).1 hσ
  rw [orient_link hσ, orient_apexCone ho hb hv hσ' ht image_id.symm, orient_link htop, hins, haσ',
    image_id, relabelSign_id, shuffleSign_insert_left ht.1]
  conv_lhs => rw [← insert_erase haσ, shuffleSign_insert_left (notMem_erase a σ),
    insert_erase haσ, shuffleSign_singleton_swap hav]
  generalize T.orient (insert v σ) = O
  generalize shuffleSign (σ.erase a) {v} = p
  generalize shuffleSign (σ.erase a) {a} = q
  generalize shuffleSign {v} {a} = r
  calc O * (p * -r) = -(O * p * r * (q * q)) := by rw [Int.units_mul_self]; simp [mul_assoc]
    _ = _ := by simp only [mul_one, neg_mul, one_mul]; ac_rfl

/-- The link of a vertex in the base of a cone is the incoming end cone, by an isomorphism that is
the identity on the link in the base. -/
theorem equivalentRel_link_of_isConeAt (hT : IsConeAt T a) (hv : v ∈ (T.link a).vertices) :
    EquivalentRel ((T.link a).link v).faces (T.link v, id)
      ((T.link a).endCone v (-1), (· + 1)) := by
  have h : EquivalentRel ((T.link a).link v).faces ((T.link a).endCone v (-1), (· + 1))
      ((T.link a).endCone v (-1), (· + 1)) :=
    ⟨Iso.refl _, Iso.fixes_refl _ _ _ fun t ht w h0 h1 => by
      refine markPoint_mem_points ?_ (add_left_injective 1).injOn h0 h1
      obtain ⟨hvt, hne, hins⟩ := mem_faces_link.1 ht
      have h0t : (t.image (· + 1)).erase 0 = t.image (· + 1) := erase_eq_of_notMem (by simp)
      refine mem_faces_endCone.2 ⟨hne.image _, ?_⟩
      rw [h0t, image_image]
      exact (image_id (s := t)).symm ▸ ⟨hvt, hins⟩⟩
  have h' := h.map (f := apexMap a id) (injOn_apexMap (Set.injOn_id _) fun p hp h =>
    (mem_faces_link.1 (vertices_link_subset hp)).1 (mem_singleton.2 h.symm))
  rwa [← link_eq_of_isConeAt hT hv, show apexMap a id ∘ (· + 1) = id from
    funext fun p => apexMap_succ a id p] at h'

open Filter Topology in
/-- An isomorphism that fixes a vertex gives an isomorphism of the links there, which fixes the
points of the simplices on whose cones the isomorphism is the identity. -/
theorem exists_iso_link_of_fixes {A B : StratifiedComplex L c} (e : Iso A B) {p : A.Space}
    (hp : p.1 = Pi.single v 1) (hep : (e.toHomeomorph p).1 = p.1) :
    ∃ E : Iso (A.link v) (B.link v), ∀ z : (A.link v).Space,
      (∀ y : A.Space, A.support y.1 ⊆ insert v ((A.link v).support z.1) →
        (e.toHomeomorph y).1 = y.1) → (E.toHomeomorph z).1 = z.1 := by
  obtain ⟨U, hU, F, hF⟩ := e.isPL p
  obtain ⟨E, r, hr0, hr1, hE, -⟩ := exists_iso_link_of_local (e.toHomeomorph p) (hep.trans hp) p hp
    hU e.toHomeomorph rfl e.toHomeomorph.continuous.continuousOn e.toHomeomorph.injective.injOn
    (e.toHomeomorph.map_nhds_eq p).ge F hF (fun y _ => e.labelAt_eq y)
    (fun s t k hs ht p hsT htT hps hpt hp h0 h0' => e.orientation_eq s t k hs ht p hsT htT
      (fun a => (hps a).le) (fun a => (hpt a).le)
      (fun ω hω => by obtain ⟨y, -, h1, h2⟩ := hp ω hω; exact ⟨y, h1, h2⟩) h0 h0')
  refine ⟨E, fun z hz => funext fun k => ?_⟩
  have h := (hE _ (fun y _ hy => by rw [hz y hy]) z subset_rfl r hr0 le_rfl
    ⟨_, ray_mem_points z hr0.le hr1.le⟩ rfl).2
  rw [hz _ (support_ray z hr0 hr1).le] at h
  change ray v r z.1 = _ at h
  rcases eq_or_ne k v with rfl | hk
  · rw [apply_eq_zero_of_link, apply_eq_zero_of_link]
  · have h' := congrFun h k
    rw [ray_of_ne hk, ray_of_ne hk] at h'
    exact (mul_left_cancel₀ hr0.ne' h').symm

end General

section Join

variable {n : ℕ} {D : DefectData.{u} n} {x : Σ i, D.Label i} {o : ℤˣ}
  {S : StratifiedComplex D.Label (x.1 + 1)}

/-- A join of spheres is the suspension of the join one dimension lower, so it is modelled on the
data at the vertices of that if that is. -/
theorem isModelledAt_joinSphere_of_mem (hi : 1 ≤ (x.1 : ℕ))
    (hK : ∀ v ∈ (joinSphere 2 x o S).vertices, IsModelledAt D.adjacency (joinSphere 2 x o S) v)
    {v : ℕ} (hv : v ∈ (joinSphere 2 x o S).vertices) :
    IsModelledAt D.adjacency (joinSphere 1 x o S) v := by
  have hT := isConeAt_topCone x o S hi
  have hl := link_topCone x o S hi
  have hv' : v ∈ ((topCone x o S).link (2 * x.1)).vertices := hl ▸ hv
  obtain ⟨hvT, hvA⟩ := hT.mem_faces_link.1 hv'
  have e₁ := equivalentRel_link_of_isConeAt hT hv'
  rw [hl] at e₁
  refine isModelledAt_of_cones hK hv _ v ?_ ((topCone x o S).link v) ((botCone x o S).link v)
    ((sub_restrict _ _ _).link v) ((sub_restrict _ _ _).link v) (fun u hu => ?_) id
    (fun s h₁ h₂ => ?_) e₁ ?_
  · rw [← hl, hT.label_link hvT hvA, label_topCone x o S hvT]
  · obtain ⟨hvu, hne, hins⟩ := mem_faces_link.1 hu
    exact (faces_subset_topCone_union_botCone x o S hins).imp
      (fun h => mem_faces_link.2 ⟨hvu, hne, h⟩) fun h => mem_faces_link.2 ⟨hvu, hne, h⟩
  · obtain ⟨hvs, hne, h₁⟩ := mem_faces_link.1 h₁
    refine ⟨s, mem_faces_link.2 ⟨hvs, hne, ?_⟩, image_id⟩
    rw [← hl]
    exact hT.mem_faces_link.2 ⟨h₁, (mem_faces_restrict.1 (mem_faces_link.1 h₂).2.2).2⟩
  · obtain ⟨R, hR⟩ := exists_iso_reverse_topCone_botCone x o S hi
    have hAv : 2 * (x.1 : ℕ) ≠ v := fun h => hvA (mem_singleton.2 h)
    obtain ⟨E, hE⟩ := exists_iso_link_of_fixes R (v := v) (p := ⟨_, single_mem_points hvT⟩) rfl
      (hR _ (Pi.single_eq_of_ne hAv 1))
    obtain ⟨e, he⟩ := e₁
    have he' : EquivalentRel ((joinSphere 2 x o S).link v).faces
        ((topCone x o S).reverse.link v, id) ((joinSphere 2 x o S).endCone v 1, (· + 1)) := by
      rw [link_reverse, ← reverse_reverse_eq ((joinSphere 2 x o S).endCone v 1), ← endCone_neg_one]
      exact ⟨e.reverse, he⟩
    obtain ⟨e', he'⟩ := he'
    refine ⟨E.symm.trans e', (Iso.Fixes.symm fun s hs w h0 h1 => ?_).trans he'⟩
    obtain ⟨z, hz, -⟩ := he' s hs w h0 h1
    refine ⟨z, hz, (hE z fun y hy => hR y (not_not.1 fun h => ?_)).trans hz⟩
    have hAz := (mem_insert.1 (hy ((ne_zero_iff_mem_support y _).1 h))).resolve_left hAv
    refine (ne_zero_iff_mem_support z _).2 hAz ((congrFun hz _).trans (sum_eq_zero fun q hq => ?_))
    obtain ⟨hqs, rfl⟩ := mem_filter.1 hq
    rw [← hl] at hs
    exact absurd (mem_insert_of_mem hqs) (mem_faces_link.1 (mem_faces_link.1 hs).2.2).1

end Join

section Poles

variable {n : ℕ} {L : Fin (n + 1) → Type u} (x : Σ i, L i) (o : ℤˣ)
  (S : StratifiedComplex L (x.1 + 1))

/-- A subcomplex with all simplices is the complex. -/
theorem eq_of_sub {c : ℕ} {A W : StratifiedComplex L c} (h : Sub A W) (h' : W.faces ⊆ A.faces) :
    W = A := by
  refine ext_of_isTop (fun s => ?_) fun s hs => h.orient_eq s ((h.isTop_iff (h' hs.mem_faces)).1 hs)
  by_cases hs : s ∈ W.faces
  · exact h.label_eq s (h' hs)
  · rw [Option.not_isSome_iff_eq_none.1 hs,
      Option.not_isSome_iff_eq_none.1 fun h'' => hs (h.mem_faces (s := s) h'')]

/-- The link of the last vertex of the sphere of a stratum in a join. -/
theorem link_joinSphere_last (hi : 1 ≤ (x.1 : ℕ)) :
    (joinSphere 1 x o S).link (2 * x.1) = joinSphere 2 x o S := by
  rw [← link_topCone x o S hi]
  refine eq_of_sub ((sub_restrict _ _ _).link _) fun s hs => ?_
  obtain ⟨h, hne, hins⟩ := mem_faces_link.1 hs
  exact mem_faces_link.2 ⟨h, hne, (mem_faces_topCone x o S).2
    ⟨insert_nonempty _ _, by rwa [insert_idem]⟩⟩

/-- The link of the first of the two points of the sphere of a line in a join. -/
theorem link_joinSphere_zero (hi : (x.1 : ℕ) = 1) :
    (joinSphere 1 x o S).link 0 = joinSphere 2 x (-o) S := by
  have hE : ∀ u : Finset ℕ, 0 ∉ u → (evenPart (insert 0 u) ⊂ range (x.1 + 1) ↔ evenPart u = ∅) :=
    fun u hu => by
      rw [show insert 0 u = insert (2 * 0) u from rfl, evenPart_insert_two_mul, hi]
      refine ⟨fun h => card_eq_zero.1 ?_, fun h => h ▸ by decide⟩
      have h := card_lt_card h
      rw [card_insert_of_notMem fun h => hu (mem_evenPart.1 h), card_range] at h
      omega
  have hE' : ∀ u : Finset ℕ, evenPart u ⊂ range x.1 ↔ evenPart u = ∅ := fun u => by
    rw [hi, range_one, ssubset_singleton_iff]
  have hlab : ∀ u, ((joinSphere 1 x o S).link 0).label u = (joinSphere 2 x (-o) S).label u :=
    fun u => by
      rw [label_joinSphere_two _ _ _ hi.ge]
      change (if 0 ∈ u ∨ u = ∅ then none else (joinSphere 1 x o S).label (insert 0 u)) = _
      by_cases h : 0 ∈ u ∨ u = ∅
      · rw [if_pos h, if_pos (h.symm.imp_right fun h => (hE' u).not.2
          (ne_empty_of_mem (mem_evenPart (k := 0).2 h)))]
      · obtain ⟨h0, hne⟩ := not_or.1 h
        rw [if_neg h, label_joinSphere_one]
        refine if_congr (or_congr (iff_of_false (insert_ne_empty _ _) hne)
          ((hE u h0).trans (hE' u).symm).not) rfl ?_
        rw [show insert 0 u = insert (2 * 0) u from rfl, oddPart_insert_two_mul]
  refine ext_of_isTop hlab fun u hu => ?_
  obtain ⟨h0, hne, hins⟩ := mem_faces_link.1 hu.mem_faces
  obtain ⟨y, hy, hc⟩ := (isTop_link hu.mem_faces).1 hu
  obtain ⟨z, hz, hc'⟩ := id hu
  have hu0 : evenPart u = ∅ := by
    change (joinSphere 1 x o S).label (insert 0 u) = some y at hy
    rw [label_joinSphere_one] at hy
    split_ifs at hy with h <;> exact (hE u h0).1 (not_not.1 (not_or.1 h).2)
  have h₁ : (joinSphere 1 x o S).orient (insert 0 u) = _ := if_pos ⟨y, hy, hc⟩
  have h₂ : (joinSphere 2 x (-o) S).orient u = _ := if_pos ⟨z, (hlab u).symm.trans hz, hc'⟩
  rw [orient_link hu, h₁, h₂, hu0, show insert 0 u = insert (2 * 0) u from rfl,
    oddPart_insert_two_mul, evenPart_insert_two_mul, hu0]
  have e₁ : (-1 : ℤˣ) ^ (range ((x.1 : ℕ) + 1 - 1 + 1) \ insert 0 ∅).sum id = -1 := by
    rw [hi]; decide
  have e₂ : (-1 : ℤˣ) ^ (range ((x.1 : ℕ) + 1 - 2 + 1) \ ∅).sum id = 1 := by rw [hi]; decide
  rw [e₁, e₂, image_oddPart_of_evenPart hu0, image_empty, image_insert, image_empty, mul_assoc,
    show shuffleSign u (insert (2 * 0) ∅) = shuffleSign u {0} from rfl, Int.units_mul_self,
    show shuffleSign u ∅ = 1 by simp [shuffleSign], mul_neg_one, mul_one (-o)]

end Poles

section Vertices

variable {n : ℕ} {D : DefectData.{u} n} {x : Σ i, D.Label i} {o : ℤˣ}
  {S : StratifiedComplex D.Label (x.1 + 1)}

/-- The join of a sphere of a stratum of positive dimension with the transverse sphere is modelled
on the data if one dimension lower the links of modelled vertices are. -/
theorem isModelledAt_joinSphere_one (hi : 1 ≤ (x.1 : ℕ))
    (hJ : ∀ (P : StratifiedComplex D.Label 1) (a : ℕ), IsModelledAt D.adjacency P a →
      ∀ m ∈ (P.link a).vertices, IsModelledAt D.adjacency (P.link a) m)
    (hm : ∀ (P : StratifiedComplex D.Label 1) (v : ℕ) (o : ℤˣ), P.label {v} = some x →
      P.link v = joinSphere 2 x o S → ((x.1 : ℕ) = 1 → o = P.orient {v}) →
      IsModelledAt D.adjacency P v) :
    ∀ v ∈ (joinSphere 1 x o S).vertices, IsModelledAt D.adjacency (joinSphere 1 x o S) v := by
  have hE : ∀ p : ℕ, evenPart {2 * p} = {p} := fun p => by ext m; simp [mem_evenPart]
  have hO : ∀ p : ℕ, oddPart {2 * p} = ∅ := fun p => by ext m; simp [mem_oddPart]; omega
  have hsub : ∀ {p k : ℕ}, p < k → 2 ≤ k → ({p} : Finset ℕ) ⊂ range k := fun {p k} hp hk =>
    Finset.ssubset_iff_subset_ne.2 ⟨singleton_subset_iff.2 (mem_range.2 hp), fun h => by
      have := congrArg card h
      rw [card_singleton, card_range] at this
      omega⟩
  have hlab : ∀ p ≤ (x.1 : ℕ), (joinSphere 1 x o S).label {2 * p} = some x := fun p hp => by
    rw [label_joinSphere_one, if_neg, if_pos (hO p)]
    rw [hE, not_or, not_not]
    exact ⟨singleton_ne_empty _, hsub (by omega) (by omega)⟩
  have hor : ∀ p ≤ (x.1 : ℕ), (x.1 : ℕ) = 1 →
      (if p = 0 then -o else o) = (joinSphere 1 x o S).orient {2 * p} := fun p hp h => by
    have h' : (joinSphere 1 x o S).orient {2 * p} = _ := if_pos ⟨x, hlab p hp, by simp [h]⟩
    rw [h', hE, hO, if_pos rfl, h, mul_one, image_empty,
      show ∀ t, shuffleSign ∅ t = 1 from fun t => by simp [shuffleSign], mul_one]
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · rw [if_pos rfl, show (range (1 + 1 - 1 + 1) \ {0}).sum id = 1 from rfl, pow_one, mul_neg_one]
    · exact (mul_one o).symm
  have hA := hm (joinSphere 1 x o S) (2 * x.1) o (hlab _ le_rfl) (link_joinSphere_last x o S hi)
    fun h => by rw [← hor _ le_rfl h, if_neg (by omega)]
  have hK := hJ _ _ hA
  rw [link_joinSphere_last x o S hi] at hK
  intro v hv
  by_cases hvK : v ∈ (joinSphere 2 x o S).vertices
  · exact isModelledAt_joinSphere_of_mem hi hK hvK
  have hv' : ((joinSphere 1 x o S).label {v}).isSome := hv
  have hvK' : ¬ ((joinSphere 2 x o S).label {v}).isSome := hvK
  rw [label_joinSphere_one] at hv'
  rw [label_joinSphere_two _ _ _ hi] at hvK'
  obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' v
  · have hp : p ≤ x.1 := by
      by_contra hp
      rw [hE, if_pos (Or.inr fun h =>
        hp (Nat.lt_succ_iff.1 (mem_range.1 (h.1 (mem_singleton_self p)))))] at hv'
      exact absurd hv' Bool.false_ne_true
    rcases hp.eq_or_lt with rfl | hlt
    · exact hA
    · have h1 : (x.1 : ℕ) = 1 := by
        by_contra h
        rw [hE, if_neg, if_pos (hO p)] at hvK'
        · exact hvK' rfl
        · exact not_or.2 ⟨singleton_ne_empty _, not_not.2 (hsub hlt (by omega))⟩
      obtain rfl : p = 0 := by omega
      exact hm _ _ (-o) (hlab 0 (Nat.zero_le _)) (link_joinSphere_zero x o S h1)
        fun h => by rw [← hor 0 (Nat.zero_le _) h, if_pos rfl]
  · have hE' : evenPart {2 * p + 1} = ∅ := by ext m; simp [mem_evenPart]; omega
    refine absurd ?_ hvK'
    rw [hE', if_neg] at hv' ⊢
    · exact hv'
    all_goals exact not_or.2 ⟨singleton_ne_empty _, not_not.2
      (empty_ssubset.2 (nonempty_range_iff.2 (by omega)))⟩

end Vertices

end FurtherTheory.PointDefects

end
