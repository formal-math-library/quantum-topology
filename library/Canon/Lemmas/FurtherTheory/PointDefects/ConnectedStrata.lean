import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.SurfaceVertices
import Canon.Lemmas.FurtherTheory.RTDefect.JoinSuspension

/-!
# Connected strata

A stratum of a complex is connected when its simplices are linked by faces within it.

## Main definitions

* `FurtherTheory.IsConnectedStratum P x`: the stratum of `P` with the label `x` is connected.

## Main results

* `FurtherTheory.IsConnectedStratum.of_union`: a stratum that is connected in a union.
* `FurtherTheory.IsConnectedStratum.of_comp`: a stratum that is connected in a composite.
* `FurtherTheory.isConnectedStratum_joinSphere`: the sphere of a stratum in a link.
-/

open Finset Relation DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism

universe u

namespace FurtherTheory

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {x : Σ i, L i}

/-- The stratum of the complex `P` with the label `x` is connected: its simplices are linked by
faces within it. -/
def IsConnectedStratum (P : StratifiedComplex L c) (x : Σ i, L i) : Prop :=
  ∀ s t, P.label s = some x → P.label t = some x → ReflTransGen (IsStratumStep P x) s t

/-- Isomorphisms keep connected strata. -/
theorem IsConnectedStratum.of_iso (h : IsConnectedStratum Q x) (e : Iso P Q) :
    IsConnectedStratum P x :=
  fun _ _ hs ht => e.reflTransGen_support h hs ht

/-- The stratum of the apex of a cone is connected. -/
theorem isConnectedStratum_of_isConeAt {a : ℕ} (h : IsConeAt P a) (ha : P.label {a} = some x) :
    IsConnectedStratum P x := fun s t hs ht => by
  have hins : ∀ s, P.label s = some x → P.label (insert a s) = some x := fun s hs => by
    by_cases hsa : s = {a}
    · rwa [hsa, insert_eq_of_mem (mem_singleton_self a)]
    · rwa [h.label_insert s (mem_faces.2 (hs ▸ rfl)) hsa]
  exact .head ⟨hins s hs, .inl (subset_insert a s)⟩
    (.head ⟨ha, .inr (singleton_subset_iff.2 (mem_insert_self a s))⟩
      (.head ⟨hins t ht, .inl (singleton_subset_iff.2 (mem_insert_self a t))⟩
        (.single ⟨ht, .inr (subset_insert a t)⟩)))

/-- The labels of a join with a transverse sphere, apart from that of the stratum, have a larger
index. -/
theorem eq_or_lt_of_label_joinSphere {o : ℤˣ} {S : StratifiedComplex L (x.1 + 1)} {s : Finset ℕ}
    {y : Σ i, L i} (h : (joinSphere c x o S).label s = some y) : y = x ∨ x.1 < y.1 := by
  change joinLabel c x S s = _ at h
  rw [joinLabel] at h
  split_ifs at h with h1 h2
  · exact .inl (Option.some_inj.1 h).symm
  · have := S.card_le h
    have := card_pos.2 (nonempty_iff_ne_empty.2 h2)
    exact .inr (Fin.lt_def.2 (by omega))

/-- The sphere of a stratum in the link of one of its points is connected if its dimension is
positive. -/
theorem isConnectedStratum_joinSphere (hc : c < x.1) (o : ℤˣ) (S : StratifiedComplex L (x.1 + 1)) :
    IsConnectedStratum (joinSphere c x o S) x := by
  obtain ⟨k, hk⟩ : ∃ k, (x.1 : ℕ) + 1 = c + (k + 2) := ⟨x.1 - c - 1, by omega⟩
  have hedge : ∀ i j, i < k + 3 → j < k + 3 →
      (joinSphere c x o S).label {2 * i, 2 * j} = some x := fun i j hi hj => by
    have h := label_image_joinSphere (o := o) (S := S) hk (insert_nonempty i {j})
      ⟨insert_subset (mem_range.2 hi) (singleton_subset_iff.2 (mem_range.2 hj)), fun h => by
        have := card_le_card h
        have := card_le_two (a := i) (b := j)
        rw [card_range] at *
        omega⟩
    rwa [image_insert, image_singleton] at h
  have hdown : ∀ s, (joinSphere c x o S).label s = some x → ∃ i < k + 3, 2 * i ∈ s := fun s hs => by
    have hs' := hs
    rw [label_joinSphere hk] at hs
    split_ifs at hs with h1 h2
    · obtain ⟨hne, hE⟩ := evenPart_ssubset hk (mem_faces.2 (by rw [hs']; rfl))
      obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 hne
      have hw2 : w % 2 = 0 := by
        by_contra h
        exact notMem_empty (w / 2) (h2 ▸ mem_oddPart.2 (by
          rwa [show 2 * (w / 2) + 1 = w by omega]))
      have hw' : 2 * (w / 2) ∈ s := by rwa [show 2 * (w / 2) = w by omega]
      exact ⟨w / 2, mem_range.1 (hE.1 (mem_evenPart.2 hw')), hw'⟩
    · have := S.card_le hs
      have := card_pos.2 (nonempty_iff_ne_empty.2 h2)
      omega
  intro s t hs ht
  obtain ⟨i, hi, his⟩ := hdown s hs
  obtain ⟨j, hj, hjt⟩ := hdown t ht
  exact .head ⟨hedge i i hi hi, .inr (by simpa using his)⟩
    (.head ⟨hedge i j hi hj, .inl (by simp)⟩
      (.head ⟨hedge j j hj hj, .inr (by simp)⟩ (.single ⟨ht, .inl (by simpa using hjt)⟩)))

/-- A stratum that is connected in a union is connected in the second part if its simplices there
that are linked in the first part are linked in the second. -/
theorem IsConnectedStratum.of_union (hPQ : ∀ s ∈ P.faces, s ∈ Q.faces → P.label s = Q.label s)
    (h : IsConnectedStratum (P.union Q) x)
    (hlink : ∀ s t, P.label s = some x → Q.label s = some x → P.label t = some x →
      Q.label t = some x → ReflTransGen (IsStratumStep P x) s t →
        ReflTransGen (IsStratumStep Q x) s t) :
    IsConnectedStratum Q x := by
  have hP : ∀ s ∈ P.faces, (P.union Q).label s = P.label s := (Sub.union_left P Q).label_eq
  have hQ : ∀ s ∈ Q.faces, (P.union Q).label s = Q.label s := fun s hs => by
    by_cases hsP : s ∈ P.faces
    · rw [hP s hsP, hPQ s hsP hs]
    · change (P.label s).or (Q.label s) = _
      rw [Option.not_isSome_iff_eq_none.1 hsP, Option.none_or]
  have hstep : ∀ s t, (P.union Q).label s = some x → (P.union Q).label t = some x → s ⊆ t →
      P.label s = some x ∧ P.label t = some x ∨ Q.label s = some x ∧ Q.label t = some x :=
    fun s t hs ht hst => by
      have hne := nonempty_of_mem_faces (mem_faces.2 (hs ▸ rfl) : s ∈ (P.union Q).faces)
      refine (exists_label_of_union ht).imp (fun h => ⟨?_, h⟩) fun h => ⟨?_, h⟩
      · rwa [← hP s (P.isSome_of_subset (h ▸ rfl) hst hne)]
      · rwa [← hQ s (Q.isSome_of_subset (h ▸ rfl) hst hne)]
  have hstep' : ∀ s t, (P.union Q).label s = some x → IsStratumStep (P.union Q) x s t →
      P.label s = some x ∧ IsStratumStep P x s t ∨ Q.label s = some x ∧ IsStratumStep Q x s t :=
    fun s t hs ⟨ht, hst⟩ => by
      rcases hst with hst | hst
      · exact (hstep s t hs ht hst).imp (And.imp_right fun h => ⟨h, .inl hst⟩)
          (And.imp_right fun h => ⟨h, .inl hst⟩)
      · exact (hstep t s ht hs hst).imp (fun h => ⟨h.2, h.1, .inr hst⟩)
          fun h => ⟨h.2, h.1, .inr hst⟩
  intro s t hs ht
  have hs' : (P.union Q).label s = some x := (hQ s (mem_faces.2 (hs ▸ rfl))).trans hs
  have ht' : (P.union Q).label t = some x := (hQ t (mem_faces.2 (ht ▸ rfl))).trans ht
  have key : ∀ u, ReflTransGen (IsStratumStep (P.union Q) x) s u →
      (P.union Q).label u = some x ∧ (Q.label u = some x ∧ ReflTransGen (IsStratumStep Q x) s u ∨
        ∃ e, P.label e = some x ∧ Q.label e = some x ∧ ReflTransGen (IsStratumStep Q x) s e ∧
          P.label u = some x ∧ ReflTransGen (IsStratumStep P x) e u) := fun u hu => by
    induction hu with
    | refl => exact ⟨hs', .inl ⟨hs, .refl⟩⟩
    | tail _ hvw ih =>
      refine ⟨hvw.1, ?_⟩
      obtain ⟨hv, ih⟩ := ih
      rcases hstep' _ _ hv hvw with ⟨hvP, hst⟩ | ⟨hvQ, hst⟩ <;>
        rcases ih with ⟨hvQ', hc⟩ | ⟨e, heP, heQ, hc, hvP', hc'⟩
      · exact .inr ⟨_, hvP, hvQ', hc, hst.1, .single hst⟩
      · exact .inr ⟨e, heP, heQ, hc, hst.1, hc'.tail hst⟩
      · exact .inl ⟨hst.1, hc.tail hst⟩
      · exact .inl ⟨hst.1, (hc.trans (hlink e _ heP heQ hvP' hvQ hc')).tail hst⟩
  rcases (key t (h s t hs' ht')).2 with ⟨-, hc⟩ | ⟨e, heP, heQ, hc, htP, hc'⟩
  exacts [hc, hc.trans (hlink e t heP heQ htP ht hc')]

/-- A stratum that is connected in a composite is connected in the second bordism if parts of it in
the common end that lie in one piece of the first bordism are linked in the end.  The pieces are
told apart by the value of `f`. -/
theorem IsConnectedStratum.of_comp {D : DefectData.{u} n} {M N O : DefectObj D}
    {W : Prebordism M N} {V : Prebordism N O} (hW : W.HasEnds) (hV : V.HasEnds)
    {x : Σ i, D.Label i} (h : IsConnectedStratum (W.comp V).complex x) (f : ℕ → ℕ)
    (hf : ∀ s ∈ W.complex.faces, ∀ v ∈ s, ∀ w ∈ s, f v = f w)
    (hN : ∀ s t, N.complex.label s = some x → N.complex.label t = some x → ∀ v ∈ s, ∀ w ∈ t,
      f (W.outMap v) = f (W.outMap w) → ReflTransGen (IsStratumStep N.complex x) s t) :
    IsConnectedStratum V.complex x := by
  set A := (W.complex.map (3 * ·)).union ((prism N.complex).map (collarMap W V))
  let g (p : ℕ) : ℕ := if p % 3 = 0 then f (p / 3) else if p % 3 = 1 then f (W.outMap (p / 3)) else
    f (W.outMap (Function.invFunOn V.inMap N.complex.vertices (p / 3)))
  have hg : ∀ v ∈ N.complex.vertices, g (3 * V.inMap v + 2) = f (W.outMap v) := fun v hv => by
    have h : (3 * V.inMap v + 2) / 3 = V.inMap v := by omega
    simp only [g, h, if_neg (show ¬(3 * V.inMap v + 2) % 3 = 0 by omega),
      if_neg (show ¬(3 * V.inMap v + 2) % 3 = 1 by omega), hV.injOn_in.leftInvOn_invFunOn hv]
  have hgC : ∀ p ∈ (prism N.complex).vertices, g (collarMap W V p) = f (W.outMap (p / 3)) :=
    fun p hp => by
      have hp' := mem_vertices_prism.1 hp
      rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
      · rw [collarMap_low W V h]
        simp [g]
      · rw [collarMap_mid W V h]
        simp [g, h]
      · rw [collarMap_high W V h, hg _ hp']
  have hgA : ∀ s ∈ A.faces, ∀ v ∈ s, ∀ w ∈ s, g v = g w := fun s hs => by
    rcases (faces_union _ _).subset hs with hs | hs
    · obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map hs
      simpa [g] using hf t ht
    · obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map hs
      have ht' : (t.image (· / 3)).image W.outMap ∈ W.complex.faces := by
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ht
        exact image_out_mem_faces hW (mem_faces.2 ((label_prism hy).2 ▸ rfl))
      simp only [forall_mem_image]
      intro p hp q hq
      rw [hgC p (mem_vertices_of_mem ht hp), hgC q (mem_vertices_of_mem ht hq)]
      exact hf _ ht' _ (mem_image_of_mem _ (mem_image_of_mem _ hp)) _
        (mem_image_of_mem _ (mem_image_of_mem _ hq))
  have hmap := injOn_three_add_two V.complex.vertices
  obtain ⟨e, -⟩ := exists_iso_map V.complex hmap
  refine IsConnectedStratum.of_iso (h.of_union (P := A) (meet_right hW hV).label_eq
    fun s t hsA hsV htA htV hst => ?_) e
  have hlab : ∀ r ∈ N.complex.faces, (V.complex.map (3 * · + 2)).label
      (r.image fun v => 3 * V.inMap v + 2) = N.complex.label r := fun r hr => by
    rw [show r.image (fun v => 3 * V.inMap v + 2) = (r.image V.inMap).image (3 * · + 2) by
      rw [image_image]; rfl, label_map_image hmap (subset_vertexFinset (image_in_mem_faces hV hr))]
    exact hV.label_in r hr
  have hcol : ∀ u, ReflTransGen (IsStratumStep A x) s u →
      u ∈ A.faces ∧ ∀ v ∈ s, ∀ w ∈ u, g v = g w := fun u hu => by
    induction hu with
    | refl => exact ⟨mem_faces.2 (hsA ▸ rfl), hgA s (mem_faces.2 (hsA ▸ rfl))⟩
    | tail _ hst ih =>
      have hr := mem_faces.2 (by rw [hst.1]; rfl)
      refine ⟨hr, fun v hv w hw => ?_⟩
      rcases hst.2 with h | h
      · obtain ⟨q, hq⟩ := nonempty_of_mem_faces ih.1
        exact (ih.2 v hv q hq).trans (hgA _ hr q (h hq) w hw)
      · exact ih.2 v hv w (h hw)
  obtain ⟨s, hs, rfl, -⟩ := (meet_right hW hV).exists_image s (mem_faces.2 (hsA ▸ rfl))
    (mem_faces.2 (hsV ▸ rfl))
  obtain ⟨t, ht, rfl, -⟩ := (meet_right hW hV).exists_image t (mem_faces.2 (htA ▸ rfl))
    (mem_faces.2 (htV ▸ rfl))
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
  obtain ⟨w, hw⟩ := nonempty_of_mem_faces ht
  have hvw := (hcol _ hst).2 _ (mem_image_of_mem _ hv) _ (mem_image_of_mem _ hw)
  rw [hg v (mem_vertices_of_mem hs hv), hg w (mem_vertices_of_mem ht hw)] at hvw
  exact (hN s t ((hlab s hs).symm.trans hsV) ((hlab t ht).symm.trans htV) v hv w hw hvw).lift
    (fun r : Finset ℕ => r.image fun v => 3 * V.inMap v + 2) fun p q hpq =>
      ⟨(hlab q (mem_faces.2 (hpq.1 ▸ rfl))).trans hpq.1,
        hpq.2.imp (image_subset_image ·) (image_subset_image ·)⟩

end FurtherTheory
