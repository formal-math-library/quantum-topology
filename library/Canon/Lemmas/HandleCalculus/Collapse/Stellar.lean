/-
Stellar subdivisions of edges preserve simplicial collapses.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Matching
import Canon.Lemmas.SimplicialComplex.PLComposition

/-!
# Subdividing edges under a collapse

Subdividing an edge of a complex that collapses onto a subcomplex gives a complex that collapses
onto the subdivided subcomplex. Hence the subdivisions that give finitely many affine functionals
constant signs, and those that refine given triangulations, can be made under a collapse.

* `HandleCalculus.mem_faces_splitEdge_iff`: the faces of a subdivided complex.
* `HandleCalculus.reflTransGen_splitEdge`: collapses survive subdivision of an edge.
* `HandleCalculus.exists_sign_subdivision_of_invariant`: constant signs, keeping a property that
  survives subdivision of edges.
* `HandleCalculus.exists_collapse_refinement`: a collapse subdivided to refine a triangulation.
-/

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

variable {K : SimplicialComplex ℝ E} {a b : E} {θ : ℝ}

/-- The faces of a complex with a subdivided edge: the old faces without the edge, and the new
vertex with a set that forms a face with the edge and does not contain it. -/
theorem mem_faces_splitEdge_iff (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) {v : Finset E} :
    v ∈ (K.splitEdge hab h0 h1).faces ↔ (v ∈ K.faces ∧ ¬ ({a, b} ⊆ v)) ∨
      ∃ t : Finset E, ¬ ({a, b} ⊆ t) ∧ t ∪ {a, b} ∈ K.faces ∧
        v = insert (AffineMap.lineMap a b θ) t := by
  have hφ : ∀ o : Option E,
      (weightedSum E ∘ₗ splitMap a b θ) (Finsupp.single o 1) =
        o.elim (AffineMap.lineMap a b θ) id := by
    rintro (_ | x)
    · exact weightedSum_splitMap_single_none a b θ
    · exact weightedSum_splitMap_single_some a b x θ
  have himage : ∀ u : Finset (Option E),
      (u.image fun o => Finsupp.single o (1 : ℝ)).image (weightedSum E ∘ₗ splitMap a b θ) =
        u.image fun o => o.elim (AffineMap.lineMap a b θ) id := fun u => by
    rw [Finset.image_image]
    exact Finset.image_congr fun o _ => hφ o
  constructor
  · rintro ⟨_, ⟨u, ⟨-, hn, hs1, hs2⟩, rfl⟩, rfl⟩
    beta_reduce
    rw [himage]
    by_cases hu : none ∈ u
    · refine Or.inr ⟨Finset.eraseNone u, hn, hs1 hu, ?_⟩
      ext x
      rw [Finset.mem_image, Finset.mem_insert, Finset.mem_eraseNone]
      constructor
      · rintro ⟨_ | y, hy, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr hy
      · rintro (rfl | hx)
        · exact ⟨none, hu, rfl⟩
        · exact ⟨some x, hx, rfl⟩
    · have : (u.image fun o => o.elim (AffineMap.lineMap a b θ) id) = Finset.eraseNone u := by
        ext x
        rw [Finset.mem_image, Finset.mem_eraseNone]
        constructor
        · rintro ⟨_ | y, hy, rfl⟩
          · exact absurd hy hu
          · exact hy
        · exact fun hx => ⟨some x, hx, rfl⟩
      rw [this]
      exact Or.inl ⟨hs2 hu, hn⟩
  · rintro (⟨hv, hn⟩ | ⟨t, hn, ht, rfl⟩)
    · refine ⟨_, ⟨v.map Function.Embedding.some, ⟨?_, ?_, fun h => ?_, fun _ => ?_⟩, rfl⟩, ?_⟩
      · exact (K.nonempty_of_mem_faces hv).map
      · rwa [Finset.eraseNone_map_some]
      · simp at h
      · rwa [Finset.eraseNone_map_some]
      · beta_reduce
        rw [himage, Finset.map_eq_image, Finset.image_image]
        exact Finset.image_id
    · refine ⟨_, ⟨Finset.insertNone t, ⟨⟨none, by simp⟩, ?_, fun _ => ?_, fun h => ?_⟩, rfl⟩, ?_⟩
      · rwa [Finset.eraseNone_insertNone]
      · rwa [Finset.eraseNone_insertNone]
      · simp at h
      · beta_reduce
        rw [himage]
        ext x
        simp [Option.exists]
        exact or_congr_left ⟨Eq.symm, Eq.symm⟩

/-- An inner point of an edge is no vertex. -/
theorem lineMap_notMem_of_edge_mem (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1)
    (he : ({a, b} : Finset E) ∈ K.faces) {v : Finset E} (hv : v ∈ K.faces) :
    AffineMap.lineMap a b θ ∉ v := by
  intro hp
  have hpv : AffineMap.lineMap a b θ ∈ K.vertices :=
    K.down_closed hv (Finset.singleton_subset_iff.2 hp) (Finset.singleton_nonempty _)
  have hmem : AffineMap.lineMap a b θ ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := by
    rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_image_lineMap]
    exact ⟨θ, ⟨h0.le, h1.le⟩, rfl⟩
  rcases Finset.mem_insert.1 ((vertex_mem_convexHull_iff hpv he).1 hmem) with h | h
  · exact hab ((AffineMap.lineMap_eq_left_iff.1 h).resolve_right h0.ne')
  · exact hab ((AffineMap.lineMap_eq_right_iff.1 (Finset.mem_singleton.1 h)).resolve_right h1.ne)

/-- An elementary collapse survives subdivision of an edge. -/
theorem reflTransGen_splitEdge_step {S L : SimplicialComplex ℝ E}
    (h : IsElementaryCollapse S L) (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) :
    Relation.ReflTransGen IsElementaryCollapse (S.splitEdge hab h0 h1)
      (L.splitEdge hab h0 h1) := by
  obtain ⟨σ, τ, hσ, hτ, hτσ, hcard, hfree, hL⟩ := h
  have hLmem : ∀ v, v ∈ L.faces ↔ v ∈ S.faces ∧ v ≠ σ ∧ v ≠ τ := fun v => by
    rw [hL]
    simp
  have hne : σ ≠ τ := fun h => by rw [h] at hcard; omega
  obtain ⟨v, hvτ, rfl⟩ : ∃ v, v ∉ τ ∧ σ = insert v τ := by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (σ \ τ).card = 1 by
      rw [Finset.card_sdiff_of_subset hτσ]; omega)
    have hv' : v ∈ σ \ τ := hv ▸ Finset.mem_singleton_self v
    refine ⟨v, (Finset.mem_sdiff.1 hv').2, ?_⟩
    rw [← Finset.sdiff_union_of_subset hτσ, hv, ← Finset.insert_eq]
  set p := AffineMap.lineMap a b θ with hp
  have hpnot : ({a, b} : Finset E) ⊆ insert v τ → ∀ u ∈ S.faces, p ∉ u := fun he u hu =>
    lineMap_notMem_of_edge_mem hab h0 h1 (S.down_closed hσ he (Finset.insert_nonempty a {b})) hu
  have hsplit : ∀ w, w ∈ (S.splitEdge hab h0 h1).faces ↔ w ∈ (L.splitEdge hab h0 h1).faces ∨
      ((w = τ ∨ w = insert v τ) ∧ ¬ ({a, b} ⊆ w)) ∨
      ∃ t : Finset E, ¬ ({a, b} ⊆ t) ∧ (t ∪ {a, b} = τ ∨ t ∪ {a, b} = insert v τ) ∧
        w = insert p t := by
    intro w
    rw [mem_faces_splitEdge_iff, mem_faces_splitEdge_iff]
    constructor
    · rintro (⟨hw, hn⟩ | ⟨t, hn, ht, he⟩)
      · by_cases hw' : w = τ ∨ w = insert v τ
        · exact Or.inr (Or.inl ⟨hw', hn⟩)
        · exact Or.inl (Or.inl ⟨(hLmem w).2 ⟨hw, fun e => hw' (Or.inr e), fun e => hw' (Or.inl e)⟩,
            hn⟩)
      · by_cases ht' : t ∪ {a, b} = τ ∨ t ∪ {a, b} = insert v τ
        · exact Or.inr (Or.inr ⟨t, hn, ht', he⟩)
        · exact Or.inl (Or.inr ⟨t, hn, (hLmem _).2 ⟨ht, fun e => ht' (Or.inr e),
            fun e => ht' (Or.inl e)⟩, he⟩)
    · rintro ((⟨hw, hn⟩ | ⟨t, hn, ht, he⟩) | ⟨hw | hw, hn⟩ | ⟨t, hn, ht | ht, he⟩)
      · exact Or.inl ⟨((hLmem w).1 hw).1, hn⟩
      · exact Or.inr ⟨t, hn, ((hLmem _).1 ht).1, he⟩
      · exact Or.inl ⟨hw ▸ hτ, hn⟩
      · exact Or.inl ⟨hw ▸ hσ, hn⟩
      · exact Or.inr ⟨t, hn, ht ▸ hτ, he⟩
      · exact Or.inr ⟨t, hn, ht ▸ hσ, he⟩
  have hτL : ∀ w ∈ (L.splitEdge hab h0 h1).faces, w ≠ τ ∨ p ∈ τ := by
    intro w hw
    rcases (mem_faces_splitEdge_iff hab h0 h1).1 hw with ⟨hw, -⟩ | ⟨t, -, -, rfl⟩
    · exact Or.inl ((hLmem w).1 hw).2.2
    · by_cases e : insert p t = τ
      · exact Or.inr (e ▸ Finset.mem_insert_self p t)
      · exact Or.inl e
  by_cases hsub : ({a, b} : Finset E) ⊆ insert v τ
  · have hps : ∀ u ∈ S.faces, p ∉ u := hpnot hsub
    have hpt : ∀ t : Finset E, t ∪ {a, b} ∈ S.faces → p ∉ t := fun t ht h =>
      hps _ ht (Finset.mem_union_left _ h)
    have hinj : ∀ t t' : Finset E, p ∉ t → p ∉ t' → insert p t = insert p t' → t = t' :=
      fun t t' ht ht' e => by rw [← Finset.erase_insert ht, e, Finset.erase_insert ht']
    have hnotL : ∀ t : Finset E, (t ∪ {a, b} = τ ∨ t ∪ {a, b} = insert v τ) →
        insert p t ∉ (L.splitEdge hab h0 h1).faces := by
      intro t ht hmem
      rcases (mem_faces_splitEdge_iff hab h0 h1).1 hmem with ⟨hw, -⟩ | ⟨t', -, ht', he⟩
      · exact hps _ ((hLmem _).1 hw).1 (Finset.mem_insert_self _ _)
      · have htS : t ∪ {a, b} ∈ S.faces := by rcases ht with e | e <;> rw [e] <;> assumption
        have := hinj t t' (hpt t htS) (hpt t' ((hLmem _).1 ht').1) he
        subst this
        rcases ht with e | e
        · exact ((hLmem _).1 ht').2.2 e
        · exact ((hLmem _).1 ht').2.1 e
    by_cases habτ : ({a, b} : Finset E) ⊆ τ
    · -- the edge lies in the free face
      let D : Finset (Finset E) := (τ.powerset.filter fun t =>
        ¬ ({a, b} ⊆ t) ∧ t ∪ {a, b} = τ).image (insert p)
      have hD : ∀ w ∈ D, ∃ t, ¬ ({a, b} ⊆ t) ∧ t ∪ {a, b} = τ ∧ w = insert p t ∧ v ∉ t ∧ p ∉ t := by
        intro w hw
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
        obtain ⟨-, hn, he⟩ := Finset.mem_filter.1 ht
        exact ⟨t, hn, he, rfl, fun h => hvτ (he ▸ Finset.mem_union_left _ h),
          hpt t (he ▸ hτ)⟩
      have hmemD : ∀ t : Finset E, ¬ ({a, b} ⊆ t) → t ∪ {a, b} = τ → insert p t ∈ D :=
        fun t hn he => Finset.mem_image_of_mem _ (Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (he ▸ Finset.subset_union_left), hn, he⟩)
      have hvp : v ≠ p := fun h => hps _ hσ (h ▸ Finset.mem_insert_self v τ)
      have hva : v ≠ a := fun h => hvτ (h ▸ habτ (Finset.mem_insert_self a {b}))
      have hvb : v ≠ b := fun h =>
        hvτ (h ▸ habτ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      have hupper : ∀ t : Finset E, ¬ ({a, b} ⊆ t) → t ∪ {a, b} = insert v τ →
          ∃ s, ¬ ({a, b} ⊆ s) ∧ s ∪ {a, b} = τ ∧ t = insert v s := by
        intro t hn he
        have hvt : v ∈ t := by
          have : v ∈ t ∪ {a, b} := he ▸ Finset.mem_insert_self v τ
          simpa [hva, hvb] using this
        refine ⟨t.erase v, fun h => hn (h.trans (Finset.erase_subset _ _)), ?_,
          (Finset.insert_erase hvt).symm⟩
        rw [← Finset.erase_insert hvτ, ← he]
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        by_cases e : x = v <;> simp [e, hva, hvb]
      refine reflTransGen_collapse_of_matching _ _ D (insert v) Finset.card ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro w
        rw [hsplit]
        constructor
        · rintro (h | ⟨hw | hw, hn⟩ | ⟨t, hn, ht | ht, he⟩)
          · exact Or.inl h
          · exact absurd (hw ▸ habτ) hn
          · exact absurd (hw ▸ habτ.trans (Finset.subset_insert v τ)) hn
          · exact Or.inr ⟨_, hmemD t hn ht, Or.inl he⟩
          · obtain ⟨s, hs, hse, rfl⟩ := hupper t hn ht
            exact Or.inr ⟨_, hmemD s hs hse, Or.inr (he.trans (Finset.insert_comm p v s))⟩
        · rintro (h | ⟨w', hw', h⟩)
          · exact Or.inl h
          · obtain ⟨t, hn, he, rfl, hvt, -⟩ := hD w' hw'
            rcases h with rfl | rfl
            · exact Or.inr (Or.inr ⟨t, hn, Or.inl he, rfl⟩)
            · refine Or.inr (Or.inr ⟨insert v t, fun hsub' => hn fun x hx => ?_, Or.inr ?_,
                Finset.insert_comm v p t⟩)
              · refine (Finset.mem_insert.1 (hsub' hx)).resolve_left ?_
                rintro rfl
                simp [hva, hvb] at hx
              · rw [Finset.insert_union, he]
      · intro w hw
        obtain ⟨t, -, he, rfl, -, -⟩ := hD w hw
        exact hnotL t (Or.inl he)
      · exact fun w _ => Finset.subset_insert v w
      · intro w hw
        obtain ⟨t, -, -, rfl, hvt, -⟩ := hD w hw
        rw [Finset.card_insert_of_notMem]
        simp [hvp, hvt]
      · intro w hw w' hw' e
        obtain ⟨t', -, -, rfl, hvt', -⟩ := hD w' hw'
        have : v ∈ insert p t' := e ▸ Finset.mem_insert_self v w
        simp [hvp, hvt'] at this
      · intro w hw w' hw' e
        obtain ⟨t, -, -, rfl, hvt, -⟩ := hD w hw
        obtain ⟨t', -, -, rfl, hvt', -⟩ := hD w' hw'
        rw [← Finset.erase_insert (show v ∉ insert p t by simp [hvp, hvt]), e,
          Finset.erase_insert (show v ∉ insert p t' by simp [hvp, hvt'])]
      · intro w hw u hu hwu
        obtain ⟨t, hn, he, rfl, hvt, hpt'⟩ := hD w hw
        rcases (mem_faces_splitEdge_iff hab h0 h1).1 hu with ⟨hu', -⟩ | ⟨t', hn', ht', rfl⟩
        · exact absurd (hwu (Finset.mem_insert_self _ _)) (hps u hu')
        have htt : t ⊆ t' := fun x hx =>
          (Finset.mem_insert.1 (hwu (Finset.mem_insert_of_mem hx))).resolve_left
            fun e => hpt' (Eq.subst (motive := (· ∈ t)) e hx)
        have hτ' : τ ⊆ t' ∪ {a, b} := he ▸ Finset.union_subset_union_left htt
        rcases hfree _ ht' hτ' with e | e
        · rcases eq_or_ne t t' with rfl | hne'
          · exact Or.inl rfl
          · refine Or.inr (Or.inr ⟨_, hmemD t' hn' e, Finset.card_lt_card ?_, Or.inl rfl⟩)
            refine ⟨Finset.insert_subset_insert _ htt, fun h => hne' (htt.antisymm fun x hx => ?_)⟩
            exact (Finset.mem_insert.1 (h (Finset.mem_insert_of_mem hx))).resolve_left
              fun e => hpt t' ht' (e ▸ hx)
        · obtain ⟨s, hs, hse, rfl⟩ := hupper t' hn' e
          have hts : t ⊆ s := fun x hx =>
            (Finset.mem_insert.1 (htt hx)).resolve_left fun e => hvt (e ▸ hx)
          rcases eq_or_ne t s with rfl | hne'
          · exact Or.inr (Or.inl (Finset.insert_comm p v t))
          · refine Or.inr (Or.inr ⟨_, hmemD s hs hse, Finset.card_lt_card ?_,
              Or.inr (Finset.insert_comm p v s)⟩)
            refine ⟨Finset.insert_subset_insert _ hts, fun h => hne' (hts.antisymm fun x hx => ?_)⟩
            exact (Finset.mem_insert.1 (h (Finset.mem_insert_of_mem hx))).resolve_left
              fun e => hpt s (hse ▸ hτ) (e ▸ hx)
    · -- the edge joins the apex to the free face
      obtain ⟨o, hoab, hovne⟩ : ∃ o, ({a, b} : Finset E) = {v, o} ∧ o ≠ v := by
        have hv : v ∈ ({a, b} : Finset E) := by
          by_contra hv
          exact habτ fun x hx =>
            (Finset.mem_insert.1 (hsub hx)).resolve_left fun e => hv (e ▸ hx)
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact ⟨b, rfl, hab.symm⟩
        · obtain rfl := Finset.mem_singleton.1 hv
          exact ⟨a, Finset.pair_comm a v, hab⟩
      have hoτ : o ∈ τ := (Finset.mem_insert.1 (hsub
        (hoab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self o)))).resolve_left hovne
      have hpτ : p ∉ τ := hps τ hτ
      have hvp : v ≠ p := fun h => hps _ hσ (h ▸ Finset.mem_insert_self v τ)
      have hop : o ≠ p := fun h => hpτ (h ▸ hoτ)
      -- the two pairs
      let w₁ := τ
      let w₂ := insert p (τ.erase o)
      let f : Finset E → Finset E := fun w => if p ∈ w then insert v w else insert p w
      let ρ : Finset E → ℕ := fun w => if p ∈ w then 0 else 1
      have hp₂ : p ∈ w₂ := Finset.mem_insert_self _ _
      have hf₁ : f τ = insert p τ := if_neg hpτ
      have hf₂ : f w₂ = insert p (insert v (τ.erase o)) := by
        rw [show f w₂ = insert v w₂ from if_pos hp₂, Finset.insert_comm]
      have hab' : ∀ t : Finset E, ¬ ({a, b} ⊆ t) → v ∈ t → o ∉ t := fun t hn hv ho =>
        hn (hoab ▸ Finset.insert_subset hv (Finset.singleton_subset_iff.2 ho))
      have hcases : ∀ t : Finset E, p ∉ t → ¬ ({a, b} ⊆ t) →
          t ∪ {a, b} = insert v τ → t = τ ∨ t = τ.erase o ∨ t = insert v (τ.erase o) := by
        intro t _ hn he
        have hin : ∀ x, x ∈ insert v τ → x ≠ v → x ≠ o → x ∈ t := fun x hx hxv hxo => by
          rw [← he, hoab] at hx
          simpa [hxv, hxo] using hx
        have hsubt : t ⊆ insert v τ := he ▸ Finset.subset_union_left
        by_cases hv : v ∈ t
        · refine Or.inr (Or.inr (Finset.ext fun x => ?_))
          simp only [Finset.mem_insert, Finset.mem_erase]
          constructor
          · intro hx
            rcases Finset.mem_insert.1 (hsubt hx) with e | e
            · exact Or.inl e
            · exact Or.inr ⟨fun e' => hab' t hn hv (e' ▸ hx), e⟩
          · rintro (rfl | ⟨hxo, hx⟩)
            · exact hv
            · exact hin x (Finset.mem_insert_of_mem hx) (fun e => hvτ (e ▸ hx)) hxo
        · have hsubτ : t ⊆ τ := fun x hx =>
            (Finset.mem_insert.1 (hsubt hx)).resolve_left fun e => hv (e ▸ hx)
          by_cases ho : o ∈ t
          · refine Or.inl (hsubτ.antisymm fun x hx => ?_)
            by_cases hxo : x = o
            · exact hxo ▸ ho
            · exact hin x (Finset.mem_insert_of_mem hx) (fun e => hvτ (e ▸ hx)) hxo
          · refine Or.inr (Or.inl (Finset.ext fun x => ?_))
            rw [Finset.mem_erase]
            exact ⟨fun hx => ⟨fun e => ho (e ▸ hx), hsubτ hx⟩,
              fun hx => hin x (Finset.mem_insert_of_mem hx.2) (fun e => hvτ (e ▸ hx.2)) hx.1⟩
      have hun : ∀ t : Finset E, τ.erase o ⊆ t → t ⊆ insert v τ → t ∪ {a, b} = insert v τ := by
        intro t ht ht'
        rw [hoab]
        refine (Finset.union_subset ht' ?_).antisymm fun x hx => ?_
        · exact Finset.insert_subset (Finset.mem_insert_self v τ)
            (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem hoτ))
        · by_cases hxo : x = o
          · simp [hxo]
          rcases Finset.mem_insert.1 hx with e | e
          · simp [e]
          · exact Finset.mem_union_left _ (ht (Finset.mem_erase.2 ⟨hxo, e⟩))
      have hnab₁ : ¬ ({a, b} ⊆ τ) := habτ
      have hnab₂ : ¬ ({a, b} ⊆ τ.erase o) := fun h => habτ (h.trans (Finset.erase_subset _ _))
      have hnab₃ : ¬ ({a, b} ⊆ insert v (τ.erase o)) := fun h => by
        have := h (hoab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self o))
        simp [hovne] at this
      refine reflTransGen_collapse_of_matching _ _ {w₁, w₂} f ρ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro w
        rw [hsplit]
        constructor
        · rintro (h | ⟨hw | hw, hn⟩ | ⟨t, hn, ht | ht, he⟩)
          · exact Or.inl h
          · exact Or.inr ⟨w₁, by simp, Or.inl hw⟩
          · exact absurd (hw ▸ hsub) hn
          · exact absurd (ht ▸ Finset.subset_union_right) habτ
          · rcases hcases t (hpt t (ht ▸ hσ)) hn ht with rfl | rfl | rfl
            · exact Or.inr ⟨w₁, by simp, Or.inr (he.trans hf₁.symm)⟩
            · exact Or.inr ⟨w₂, by simp, Or.inl he⟩
            · exact Or.inr ⟨w₂, by simp, Or.inr (he.trans hf₂.symm)⟩
        · rintro (h | ⟨w', hw', h⟩)
          · exact Or.inl h
          rcases Finset.mem_insert.1 hw' with h₁ | hw' <;> [subst w'; skip]
          · rcases h with rfl | rfl
            · exact Or.inr (Or.inl ⟨Or.inl rfl, hnab₁⟩)
            · exact Or.inr (Or.inr ⟨τ, hnab₁, Or.inr (hun τ (Finset.erase_subset _ _)
                (Finset.subset_insert _ _)), hf₁⟩)
          · obtain rfl := Finset.mem_singleton.1 hw'
            rcases h with rfl | rfl
            · exact Or.inr (Or.inr ⟨_, hnab₂, Or.inr (hun _ subset_rfl
                ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _))), rfl⟩)
            · exact Or.inr (Or.inr ⟨_, hnab₃, Or.inr (hun _ (Finset.subset_insert _ _)
                (Finset.insert_subset_insert _ (Finset.erase_subset _ _))), hf₂⟩)
      · intro w hw hL'
        rcases Finset.mem_insert.1 hw with h₁ | hw <;> [subst w; skip]
        · exact (hτL _ hL').elim (fun e => e rfl) hpτ
        · obtain rfl := Finset.mem_singleton.1 hw
          exact hnotL _ (Or.inr (hun _ subset_rfl
            ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _)))) hL'
      · intro w _
        simp only [f]
        split_ifs <;> exact Finset.subset_insert _ _
      · intro w hw
        rcases Finset.mem_insert.1 hw with h₁ | hw <;> [subst w; skip]
        · rw [show f w₁ = insert p τ from hf₁, Finset.card_insert_of_notMem hpτ]
        · obtain rfl := Finset.mem_singleton.1 hw
          rw [show f w₂ = insert v w₂ from if_pos hp₂, Finset.card_insert_of_notMem]
          simp [w₂, hvp, hvτ]
      · intro w hw w' hw' e
        have hpf : p ∈ f w := by
          simp only [f]
          split_ifs with h
          · exact Finset.mem_insert_of_mem h
          · exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.1 hw' with h₁ | hw'
        · rw [h₁] at e
          exact hpτ ((congrArg (p ∈ ·) e).mp hpf)
        · obtain rfl := Finset.mem_singleton.1 hw'
          rcases Finset.mem_insert.1 hw with h₁ | hw <;> [subst w; skip]
          · have : o ∈ w₂ := e ▸ (show f w₁ = insert p τ from hf₁) ▸ Finset.mem_insert_of_mem hoτ
            simp [w₂, hop] at this
          · obtain rfl := Finset.mem_singleton.1 hw
            have : v ∈ w₂ := e ▸ (show f w₂ = insert v w₂ from if_pos hp₂) ▸
              Finset.mem_insert_self v w₂
            simp [w₂, hvp, hvτ] at this
      · intro w hw w' hw' e
        have ho₁ : o ∈ f w₁ := (show f w₁ = insert p τ from hf₁) ▸ Finset.mem_insert_of_mem hoτ
        have ho₂ : o ∉ f w₂ := by
          rw [show f w₂ = insert v w₂ from if_pos hp₂]
          simp [w₂, hop, hovne]
        rcases Finset.mem_insert.1 hw with h₁ | hw <;>
          rcases Finset.mem_insert.1 hw' with h₂ | hw'
        · exact h₁.trans h₂.symm
        · rw [h₁, Finset.mem_singleton.1 hw'] at e
          exact absurd (e ▸ ho₁) ho₂
        · rw [h₂, Finset.mem_singleton.1 hw] at e
          exact absurd (e.symm ▸ ho₁) ho₂
        · rw [Finset.mem_singleton.1 hw, Finset.mem_singleton.1 hw']
      · intro w hw u hu hwu
        rcases Finset.mem_insert.1 hw with h₁ | hw <;> [subst w; skip]
        · rcases (mem_faces_splitEdge_iff hab h0 h1).1 hu with ⟨hu', hn⟩ | ⟨t', hn', ht', rfl⟩
          · rcases hfree u hu' hwu with rfl | rfl
            · exact Or.inl rfl
            · exact absurd hsub hn
          · have hτt : τ ⊆ t' := fun x hx =>
              (Finset.mem_insert.1 (hwu hx)).resolve_left
              fun e => hpτ (Eq.subst (motive := (· ∈ τ)) e hx)
            rcases hfree _ ht' (hτt.trans Finset.subset_union_left) with e | e
            · exact absurd (e ▸ Finset.subset_union_right) habτ
            · rcases hcases t' (hpt t' ht') hn' e with rfl | rfl | rfl
              · exact Or.inr (Or.inl hf₁.symm)
              · exact absurd (hτt hoτ) (Finset.notMem_erase o τ)
              · exact absurd (hτt hoτ) (by simp [hovne])
        · obtain rfl := Finset.mem_singleton.1 hw
          rcases (mem_faces_splitEdge_iff hab h0 h1).1 hu with ⟨hu', -⟩ | ⟨t', hn', ht', rfl⟩
          · exact absurd (hwu hp₂) (hps u hu')
          · have het : τ.erase o ⊆ t' := fun x hx =>
              (Finset.mem_insert.1 (hwu (Finset.mem_insert_of_mem hx))).resolve_left
                fun e => hpτ (Eq.subst (motive := (· ∈ τ)) e (Finset.mem_erase.1 hx).2)
            have hτ' : τ ⊆ t' ∪ {a, b} := fun x hx => by
              by_cases e : x = o
              · exact Finset.mem_union_right _ (by rw [hoab, e]; simp)
              · exact Finset.mem_union_left _ (het (Finset.mem_erase.2 ⟨e, hx⟩))
            rcases hfree _ ht' hτ' with e | e
            · exact absurd (e ▸ Finset.subset_union_right) habτ
            · rcases hcases t' (hpt t' ht') hn' e with rfl | rfl | rfl
              · refine Or.inr (Or.inr ⟨w₁, by simp, ?_, Or.inr hf₁.symm⟩)
                simp [ρ, w₁, hp₂, hpτ]
              · exact Or.inl rfl
              · exact Or.inr (Or.inl hf₂.symm)
  · -- the edge is not in the collapsed simplex
    have hnσ : ∀ t : Finset E, t ∪ {a, b} ≠ insert v τ := fun t e =>
      hsub (e ▸ Finset.subset_union_right)
    have hnτ : ∀ t : Finset E, t ∪ {a, b} ≠ τ := fun t e =>
      hsub ((e ▸ Finset.subset_union_right).trans (Finset.subset_insert v τ))
    refine Relation.ReflTransGen.single ⟨insert v τ, τ, (hsplit _).2 (Or.inr (Or.inl ⟨Or.inr rfl,
      hsub⟩)), (hsplit _).2 (Or.inr (Or.inl ⟨Or.inl rfl, fun h => hsub (h.trans
        (Finset.subset_insert v τ))⟩)), hτσ, hcard, fun u hu hτu => ?_, ?_⟩
    · rcases (mem_faces_splitEdge_iff hab h0 h1).1 hu with ⟨hu', -⟩ | ⟨t', -, ht', rfl⟩
      · exact hfree u hu' hτu
      · have hpτ : p ∉ τ := lineMap_notMem_of_edge_mem hab h0 h1
          (S.down_closed ht' Finset.subset_union_right (Finset.insert_nonempty a {b})) hτ
        have : τ ⊆ t' ∪ {a, b} := fun x hx => Finset.mem_union_left _
          ((Finset.mem_insert.1 (hτu hx)).resolve_left
              fun e => hpτ (Eq.subst (motive := (· ∈ τ)) e hx))
        exact absurd (hfree _ ht' this) fun e => e.elim (hnτ t') (hnσ t')
    · ext u
      constructor
      · intro hu
        refine ⟨(hsplit u).2 (Or.inl hu), ?_⟩
        rcases (mem_faces_splitEdge_iff hab h0 h1).1 hu with ⟨hu', -⟩ | ⟨t', -, ht', rfl⟩
        · simpa using ((hLmem u).1 hu').2
        · have hpn : ∀ w ∈ S.faces, p ∉ w := fun w hw => lineMap_notMem_of_edge_mem hab h0 h1
            (S.down_closed ((hLmem _).1 ht').1 Finset.subset_union_right
              (Finset.insert_nonempty a {b})) hw
          rintro (e | e)
          · exact hpn _ hσ (e ▸ Finset.mem_insert_self p t')
          · exact hpn _ hτ (e ▸ Finset.mem_insert_self p t')
      · rintro ⟨hu, hu'⟩
        rcases (hsplit u).1 hu with h | ⟨h | h, -⟩ | ⟨t, -, h | h, -⟩
        · exact h
        · exact absurd (Or.inr h) hu'
        · exact absurd (Or.inl h) hu'
        · exact absurd h (hnτ t)
        · exact absurd h (hnσ t)

/-- A collapse survives subdivision of an edge. -/
theorem reflTransGen_splitEdge {S L : SimplicialComplex ℝ E}
    (h : Relation.ReflTransGen IsElementaryCollapse S L) (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) :
    Relation.ReflTransGen IsElementaryCollapse (S.splitEdge hab h0 h1)
      (L.splitEdge hab h0 h1) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.trans (reflTransGen_splitEdge_step hstep hab h0 h1)

/-- Finitely many affine functionals are given constant signs on the faces by subdividing edges,
so that every property that survives these subdivisions is kept. -/
theorem exists_sign_subdivision_of_invariant (Q : SimplicialComplex ℝ E → Prop)
    (hQ : ∀ K, Q K → ∀ (a b : E) (θ : ℝ) (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1),
      Q (K.splitEdge hab h0 h1))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hQK : Q K)
    {L : Set (E →ᵃ[ℝ] ℝ)} (hL : L.Finite) :
    ∃ K' : SimplicialComplex ℝ E, Q K' ∧ K'.faces.Finite ∧ K'.space = K.space ∧
      (∀ σ ∈ K'.faces, ∃ s ∈ K.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)) ∧
      ∀ σ ∈ K'.faces, ∀ ℓ ∈ L, (∀ x ∈ convexHull ℝ (σ : Set E), 0 ≤ ℓ x) ∨
        (∀ x ∈ convexHull ℝ (σ : Set E), ℓ x ≤ 0) := by
  induction L, hL using Set.Finite.induction_on with
  | empty =>
    exact ⟨K, hQK, hK, rfl, fun σ hσ => ⟨σ, hσ, subset_rfl⟩, fun _ _ ℓ hℓ =>
      absurd hℓ (Set.notMem_empty ℓ)⟩
  | @insert ℓ L _ _ ih =>
    obtain ⟨K₁, hQ₁, hK₁, hsp₁, href₁, hsign₁⟩ := ih
    let B : SimplicialComplex ℝ E → Set (E × E) := fun K =>
      {xy | ∃ s ∈ K.faces, xy.1 ∈ s ∧ xy.2 ∈ s ∧ ℓ xy.1 < 0 ∧ 0 < ℓ xy.2}
    have hBfin : ∀ K : SimplicialComplex ℝ E, K.faces.Finite → (B K).Finite := by
      intro K hK
      have hV : (⋃ s ∈ K.faces, (s : Set E)).Finite := hK.biUnion fun s _ => s.finite_toSet
      refine (hV.prod hV).subset ?_
      rintro ⟨x, y⟩ ⟨s, hs, hx, hy, -, -⟩
      exact ⟨mem_biUnion hs hx, mem_biUnion hs hy⟩
    suffices H : ∀ n : ℕ, ∀ K : SimplicialComplex ℝ E, Q K → K.faces.Finite → (B K).ncard = n →
        ∃ K' : SimplicialComplex ℝ E, Q K' ∧ K'.faces.Finite ∧ K'.space = K.space ∧
          (∀ σ ∈ K'.faces, ∃ s ∈ K.faces,
            convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)) ∧
          ∀ σ ∈ K'.faces, (∀ x ∈ σ, 0 ≤ ℓ x) ∨ (∀ x ∈ σ, ℓ x ≤ 0) by
      obtain ⟨K₂, hQ₂, hK₂, hsp₂, href₂, hsign₂⟩ := H _ K₁ hQ₁ hK₁ rfl
      refine ⟨K₂, hQ₂, hK₂, hsp₂.trans hsp₁, fun σ hσ => ?_, fun σ hσ m hm => ?_⟩
      · obtain ⟨τ, hτ, hστ⟩ := href₂ σ hσ
        obtain ⟨s, hs, hτs⟩ := href₁ τ hτ
        exact ⟨s, hs, hστ.trans hτs⟩
      · rcases Set.mem_insert_iff.1 hm with rfl | hm
        · refine (hsign₂ σ hσ).imp (fun h => ?_) fun h => ?_
          · exact convexHull_min (fun x hx => h x hx) ((convex_Ici (0 : ℝ)).affine_preimage m)
          · exact convexHull_min (fun x hx => h x hx) ((convex_Iic (0 : ℝ)).affine_preimage m)
        · obtain ⟨τ, hτ, hστ⟩ := href₂ σ hσ
          exact (hsign₁ τ hτ m hm).imp (fun h x hx => h x (hστ hx)) fun h x hx => h x (hστ hx)
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro K hQK hK hn
      by_cases hB : B K = ∅
      · refine ⟨K, hQK, hK, rfl, fun σ hσ => ⟨σ, hσ, subset_rfl⟩, fun σ hσ => ?_⟩
        by_contra hcon
        push Not at hcon
        obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hcon
        exact Set.eq_empty_iff_forall_notMem.1 hB (x, y) ⟨σ, hσ, hx, hy, hx', hy'⟩
      obtain ⟨⟨a, b⟩, s, hs, ha, hb, hla, hlb⟩ := Set.nonempty_iff_ne_empty.2 hB
      have hab : a ≠ b := by
        rintro rfl
        exact lt_asymm hla hlb
      have hden : ℓ a - ℓ b < 0 := sub_neg.2 (hla.trans_le hlb.le)
      have h0 : 0 < ℓ a / (ℓ a - ℓ b) := div_pos_of_neg_of_neg hla hden
      have h1 : ℓ a / (ℓ a - ℓ b) < 1 := by
        rw [div_lt_one_of_neg hden]
        exact sub_lt_self _ hlb
      have hp : ℓ (AffineMap.lineMap a b (ℓ a / (ℓ a - ℓ b))) = 0 := by
        rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
        simp only [smul_eq_mul]
        field_simp [hden.ne]
        ring
      have hsub : B (K.splitEdge hab h0 h1) ⊆ B K \ {(a, b)} := by
        rintro ⟨x, y⟩ ⟨σ, hσ, hx, hy, hlx, hly⟩
        obtain ⟨s', hs', t, hts, hnab, hcase⟩ := exists_of_mem_faces_splitEdge hab h0 h1 hσ
        have hxy : x ∈ t ∧ y ∈ t := by
          rcases hcase with rfl | ⟨rfl, -, -⟩
          · exact ⟨hx, hy⟩
          · refine ⟨(Finset.mem_insert.1 hx).resolve_left ?_,
              (Finset.mem_insert.1 hy).resolve_left ?_⟩
            · rintro rfl
              exact lt_irrefl _ (hp ▸ hlx)
            · rintro rfl
              exact lt_irrefl _ (hp ▸ hly)
        refine ⟨⟨s', hs', hts hxy.1, hts hxy.2, hlx, hly⟩, fun h => ?_⟩
        rw [Set.mem_singleton_iff, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hnab (Finset.insert_subset hxy.1 (Finset.singleton_subset_iff.2 hxy.2))
      have hlt : (B (K.splitEdge hab h0 h1)).ncard < n := by
        rw [← hn]
        exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (hsub.trans Set.sdiff_subset)).2
          ⟨(a, b), ⟨s, hs, ha, hb, hla, hlb⟩, fun h => (hsub h).2 rfl⟩) (hBfin K hK)
      obtain ⟨K', hQ', hK', hsp, href, hsign⟩ := ihn _ hlt (K.splitEdge hab h0 h1)
        (hQ K hQK a b _ hab h0 h1) (finite_faces_splitEdge hK hab h0 h1) rfl
      refine ⟨K', hQ', hK', hsp.trans (space_splitEdge hab h0 h1), fun σ hσ => ?_, hsign⟩
      obtain ⟨τ, hτ, hστ⟩ := href σ hσ
      obtain ⟨s', hs', hτs⟩ := exists_convexHull_subset_of_mem_faces_splitEdge hab h0 h1 hτ
      exact ⟨s', hs', hστ.trans hτs⟩

omit [DecidableEq E] in
/-- **A collapse can be subdivided to refine a triangulation.** If `S` collapses onto `L` and `T`
is a finite complex whose polyhedron contains that of `S`, then a subdivision of `S` whose faces
lie in faces of `T` collapses onto a complex with the polyhedron of `L`. -/
theorem exists_collapse_refinement {S L T : SimplicialComplex ℝ E} (hS : S.faces.Finite)
    (h : Relation.ReflTransGen IsElementaryCollapse S L) (hT : T.faces.Finite)
    (hsub : S.space ⊆ T.space) :
    ∃ S' L' : SimplicialComplex ℝ E, S'.faces.Finite ∧ S'.space = S.space ∧ L'.space = L.space ∧
      Relation.ReflTransGen IsElementaryCollapse S' L' ∧
      (∀ σ ∈ S'.faces, ∃ s ∈ S.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)) ∧
      ∀ σ ∈ S'.faces, ∃ t ∈ T.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  have hex : ∀ u, ∃ c : E →ᵃ[ℝ] (E →₀ ℝ), u ∈ T.faces → ∀ w ∈ convexHull ℝ
      ((u.image fun i => Finsupp.single i (1 : ℝ) : Finset (E →₀ ℝ)) : Set (E →₀ ℝ)),
      c (weightedSum E w) = w := fun u => by
    by_cases hu : u ∈ T.faces
    · exact (exists_affineMap_weights T hu).imp fun c hc _ => hc
    · exact ⟨AffineMap.const ℝ E 0, fun h => absurd h hu⟩
  choose c hc using hex
  obtain ⟨S', ⟨L', hL', hcol⟩, hS', hsp, href, hsign⟩ := exists_sign_subdivision_of_invariant
    (fun K => ∃ L' : SimplicialComplex ℝ E, L'.space = L.space ∧
      Relation.ReflTransGen IsElementaryCollapse K L')
    (fun K ⟨L', hL', hc'⟩ a b θ hab h0 h1 => ⟨L'.splitEdge hab h0 h1,
      (space_splitEdge hab h0 h1).trans hL', reflTransGen_splitEdge hc' hab h0 h1⟩)
    S hS ⟨L, rfl, h⟩
    (L := ⋃ u ∈ T.faces, (fun k => (Finsupp.lapply k).toAffineMap.comp (c u)) '' (u : Set E))
    (hT.biUnion fun u _ => u.finite_toSet.image _)
  refine ⟨S', L', hS', hsp, hL', hcol, href, fun σ hσ => ?_⟩
  exact exists_face_convexHull_superset T hT c hc (convex_convexHull ℝ _)
    (convexHull_nonempty_iff.2 (S'.nonempty_of_mem_faces hσ))
    ((S'.convexHull_subset_space hσ).trans (hsp.le.trans hsub))
    fun u hu k hk => hsign σ hσ _ (mem_biUnion hu ⟨k, hk, rfl⟩)

end HandleCalculus
