import Canon.Lemmas.FurtherProofs.BlobGluing.Levels
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.SqueezedLabels

/-!
# Squeezing small blobs with levels

Let `f` be a function on a part `D` of a manifold, and let a half bicollar of `D` push it above the
level `β`.  If each of finitely many configurations of blobs in `D` consists of at most `e` small
blobs, then the squeeze on `D` and the parts of `D` below `e + 1` generic levels satisfy the laws of
`Cuts.Levels`.

## Main results

* `FurtherProofs.BlobGluing.exists_levels_of_small`
-/

open Set PLBlob PLTopology Function Finsupp
open scoped Manifold

universe w

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] (U : LocalRelations S K)
  {X D : Manifold (n + 1)} {γ : Type*} [LinearOrder γ] {ν : γ ≃ Blob X}

/-- Squeezing on the part `D`, and the parts `L j` of `D` below given levels, satisfy the laws of
`Cuts.Levels` for the configurations `P` and fields `x` with `G P x`. -/
theorem exists_levels {p : D → X} (hp : IsPart p) {f : D → ℝ} {H : HalfBicollar D} {β β' : ℝ}
    (hH : H.IsAbove f β β') (hβ : ∃ y, f y < β) {e : ℕ} {u : Fin (e + 1) → ℝ}
    (hu : ∀ j, β' ≤ u j) {L : Fin (e + 1) → γ} {i : ∀ j, (ν (L j)).ball → D}
    (hi : ∀ j, IsPiece (i j) {y | f y ≤ u j}) (hiL : ∀ j, p ∘ i j = (ν (L j)).map)
    (hmono : ∀ j k, j ≤ k → ν (L j) ≤ ν (L k)) {Ψ : Finset γ} (hΨ : ∀ r ∈ Ψ, ∀ j, ν (L j) < ν r)
    {S₀ : Set (S.Field X)} {A : Set γ} (hLA : ∀ j, L j ∈ A) {g : S.Field X → S.Field X}
    {G : Finset γ → S.Field X → Prop} (herase : ∀ {P x}, G P x → ∀ c ∈ P, G (P.erase c) x)
    (hcard : ∀ {P x}, G P x → P.card ≤ e) (hS₀ : ∀ {P x}, G P x → g x ∈ S₀)
    (hA : ∀ {P x}, G P x → ∀ q ∈ P, q ∈ A ∧ ∀ q', IsMoved p H.push (ν q) (ν q') → q' ∈ A)
    (hq : ∀ {P x}, G P x → ∀ q ∈ P, q ∉ range L ∧ ∃ t : (ν q).ball → D, IsPart t ∧
      p ∘ t = (ν q).map ∧ ∃ i₀, ∀ j ≠ i₀, ν q < ν (L j) ∨ ∀ y, u j ≤ f (t y))
    (hcut : ∀ {P x}, G P x → ∀ I : Finset (Fin (e + 1)), (∀ j ∈ I, ∀ q ∈ P, ν q < ν (L j) ∨
      ∃ t : (ν q).ball → D, IsPart t ∧ p ∘ t = (ν q).map ∧ ∀ y, u j ≤ f (t y)) →
        (blobCuts U ν).IsCut (Ψ ∪ (I.image L ∪ P)) x)
    (hsq : ∀ {P x}, G P x → ∀ j (h : ∀ d, H.incl d ∈ range (i j)),
      S.IsSqueezedOn (p ∘ i j) (H.restrict (hi j).isPL (hi j).injective h) x (g x)) :
    ∃ M : (blobCuts U ν).Levels S₀ Ψ A G e, M.field = g ∧
      ∀ {P x}, G P x → ∀ q ∈ P, IsMoved p H.push (ν q) (ν (M.blob q)) := by
  classical
  let m : γ → γ := fun q =>
    if h : q ∉ range L ∧ ∃ q', IsMoved p H.push (ν q) (ν q') then h.2.choose else q
  have hm : ∀ {P x}, G P x → ∀ q ∈ P, IsMoved p H.push (ν q) (ν (m q)) := fun {P x} hx q hqP => by
    obtain ⟨hqL, t, ht, htq, -⟩ := hq hx q hqP
    obtain ⟨b, e, he⟩ := Blob.exists_of_isPart (ν q).isBall_ball
      (hp.comp ((isPart_push H).comp ht))
    have h : q ∉ range L ∧ ∃ q', IsMoved p H.push (ν q) (ν q') := ⟨hqL, ν.symm b, by
      rw [ν.apply_symm_apply]
      exact ⟨t, e, ht, htq, he⟩⟩
    rw [show m q = h.2.choose from dif_pos h]
    exact h.2.choose_spec
  have hL (j) (d) : H.incl d ∈ range (i j) :=
    (hi j).range_eq.superset ((hH.incl_le d).trans (hu j))
  let H' (j) := H.restrict (hi j).isPL (hi j).injective (hL j)
  have hmove : ∀ {P x}, G P x → ∀ q ∈ P, ∀ j, ν q < ν (L j) →
      IsMoved (ν (L j)).map (H' j).push (ν q) (ν (m q)) := fun {P x} hx q hqP j hqj => by
    obtain ⟨t, ht, htq⟩ := hqj.le
    rw [← hiL j] at htq
    exact hiL j ▸ (hm hx q hqP).of_comp hp (funext (H.push_restrict _ _ (hL j))) ht
      (hi j).isPL.continuous htq
  have hsq' : ∀ {P x}, G P x → ∀ j, S.IsSqueezedOn (ν (L j)).map (H' j) x (g x) :=
    fun hx j => hiL j ▸ hsq hx j (hL j)
  have hmL (j) : m (L j) = L j := dif_neg fun h => h.1 ⟨j, rfl⟩
  -- points below the level `β`
  obtain ⟨y₀, hy₀⟩ := hβ
  have hy₀' (j) : f y₀ < u j := lt_of_not_ge fun h =>
    hy₀.not_ge (hH.mem_range_push_iff.1 ⟨y₀, hH.push_eq ((hu j).trans h)⟩)
  -- blobs above a level
  let above (j : Fin (e + 1)) : Set γ :=
    {q | ∃ t : (ν q).ball → D, IsPart t ∧ p ∘ t = (ν q).map ∧ ∀ y, u j ≤ f (t y)}
  have habove : ∀ {P x}, G P x → ∀ q ∈ P, ∀ j, q ∈ above j → m q = q :=
    fun hx q hqP j ⟨t, ht, htq, htj⟩ => by
      obtain ⟨t', e', ht', htq', hq'⟩ := hm hx q hqP
      obtain rfl := hp.eq_of_comp_eq ht' ht.isPL.continuous (htq'.trans htq.symm)
      refine ν.injective (Quotient.out_equiv_out.1 ⟨e', ?_⟩)
      change (ν q).map ∘ e' = (ν (m q)).map
      rw [← hq', ← htq]
      exact funext fun z => congrArg p (hH.push_eq ((hu j).trans (htj _))).symm
  have hnot : ∀ q j, q ∈ above j → ¬ν (L j) < ν q := fun q j ⟨t, ht, htq, htj⟩ h => by
    obtain ⟨s, hs, hsj⟩ := h.le
    have h1 : t ∘ s = i j := hp.eq_of_comp_eq (ht.comp hs) (hi j).isPL.continuous
      ((congrArg (· ∘ s) htq).trans (hsj.trans (hiL j).symm))
    obtain ⟨z, hz⟩ := (hi j).range_eq.superset (hy₀' j).le
    exact (hy₀' j).not_ge (by
      rw [← hz, ← h1]
      exact htj _)
  have hex : ∀ {P x}, G P x → ∃ j, ∀ q ∈ P, ν q < ν (L j) ∨ q ∈ above j := fun {P x} hx => by
    have h : ∀ q ∈ P, ∃ i₀, ∀ j ≠ i₀, ν q < ν (L j) ∨ q ∈ above j := fun q hqP =>
      let ⟨_, t, ht, htq, i₀, hi₀⟩ := hq hx q hqP
      ⟨i₀, fun j hj => (hi₀ j hj).imp_right fun h => ⟨t, ht, htq, h⟩⟩
    choose! i₀ hi₀ using h
    obtain ⟨j, hj⟩ : ∃ j, j ∉ P.image i₀ := by
      by_contra! h
      have h1 := Finset.card_le_card (s := Finset.univ) fun j _ => h j
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact absurd (h1.trans (Finset.card_image_le.trans (hcard hx))) (Nat.not_succ_le_self e)
    exact ⟨j, fun q hqP => hi₀ q hqP j fun h => hj (h ▸ Finset.mem_image_of_mem i₀ hqP)⟩
  have hcut' : ∀ {P x}, G P x → ∀ j, (∀ q ∈ P, ν q < ν (L j) ∨ q ∈ above j) →
      (blobCuts U ν).IsCut (Ψ ∪ ({L j} ∪ P)) x := fun hx j hj =>
    hcut hx {j} fun k hk => Finset.mem_singleton.1 hk ▸ hj
  refine ⟨{
    field := g
    blob := m
    below := L
    above := above
    erase := herase
    field_mem := hS₀
    blob_mem := fun hx q hqP => ⟨(hA hx q hqP).1, (hA hx q hqP).2 _ (hm hx q hqP)⟩
    below_mem := hLA
    below_notMem := fun hx j hj => (hq hx _ hj).1 ⟨j, rfl⟩
    blob_below := hmL
    exists_forall_ne := fun hx q hqP =>
      let ⟨_, t, ht, htq, i₀, hi₀⟩ := hq hx q hqP
      ⟨i₀, fun j hj => (hi₀ j hj).imp_right fun h => ⟨t, ht, htq, h⟩⟩
    blob_above := habove
    inside_below := ?_
    isCut := ?_
    map_mem_null := ?_
    map_mem_null_fixed := ?_
    sub_mem_null := ?_ }, rfl, hm⟩
  · intro P x hx q hqP j hqj
    refine (hmove hx q hqP j hqj).lt (isPart_push (H' j)) fun hs => ?_
    obtain ⟨z, hz⟩ := (hi j).range_eq.superset (hy₀' j).le
    obtain ⟨v, hv⟩ := hs z
    refine hy₀.not_ge (hH.mem_range_push_iff.1 ⟨i j v, ?_⟩)
    rw [← H.push_restrict (hi j).isPL (hi j).injective (hL j), ← hz]
    exact congrArg (i j) hv
  · intro P x hx I hI
    refine ⟨hcut hx I hI, ?_⟩
    -- squeeze in the lowest level
    obtain ⟨j, hj, hjI⟩ : ∃ j, (∀ q ∈ P, ν q < ν (L j) ∨ q ∈ above j) ∧ ∀ k ∈ I, j ≤ k := by
      rcases I.eq_empty_or_nonempty with rfl | h
      · obtain ⟨j, hj⟩ := hex hx
        exact ⟨j, hj, by simp⟩
      · exact ⟨I.min' h, hI _ (I.min'_mem h), fun k hk => I.min'_le k hk⟩
    have h1 := hcut hx (insert j I) fun k hk => (Finset.mem_insert.1 hk).elim
      (fun h => h ▸ hj) (hI k)
    refine SystemOfFields.IsCut.squeeze h1 (mem_map_names (by simp)) (hsq' hx j) fun _ h => ?_
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.1 h
    rcases Finset.mem_union.1 hq' with hr | hq'
    · exact .inl ⟨mem_map_names (Finset.mem_union_left _ hr), (hΨ q' hr j).not_gt⟩
    rcases Finset.mem_union.1 hq' with hq' | hq'
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hq'
      exact .inl ⟨mem_map_names (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem L (Finset.mem_insert_of_mem hk)))), (hmono j k (hjI k hk)).not_gt⟩
    · obtain ⟨q, hqP, rfl⟩ := Finset.mem_image.1 hq'
      have hq₁ := mem_map_names (ν := ν)
        (Finset.mem_union_right Ψ (Finset.mem_union_right ((insert j I).image L) hqP))
      by_cases hqj : ν q < ν (L j)
      · exact .inr ⟨ν q, hq₁, hmove hx q hqP j hqj⟩
      · rw [habove hx q hqP j ((hj q hqP).resolve_left hqj)]
        exact .inl ⟨hq₁, hqj⟩
  · intro P v hv q hqP h
    by_cases h0 : v = 0
    · rw [h0, mapDomain_zero]
      exact zero_mem _
    obtain ⟨x, hx⟩ := support_nonempty_iff.2 h0
    obtain ⟨j, hj⟩ := hex (hv x hx)
    have hv' : ∀ x ∈ v.support, (blobCuts U ν).IsCut {L j, q} x ∧
        S.IsSqueezedOn (ν (L j)).map (H' j) x (g x) := fun x hx =>
      ⟨(blobCuts U ν).isCut_mono (Finset.insert_subset (by simp) (by simp [hqP]))
        (hcut' (hv x hx) j hj), hsq' (hv x hx) j⟩
    by_cases hqj : ν q < ν (L j)
    · exact mapDomain_mem_null_of_isMoved U (mem_map_names (Finset.mem_insert_self _ {q}))
        (mem_map_names (by simp)) (hmove (hv x hx) q hqP j hqj) hv' h
    · have hq₁ := (hj q hqP).resolve_left hqj
      rw [habove (hv x hx) q hqP j hq₁]
      exact mapDomain_mem_null_of_disjoint U (hnot q j hq₁) hqj
        (fun h => (hq (hv x hx) q hqP).1 ⟨j, h⟩) hv' h
  · intro P v hv r hr h
    by_cases h0 : v = 0
    · rw [h0, mapDomain_zero]
      exact zero_mem _
    obtain ⟨x, hx⟩ := support_nonempty_iff.2 h0
    obtain ⟨j, hj⟩ := hex (hv x hx)
    exact mapDomain_mem_null_of_lt U (hΨ r hr j) (fun x hx =>
      ⟨(blobCuts U ν).isCut_mono (Finset.insert_subset (by simp) (by simp [hr]))
        (hcut' (hv x hx) j hj), hsq' (hv x hx) j⟩) h
  · intro P x hx j hj
    exact single_sub_single_mem_null U ((isCut_singleton U).1 ((blobCuts U ν).isCut_mono
      (by simp) (hcut' hx j hj))) (hsq' hx j)

/-- **Squeezing small blobs.** The configurations and fields of a finite set `Q` consist of at most
`e` blobs in the part `D`, each of which crosses levels of at most one of the sets `J j`.  Then
there are levels with values in these sets such that squeezing on `D` satisfies the laws of
`Cuts.Levels`. -/
theorem exists_levels_of_small {p : D → X} (hp : IsPart p) {f : D → ℝ}
    (hf : PL.IsPLMap 𝓘(ℝ, ℝ) f) {H : HalfBicollar D} {β β' : ℝ} (hH : H.IsAbove f β β')
    (hβ : ∃ y, f y < β) {e : ℕ} {J : Fin (e + 1) → Set ℝ} (hJ : ∀ j, ¬IsMeagre (J j))
    (hlt : ∀ i j, i < j → ∀ t ∈ J i, ∀ t' ∈ J j, t ≤ t')
    (hJβ : ∀ j, ∀ t ∈ J j, β' ≤ t ∧ t ∈ range f) {Ψ : Finset γ} {S₀ : Set (S.Field X)} {A : Set γ}
    (hball : ∀ j, ∀ t ∈ J j, ∃ (q : γ) (i : (ν q).ball → D), IsPiece i {y | f y ≤ t} ∧ IsPart i ∧
      p ∘ i = (ν q).map ∧ q ∈ A ∧ ∀ r ∈ Ψ, ν q < ν r) {g : S.Field X → S.Field X}
    {Q : Finset (Finset γ × S.Field X)} (hQ : ∀ a ∈ Q, a.1.card ≤ e ∧
      S.IsSqueezedOn p H a.2 (g a.2) ∧ g a.2 ∈ S₀ ∧
      (∀ q ∈ a.1, q ∈ A ∧ ∀ q', IsMoved p H.push (ν q) (ν q') → q' ∈ A) ∧
      ∃ (M : Manifold (n + 1)) (s : GluingSequence M D) (d : S.Field D) (m : S.Field M),
        S.Splits s d m ∧ (∀ q ∈ a.1, ∃ t : (ν q).ball → D, s.HasPart t ∧ p ∘ t = (ν q).map ∧
          ∃ i₀, ∀ j ≠ i₀, ∀ u ∈ J j, (∀ y, f (t y) ≤ u) ∨ ∀ y, u ≤ f (t y)) ∧
        ∀ (M' : Manifold (n + 1)) (s' : GluingSequence M' D) (m' : S.Field M'), S.Splits s' d m' →
          ∀ P : Finset γ, (∀ q ∈ P, ∃ t : (ν q).ball → D, s'.HasPart t ∧ p ∘ t = (ν q).map) →
            (blobCuts U ν).IsCut (Ψ ∪ P) a.2) :
    ∃ (G : Finset γ → S.Field X → Prop) (M : (blobCuts U ν).Levels S₀ Ψ A G e),
      (∀ a ∈ Q, G a.1 a.2) ∧ M.field = g ∧ ∀ {P x}, G P x → (∃ P₀, (P₀, x) ∈ Q ∧ P ⊆ P₀) ∧
        ∀ q ∈ P, IsMoved p H.push (ν q) (ν (M.blob q)) := by
  choose M s d m hs ht hins using fun a : Q => (hQ a a.2).2.2.2.2
  choose t ht htq i₀ hi₀ using ht
  choose L i hi hip hiL hLA hLΨ using hball
  -- the exceptional levels
  choose T₁ hT₁ h₁ using fun a : Q => (hQ a a.2).2.1.exists_isMeagre hf hH
  choose T₂ hT₂ h₂ using fun (a : Q) q (hq : q ∈ a.1.1) =>
    exists_finite_isPart_lift (p := t a q hq) ⟨_, _, ht a q hq⟩ hf
  choose T₃ hT₃ h₃ using fun j t (h : t ∈ J j) => exists_finite_isPart_lift (hip j t h) hf
  have hN : IsMeagre (⋃ a : Q, T₁ a ∪ ⋃ (q) (h : q ∈ a.1.1),
      (T₂ a q h ∪ {v | IsLUB (range (f ∘ t a q h)) v})) :=
    isMeagre_iUnion fun a => (hT₁ a).union (a.1.1.finite_toSet.biUnion' fun q h =>
      (hT₂ a q h).union (Set.Subsingleton.finite fun v hv v' hv' => hv.unique hv')).isMeagre
  obtain ⟨u, hu, hu', h⟩ := exists_splits_levels S hf hs hN
    (N' := fun t => ⋃ (j) (h : t ∈ J j), T₃ j t h)
    (fun t => (finite_iUnion fun j => finite_iUnion fun h => hT₃ j t h).isMeagre) hJ hlt
  have hu₁ (a : Q) (j) : u j ∉ T₁ a := fun h => (hu j).2 (mem_iUnion.2 ⟨a, .inl h⟩)
  have hu₂ (a : Q) (j) (q) (hq : q ∈ a.1.1) : u j ∉ T₂ a q hq := fun h =>
    (hu j).2 (mem_iUnion.2 ⟨a, .inr (mem_iUnion₂.2 ⟨q, hq, .inl h⟩)⟩)
  have hu₃ (a : Q) (j) (q) (hq : q ∈ a.1.1) : ¬IsLUB (range (f ∘ t a q hq)) (u j) := fun h =>
    (hu j).2 (mem_iUnion.2 ⟨a, .inr (mem_iUnion₂.2 ⟨q, hq, .inr h⟩)⟩)
  let L' (j) := L j (u j) (hu j).1
  let i' (j) : (ν (L' j)).ball → D := i j (u j) (hu j).1
  have hi' (j) : IsPiece (i' j) {y | f y ≤ u j} := hi j _ (hu j).1
  have hiL' (j) : p ∘ i' j = (ν (L' j)).map := hiL j _ (hu j).1
  have huniq (a : Q) (q) (hq : q ∈ a.1.1) {t' : (ν q).ball → D} (ht' : IsPart t')
      (h : p ∘ t' = (ν q).map) : t a q hq = t' :=
    (hp.eq_of_comp_eq ht' (IsPart.isPL ⟨_, _, ht a q hq⟩).continuous
      (h.trans (htq a q hq).symm)).symm
  have hL' (a : Q) (q) (hq : q ∈ a.1.1) : q ∉ range L' := by
    rintro ⟨j, rfl⟩
    refine hu₃ a j _ hq ?_
    rw [huniq a _ hq (hip j _ (hu j).1) (hiL' j)]
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact (hi' j).range_eq.subset (mem_range_self y)
    · obtain ⟨y, hy⟩ := (hJβ j _ (hu j).1).2
      obtain ⟨z, rfl⟩ := (hi' j).range_eq.superset hy.le
      exact hy ▸ hb ⟨z, rfl⟩
  have hmono (j k) (hjk : j ≤ k) : ν (L' j) ≤ ν (L' k) := by
    obtain rfl | hjk := hjk.eq_or_lt
    · exact le_rfl
    obtain ⟨s, hs, hsi⟩ := h₃ j _ (hu j).1 (u k)
      (fun h => hu' j k hjk (mem_iUnion₂.2 ⟨j, (hu j).1, h⟩)) (fun y =>
        ((hi' j).range_eq.subset (mem_range_self y)).trans (hlt j k hjk _ (hu j).1 _ (hu k).1))
          _ _ (hi' k)
    exact ⟨s, hs, (congrArg (· ∘ s) (hiL' k).symm).trans
      ((congrArg (p ∘ ·) hsi).trans (hiL' j))⟩
  -- blobs on either side of a level
  have hside (a : Q) (q) (hq : q ∈ a.1.1) (j) (h : ∀ y, f (t a q hq y) ≤ u j) :
      ν q < ν (L' j) := by
    obtain ⟨s, hs, hsi⟩ := h₂ a q hq _ (hu₂ a j q hq) h _ _ (hi' j)
    exact lt_of_le_of_ne ⟨s, hs, (congrArg (· ∘ s) (hiL' j).symm).trans
      ((congrArg (p ∘ ·) hsi).trans (htq a q hq))⟩ fun h => hL' a q hq ⟨j, ν.injective h.symm⟩
  have hside' (a : Q) (q) (hq : q ∈ a.1.1) (j) (h : ν q < ν (L' j) ∨ ∃ t' : (ν q).ball → D,
      IsPart t' ∧ p ∘ t' = (ν q).map ∧ ∀ y, u j ≤ f (t' y)) :
      (∀ y, f (t a q hq y) ≤ u j) ∨ ∀ y, u j ≤ f (t a q hq y) := by
    rcases h with h | ⟨t', ht', htq', h⟩
    · obtain ⟨s, hs, hsq⟩ := h.le
      rw [huniq a q hq ((hip j _ (hu j).1).comp hs) ((congrArg (· ∘ s) (hiL' j)).trans hsq)]
      exact .inl fun y => (hi' j).range_eq.subset (mem_range_self (s y))
    · exact .inr (huniq a q hq ht' htq' ▸ h)
  obtain ⟨M', hMg, hMb⟩ := exists_levels U hp hH hβ (u := u) (fun j => (hJβ j _ (hu j).1).1)
    hi' hiL' hmono (fun r hr j => hLΨ j _ (hu j).1 r hr) (S₀ := S₀) (A := A)
    (fun j => hLA j _ (hu j).1) (g := g) (G := fun P x => ∃ P₀, (P₀, x) ∈ Q ∧ P ⊆ P₀)
    (fun ⟨P₀, ha, hP⟩ c _ => ⟨P₀, ha, (Finset.erase_subset c _).trans hP⟩)
    (fun ⟨P₀, ha, hP⟩ => (Finset.card_le_card hP).trans (hQ _ ha).1)
    (fun ⟨P₀, ha, hP⟩ => (hQ _ ha).2.2.1) (fun ⟨P₀, ha, hP⟩ q hq => (hQ _ ha).2.2.2.1 q (hP hq))
    (fun ⟨P₀, ha, hP⟩ q hq => ⟨hL' ⟨_, ha⟩ q (hP hq), t ⟨_, ha⟩ q (hP hq),
      ⟨_, _, ht ⟨_, ha⟩ q (hP hq)⟩, htq ⟨_, ha⟩ q (hP hq), i₀ ⟨_, ha⟩ q (hP hq), fun j hj =>
        (hi₀ ⟨_, ha⟩ q (hP hq) j hj (u j) (hu j).1).imp_left (hside ⟨_, ha⟩ q (hP hq) j)⟩)
    (fun {P x} ⟨P₀, ha, hP⟩ I hI => by
      obtain ⟨M', s', m', hs', hL₁, hp₁⟩ := h ⟨_, ha⟩ I
      refine hins ⟨_, ha⟩ M' s' m' hs' _ fun q hq => ?_
      rcases Finset.mem_union.1 hq with hq | hq
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
        exact ⟨i' j, hL₁ j hj _ _ (hi' j), hiL' j⟩
      · exact ⟨_, hp₁ _ _ (ht ⟨_, ha⟩ q (hP hq)) fun j hj =>
          hside' ⟨_, ha⟩ q (hP hq) j (hI j hj q hq), htq ⟨_, ha⟩ q (hP hq)⟩)
    (fun ⟨P₀, ha, hP⟩ j hj => h₁ ⟨_, ha⟩ _ (hu₁ ⟨_, ha⟩ j) (hJβ j _ (hu j).1).1 _ _ (hi' j) hj)
  exact ⟨_, M', fun a ha => ⟨a.1, ha, subset_rfl⟩, hMg, fun hx => ⟨hx, hMb hx⟩⟩

end FurtherProofs.BlobGluing
