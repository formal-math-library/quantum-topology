import Canon.Lemmas.FurtherProofs.BlobAction.BlobRegions
import Canon.Lemmas.FurtherProofs.PLTopology.PolytopeParts
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.SqueezedBlobs

/-!
# Squeezing regions

Squeezing fields on a blob `T` commutes with changes inside other blobs.  So the regions inside a
region with the blob `T` can be squeezed inside `T`, monotonically.

## Main definitions

* `PLBlob.Region.IsSqueezedAt r r' T H`: the region `r'` is the region `r` squeezed inside `T`.

## Main results

* `PLBlob.SystemOfFields.IsChange.squeeze`: squeezing fields that agree outside a configuration.
* `PLBlob.Region.exists_squeeze`: squeezing a region at one of its blobs.
* `PLBlob.Region.IsSqueezedAt.mono`: squeezing regions is monotone.
-/

open Set PLBlob PLTopology FurtherProofs.BlobGluing

namespace PLTopology.HalfBicollar

variable {n k : ℕ} {S : SystemOfFields n} {M : Manifold (k + 1)} {H : HalfBicollar M}

/-- If a field can be squeezed, then so can every field with the same boundary value. -/
theorem IsSqueezed.exists_of_bd_eq {x x' y : S.Field M} (h : H.IsSqueezed S x x')
    (hb : S.bd x = S.bd y) : ∃ y', H.IsSqueezed S y y' ∧ S.bd x' = S.bd y' := by
  obtain ⟨s, e, hs, he, hx, hxe⟩ := h
  let C := H.collaringHomeo
  have hbase := H.isCover.isPL_seam_left
  have h1 : C.glue.proj ∘ C.inl = H.push := H.collaringHomeo_proj_inl
  have h2 : C.glue.proj ∘ C.inr = H.collar := H.collaringHomeo_proj_inr
  obtain ⟨z, hz, hz'⟩ := S.exists_sum C.isSum x e
  obtain ⟨w, hw, hw'⟩ := S.exists_sum C.isSum y e
  obtain ⟨y', ⟨_, hy, hy'⟩, hbd⟩ := S.exists_splits (.glue C.glue (.homeo (.refl _)))
    ⟨x', S.restricts_id x', S.restricts_sum C.isSum hz hz' (h1 ▸ hx) (h2 ▸ hxe)⟩
    (S.bd_eq_of_summands C.isSum hz hw hz' hw' hb rfl)
  obtain rfl := S.restricts_unique (S.restricts_id y') hy
  rw [S.restricts_incl_comp_iff hbase, hb, ← S.restricts_incl_comp_iff hbase] at hs
  exact ⟨y', ⟨s, e, hs, he, h1 ▸ S.restricts_comp hy' hw, h2 ▸ S.restricts_comp hy' hw'⟩, hbd⟩

end PLTopology.HalfBicollar

namespace PLBlob.SystemOfFields

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)} {Q V V' : Finset (Blob X)}
  {a b b' : Blob X} {x x' x'' y y' : S.Field X} {H : HalfBicollar b.ball}

/-- Squeezing on a blob is a partial map. -/
theorem IsSqueezedOn.unique (h : S.IsSqueezedOn b.map H x x') (h' : S.IsSqueezedOn b.map H x x'') :
    x' = x'' := by
  obtain ⟨h1, d, d', hd, hd', h⟩ := h
  obtain ⟨h2, c, c', hc, hc', h'⟩ := h'
  obtain rfl := S.restricts_unique hd hc
  obtain rfl := h.unique h'
  exact h1.eq h2 hd' hc'

/-- If a field can be squeezed on a blob, then so can every field with the same boundary value on
the blob. -/
theorem IsSqueezedOn.exists_of_bd_eq (h : S.IsSqueezedOn b.map H x x')
    (hy : S.IsCut Q y) (hb : b ∈ Q) (hbd : S.bd (S.restrict b x) = S.bd (S.restrict b y)) :
    ∃ y', S.IsSqueezedOn b.map H y y' := by
  obtain ⟨hxx, d, d', hd, hd', h⟩ := h
  rw [restrict_eq hd] at hbd
  obtain ⟨c', hc, hc'⟩ := h.exists_of_bd_eq hbd
  exact ⟨_, hy.isSqueezedOn hb hc (by rw [← hbd, hxx.bd_eq_restrict hd hd', hc'])⟩

/-- Squeezing on a blob commutes with changes on another one. -/
theorem IsSqueezedOn.replace (h : S.IsSqueezedOn b.map H x x') (hx : S.IsCut Q x)
    (ha : Minimal (· ∈ Q) a) (hb : Minimal (· ∈ Q) b) (hab : a ≠ b) (e : S.Field a.ball) :
    S.IsSqueezedOn b.map H (S.replace a e x) (S.replace a e x') := by
  obtain ⟨hxx, d, d', hd, hd', h⟩ := h
  rw [← replace_eq hxx hd', hx.replace_comm ha hb hab]
  have hdd := hxx.bd_eq_restrict hd hd'
  obtain rfl := restrict_eq hd
  have h1 := hx.restrict_replace ha hb.1 (fun h => hab (hb.eq_of_le ha.1 h)) e
  exact (hx.replace ha e).isSqueezedOn hb.1 (h1 ▸ h) (h1 ▸ hdd)

/-- Squeezing on a blob after a change on this blob. -/
theorem IsSqueezedOn.replace_self (h : S.IsSqueezedOn b.map H x x') (hx : S.IsCut {b} x)
    {e : b'.ball.Homeo b.ball} (he : b.map ∘ H.push ∘ e = b'.map) {c : S.Field b'.ball}
    (hc : S.bd (S.restrict b' x') = S.bd c) :
    S.IsSqueezedOn b.map H (S.replace b (S.map e c) x) (S.replace b' c x') := by
  have hb := Finset.mem_singleton_self b
  have hbb : IsMoved b.map H.push b b' := ⟨id, e, isPart_id _, rfl, he⟩
  have hxb := restrict_eq (h.restricts (t := id) isPL_id rfl he (hx.restricts hb))
  have hbd : S.bd (S.restrict b x) = S.bd (S.map e c) := by
    have h1 : S.map e (S.map e.symm (S.restrict b x)) = S.restrict b x :=
      S.restricts_homeo_iff.1 (S.restricts_map_symm e.symm _)
    rw [← h1, ← hxb, S.bd_map, S.bd_map, hc]
  have hy := hx.replace (minimal_singleton b) (S.map e c)
  have hres := hx.restrict_replace_self (minimal_singleton b) hbd
  obtain ⟨y', hy'⟩ := h.exists_of_bd_eq hy hb (hbd.trans (congrArg S.bd hres.symm))
  have h2 := (hx.sameOutside_replace (minimal_singleton b) (S.map e c)).squeeze hx hb hb h hy' hbb
  have h3 := hy'.restricts (t := id) isPL_id rfl he (hy.restricts hb)
  rw [hres, S.restricts_homeo_iff.1 (S.restricts_map_symm e c)] at h3
  rwa [replace_eq h2 h3]

/-- The minimal blobs among two blobs of which the first one is minimal and not contained in the
second one. -/
theorem minimal_pair [DecidableEq (Blob X)] (ha : Minimal (· ∈ Q) a) (hb : b ∈ Q) (hab : ¬a ≤ b) :
    Minimal (· ∈ ({a, b} : Finset (Blob X))) a ∧ Minimal (· ∈ ({a, b} : Finset (Blob X))) b := by
  have hba : ¬b ≤ a := fun h => hab (ha.2 hb h)
  refine ⟨⟨by simp, fun c hc hca => ?_⟩, by simp, fun c hc hcb => ?_⟩ <;>
    rcases Finset.mem_insert.1 hc with rfl | hc
  · exact le_rfl
  · exact absurd (Finset.mem_singleton.1 hc ▸ hca) hba
  · exact absurd hcb hab
  · exact (Finset.mem_singleton.1 hc).ge

/-- **Squeezing changes.** If two fields agree outside the blobs of `V`, then the fields that are
squeezed on a blob agree outside the pushed blobs. -/
theorem IsChange.squeeze (h : S.IsChange V x y) (hx : S.IsCut Q x) (hb : b ∈ Q)
    (hV : ∀ a ∈ V, Minimal (· ∈ Q) a)
    (hV₁ : ∀ a ∈ V, (¬a ≤ b ∧ a ∈ V') ∨ ∃ a' ∈ V', IsMoved b.map H.push a a')
    (hV₂ : ∀ a' ∈ V', (a' ∈ Q ∧ ¬a' < b) ∨ ∃ a ∈ Q, IsMoved b.map H.push a a')
    (hxx : S.IsSqueezedOn b.map H x x') :
    ∃ y', S.IsSqueezedOn b.map H y y' ∧ S.IsChange V' x' y' := by
  classical
  induction h with
  | refl => exact ⟨x', hxx, .refl⟩
  | @tail z y hz hzy ih =>
    obtain ⟨z', hz', hxz⟩ := ih
    obtain ⟨-, a, ha, e, rfl⟩ := hzy
    have hzQ := isCut hz hV hx
    have hcut : S.IsCut V' z' := hzQ.squeeze hb hz' hV₂
    obtain ⟨hab, haV⟩ | ⟨a', ha', haa⟩ := hV₁ a ha
    · obtain ⟨h1, h2⟩ := minimal_pair (hV a ha) hb hab
      have hz₂ := hzQ.mono (P := {a, b}) (Finset.insert_subset (hV a ha).1
        (Finset.singleton_subset_iff.2 hb))
      exact ⟨_, hz'.replace hz₂ h1 h2 (fun h => hab h.le) e, hxz.tail ⟨hcut, a, haV, e, rfl⟩⟩
    · have hy := hzQ.replace (hV a ha) e
      obtain ⟨y', hy'⟩ := hz'.exists_of_bd_eq hy hb (hzQ.bd_restrict_replace (hV a ha) hb e).symm
      have hyy := (hzQ.sameOutside_replace (hV a ha) e).squeeze hzQ hb (hV a ha).1 hz' hy' haa
      have hcut' : S.IsCut V' y' := hy.squeeze hb hy' hV₂
      exact ⟨y', hy', hxz.tail ⟨hcut, a', ha', _, (replace_restrict_eq hcut' ha' hyy).symm⟩⟩

end PLBlob.SystemOfFields

namespace PLBlob

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)}

/-- Images of smaller blobs are smaller. -/
theorem IsMoved.mono {D : Manifold (k + 1)} {p : D → X} (hp : IsPart p) {f : D → D}
    {a a' b b' : Blob X} (ha : IsMoved p f a a') (hb : IsMoved p f b b') (h : a ≤ b) : a' ≤ b' := by
  obtain ⟨t, e, ht, hta, hea⟩ := ha
  obtain ⟨s, g, hs, hsb, hgb⟩ := hb
  obtain ⟨u, hu, hub⟩ := h
  have h1 : s ∘ u = t := hp.eq_of_comp_eq (hs.comp hu) ht.isPL.continuous (by
    rw [hta, ← hub, ← hsb]
    rfl)
  refine ⟨g.symm ∘ u ∘ e, (isPart_homeo g.symm).comp (hu.comp (isPart_homeo e)), ?_⟩
  rw [← hgb, ← hea, ← h1]
  exact funext fun x => congrArg (fun y => p (f (s y))) (g.apply_symm_apply _)

theorem IsMoved.le {a a' T : Blob X} {f : T.ball → T.ball} (h : IsMoved T.map f a a') : a ≤ T :=
  let ⟨t, _, ht, hta, _⟩ := h
  ⟨t, ht, hta⟩

namespace Region

open scoped Classical in
/-- **Squeezing a region** at one of its blobs. -/
theorem exists_squeeze (r : Region S X) {b : Blob X} (hb : b ∈ r.blobs) {H : HalfBicollar b.ball}
    {x' : S.Field X} (h : S.IsSqueezedOn b.map H r.field x') :
    ∃ (r' : Region S X) (b' : Blob X) (e : b'.ball.Homeo b.ball), b.map ∘ H.push ∘ e = b'.map ∧
      r'.blobs = insert b' (r.blobs.erase b) ∧ r'.field = x' ∧ r' ≤ r := by
  obtain ⟨b', e, he⟩ := Blob.exists_of_isPart b.isBall_ball (b.isPart_map.comp (isPart_push H))
  have hbb : b' ≤ b := ⟨H.push ∘ e, (isPart_push H).comp (isPart_homeo e), he⟩
  have hmoved : IsMoved b.map H.push b b' := ⟨id, e, isPart_id _, rfl, he⟩
  have hanti : IsAntichain (· ≤ ·) (insert b' (r.blobs.erase b) : Set (Blob X)) := by
    refine (r.isAntichain.subset fun a ha => Finset.mem_of_mem_erase ha).insert
      (fun a ha _ hab => ?_) fun a ha _ hab => ?_
    · exact Finset.ne_of_mem_erase ha
        (r.isAntichain.eq (Finset.mem_of_mem_erase ha) hb (hab.trans hbb))
    · have ha' := Finset.mem_of_mem_erase ha
      exact Finset.ne_of_mem_erase ha ((r.isCut.le_or_le ha' hb hab hbb).elim
        (r.isAntichain.eq ha' hb) fun h => (r.isAntichain.eq hb ha' h).symm)
  have hcut : S.IsCut (insert b' (r.blobs.erase b) ∪ r.blobs) x' := by
    refine r.isCut.squeeze hb h fun a ha => ?_
    rcases Finset.mem_union.1 ha with ha | ha
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · exact .inr ⟨b, hb, hmoved⟩
      · have ha' := Finset.mem_of_mem_erase ha
        exact .inl ⟨ha', fun h => h.ne (r.isAntichain.eq ha' hb h.le)⟩
    · exact .inl ⟨ha, fun h => h.ne (r.isAntichain.eq ha hb h.le)⟩
  refine ⟨⟨insert b' (r.blobs.erase b), (Finset.coe_insert b' _).symm ▸ hanti, x',
    hcut.mono Finset.subset_union_left⟩, b', e, he, rfl, rfl, fun a ha => ?_, hcut, ?_⟩
  · rcases Finset.mem_insert.1 ha with rfl | ha
    exacts [⟨b, hb, hbb⟩, ⟨a, Finset.mem_of_mem_erase ha, le_rfl⟩]
  · obtain ⟨hxx, d, d', hd, hd', -⟩ := h
    exact .single ⟨hcut.mono Finset.subset_union_right, b, hb, d,
      (SystemOfFields.replace_eq hxx.symm hd).symm⟩

/-- The region `r'` is the region `r` **squeezed** inside the blob `T`: the blobs inside `T` are
pushed, the other ones are kept, and the field is squeezed. -/
structure IsSqueezedAt (r r' : Region S X) (T : Blob X) (H : HalfBicollar T.ball) : Prop where
  exists_isMoved : ∀ a ∈ r.blobs, (¬a ≤ T ∧ a ∈ r'.blobs) ∨
    ∃ a' ∈ r'.blobs, IsMoved T.map H.push a a'
  of_mem : ∀ a' ∈ r'.blobs, (a' ∈ r.blobs ∧ ¬a' ≤ T) ∨ ∃ a ∈ r.blobs, IsMoved T.map H.push a a'
  field : S.IsSqueezedOn T.map H r.field r'.field

/-- **Squeezing regions is monotone** for the regions inside a region with the blob `T`. -/
theorem IsSqueezedAt.mono {r r' s s' v : Region S X} {T : Blob X} {H : HalfBicollar T.ball}
    (hr : r.IsSqueezedAt r' T H) (hs : s.IsSqueezedAt s' T H) (h : r ≤ s) (hv : s ≤ v)
    (hT : T ∈ v.blobs) : r' ≤ s' := by
  classical
  have hcut : S.IsCut (s.blobs ∪ v.blobs ∪ r.blobs) r.field := h.isCut_union hv
  have hTQ : T ∈ s.blobs ∪ v.blobs ∪ r.blobs :=
    Finset.mem_union_left _ (Finset.mem_union_right _ hT)
  have hTs : ∀ a ∈ s.blobs, T ≤ a → a ≤ T := fun a ha hTa => by
    obtain ⟨D, hD, haD⟩ := hv.1 a ha
    exact haD.trans (v.isAntichain.eq hT hD (hTa.trans haD)).ge
  refine ⟨fun a' ha' => ?_, hcut.squeeze hTQ hr.field fun a' ha' => ?_, ?_⟩
  · obtain ⟨ha, haT⟩ | ⟨a, ha, haa⟩ := hr.of_mem a' ha'
    · obtain ⟨d, hd, had⟩ := h.1 a' ha
      obtain ⟨-, hd'⟩ | ⟨d', -, hd'⟩ := hs.exists_isMoved d hd
      exacts [⟨d, hd', had⟩, absurd (had.trans hd'.le) haT]
    · obtain ⟨d, hd, had⟩ := h.1 a ha
      obtain ⟨hdT, -⟩ | ⟨d', hd', hdd⟩ := hs.exists_isMoved d hd
      · obtain ⟨D, hD, hdD⟩ := hv.1 d hd
        refine absurd (hdD.trans_eq ?_) hdT
        exact (v.isCut.le_or_le hD hT (had.trans hdD) haa.le).elim (v.isAntichain.eq hD hT)
          fun h => (v.isAntichain.eq hT hD h).symm
      · exact ⟨d', hd', haa.mono T.isPart_map hdd had⟩
  · rcases Finset.mem_union.1 ha' with ha' | ha'
    · exact (hr.of_mem a' ha').imp
        (fun h => ⟨Finset.mem_union_right _ h.1, fun h' => h.2 h'.le⟩)
        fun ⟨a, ha, haa⟩ => ⟨a, Finset.mem_union_right _ ha, haa⟩
    · exact (hs.of_mem a' ha').imp
        (fun h => ⟨Finset.mem_union_left _ (Finset.mem_union_left _ h.1), fun h' => h.2 h'.le⟩)
        fun ⟨a, ha, haa⟩ => ⟨a, Finset.mem_union_left _ (Finset.mem_union_left _ ha), haa⟩
  · have hV : ∀ a ∈ s.blobs, Minimal (· ∈ insert T s.blobs) a := fun a ha =>
      ⟨Finset.mem_insert_of_mem ha, fun c hc hca => by
        rcases Finset.mem_insert.1 hc with rfl | hc
        exacts [hTs a ha hca, (s.isAntichain.eq hc ha hca).ge]⟩
    obtain ⟨y', hy', hxy⟩ := h.2.2.squeeze (hcut.mono (Finset.insert_subset hTQ fun a ha =>
      Finset.mem_union_left _ (Finset.mem_union_left _ ha))) (Finset.mem_insert_self _ _) hV
      hs.exists_isMoved (fun a' ha' => (hs.of_mem a' ha').imp
        (fun h => ⟨Finset.mem_insert_of_mem h.1, fun h' => h.2 h'.le⟩)
        fun ⟨a, ha, haa⟩ => ⟨a, Finset.mem_insert_of_mem ha, haa⟩) hr.field
    exact hy'.unique hs.field ▸ hxy

end Region

end PLBlob
