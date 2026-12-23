import Canon.Lemmas.FurtherProofs.BlobGluing.BlobCuts
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.SqueezedParts
import Canon.Lemmas.StatementNotions.PLBlobs.Push

/-!
# Squeezing fields on a blob

Let a field split along a configuration of blobs.  Squeezing its restriction to one of the blobs
gives a field that splits along the pushed configuration.  Two fields agree outside a blob if and
only if the squeezed fields agree outside the pushed one.

## Main results

* `PLBlob.SystemOfFields.IsCut.exchange_inside`: a configuration can be changed inside a blob.
* `PLBlob.SystemOfFields.IsCut.squeeze`: squeezing a configuration.
* `PLBlob.SystemOfFields.SameOutside.squeeze`, `PLBlob.SystemOfFields.SameOutside.of_squeeze`:
  squeezing fields that agree outside a blob.
-/

open Set Function PLTopology FurtherProofs.BlobGluing

namespace PLBlob

variable {n k : ℕ} {S : SystemOfFields n}

/-- If a field splits along a gluing decomposition, then the squeezed field splits along the pushed
one. -/
theorem exists_splits_of_isSqueezed {A D : Manifold (k + 1)} {H : HalfBicollar D}
    {d d' : S.Field D} (h : H.IsSqueezed S d d') {s : GluingSequence A D} {a : S.Field A}
    (hs : S.Splits s d a) : ∃ (A' : Manifold (k + 1)) (s' : GluingSequence A' D) (a' : S.Field A'),
      S.Splits s' d' a' ∧
        ∀ {P : Manifold (k + 1)} (q : P → D), s.HasPart q → s'.HasPart (H.push ∘ q) := by
  obtain ⟨y, e, -, -, hd, he⟩ := h
  let C := H.collaringHomeo
  have h1 : C.glue.proj ∘ C.inl = H.push := H.collaringHomeo_proj_inl
  have h2 : C.glue.proj ∘ C.inr = H.collar := H.collaringHomeo_proj_inr
  obtain ⟨z, hz, hz'⟩ := S.exists_sum C.isSum d e
  obtain ⟨M, i', j', h', -, -, -, hs', -, hS⟩ :=
    exists_refinement s C.isSum (.glue C.glue (.homeo (.refl _)))
  obtain ⟨m, hm, -⟩ := hS S (w := d') (m := z) ⟨d', S.restricts_id d',
    S.restricts_sum C.isSum hz hz' (h1 ▸ hd) (h2 ▸ he)⟩ hz hs
  exact ⟨M, h', m, hm, fun q hq => h1 ▸ hs' q hq⟩

namespace SystemOfFields

variable {X : Manifold (k + 1)} {Q : Finset (Blob X)} {b q q' : Blob X} {x x' y y' : S.Field X}
  {H : HalfBicollar b.ball}

theorem IsCut.isSqueezedOn (hx : S.IsCut Q x) (hb : b ∈ Q) {d : S.Field b.ball}
    (h : H.IsSqueezed S (S.restrict b x) d) (hbd : S.bd (S.restrict b x) = S.bd d) :
    S.IsSqueezedOn b.map H x (S.replace b d x) := by
  have hx' := hx.mono (Finset.singleton_subset_iff.2 hb)
  have h1 := (hx'.replace (minimal_singleton b) d).restricts (Finset.mem_singleton_self b)
  rw [hx'.restrict_replace_self (minimal_singleton b) hbd] at h1
  exact ⟨hx'.sameOutside_replace (minimal_singleton b) d, _, d, hx.restricts hb, h1, h⟩

/-- The restriction of a field to a blob of a configuration splits along the smaller blobs. -/
theorem IsCut.exists_splits_restrict (hQ : S.IsCut Q x) (hb : b ∈ Q) {d : S.Field b.ball}
    (hd : S.Restricts b.map x d) :
    ∃ (A : Manifold (k + 1)) (s : GluingSequence A b.ball) (a : S.Field A), S.Splits s d a ∧
      ∀ q ∈ Q, ∀ t : q.ball → b.ball, IsPart t → b.map ∘ t = q.map → s.HasPart t := by
  obtain ⟨M, s, m, hm, hQ⟩ := hQ
  obtain ⟨c⟩ := exists_coarsening (hQ b hb)
  obtain ⟨m₁, d₁, a, r, hm₁, hd₁, -, ha, -, -⟩ := c.splits S hm
  obtain rfl := S.restricts_unique (c.rest_comp_i ▸ S.restricts_comp hm₁.restricts_proj hd₁) hd
  refine ⟨_, c.first, a, ha, fun q hq t ht htq => ?_⟩
  obtain ⟨t', ht', htq'⟩ | hq := c.parts q.map (hQ q hq)
  · obtain rfl : t = t' := b.isPart_map.eq_of_comp_eq ht (IsPart.isPL ⟨_, _, ht'⟩).continuous
      (htq.trans htq'.symm)
    exact ht'
  · have hqb : q ≤ b := ⟨t, ht, htq⟩
    obtain rfl : q = b := by
      obtain ⟨c'⟩ := exists_coarsening hq
      obtain ⟨R', d, d', hd, hdi⟩ | hr := c'.exists_lift_or_subset c.isSum
      · exact hqb.antisymm (c'.le_of_comp_eq c.rest_comp_i hd hdi)
      · exact absurd (c.rest_comp_i ▸ hr) (Blob.not_subset_closure (.inr hqb))
    exact q.isPart_map.eq_id ht.isPL.continuous htq ▸ c.first.hasPart_id

/-- A configuration can be changed inside one of its blobs. -/
theorem IsCut.exchange_inside (hQ : S.IsCut Q x) (hb : b ∈ Q) {d : S.Field b.ball}
    (hd : S.Restricts b.map x d) {A : Manifold (k + 1)} {s : GluingSequence A b.ball}
    {a : S.Field A} (hs : S.Splits s d a) {R : Finset (Blob X)}
    (hR : ∀ q ∈ R, (q ∈ Q ∧ ¬q < b) ∨ ∃ t, s.HasPart t ∧ b.map ∘ t = q.map) : S.IsCut R x := by
  obtain ⟨M, h, m, hm, hQ⟩ := hQ
  obtain ⟨c⟩ := exists_coarsening (hQ b hb)
  obtain ⟨m₁, d₁, -, -, hm₁, hd₁, -⟩ := c.splits S hm
  obtain rfl := S.restricts_unique (c.rest_comp_i ▸ S.restricts_comp hm₁.restricts_proj hd₁) hd
  obtain ⟨M', i', j', h', -, -, -, hsub, hh, hS⟩ := exists_refinement s c.isSum c.rest
  obtain ⟨m', hm', -⟩ := hS S hm₁ hd₁ hs
  refine ⟨M', h', m', hm', fun q hq => ?_⟩
  rcases hR q hq with ⟨hq, hqb⟩ | ⟨t, ht, htq⟩
  · rcases eq_or_ne q b with rfl | hne
    · exact hh _ (.first c.isSum c.rest_comp_i)
    obtain ⟨t, ht, htq⟩ | hq := c.parts q.map (hQ q hq)
    · exact absurd (lt_of_le_of_ne (show q ≤ b from ⟨t, ⟨_, _, ht⟩, htq⟩) hne) hqb
    · exact hh _ hq
  · have := hsub t ht
    rwa [← comp_assoc, c.rest_comp_i, htq] at this

/-- **Squeezing a configuration.** If a field splits along a configuration, then the field that is
squeezed on a blob `b` of the configuration splits along the pushed blobs inside `b`, the blob `b`
and the blobs that do not lie inside `b`. -/
theorem IsCut.squeeze (hQ : S.IsCut Q x) (hb : b ∈ Q) (h : S.IsSqueezedOn b.map H x x')
    {R : Finset (Blob X)}
    (hR : ∀ q' ∈ R, (q' ∈ Q ∧ ¬q' < b) ∨ ∃ q ∈ Q, IsMoved b.map H.push q q') : S.IsCut R x' := by
  classical
  obtain ⟨hxx, d, d', hd, hd', h⟩ := h
  obtain ⟨A, s, a, ha, hs⟩ := hQ.exists_splits_restrict hb hd
  obtain ⟨A', s', a', ha', hs'⟩ := exists_splits_of_isSqueezed h ha
  have hmin : Minimal (· ∈ Q.filter fun q => ¬q < b) b := ⟨Finset.mem_filter.2 ⟨hb, lt_irrefl b⟩,
    fun q hq hqb => not_lt_iff_le_imp_ge.1 (Finset.mem_filter.1 hq).2 hqb⟩
  have hP := (hQ.mono (Finset.filter_subset (fun q => ¬q < b) Q)).replace hmin d'
  rw [replace_eq hxx hd'] at hP
  refine hP.exchange_inside hmin.1 hd' ha' fun q' hq' => (hR q' hq').imp
    (fun h => ⟨Finset.mem_filter.2 h, h.2⟩) fun ⟨q, hq, t, e, ht, htq, hq'⟩ => ?_
  exact ⟨H.push ∘ t ∘ e, hasPart_comp_homeo (hs' t (hs q hq t ht htq)) e, hq'⟩

/-- The restriction of a squeezed field to a pushed blob. -/
theorem IsSqueezedOn.restricts (h : S.IsSqueezedOn b.map H x x') {t : q.ball → b.ball}
    (ht : IsPL t) (htq : b.map ∘ t = q.map) {e : q'.ball.Homeo q.ball}
    (hq' : b.map ∘ H.push ∘ t ∘ e = q'.map) {r : S.Field q.ball} (hr : S.Restricts q.map x r) :
    S.Restricts q'.map x' (S.map e.symm r) := by
  obtain ⟨-, d, d', hd, hd', -, -, -, -, hp, -⟩ := h
  exact hq' ▸ S.restricts_comp hd' (S.restricts_comp hp (S.restricts_comp
    (S.restricts_of_comp ht hd (htq ▸ hr)) (S.restricts_map_symm e.symm r)))

/-- Fields that agree outside a blob `q` inside `b` agree outside the pushed blob after
squeezing. -/
theorem SameOutside.squeeze (h : S.SameOutside q.map x y) (hx : S.IsCut Q x) (hb : b ∈ Q)
    (hq : q ∈ Q) (hx' : S.IsSqueezedOn b.map H x x') (hy' : S.IsSqueezedOn b.map H y y')
    (hqq : IsMoved b.map H.push q q') : S.SameOutside q'.map x' y' := by
  obtain ⟨t, e, ht, htq, hq'⟩ := hqq
  obtain ⟨hxy, h1⟩ := sameOutside_of_isPart hx hq hb ht htq h
  obtain ⟨hxx, d, d', hd, hd', w, e₁, hw, he₁, hp, hc⟩ := hx'
  obtain ⟨hyy, c, c', hcy, hcy', w', e₂, hw', he₂, hp', hc'⟩ := hy'
  -- the product fields in the free collar
  have hdc := hxy.bd_eq_restrict hd hcy
  have hbase := H.isCover.isPL_seam_left
  rw [S.restricts_incl_comp_iff hbase, hdc, ← S.restricts_incl_comp_iff hbase] at hw
  obtain rfl := S.restricts_unique hw hw'
  obtain rfl := S.restricts_unique he₁ he₂
  have h2 := (sameOutside_of_isCover H.isCover hdc hp hp' hc hc').comp hp hp'
    ((h1 hd hcy).comp_homeo e)
  exact hq' ▸ ((hxx.symm.trans hxy).trans hyy).comp hd' hcy' h2

/-- Fields agree outside a blob `q` inside `b` if they agree outside the pushed blob after
squeezing. -/
theorem SameOutside.of_squeeze (h : S.SameOutside q'.map x' y') (hx : S.IsCut Q x)
    (hy : S.IsCut Q y) (hb : b ∈ Q) (hq : q ∈ Q) (hx' : S.IsSqueezedOn b.map H x x')
    (hy' : S.IsSqueezedOn b.map H y y') (hqq : IsMoved b.map H.push q q') :
    S.SameOutside q.map x y := by
  classical
  obtain ⟨t, e, ht, htq, hq'⟩ := id hqq
  -- the image of `b`
  obtain ⟨b', e', hb'⟩ := Blob.exists_of_isPart b.isBall_ball (b.isPart_map.comp (isPart_push H))
  have hcut : S.IsCut {q', b', b} x' := hx.squeeze hb hx' fun p hp => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    obtain rfl | rfl | rfl := hp
    exacts [.inr ⟨q, hq, hqq⟩, .inr ⟨b, hb, id, e', isPart_id _, rfl, hb'⟩, .inl ⟨hb, lt_irrefl _⟩]
  have hte : IsPart (t ∘ e) := ht.comp (GluingSequence.homeo e).isPart_proj
  have hxy := (hx'.1.trans (sameOutside_of_le hcut (by simp) (b := b) (by simp)
    ⟨H.push ∘ t ∘ e, (isPart_push H).comp hte, hq'⟩ h)).trans hy'.1.symm
  have hd := hx.restricts hb
  have hc := hy.restricts hb
  -- the squeezed fields on the image of `b`
  have h1 := (sameOutside_of_isPart hcut (by simp) (b := b') (by simp) (t := e'.symm ∘ t ∘ e)
    ((GluingSequence.homeo e'.symm).isPart_proj.comp hte) (by
      rw [← hb', ← hq']
      exact funext fun y => congrArg (fun z => b.map (H.push z)) (e'.apply_symm_apply _)) h).2
    (hx'.restricts isPL_id rfl hb' hd) (hy'.restricts isPL_id rfl hb' hc)
  have hd' := S.restricts_map_symm e'.symm (S.restrict b x)
  have hc' := S.restricts_map_symm e'.symm (S.restrict b y)
  have h2 := (Splits.sameOutside (h := .homeo e') hd' hc' (by
    rw [S.bd_map, S.bd_map, hxy.bd_eq_restrict hd hc])).comp hd' hc' h1
  have h3 : (e' ∘ e'.symm ∘ t ∘ e) ∘ e.symm = t := funext fun y =>
    (e'.apply_symm_apply _).trans (congrArg t (e.apply_symm_apply y))
  exact htq ▸ hxy.comp hd hc (h3 ▸ h2.comp_homeo e.symm)

end SystemOfFields

end PLBlob
