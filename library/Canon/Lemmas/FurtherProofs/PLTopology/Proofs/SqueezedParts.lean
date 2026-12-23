import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.FieldLevels
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.SqueezedFields
import Canon.Lemmas.StatementNotions.PLBlobs.Parts

/-!
# Squeezing fields on a part of a manifold

A field can be squeezed on a part of a manifold that has a half bicollar.  Squeezing is local: if
nothing above the level `γ` is moved, then a field that is squeezed on a part is also squeezed on
the part below a generic level above `γ`.

## Main definitions

* `PLBlob.IsMoved p f q q'`: the blob `q'` is the image of `q` under a self-map of a part.
* `PLBlob.SystemOfFields.IsSqueezedOn p H x x'`: the field `x'` is the field `x` squeezed on a part.

## Main results

* `PLBlob.SystemOfFields.sameOutside_of_isCover`: fields that agree outside a part.
* `PLBlob.SystemOfFields.IsSqueezedOn.exists_isMeagre`: squeezing is local.
-/

open Set Function PLTopology
open scoped Manifold

namespace PLBlob

variable {n k : ℕ} {S : SystemOfFields n}

/-- The last stage of a gluing decomposition. -/
theorem GluingSequence.hasPart_id {M W : Manifold k} (h : GluingSequence M W) : h.HasPart id := by
  induction h with
  | homeo e =>
    obtain ⟨R, j, hj⟩ := Manifold.exists_isSum e.symm.isPL (EquivLike.injective e.symm)
      (by rw [(EquivLike.surjective e.symm).range_eq]; exact isClopen_univ)
    exact .first hj (funext e.apply_symm_apply)
  | glue g h ih => exact .inr ih

theorem isPart_push {D : Manifold (k + 1)} (H : HalfBicollar D) : IsPart H.push :=
  ⟨_, .glue H.collaringHomeo.glue (.homeo (.refl _)),
    .first H.collaringHomeo.isSum H.collaringHomeo_proj_inl⟩

variable {D L X : Manifold (k + 1)} {p : D → X}

/-- The blob `q'` is the image of the blob `q`, which lies in the part `D`, under the map `f` of `D`
to itself. -/
def IsMoved (p : D → X) (f : D → D) (q q' : Blob X) : Prop :=
  ∃ (t : q.ball → D) (e : q'.ball.Homeo q.ball), IsPart t ∧ p ∘ t = q.map ∧ p ∘ f ∘ t ∘ e = q'.map

/-- A part of a blob that is not the whole blob is a smaller blob. -/
theorem Blob.lt_of_not_surjective {a b : Blob X} {t : a.ball → b.ball} (ht : IsPart t)
    (h : b.map ∘ t = a.map) (hs : ¬Surjective t) : a < b :=
  lt_of_le_of_ne ⟨t, ht, h⟩ <| by
    rintro rfl
    exact hs (a.isPart_map.eq_id ht.isPL.continuous h ▸ surjective_id)

/-- The image of a blob under a map of `b` that is not surjective is smaller than `b`. -/
theorem IsMoved.lt {b q q' : Blob X} {f : b.ball → b.ball} (h : IsMoved b.map f q q')
    (hf : IsPart f) (hs : ¬Surjective f) : q' < b := by
  obtain ⟨t, e, ⟨M, s, ht⟩, -, hq'⟩ := h
  exact Blob.lt_of_not_surjective (hf.comp ⟨M, s, hasPart_comp_homeo ht e⟩) hq' (mt .of_comp hs)

/-- Moving a blob in a part amounts to moving it in a smaller part. -/
theorem IsMoved.of_comp (hp : IsPart p) {f : D → D} {q q' : Blob X}
    (h : IsMoved p f q q') {i : L → D} {g : L → L} (hig : i ∘ g = f ∘ i) {t : q.ball → L}
    (ht : IsPart t) (hi : Continuous i) (htq : (p ∘ i) ∘ t = q.map) : IsMoved (p ∘ i) g q q' := by
  obtain ⟨t', e, ht', htq', hq'⟩ := h
  obtain rfl := hp.eq_of_comp_eq ht' (hi.comp ht.isPL.continuous) (htq'.trans htq.symm)
  exact ⟨t, e, ht, htq, hq' ▸ congrArg (fun h => p ∘ h ∘ t ∘ e) hig⟩

namespace SystemOfFields

variable {x x' : S.Field X} {d d' : S.Field D}

/-- A field that restricts to two pieces that cover the manifold also restricts to their seam. -/
theorem exists_restricts_seam_of_isCover {L R : Manifold (k + 1)} {N : Manifold k} {i : L → D}
    {u : R → D} {c : N → L.boundary} {c' : N → R.boundary} (hc : IsCover i u c c') {l : S.Field L}
    {r : S.Field R} (hl : S.Restricts i d l) (hr : S.Restricts u d r) :
    ∃ s, S.Restricts (L.incl ∘ c) l s := by
  obtain ⟨Z, a, b, hab⟩ := exists_isSum L R
  obtain ⟨z, hz, hzr⟩ := S.exists_sum hab l r
  have hga : (gluingOfCover hab hc).proj ∘ a = i := funext (gluingOfCover_proj_left hab hc)
  have hgb : (gluingOfCover hab hc).proj ∘ b = u := funext (gluingOfCover_proj_right hab hc)
  obtain ⟨s, hs⟩ := S.exists_restricts_seam (gluingOfCover hab hc) d z
    (S.restricts_sum hab hz hzr (hga.symm ▸ hl) (hgb.symm ▸ hr))
  exact ⟨s, S.restricts_of_comp (L.isPL_incl.comp hc.isPL_seam_left) hz hs⟩

/-- Two fields agree outside a part if their restrictions to it have the same boundary value and
they agree on the rest of the manifold. -/
theorem sameOutside_of_isCover {R : Manifold (k + 1)} {N : Manifold k} {i : L → D} {u : R → D}
    {c : N → L.boundary} {c' : N → R.boundary} (hc : IsCover i u c c') {l l' : S.Field L}
    (hb : S.bd l = S.bd l') (hl : S.Restricts i d l) (hl' : S.Restricts i d' l') {r : S.Field R}
    (hr : S.Restricts u d r) (hr' : S.Restricts u d' r) : S.SameOutside i d d' := by
  obtain ⟨Z, a, b, hab⟩ := exists_isSum L R
  let g := gluingOfCover hab hc
  have hga : g.proj ∘ a = i := funext fun _ ↦ gluingOfCover_proj_left _ hc _
  have hgb : g.proj ∘ b = u := funext fun _ ↦ gluingOfCover_proj_right _ hc _
  obtain ⟨z, hz, hzr⟩ := S.exists_sum hab l r
  obtain ⟨z', hz', hzr'⟩ := S.exists_sum hab l' r
  exact ⟨R, Z, a, b, .glue g (.homeo (.refl _)), z, z', hab, hga,
    ⟨d, S.restricts_id d, S.restricts_sum hab hz hzr (hga ▸ hl) (hgb ▸ hr)⟩,
    ⟨d', S.restricts_id d', S.restricts_sum hab hz' hzr' (hga ▸ hl') (hgb ▸ hr')⟩,
    S.bd_eq_of_summands hab hz hz' hzr hzr' hb rfl, r, hzr, hzr'⟩

/-- For all levels of a function outside a meagre set, fields with a given boundary value that agree
above the level have the same boundary value below the level. -/
theorem exists_isMeagre_bd_eq {f : D → ℝ} (hf : PL.IsPLMap 𝓘(ℝ, ℝ) f) (b₀ : S.Field D.boundary) :
    ∃ T : Set ℝ, IsMeagre T ∧ ∀ t ∉ T, ∀ {L R : Manifold (k + 1)} {N : Manifold k} {i : L → D}
      {u : R → D} {c : N → L.boundary} {c' : N → R.boundary}, IsCover i u c c' →
        range i = {y | f y ≤ t} → ∀ {d d' : S.Field D} {l l' r}, S.bd d = b₀ → S.bd d' = b₀ →
          S.Restricts i d l → S.Restricts i d' l' → S.Restricts u d r → S.Restricts u d' r →
            S.bd l = S.bd l' := by
  have hf' := isPLMap_comp hf D.isPL_incl
  obtain ⟨T₁, hT₁, h₁⟩ := exists_isMeagre_restricts hf' b₀
  obtain ⟨T₂, hT₂, h₂⟩ := exists_finite_isPiece D.boundary hf'
  refine ⟨T₁ ∪ T₂, hT₁.union hT₂.isMeagre,
    fun t ht L R N i u c c' hc hi d d' l l' r hd hd' hl hl' hr hr' ↦ ?_⟩
  obtain ⟨⟨A, α, hα⟩, -⟩ := h₂ t fun h ↦ ht (.inr h)
  obtain ⟨y, hy⟩ := h₁ t (fun h ↦ ht (.inl h)) A α (.inl hα)
  -- the boundary points of `D` below the level are boundary points of `L`
  obtain ⟨q, hq, hqi⟩ := exists_lift hc.isPL_left hc.injective_left (D.isPL_incl.comp hα.isPL)
    fun x ↦ hi ▸ hα.range_eq.subset (mem_range_self x)
  obtain ⟨ρ, hρ, rfl⟩ := exists_incl_comp_eq hq fun x ↦ Manifold.mem_range_incl_iff.2
    (mem_boundary_of_injective hc.isPL_left.continuous hc.injective_left
      (hqi x ▸ Manifold.mem_range_incl_iff.1 (mem_range_self (α x))))
  have hiρ : i ∘ L.incl ∘ ρ = D.incl ∘ α := funext hqi
  have hiu : i ∘ L.incl ∘ c = u ∘ R.incl ∘ c' := funext hc.apply_eq
  have hLρ := L.isPL_incl.comp hρ
  have hLc := L.isPL_incl.comp hc.isPL_seam_left
  have hρl : ∀ {d l}, S.bd d = b₀ → S.Restricts i d l → S.Restricts (L.incl ∘ ρ) l y :=
    fun {d l} hd hl ↦ S.restricts_of_comp hLρ hl
      (hiρ ▸ S.restricts_comp (S.restricts_bd d) (hd ▸ hy))
  obtain ⟨s, hs⟩ := exists_restricts_seam_of_isCover hc hl hr
  have hs' : S.Restricts (L.incl ∘ c) l' s := S.restricts_of_comp hLc hl' (hiu ▸ S.restricts_comp
    hr' (S.restricts_of_comp (R.isPL_incl.comp hc.isPL_seam_right) hr
      (hiu ▸ S.restricts_comp hl hs)))
  refine eq_of_restricts₂ (f₁ := ρ) (f₂ := c) (fun w ↦ ?_)
    ((S.restricts_incl_comp_iff hρ).1 (hρl hd hl))
    ((S.restricts_incl_comp_iff hc.isPL_seam_left).1 hs)
    ((S.restricts_incl_comp_iff hρ).1 (hρl hd' hl'))
    ((S.restricts_incl_comp_iff hc.isPL_seam_left).1 hs')
  by_cases hw : i (L.incl w) ∈ range u
  · obtain ⟨p, hp⟩ := hw
    obtain ⟨s, hs, -⟩ := (hc.eq_iff _ _).1 hp.symm
    exact .inr ⟨s, (L.incl_injective hs).symm⟩
  · have hopen := (isCompact_range hc.isPL_right.continuous).isClosed.isOpen_compl
    obtain ⟨v, hv⟩ := mem_rim_of_mem_nhds hc.isPL_left hc.injective_left (Filter.mem_of_superset
      (hopen.mem_nhds hw) fun m hm ↦ (hc.mem_or_mem m).resolve_right hm) ⟨w, rfl⟩
    obtain ⟨x, rfl⟩ := hα.range_eq.superset (show f (D.incl v) ≤ t from
      hv ▸ hi.subset (mem_range_self (L.incl w)))
    exact .inl ⟨x, L.incl_injective (hc.injective_left ((hqi x).trans hv))⟩

variable (S) in
/-- The field `x'` is the field `x` **squeezed on the part** `D`. -/
def IsSqueezedOn (p : D → X) (H : HalfBicollar D) (x x' : S.Field X) : Prop :=
  S.SameOutside p x x' ∧ ∃ d d', S.Restricts p x d ∧ S.Restricts p x' d' ∧ H.IsSqueezed S d d'

/-- Squeezing a field on the whole manifold. -/
theorem isSqueezedOn_id {H : HalfBicollar X} (h : H.IsSqueezed S x x') (hbd : S.bd x = S.bd x') :
    S.IsSqueezedOn id H x x' := by
  obtain ⟨R, j, hj⟩ := Manifold.exists_isSum (c := (id : X → X)) isPL_id injective_id
    (by rw [range_id]; exact isClopen_univ)
  have : IsEmpty R := ⟨fun y ↦ IsSum.left_ne_right hj (j y) y rfl⟩
  exact ⟨⟨R, X, id, j, .homeo (.refl _), x, x', hj, rfl, S.restricts_id x, S.restricts_id x', hbd,
    _, S.restricts_right hj x, restricts_of_isEmpty _ _ _⟩, x, x', S.restricts_id x,
    S.restricts_id x', h⟩

/-- A field that is squeezed on a part is squeezed on the part below a generic level above which
nothing is moved. -/
theorem IsSqueezedOn.exists_isMeagre {H : HalfBicollar D} (h : S.IsSqueezedOn p H x x') {f : D → ℝ}
    (hf : PL.IsPLMap 𝓘(ℝ, ℝ) f) {β γ : ℝ} (hH : H.IsAbove f β γ) :
    ∃ T : Set ℝ, IsMeagre T ∧ ∀ t ∉ T, γ ≤ t → ∀ (L : Manifold (k + 1)) (i : L → D)
      (hi : IsPiece i {y | f y ≤ t}) (hL : ∀ d, H.incl d ∈ range i),
        S.IsSqueezedOn (p ∘ i) (H.restrict hi.isPL hi.injective hL) x x' := by
  obtain ⟨hxx, d, d', hd, hd', hdd⟩ := h
  obtain ⟨T₀, hT₀, h₀⟩ := exists_finite_isCover_level D hf
  obtain ⟨T₁, hT₁, h₁⟩ := exists_isMeagre_restricts hf d
  obtain ⟨T₂, hT₂, h₂⟩ := exists_isMeagre_restricts hf d'
  obtain ⟨T₃, hT₃, h₃⟩ := exists_isMeagre_bd_eq hf (S.bd d)
  refine ⟨T₀ ∪ T₁ ∪ T₂ ∪ T₃, ((hT₀.isMeagre.union hT₁).union hT₂).union hT₃,
    fun t ht hγ L i hi hL ↦ ?_⟩
  obtain ⟨E, C, N, a, b, c, c', hab, ha, hb⟩ := h₀ t fun h ↦ ht (.inl (.inl (.inl h)))
  have hE : IsPiece a {y | f y ≤ t} := ⟨hab.isPL_left, hab.injective_left, ha⟩
  obtain ⟨e, rfl⟩ := hE.exists_homeo hi
  have h₁' := h₁ t fun h ↦ ht (.inl (.inl (.inr h)))
  obtain ⟨l, hl⟩ := h₁' L _ (.inl hi)
  obtain ⟨r, hr⟩ := h₁' C b (.inr ⟨hab.isPL_right, hab.injective_right, hb⟩)
  obtain ⟨l', hl'⟩ := h₂ t (fun h ↦ ht (.inl (.inr h))) L _ (.inl hi)
  have hpush : H.push ∘ b = b := funext fun y ↦
    hH.push_eq (hγ.trans (hb.subset (mem_range_self y)))
  have hr' : S.Restricts b d' r := by
    obtain ⟨-, -, -, -, hp, -⟩ := id hdd
    exact hpush ▸ S.restricts_comp hp hr
  refine ⟨hxx.comp hd hd' (.comp_homeo ?_ e), l, l', S.restricts_comp hd hl,
    S.restricts_comp hd' hl', hdd.restrict _ _ hL hl hl'⟩
  have he : (a ∘ e) ∘ e.symm = a := funext fun y ↦ congrArg a (e.apply_symm_apply y)
  have hal := he ▸ S.restricts_comp hl (S.restricts_map_symm e l)
  have hal' := he ▸ S.restricts_comp hl' (S.restricts_map_symm e l')
  exact sameOutside_of_isCover hab (h₃ t (fun h ↦ ht (.inr h)) hab ha rfl
    (hxx.bd_eq_restrict hd hd').symm hal hal' hr hr') hal hal' hr hr'

end SystemOfFields

end PLBlob
