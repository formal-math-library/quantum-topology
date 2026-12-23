import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.HalfBicollar
import Canon.Lemmas.StatementNotions.PLFields.Homeomorphisms
import Canon.Lemmas.StatementNotions.PLFields.Pieces
import Canon.Lemmas.StatementNotions.PLProducts.Intervals
import Canon.Lemmas.Topology.MeagreReal
import Canon.StatementNotions.PLLocalRelations

/-!
# Squeezed fields

Pushing a manifold inwards along a half bicollar and filling the free collar with a product field
takes a field to another one.  If the boundary value splits along the boundary of the seam, then it
does not change, and the two fields are extended isotopic.

## Main definitions

* `PLTopology.HalfBicollar.collaringHomeo`: the collaring homeomorphism of a half bicollar.
* `PLTopology.HalfBicollar.IsSqueezed`: the squeezed field.

## Main results

* `PLTopology.HalfBicollar.IsSqueezed.sub_mem`: the difference of a field and the squeezed one is a
  local relation.
* `PLTopology.HalfBicollar.IsSqueezed.restrict`: squeezing is local.
* `PLTopology.HalfBicollar.exists_isMeagre_isSqueezed`: squeezing above a generic level.
-/

open Set PLBlob
open scoped Manifold

noncomputable section

namespace PLTopology.HalfBicollar

variable {n k : ℕ} {M : Manifold (k + 1)} (H : HalfBicollar M)

theorem isIntervalProduct_proj : IsIntervalProduct H.seam.rim H.proj :=
  ⟨_, H.isPL_height, H.height_eq_zero, H.height_pos, H.chart, H.chart_fst⟩

/-- **The collaring homeomorphism of a half bicollar.** -/
def collaringHomeo : CollaringHomeo M :=
  have h := (exists_isSum M H.body).choose_spec.choose_spec.choose_spec
  { collar := H.body
    sum := (exists_isSum M H.body).choose
    inl := (exists_isSum M H.body).choose_spec.choose
    inr := (exists_isSum M H.body).choose_spec.choose_spec.choose
    isSum := h
    glue := gluingOfCover h H.isCover
    base := H.base
    inl_base := fun y ↦ rfl
    proj := H.proj
    isProduct_proj := H.isIntervalProduct_proj.isProduct (.inr rfl)
    exists_height := H.isIntervalProduct_proj.exists_height
    subsingleton_proj := fun _ ↦ H.isIntervalProduct_proj.subsingleton_iff.2
    exists_inr_eq := fun y ↦ ⟨H.foot y, congrArg
      (exists_isSum M H.body).choose_spec.choose_spec.choose (H.incl_bottom y).symm, H.proj_foot y⟩
    inner := H.body
    innerIncl := H.incl
    isPL_innerIncl := H.isPL_incl
    innerIncl_injective := H.incl_injective
    innerProj := H.proj
    isProduct_innerProj := H.isIntervalProduct_proj.isProduct (.inr rfl)
    exists_innerHeight := H.isIntervalProduct_proj.exists_height
    subsingleton_innerProj := fun _ ↦ H.isIntervalProduct_proj.subsingleton_iff.2
    exists_innerIncl_eq := fun y ↦ ⟨H.foot y, (H.incl_base y).symm, H.proj_foot y⟩
    glue_boundary := fun b hb ↦ (gluingOfCover_proj_left _ _ _).trans (H.push_boundary hb)
    glue_outside := fun m hm ↦ (gluingOfCover_proj_left _ _ _).trans (H.push_of_notMem hm)
    glue_inner := fun d ↦ ⟨H.move 1 (by norm_num) d,
      (gluingOfCover_proj_left _ _ _).trans (H.push_incl d), H.proj_move d⟩
    glue_collar := fun d ↦ ⟨H.move (-1) (by norm_num) d,
      gluingOfCover_proj_right _ _ _, H.proj_move d⟩ }

theorem collaringHomeo_proj_inl :
    H.collaringHomeo.glue.proj ∘ H.collaringHomeo.inl = H.push :=
  funext fun _ ↦ gluingOfCover_proj_left _ H.isCover _

theorem collaringHomeo_proj_inr :
    H.collaringHomeo.glue.proj ∘ H.collaringHomeo.inr = H.collar :=
  funext fun _ ↦ gluingOfCover_proj_right _ H.isCover _

variable (S : SystemOfFields n)

/-- The field `x'` is obtained from `x` by pushing the manifold inwards and filling the free collar
with a product field. -/
def IsSqueezed (x x' : S.Field M) : Prop :=
  ∃ (y : S.Field H.seam) (e : S.Field H.body), S.Restricts (M.incl ∘ H.base) x y ∧
    S.Restricts H.proj y e ∧ S.Restricts H.push x' x ∧ S.Restricts H.collar x' e

variable {H S} {x x' x'' : S.Field M}

theorem IsSqueezed.isCollarImage (h : H.IsSqueezed S x x') : IsCollarImage S x x' := by
  obtain ⟨y, e, hy, he, hx, he'⟩ := h
  exact ⟨H.collaringHomeo, y, e, hy, he, by rwa [H.collaringHomeo_proj_inl],
    by rwa [H.collaringHomeo_proj_inr]⟩

/-- A field can be squeezed if its restriction to the seam exists. -/
theorem exists_isSqueezed (hk : k < n) {y : S.Field H.seam}
    (hy : S.Restricts (M.incl ∘ H.base) x y) : ∃ x', H.IsSqueezed S x x' := by
  obtain ⟨e, he⟩ := S.exists_restricts_product hk (.inr H.isIntervalProduct_proj) y
  obtain ⟨z, hz, hz'⟩ := S.exists_sum H.collaringHomeo.isSum x e
  have h1 : H.proj ∘ H.foot = id := funext H.proj_foot
  have h2 : S.Restricts (H.collaringHomeo.inl ∘ M.incl ∘ H.base) z y := S.restricts_comp hz hy
  have h3 : S.Restricts (H.collaringHomeo.inr ∘ H.foot) z y :=
    S.restricts_comp hz' (S.restricts_of_comp H.isPL_foot he (h1 ▸ S.restricts_id y))
  have h4 : H.collaringHomeo.inr ∘ H.foot =
      H.collaringHomeo.sum.incl ∘ H.collaringHomeo.glue.snd :=
    funext fun y ↦ congrArg H.collaringHomeo.inr (H.incl_bottom y).symm
  obtain ⟨x', hx'⟩ := S.exists_glue H.collaringHomeo.glue z y h2 (h4 ▸ h3)
  exact ⟨x', y, e, hy, he, H.collaringHomeo_proj_inl ▸ S.restricts_comp hx' hz,
    H.collaringHomeo_proj_inr ▸ S.restricts_comp hx' hz'⟩

/-- Squeezing is a partial map. -/
theorem IsSqueezed.unique (h : H.IsSqueezed S x x') (h' : H.IsSqueezed S x x'') : x' = x'' := by
  obtain ⟨y, e, hy, he, hx, hxe⟩ := h
  obtain ⟨y', e', hy', he', hx', hxe'⟩ := h'
  obtain rfl := S.restricts_unique hy hy'
  obtain rfl := S.restricts_unique he he'
  obtain ⟨Z, i, j, hij⟩ := exists_isSum M H.body
  obtain ⟨z, hz, hz'⟩ := S.exists_sum hij x e
  let g := gluingOfCover hij H.isCover
  have h1 : g.proj ∘ i = H.push := funext fun _ ↦ gluingOfCover_proj_left _ H.isCover _
  have h2 : g.proj ∘ j = H.collar := funext fun _ ↦ gluingOfCover_proj_right _ H.isCover _
  exact S.eq_of_restricts_surjective g.proj_surjective
    (S.restricts_sum hij hz hz' (h1 ▸ hx) (h2 ▸ hxe))
    (S.restricts_sum hij hz hz' (h1 ▸ hx') (h2 ▸ hxe'))

/-- The upper end of an interval. -/
def top (H : HalfBicollar M) (y : H.seam) : H.body :=
  H.point y (H.height y) (right_mem_Icc.2 (H.height_nonneg y))

variable (H) in
theorem isPL_top : IsPL H.top :=
  H.chart.symm.isPL.comp ((isPL_iff_val fun _ ↦ rfl).1
    (isPL_id.prodMk (g := fun y ↦ (⟨H.height y, mem_univ _⟩ : (univ : Set ℝ))) H.isPL_height))

theorem proj_top (y : H.seam) : H.proj (H.top y) = y := proj_point _

/-- The upper ends of the intervals of the free collar are the boundary points. -/
theorem collar_top (y : H.seam) : H.collar (H.top y) = M.incl (H.base y) := by
  rw [incl_base]
  exact congrArg H.incl (ext (by simp [proj_top]) (by simp [top]))

/-- A squeezed field has the same restriction to the seam. -/
theorem IsSqueezed.restricts_base (h : H.IsSqueezed S x x') {y : S.Field H.seam}
    (hy : S.Restricts (M.incl ∘ H.base) x y) : S.Restricts (M.incl ∘ H.base) x' y := by
  obtain ⟨y', e, hy', he, -, hxe⟩ := h
  obtain rfl := S.restricts_unique hy hy'
  have h1 : H.proj ∘ H.top = id := funext proj_top
  have h2 : H.collar ∘ H.top = M.incl ∘ H.base := funext collar_top
  exact h2 ▸ S.restricts_comp hxe (S.restricts_of_comp H.isPL_top he (h1 ▸ S.restricts_id y))

/-- A squeezed field has the same boundary value, if this splits along the boundary of the seam. -/
theorem IsSqueezed.bd_eq (h : H.IsSqueezed S x x') {R : Manifold k} {r : R → M.boundary}
    (hr : IsPL r) (hpush : ∀ p, M.incl (r p) ∈ range H.push)
    (hcov : ∀ b, b ∈ range r ∨ b ∈ range H.base) {c : S.Field R}
    (hc : S.Restricts (M.incl ∘ r) x c) : S.bd x' = S.bd x := by
  obtain ⟨y, -, hy, -, hx, -⟩ := id h
  have hbase := H.isCover.isPL_seam_left
  have hpush' : H.push ∘ M.incl ∘ r = M.incl ∘ r :=
    funext fun p ↦ H.push_eq_self_of_mem_rim ⟨r p, rfl⟩ (hpush p)
  exact SystemOfFields.eq_of_restricts₂ hcov
    (S.restricts_of_comp hr (S.restricts_bd x') (hpush' ▸ S.restricts_comp hx hc))
    (S.restricts_of_comp hbase (S.restricts_bd x') (h.restricts_base hy))
    (S.restricts_of_comp hr (S.restricts_bd x) hc)
    (S.restricts_of_comp hbase (S.restricts_bd x) hy)

theorem IsSqueezed.extendedIsotopic (h : H.IsSqueezed S x x') : ExtendedIsotopic S x x' :=
  .rel _ _ (.inr h.isCollarImage)

/-- **The difference of a field and the squeezed one is a local relation.** -/
theorem IsSqueezed.sub_mem {S : SystemOfFields (n + 1)} {M : Manifold (n + 1)} {H : HalfBicollar M}
    {x x' : S.Field M} {K : Type*} [CommRing K] (U : LocalRelations S K) (hM : M.IsBall)
    (h : H.IsSqueezed S x x') :
    Finsupp.single x 1 - Finsupp.single x' 1 ∈ U.rel M hM (S.bd x) :=
  U.sub_mem_of_extendedIsotopic hM x x'
    ⟨⟨rfl, (SystemOfFields.bd_eq_of_extendedIsotopic h.extendedIsotopic).symm⟩, h.extendedIsotopic⟩

/-- **Squeezing is local**: the restriction of a squeezed field to a part that contains the fibred
part is squeezed. -/
theorem IsSqueezed.restrict (h : H.IsSqueezed S x x') {L : Manifold (k + 1)} {i : L → M}
    (hi : IsPL i) (hinj : Function.Injective i) (hL : ∀ d, H.incl d ∈ range i) {l l' : S.Field L}
    (hl : S.Restricts i x l) (hl' : S.Restricts i x' l') :
    (H.restrict hi hinj hL).IsSqueezed S l l' := by
  let H' := H.restrict hi hinj hL
  obtain ⟨y, e, hy, he, hx, hxe⟩ := h
  have hpush : i ∘ H'.push = H.push ∘ i := funext (H.push_restrict hi hinj hL)
  have hcollar : i ∘ H'.collar = H.collar := funext (H.collar_restrict hi hinj hL)
  have hbase : i ∘ L.incl ∘ H'.base = M.incl ∘ H.base := funext fun y ↦
    (congrArg i (H'.incl_base y)).trans ((H.apply_lift hi hinj hL _).trans (H.incl_base y).symm)
  exact ⟨y, e, S.restricts_of_comp (L.isPL_incl.comp H'.isCover.isPL_seam_left) hl (hbase ▸ hy), he,
    S.restricts_of_comp H'.isPL_push hl' (hpush ▸ S.restricts_comp hx hl),
    S.restricts_of_comp H'.isPL_collar hl' (hcollar ▸ hxe)⟩

end PLTopology.HalfBicollar

namespace PLTopology

variable {n k : ℕ} {S : SystemOfFields n}

/-- For all levels of a piecewise-linear function outside a meagre set, a field restricts to the
parts below and above the level. -/
theorem exists_isMeagre_restricts {X : Manifold k} {h : X → ℝ} (hh : PL.IsPLMap 𝓘(ℝ, ℝ) h)
    (x : S.Field X) : ∃ T : Set ℝ, IsMeagre T ∧ ∀ t ∉ T, ∀ (L : Manifold k) (a : L → X),
      IsPiece a {p | h p ≤ t} ∨ IsPiece a {p | t ≤ h p} → ∃ y, S.Restricts a x y := by
  obtain ⟨T, hT, h1⟩ := S.exists_isMeagre_restricts_sublevel h hh x
  have hneg : IsPL fun y : (univ : Set ℝ) ↦ (⟨-y, mem_univ _⟩ : (univ : Set ℝ)) :=
    isPL_of_affine (by fun_prop) (-AffineMap.id ℝ ℝ) fun _ ↦ rfl
  have hh' : PL.IsPLMap 𝓘(ℝ, ℝ) fun p ↦ -h p :=
    hneg.comp (f := fun p ↦ (⟨h p, mem_univ _⟩ : (univ : Set ℝ))) hh
  obtain ⟨T', hT', h2⟩ := S.exists_isMeagre_restricts_sublevel _ hh' x
  refine ⟨T ∪ Neg.neg ⁻¹' T', hT.union (hT'.preimage_of_isOpenMap continuous_neg
    (Homeomorph.neg ℝ).isOpenMap), fun t ht L a ha ↦ ?_⟩
  rcases ha with ha | ha
  · exact h1 t (fun h ↦ ht (.inl h)) L a ha.isPL ha.injective ha.range_eq
  · exact h2 (-t) (fun h ↦ ht (.inr h)) L a ha.isPL ha.injective (by simpa using ha.range_eq)

namespace HalfBicollar

variable {M : Manifold (k + 1)}

/-- **Squeezing above a generic level.** Let `b` be a boundary value.  For all levels of a
piecewise-linear function outside a meagre set, each field with boundary value `b` can be squeezed
above the level, and the boundary value does not change. -/
theorem exists_isMeagre_isSqueezed (hk : k < n) {h : M → ℝ} (hh : PL.IsPLMap 𝓘(ℝ, ℝ) h)
    (b : S.Field M.boundary) : ∃ T : Set ℝ, IsMeagre T ∧ ∀ β ∉ T, ∀ (H : HalfBicollar M) (γ : ℝ),
      H.IsAbove h β γ → ∀ x, S.bd x = b → ∃ x', H.IsSqueezed S x x' ∧ S.bd x' = b := by
  have hb := isPLMap_comp hh M.isPL_incl
  obtain ⟨T₁, hT₁, h₁⟩ := exists_isMeagre_restricts hb b
  obtain ⟨T₂, hT₂, h₂⟩ := exists_finite_isPiece M.boundary hb
  refine ⟨T₁ ∪ T₂, hT₁.union hT₂.isMeagre, fun β hβ H γ hH x hx ↦ ?_⟩
  obtain ⟨-, R, r, hr⟩ := h₂ β fun h ↦ hβ (.inr h)
  obtain ⟨c, hc⟩ := h₁ β (fun h ↦ hβ (.inl h)) R r (.inr hr)
  have hxb : S.Restricts M.incl x b := hx ▸ S.restricts_bd x
  have hbase : IsPiece H.base {p | h (M.incl p) ≤ β} :=
    ⟨H.isCover.isPL_seam_left, H.isCover.seam_left_injective, by
      ext p
      rw [mem_range_base_iff, hH.mem_range_collar_iff]
      rfl⟩
  obtain ⟨y, hy⟩ := h₁ β (fun h ↦ hβ (.inl h)) H.seam H.base (.inl hbase)
  obtain ⟨x', hx'⟩ := exists_isSqueezed hk (S.restricts_comp hxb hy)
  exact ⟨x', hx', (hx'.bd_eq hr.isPL (fun p ↦ hH.mem_range_push_iff.2
    (hr.range_eq.subset (mem_range_self p))) (fun p ↦ (le_total β (h (M.incl p))).imp
      (fun hp ↦ hr.range_eq.superset hp) fun hp ↦ hbase.range_eq.superset hp)
        (S.restricts_comp hxb hc)).trans hx⟩

end HalfBicollar

end PLTopology

end
