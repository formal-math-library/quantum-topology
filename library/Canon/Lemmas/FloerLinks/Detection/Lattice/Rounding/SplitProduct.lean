/-
Lemmas only: the indicator of a new sector as a product over free and reached axes.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.MixedTangent
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitFaces

/-!
# New sectors as products

Call an axis reached when the old sector at a vertex reaches a sheet across it, free otherwise.
The old sector is full along the free axes.  If a new sector holds every old octant that agrees on
the free axes with one of its own, as in a split by a slab that keeps still where old sheets cross
coarse lines, its indicator is that of the old sector times a weight of the free coordinates
alone.  So a vector of free axes against the new directions
raises the new indicator and keeps the old one, and one of reached axes moves the new indicator by
the free weight times the old.

## Main results

* `FloerLinks.Lattice.sectorFun_eq_mul_freeWeight`: the product.
* `FloerLinks.Lattice.fderiv_sectorFun_eq_zero_of_free`,
  `FloerLinks.Lattice.fderiv_sectorFun_nonneg_of_inward`,
  `FloerLinks.Lattice.fderiv_sectorFun_eq_freeWeight_mul`: the differentials.
* `FloerLinks.Lattice.Layout.sameSector_split_of_agree`,
  `FloerLinks.Lattice.Layout.sameSector_split_of_agree_offCoarse`: split sectors are such
  products.
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

variable {sheets sheets' : Set Square} {v : Vertex} {o a b : Octant} {p p' : ℝ × ℝ × ℝ}
  {q : Plane}

/-- The sector of the octant reaches a sheet across the axis. -/
def IsReached (sheets : Set Square) (v : Vertex) (o : Octant) (r : Plane) : Prop :=
  ∃ a, SameSector sheets v o a ∧ IsExposed sheets v a r

/-- The octant with the reached sides of one and the free sides of another. -/
def mergeOctant (sheets : Set Square) (v : Vertex) (o b c : Octant) : Octant :=
  open Classical in
  let f := fun r => if IsReached sheets v o r then b.side r else c.side r
  (f .yz, f .xz, f .xy)

/-- The reached sides of a merge. -/
theorem side_mergeOctant_of_reached (hq : IsReached sheets v o q) (b c : Octant) :
    (mergeOctant sheets v o b c).side q = b.side q := by
  cases q <;> exact if_pos hq

/-- The free sides of a merge. -/
theorem side_mergeOctant_of_free (hq : ¬IsReached sheets v o q) (b c : Octant) :
    (mergeOctant sheets v o b c).side q = c.side q := by
  cases q <;> exact if_neg hq

/-- The old sector is full along the free axes. -/
theorem sameSector_of_agree_reached (ha : SameSector sheets v o a)
    (h : ∀ r, IsReached sheets v o r → b.side r = a.side r) : SameSector sheets v o b := by
  have step : ∀ c r, SameSector sheets v o c → (IsReached sheets v o r → c.side r = b.side r) →
      ∃ d, SameSector sheets v o d ∧ d.side r = b.side r ∧ ∀ s, s ≠ r → d.side s = c.side s :=
    fun c r hc hr => by
      by_cases e : c.side r = b.side r
      · exact ⟨c, hc, e, fun _ _ => rfl⟩
      · refine ⟨c.flip r, hc.trans (SameSector.flip fun he => e (hr ⟨c, hc, he⟩)), ?_,
          fun s hs => c.side_flip_of_ne hs⟩
        rw [Octant.side_flip_self]
        exact (Bool.eq_not.2 (Ne.symm e)).symm
  obtain ⟨c, hc, cx, crest⟩ := step a .yz ha fun hr => (h _ hr).symm
  obtain ⟨d, hd, dy, drest⟩ := step c .xz hc fun hr => (crest _ (by decide)).trans (h _ hr).symm
  obtain ⟨e, he, ez, erest⟩ := step d .xy hd fun hr => by
    rw [drest _ (by decide), crest _ (by decide), ← h _ hr]
  rwa [show b = e from Octant.ext_side fun s => by
    cases s
    · exact ez.symm
    · rw [erest _ (by decide), dy]
    · rw [erest _ (by decide), drest _ (by decide), cx]]

open Classical in
/-- The share of the new sector among the free coordinates. -/
def freeWeight (sheets sheets' : Set Square) (v : Vertex) (o : Octant) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∑ a ∈ (sector sheets' v o).filter (fun a => ∀ r, IsReached sheets v o r → a.side r = o.side r),
    ∏ r ∈ planes.filter (fun r => ¬IsReached sheets v o r),
      sideWeight (a.side r) (pointCoord r p - normalCoord r v)

open Classical in
/-- The share of the old sector among the reached coordinates. -/
def reachedWeight (sheets : Set Square) (v : Vertex) (o : Octant) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∑ a ∈ (sector sheets v o).filter (fun a => ∀ r, ¬IsReached sheets v o r → a.side r = o.side r),
    ∏ r ∈ planes.filter (fun r => IsReached sheets v o r),
      sideWeight (a.side r) (pointCoord r p - normalCoord r v)

/-- The free share is not negative. -/
theorem freeWeight_nonneg : 0 ≤ freeWeight sheets sheets' v o p :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => sideWeight_nonneg _ _

/-- The free share depends on the free coordinates alone. -/
theorem freeWeight_congr
    (h : ∀ r, ¬IsReached sheets v o r → pointCoord r p' = pointCoord r p) :
    freeWeight sheets sheets' v o p' = freeWeight sheets sheets' v o p :=
  sum_congr rfl fun a _ => prod_congr rfl fun r hr => by
    classical
    rw [h r (mem_filter.1 hr).2]

/-- Over all free sides the share is one. -/
theorem freeWeight_self : freeWeight sheets sheets v o p = 1 := by
  classical
  have hT : (sector sheets v o).filter
      (fun a => ∀ r, IsReached sheets v o r → a.side r = o.side r) =
      univ.filter fun a : Octant => ∀ r, IsReached sheets v o r → a.side r = o.side r := by
    ext a
    simp only [mem_filter, mem_sector, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h => sameSector_of_agree_reached .refl h
  rw [freeWeight, hT, sum_filter]
  let g : Plane → Bool → ℝ := fun r b => if IsReached sheets v o r then
    (if b = o.side r then 1 else 0) else sideWeight b (pointCoord r p - normalCoord r v)
  have hg : ∀ r, g r true + g r false = 1 := fun r => by
    simp only [g]
    split_ifs <;> first
      | exact sideWeight_add true _
      | simp_all
  have hfac : ∀ a : Octant,
      (if ∀ r, IsReached sheets v o r → a.side r = o.side r then
        ∏ r ∈ planes.filter (fun r => ¬IsReached sheets v o r),
          sideWeight (a.side r) (pointCoord r p - normalCoord r v)
      else 0) = ∏ r ∈ planes, g r (a.side r) := fun a => by
    split_ifs with h
    · rw [prod_filter]
      refine prod_congr rfl fun r _ => ?_
      by_cases hr : IsReached sheets v o r <;> simp [g, hr, h]
    · push Not at h
      obtain ⟨r, hr, hne⟩ := h
      exact (prod_eq_zero (mem_planes r) (by simp [g, hr, hne])).symm
  rw [sum_congr rfl fun a _ => hfac a]
  have hexp : ∑ a : Octant, ∏ r ∈ planes, g r (a.side r) =
      (g .xy true + g .xy false) * (g .xz true + g .xz false) * (g .yz true + g .yz false) := by
    simp [planes, Fintype.sum_prod_type, Octant.side]
    ring
  rw [hexp, hg, hg, hg, one_mul, one_mul]

/-- A sector that is a product has the product of the two shares. -/
theorem sectorFun_eq_reachedWeight_mul (hsub : sheets ⊆ sheets')
    (hkey : ∀ a b, SameSector sheets' v o a → SameSector sheets v o b →
      (∀ r, ¬IsReached sheets v o r → b.side r = a.side r) → SameSector sheets' v o b) :
    sectorFun sheets' v o p = reachedWeight sheets v o p * freeWeight sheets sheets' v o p := by
  classical
  rw [reachedWeight, freeWeight, sum_mul_sum, ← sum_product']
  have hmerge : ∀ {b c : Octant}, SameSector sheets v o b → SameSector sheets' v o c →
      SameSector sheets' v o (mergeOctant sheets v o b c) := fun {b c} hb hc =>
    hkey c _ hc (sameSector_of_agree_reached hb fun r hr => side_mergeOctant_of_reached hr b c)
      fun r hr => side_mergeOctant_of_free hr b c
  refine sum_nbij' (fun a => (mergeOctant sheets v o a o, mergeOctant sheets v o o a))
    (fun x => mergeOctant sheets v o x.1 x.2) (fun a ha => ?_) (fun x hx => ?_) (fun a _ => ?_)
    (fun x hx => ?_) fun a _ => ?_
  · rw [mem_sector] at ha
    simp only [mem_product, mem_filter, mem_sector]
    refine ⟨⟨sameSector_of_agree_reached (ha.of_subset hsub) fun r hr =>
      side_mergeOctant_of_reached hr a o, fun r hr => side_mergeOctant_of_free hr a o⟩,
      hmerge .refl ha, fun r hr => side_mergeOctant_of_reached hr o a⟩
  · simp only [mem_product, mem_filter, mem_sector] at hx
    exact mem_sector.2 (hmerge hx.1.1 hx.2.1)
  · refine Octant.ext_side fun r => ?_
    by_cases h : IsReached sheets v o r
    · rw [side_mergeOctant_of_reached h, side_mergeOctant_of_reached h]
    · rw [side_mergeOctant_of_free h, side_mergeOctant_of_free h]
  · simp only [mem_product, mem_filter, mem_sector] at hx
    refine Prod.ext (Octant.ext_side fun r => ?_) (Octant.ext_side fun r => ?_) <;>
      by_cases h : IsReached sheets v o r
    · rw [side_mergeOctant_of_reached h, side_mergeOctant_of_reached h]
    · rw [side_mergeOctant_of_free h, hx.1.2 r h]
    · rw [side_mergeOctant_of_reached h, hx.2.2 r h]
    · rw [side_mergeOctant_of_free h, side_mergeOctant_of_free h]
  · rw [octantWeight, ← prod_filter_mul_prod_filter_not planes (fun r => IsReached sheets v o r)]
    refine congrArg₂ _ (prod_congr rfl fun r hr => ?_) (prod_congr rfl fun r hr => ?_)
    · rw [side_mergeOctant_of_reached (mem_filter.1 hr).2]
    · rw [side_mergeOctant_of_free (mem_filter.1 hr).2]

/-- The old sector is its share among the reached coordinates. -/
theorem sectorFun_eq_reachedWeight :
    sectorFun sheets v o p = reachedWeight sheets v o p := by
  rw [sectorFun_eq_reachedWeight_mul subset_rfl fun a b _ hb _ => hb, freeWeight_self, mul_one]

/-- **A new sector as a product.** -/
theorem sectorFun_eq_mul_freeWeight (hsub : sheets ⊆ sheets')
    (hkey : ∀ a b, SameSector sheets' v o a → SameSector sheets v o b →
      (∀ r, ¬IsReached sheets v o r → b.side r = a.side r) → SameSector sheets' v o b) :
    sectorFun sheets' v o p = sectorFun sheets v o p * freeWeight sheets sheets' v o p := by
  rw [sectorFun_eq_reachedWeight (sheets := sheets), sectorFun_eq_reachedWeight_mul hsub hkey]

/-- A vector of free axes keeps the old indicator. -/
theorem fderiv_sectorFun_eq_zero_of_free (hac : IsAcuteAt sheets v) {e : ℝ × ℝ × ℝ}
    (he : ∀ r, IsReached sheets v o r → pointCoord r e = 0) :
    fderiv ℝ (sectorFun sheets v o) p e = 0 := by
  classical
  obtain ⟨d, hd⟩ := hac.exists_direction o
  rw [fderiv_sectorFun_apply hd]
  refine sum_eq_zero fun r _ => ?_
  by_cases hr : IsReached sheets v o r
  · simp [he r hr]
  · simp [(hd.1 r).2 fun a ha hx => hr ⟨a, ha, hx⟩]

/-- A vector nowhere along the directions of a sector does not lower its indicator. -/
theorem fderiv_sectorFun_nonneg_of_inward {d : Plane → ℤ} (hd : IsDirection sheets v o d)
    {e : ℝ × ℝ × ℝ} (he : ∀ r, pointCoord r e * d r ≤ 0) :
    0 ≤ fderiv ℝ (sectorFun sheets v o) p e := by
  rw [fderiv_sectorFun_apply hd]
  exact sum_nonneg fun r _ => mul_nonneg (neg_nonneg.2 (he r))
    (mul_nonneg monotone_step.deriv_nonneg (exposedWeight_nonneg _ _))

/-- **A vector of reached axes** moves the new indicator by the free share times the old. -/
theorem fderiv_sectorFun_eq_freeWeight_mul (hsub : sheets ⊆ sheets')
    (hkey : ∀ a b, SameSector sheets' v o a → SameSector sheets v o b →
      (∀ r, ¬IsReached sheets v o r → b.side r = a.side r) → SameSector sheets' v o b)
    {e : ℝ × ℝ × ℝ} (he : ∀ r, ¬IsReached sheets v o r → pointCoord r e = 0) :
    fderiv ℝ (sectorFun sheets' v o) p e =
      freeWeight sheets sheets' v o p * fderiv ℝ (sectorFun sheets v o) p e := by
  have hl : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add p
  have hf : ∀ S : Set Square, HasDerivAt (fun t : ℝ => sectorFun S v o (p + t • e))
      (fderiv ℝ (sectorFun S v o) p e) 0 := fun S => by
    have h : HasFDerivAt (sectorFun S v o) (fderiv ℝ (sectorFun S v o) p)
        ((fun t : ℝ => p + t • e) 0) := by
      simpa using ((contDiff_sectorFun (sheets := S) (v := v) (o := o)).differentiable
        (by simp) p).hasFDerivAt
    exact h.comp_hasDerivAt (f := fun t : ℝ => p + t • e) (0 : ℝ) hl
  refine (hf sheets').unique (((hf sheets).const_mul _).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_))
  simp only
  rw [sectorFun_eq_mul_freeWeight hsub hkey, mul_comm, freeWeight_congr (p := p)]
  exact fun r hr => by rw [pointCoord_add_smul, he r hr, mul_zero, add_zero]

/-- **Split sectors are products.** Where old sheets are reached a new sector holds each old
octant that agrees with one of its own off the coarse planes. -/
theorem Layout.sameSector_split_of_agree_offCoarse {L : Layout} {M : ℕ}
    {slab : Finset Vertex} {c : Octant}
    {above : Vertex → Bool} (hM : 0 < M) (hac : ∀ w, IsAcuteAt L.sheets w)
    (hstill : L.IsStillAt M slab v)
    (ha : SameSector (L.split M slab above).sheets v o a)
    (hb : SameSector (L.refined M).sheets v o b)
    (hc : SameSector (L.refined M).sheets v o c) (hce : IsExposed (L.refined M).sheets v c q)
    (hagree : ∀ r, ¬OnCoarse M v r → b.side r = a.side r) :
    SameSector (L.split M slab above).sheets v o b := by
  have hacr : IsAcuteAt (L.refined M).sheets v := (hac _).refine hM (Layout.mem_refined hM)
  have hsub : (L.refined M).sheets ⊆ (L.split M slab above).sheets :=
    fun _ h => Layout.mem_split.2 (.inl h)
  refine ha.trans ?_
  refine hacr.induction_toward ((ha.of_subset hsub).symm.trans hb)
    (P := fun x y => (∀ r, x.side r ≠ y.side r → OnCoarse M v r) →
      SameSector (L.refined M).sheets v o x → SameSector (L.refined M).sheets v o y →
        SameSector (L.split M slab above).sheets v x y)
    (fun _ _ _ _ => .refl) ?_ ?_
    (fun r hr => by_contra fun h => hr (hagree r h).symm) (ha.of_subset hsub) hb
  · intro x y r hr hne ih hd hx hy
    refine (SameSector.flip fun h =>
      Layout.not_onCoarse_of_added hM hstill hc hce hx h hr (hd r hne)).trans
        (ih (fun s hs => hd s fun e => hs ?_) (hx.trans (SameSector.flip hr)) hy)
    rwa [Octant.side_flip_of_ne _ fun h : s = r => hne (h ▸ e)]
  · intro x y r hr hne ih hd hx hy
    refine (ih (fun s hs => hd s fun e => hs ?_) hx (hy.trans (SameSector.flip hr))).trans
      (SameSector.flip fun h =>
        Layout.not_onCoarse_of_added hM hstill hc hce hy h hr (hd r hne)).symm
    rwa [Octant.side_flip_of_ne _ fun h : s = r => hne (h ▸ e)]

/-- A new sector holds each old octant that agrees with one of its own on the free axes. -/
theorem Layout.sameSector_split_of_agree {L : Layout} {M : ℕ} {slab : Finset Vertex}
    {above : Vertex → Bool} (hM : 0 < M) (hac : ∀ w, IsAcuteAt L.sheets w)
    (hstill : L.IsStillAt M slab v)
    (ha : SameSector (L.split M slab above).sheets v o a)
    (hb : SameSector (L.refined M).sheets v o b)
    (hagree : ∀ r, ¬IsReached (L.refined M).sheets v o r → b.side r = a.side r) :
    SameSector (L.split M slab above).sheets v o b := by
  by_cases h : ∃ c s, SameSector (L.refined M).sheets v o c ∧ IsExposed (L.refined M).sheets v c s
  · obtain ⟨c, s, hc, hce⟩ := h
    exact Layout.sameSector_split_of_agree_offCoarse hM hac hstill ha hb hc hce fun r hr =>
      hagree r fun ⟨_, _, he⟩ => hr (Layout.onCoarse_of_isExposed hM he)
  · rwa [show b = a from Octant.ext_side fun r => hagree r fun ⟨x, hx, he⟩ => h ⟨x, r, hx, he⟩]

end FloerLinks.Lattice
