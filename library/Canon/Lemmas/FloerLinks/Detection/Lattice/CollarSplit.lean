/-
Lemmas only: a split by a collar keeps a layout sampled.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.CollarReach
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineSampled
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefinedValues
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitRank
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitVertices

/-!
# Splitting by a collar

A collar is split off a region that need not be collared.  No new square is at a subedge, so a pass
between two coarse squares is kept at every subedge, and the other steps are lost only to a higher
rank.  So if the rank keeps to bands along the sides and every coarse pass has a falling column
that starts with rank `0`, the deep subsquares and the old squares off the faces stay within
reach.  If so does the rest of the old region, it is entered, and the split is sampled with the
slab closed, for the refined curve.

## Main results

* `FloerLinks.Lattice.Layout.passes_split_of_ne`: passes between coarse squares are kept.
* `FloerLinks.Lattice.Layout.reach_split_of_band`
* `FloerLinks.Lattice.Layout.isSampledAt_split_of_band`
-/

open Grid.Cubical Relation
open FloerLinks.Detection (edgeSquare sidePlane refinedCurve refinedNext exists_edgeSquare
  exists_axis_of_adjacent adjacent_of_boundary_ne_zero boundary_swap edgeSign)

namespace FloerLinks.Lattice.Layout

variable {L : Layout} {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {c₀ c₁ : Vertex}
  {K : Set Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- The refined squares keep their negative sides in a split. -/
theorem split_neg_keep (L : Layout) (M : ℕ) (slab : Finset Vertex) (above : Vertex → Bool) :
    ∀ s ∈ (L.refined M).squares, (L.split M slab above).neg s = (L.refined M).neg s :=
  fun _ hs => split_neg_of_mem hs

open Classical in
/-- The old squares at a new one are halves of one square. -/
theorem eq_of_isSubsquare_at_new (hM : 0 < M)
    (hslab : ∀ c ∈ slab, SameRegion (L.refined M).sheets c₁ c) (hc₁ : c₁ ∉ K)
    (h : (L.refined M).IsSampledAt K S next)
    (hline : ∀ v o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    {n : (L.split M slab above).squares} {f g : (L.refined M).squares} {u v : Vertex}
    (hn : (n : Square) ∉ (L.refined M).squares) (hnv : (L.split M slab above).edgeValue n u v ≠ 0)
    (hfv : (L.refined M).edgeValue f u v ≠ 0) (hgv : (L.refined M).edgeValue g u v ≠ 0)
    {s t : Square} (hf : IsSubsquare M s f) (hg : IsSubsquare M t g) : s = t := by
  have key : ∀ (P : Plane) (a : Vertex), (n : Square).boundary a (P.normal.translate a) ≠ 0 →
      (f : Square).boundary a (P.normal.translate a) ≠ 0 →
      (g : Square).boundary a (P.normal.translate a) ≠ 0 → s = t := by
    intro P a hna hfa hga
    obtain ⟨qn, bn, en⟩ := exists_edgeSquare hna
    obtain ⟨qf, bf, ef⟩ := exists_edgeSquare hfa
    obtain ⟨qg, bg, eg⟩ := exists_edgeSquare hga
    obtain ⟨rfl, -, hoff, -, -⟩ := exists_plane_of_old hM hslab hc₁ h hline (qn := qn) (bn := bn)
      (qt := qf) (bt := bf) (P := P) (a := a) (above := above) (by rw [en]; exact n.2)
      (by rw [en]; exact hn) (by rw [ef]; exact f.2)
    rw [← ef] at hf
    rw [← eg] at hg
    obtain rfl : qg = qf := by
      by_contra he
      rw [Bool.eq_not_of_ne he] at hg
      exact hoff ((isSubsquare_edgeSquare_iff hM t _ bg).1 hg).1
    refine ((isSubsquare_edgeSquare_iff hM s qg bf).1 hf).2.trans
      (((isSubsquare_edgeSquare_iff hM t qg bg).1 hg).2.trans ?_).symm
    simp [hoff]
  have hnb := right_ne_zero_of_mul hnv
  have hfb := right_ne_zero_of_mul hfv
  have hgb := right_ne_zero_of_mul hgv
  obtain ⟨P, rfl | rfl⟩ := exists_axis_of_adjacent (adjacent_of_boundary_ne_zero hfb)
  · exact key P u hnb hfb hgb
  · rw [boundary_swap _ v (P.normal.translate v), neg_ne_zero] at hfb hnb hgb
    exact key P v hnb hfb hgb

open Classical in
/-- **A pass between subsquares of two squares is kept**: no new square is at a subedge. -/
theorem passes_split_of_ne (hM : 0 < M)
    (hslab : ∀ c ∈ slab, SameRegion (L.refined M).sheets c₁ c) (hc₁ : c₁ ∉ K)
    (h : (L.refined M).IsSampledAt K S next)
    (hline : ∀ v o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    {f g : (L.refined M).squares} (hfg : (L.refined M).Passes S next f g) {s t : Square}
    (hf : IsSubsquare M s f) (hg : IsSubsquare M t g) (hne : s ≠ t) :
    (L.split M slab above).Passes S next ⟨f, mem_split_of_mem f.2⟩ ⟨g, mem_split_of_mem g.2⟩ := by
  obtain ⟨u, v, hc, hfv, hgv, honly⟩ := hfg
  exact passes_of_subset (fun _ => mem_split_of_mem) (split_neg_keep L M slab above) hc hfv hgv
    honly fun n hn e => hne (eq_of_isSubsquare_at_new hM hslab hc₁ h hline hn (e.trans_ne hfv) hfv
      (hgv.trans_ne (neg_ne_zero.2 hfv)) hf hg)

open Classical in
/-- **The deep subsquares and the old squares off the faces stay within reach** through old
squares. -/
theorem reach_split_of_band {w : ℕ} (hw : 2 * w < M)
    (hreg : L.IsRegular) (h : L.IsSampledAt K S next) (hc₀ : c₀ ∉ K)
    (hc : SameRegion L.sheets c₀ (coarseCube M c₁))
    (hslab : ∀ c ∈ slab, SameRegion L.sheets c₀ (coarseCube M c))
    (hline : ∀ v o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    (hband : IsBandRank M w L.sheets ((L.refined M).splitRank slab above c₁))
    (hzero : ∀ s t : L.squares, L.Passes S next s t → ∃ k, IsDeep M w k ∧
      ∀ σ τ (f g : (L.refined M).squares), (f : Square) = columnAt M s σ k 0 →
        (g : Square) = columnAt M t τ k 0 →
          (L.refined M).Passes (refinedCurve M S next) (refinedNext M h.curve) f g →
            (L.refined M).splitRank slab above c₁ f = 0 ∧
              IsFallingColumn M w ((L.refined M).splitRank slab above c₁) s σ k ∧
              IsFallingColumn M w ((L.refined M).splitRank slab above c₁) t τ k)
    (f : (L.refined M).squares)
    (hf : ¬(L.refined M).Faces c₁ f ∨ ∃ t ∈ L.squares, IsDeepSubsquare M w t f) :
    ∃ r u v, curveChain (refinedCurve M S next) (refinedNext M h.curve) u v ≠ 0 ∧
      (L.split M slab above).edgeValue r u v ≠ 0 ∧ (r : Square) ∈ (L.refined M).squares ∧
      ReflTransGen (fun a b =>
        (L.split M slab above).Passes (refinedCurve M S next) (refinedNext M h.curve) a b ∧
          (b : Square) ∈ (L.refined M).squares) r ⟨f, mem_split_of_mem f.2⟩ := by
  have hM : 0 < M := by omega
  have hkeep : ∀ s ∈ L.sheets, ∀ s', IsSubsquare M s s' → (L.refined M).neg s' = L.neg s :=
    fun s _ s' hs => (refined_keep hM hs).1
  have hat := h.refine hreg hM (mem_refined hM) fun _ _ _ hs => refined_keep hM hs
  have hslab' : ∀ c ∈ slab, SameRegion (L.refined M).sheets c₁ c := fun c hc' =>
    (sameRegion_refined_iff hM).2 (hc.symm.trans (hslab c hc'))
  have hc₁ : c₁ ∉ coarseCube M ⁻¹' K := fun hK => hc₀ (h.regions _ _ hc.symm hK)
  have hval : ∀ (x : (L.refined M).squares) u v,
      (L.split M slab above).edgeValue ⟨x, mem_split_of_mem x.2⟩ u v =
        (L.refined M).edgeValue x u v :=
    edgeValue_of_subset (fun _ => mem_split_of_mem) (split_neg_keep L M slab above)
  have hstrip := fun (n : (L.split M slab above).squares) (a b : (L.refined M).squares) u v hn ha hb
    hnv => splitRank_lt_of_rim hM hslab' hc₁ hat hline n a b u v hn ha hb hnv
  have hcross : ∀ s t : L.squares, L.Passes S next s t → ∃ σ τ k l,
      IsFallingColumn M w ((L.refined M).splitRank slab above c₁) s σ k ∧
      IsFallingColumn M w ((L.refined M).splitRank slab above c₁) t τ l ∧
      (L.refined M).splitRank slab above c₁ (columnAt M s σ k 0) = 0 ∧
      ∃ x y : (L.refined M).squares, (x : Square) = columnAt M s σ k 0 ∧
        (y : Square) = columnAt M t τ l 0 ∧
          (L.split M slab above).Passes (refinedCurve M S next) (refinedNext M h.curve)
            ⟨x, mem_split_of_mem x.2⟩ ⟨y, mem_split_of_mem y.2⟩ := by
    intro s t hst
    obtain ⟨k, hk, hk'⟩ := hzero s t hst
    have hkM : k < M := by have := hk.2; omega
    obtain ⟨σ, τ, x, y, hx, hy, hxy⟩ := exists_subedge_passes (L' := L.refined M) (mem_refined hM)
      hkeep (curveChain_refined_subedge h.curve) hst hkM
    have hne : (s : Square) ≠ (t : Square) := by
      intro e
      obtain ⟨u, v, -, hs, ht, -⟩ := hst
      obtain rfl : s = t := Subtype.ext e
      omega
    obtain ⟨h0, hfs, hft⟩ := hk' σ τ x y hx hy hxy
    exact ⟨σ, τ, k, k, hfs, hft, hx ▸ h0, x, y, hx, hy,
      passes_split_of_ne hM hslab' hc₁ hat hline hxy (hx ▸ isSubsquare_columnAt σ hkM (by omega))
        (hy ▸ isSubsquare_columnAt τ hkM (by omega)) hne⟩
  rcases hf with hf | ⟨t, ht, hf⟩
  · exact reach_of_strip (fun _ => mem_split_of_mem) (split_neg_keep L M slab above) hw
      (mem_refined hM) hkeep (curveChain_refined_off h.curve) (curveChain_refined_subedge h.curve)
      h.reach _ hstrip hband hcross
      (fun n x u v hn hnv hxv => (exists_rim_pair hM hslab' hc₁ hat hline n
        ⟨x, mem_split_of_mem x.2⟩ u v hn x.2 hnv ((hval x u v).trans_ne hxv)).1) f hf
  · exact reach_deep_of_strip (fun _ => mem_split_of_mem) (split_neg_keep L M slab above) hw
      (mem_refined hM) hkeep (curveChain_refined_off h.curve) (curveChain_refined_subedge h.curve)
      h.reach _ hstrip hband hcross ⟨t, ht⟩ f hf

open Classical in
/-- **A split by a collar keeps a layout sampled**, if the rank keeps to bands, every pass has a
falling column of rank `0` and the squares over the region are within reach of the curve. -/
theorem isSampledAt_split_of_band {w : ℕ} (hw : 2 * w < M) (hreg : L.IsRegular)
    (h : L.IsSampledAt K S next) (hc₀ : c₀ ∉ K)
    (hc : SameRegion L.sheets c₀ (coarseCube M c₁))
    (hslab : ∀ c ∈ slab, SameRegion L.sheets c₀ (coarseCube M c))
    (hunate : ∀ v o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hside : ∀ v a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b))
    (hline : ∀ v o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    (hband : IsBandRank M w L.sheets ((L.refined M).splitRank slab above c₁))
    (hzero : ∀ s t : L.squares, L.Passes S next s t → ∃ k, IsDeep M w k ∧
      ∀ σ τ (f g : (L.refined M).squares), (f : Square) = columnAt M s σ k 0 →
        (g : Square) = columnAt M t τ k 0 →
          (L.refined M).Passes (refinedCurve M S next) (refinedNext M h.curve) f g →
            (L.refined M).splitRank slab above c₁ f = 0 ∧
              IsFallingColumn M w ((L.refined M).splitRank slab above c₁) s σ k ∧
              IsFallingColumn M w ((L.refined M).splitRank slab above c₁) t τ k)
    (hfed : ∀ t : (L.split M slab above).squares, (L.refined M).Touches c₁ (t : Square) →
      ∃ r u v, curveChain (refinedCurve M S next) (refinedNext M h.curve) u v ≠ 0 ∧
        (L.split M slab above).edgeValue r u v ≠ 0 ∧
        ReflTransGen ((L.split M slab above).Passes (refinedCurve M S next)
          (refinedNext M h.curve)) r t) :
    (L.split M slab above).IsSampledAt (coarseCube M ⁻¹' K ∪ ↑slab) (refinedCurve M S next)
      (refinedNext M h.curve) := by
  have hM : 0 < M := by omega
  have hat := h.refine hreg hM (mem_refined hM) fun _ _ _ hs => refined_keep hM hs
  have hslab' : ∀ c ∈ slab, SameRegion (L.refined M).sheets c₁ c := fun c hc' =>
    (sameRegion_refined_iff hM).2 (hc.symm.trans (hslab c hc'))
  have hc₁ : c₁ ∉ coarseCube M ⁻¹' K := fun hK => hc₀ (h.regions _ _ hc.symm hK)
  have hreach := reach_split_of_band hw hreg h hc₀ hc hslab hline hband hzero
  have hnew : ∀ n : (L.split M slab above).squares, (n : Square) ∉ (L.refined M).squares →
      (L.refined M).Touches c₁ (n : Square) := fun n hn => by
    have hch := (mem_split.1 (show (n : Square) ∈ (L.split M slab above).sheets from n.2)
      ).resolve_left hn
    rw [ne_eq, decide_eq_decide] at hch
    by_cases ht : (n : Square).cubeOn true ∈ slab
    · exact ⟨true, hslab' _ ht⟩
    · exact ⟨false, hslab' _ (by_contra fun hf => hch (iff_of_false ht hf))⟩
  have hval : ∀ (x : (L.refined M).squares) u v,
      (L.split M slab above).edgeValue ⟨x, mem_split_of_mem x.2⟩ u v =
        (L.refined M).edgeValue x u v :=
    edgeValue_of_subset (fun _ => mem_split_of_mem) (split_neg_keep L M slab above)
  have hcurve : ∀ n : (L.split M slab above).squares, (n : Square) ∉ (L.refined M).squares →
      ∀ u v, curveChain (refinedCurve M S next) (refinedNext M h.curve) u v ≠ 0 →
        (L.split M slab above).edgeValue n u v = 0 := fun n hn u v hcv => by
    by_contra hnv
    obtain ⟨t₀, t₁, -, -, e₀, e₁, hall⟩ := hat.knot u v hcv
    obtain ⟨-, g, hgm, -, hg, -⟩ := exists_rim_pair hM hslab' hc₁ hat hline n
      ⟨t₀, mem_split_of_mem t₀.2⟩ u v hn t₀.2 hnv ((hval t₀ u v).trans_ne (e₀.trans_ne hcv))
    rw [hval t₀ u v, e₀] at hg
    have hg' := (hval ⟨g, hgm⟩ u v).symm.trans hg
    rcases hall _ (hg'.trans_ne (neg_ne_zero.2 hcv)) with e | e <;> rw [e] at hg' <;> omega
  have hzone : ∀ t : (L.split M slab above).squares, (L.refined M).Touches c₁ (t : Square) →
      (L.refined M).IsEnteredWithin (L.split M slab above) (refinedCurve M S next)
        (refinedNext M h.curve) c₁ t := fun t ht => by
    obtain ⟨r, u, v, hcv, hr, hp⟩ := hfed t ht
    exact isEnteredWithin_of_reach (fun _ => mem_split_of_mem) (split_neg_keep L M slab above)
      hcurve hnew
      (fun n x u v hn hnv hxv => (exists_rim_pair hM hslab' hc₁ hat hline n
        ⟨x, mem_split_of_mem x.2⟩ u v hn x.2 hnv ((hval x u v).trans_ne hxv)).1)
      hcv hr hp ht
  have H := isSampledInsertion_split_of_zone (above := above) hM hreg hslab' hc₁ hat hunate hside
    hline hzone
  refine H.isSampledAt (fun f hf => ?_) hat
  obtain ⟨r, u, v, hcv, hr, -, hpath⟩ := hreach f (.inl hf)
  exact ⟨r, u, v, hcv, hr, ReflTransGen.mono (fun _ _ hab => hab.1) _ _ hpath⟩

end FloerLinks.Lattice.Layout
