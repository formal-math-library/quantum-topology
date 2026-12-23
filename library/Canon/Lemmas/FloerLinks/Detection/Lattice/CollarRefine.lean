/-
Lemmas only: a collared region stays collared when the lattice is refined.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Collared
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefinedValues
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitRegions

/-!
# Collared regions in refined layouts

Three squares meet at a fine edge only on a subedge, where they are as at the coarse edge; and
squares are reached off the faces as in the layout.  So a collared region stays collared in the
refined layout, for the refined curve.

## Main results

* `FloerLinks.Lattice.Layout.IsCollaredAt.refined`
-/

open Grid.Cubical Relation
open FloerLinks.Detection (edgeSquare sidePlane boundary_swap refinedCurve refinedNext
  exists_edgeSquare exists_axis_of_adjacent adjacent_of_boundary_ne_zero)

namespace FloerLinks.Lattice.Layout

variable {L : Layout} {M : ℕ} {S : Finset Vertex} {next : Equiv.Perm Vertex} {c₀ c : Vertex}

/-- A fine square faces a region over an old one exactly when its coarse square faces that. -/
theorem faces_refined_iff (hM : 0 < M) (hc : SameRegion L.sheets c₀ (coarseCube M c))
    {s' : (L.refined M).squares} {s : L.squares} (h : IsSubsquare M (s : Square) s') :
    (L.refined M).Faces c s' ↔ L.Faces c₀ s := by
  refine exists_congr fun up => ?_
  rw [sameRegion_refined_iff hM, h.coarseCube_cubeOn hM up]
  exact ⟨hc.trans, hc.symm.trans⟩

/-- **Corners of one kind stay excluded** when the lattice is refined. -/
theorem noCorner_refined (hS : IsCurve S next) (hM : 0 < M) {p : L.squares → Prop}
    {p' : (L.refined M).squares → Prop}
    (hp : ∀ (s' : (L.refined M).squares) (s : L.squares),
      IsSubsquare M (s : Square) s' → p' s' → p s)
    (h : ∀ u v (s t r : L.squares), curveChain S next u v = 0 → r ≠ s → r ≠ t →
      L.edgeValue r u v ≠ 0 → L.edgeValue s u v ≠ 0 → L.edgeValue t u v ≠ 0 →
        p s → p t → L.edgeValue t u v = L.edgeValue s u v)
    (u v : Vertex) (s t r : (L.refined M).squares)
    (hcv : curveChain (refinedCurve M S next) (refinedNext M hS) u v = 0) (hrs : r ≠ s)
    (hrt : r ≠ t) (hr : (L.refined M).edgeValue r u v ≠ 0) (hs : (L.refined M).edgeValue s u v ≠ 0)
    (ht : (L.refined M).edgeValue t u v ≠ 0) (hfs : p' s) (hft : p' t) :
    (L.refined M).edgeValue t u v = (L.refined M).edgeValue s u v := by
  set C := curveChain (refinedCurve M S next) (refinedNext M hS)
  have hswap : ∀ (x : (L.refined M).squares) (u v : Vertex),
      (L.refined M).edgeValue x v u = -(L.refined M).edgeValue x u v :=
    fun x u v => by simp [edgeValue, Detection.edgeSign, boundary_swap _ u v]
  have key : ∀ (P : Plane) (a : Vertex), C a (P.normal.translate a) = 0 →
      (L.refined M).edgeValue r a (P.normal.translate a) ≠ 0 →
      (L.refined M).edgeValue s a (P.normal.translate a) ≠ 0 →
      (L.refined M).edgeValue t a (P.normal.translate a) ≠ 0 →
      (L.refined M).edgeValue t a (P.normal.translate a) =
        (L.refined M).edgeValue s a (P.normal.translate a) := by
    intro P a hc₀ hr hs ht
    by_cases hst : s = t
    · rw [hst]
    have data : ∀ x : (L.refined M).squares,
        (L.refined M).edgeValue x a (P.normal.translate a) ≠ 0 →
        ∃ q b, edgeSquare P a q b = x ∧ OnCoarse M a (sidePlane P q) := fun x hx => by
      obtain ⟨q, b, e⟩ := exists_edgeSquare (right_ne_zero_of_mul hx)
      obtain ⟨x₀, -, hsub⟩ := (mem_refined hM _).1 x.2
      exact ⟨q, b, e, ((isSubsquare_edgeSquare_iff hM x₀ q b).1 (e.symm ▸ hsub)).1⟩
    obtain ⟨qr, br, er, hqr⟩ := data r hr
    obtain ⟨qs, bs, es, hqs⟩ := data s hs
    obtain ⟨qt, bt, et, hqt⟩ := data t ht
    have hon : ∀ q, OnCoarse M a (sidePlane P q) := fun q => by
      by_contra hq
      have one : ∀ q', OnCoarse M a (sidePlane P q') → q' = !q := fun q' h' =>
        Bool.eq_not_of_ne fun e => hq (e ▸ h')
      obtain rfl := one qr hqr
      obtain rfl := one qs hqs
      obtain rfl := one qt hqt
      have hne : ∀ {x y : (L.refined M).squares} {b b' : Bool}, x ≠ y →
          edgeSquare P a (!q) b = x →
          edgeSquare P a (!q) b' = y → b ≠ b' :=
        fun hxy ex ey e => hxy (Subtype.ext (ex.symm.trans (e ▸ ey)))
      have h₁ := hne hrs er es
      have h₂ := hne hrt er et
      have h₃ := hne hst es et
      cases br <;> cases bs <;> cases bt <;> contradiction
    -- the squares of the layout at the edge below
    have down : ∀ (x : (L.refined M).squares) q b, edgeSquare P a q b = x →
        ∃ x₀ : L.squares, (x₀ : Square) = edgeSquare P (coarseCube M a) q b ∧
          IsSubsquare M (x₀ : Square) x ∧
          (L.refined M).edgeValue x a (P.normal.translate a) =
            L.edgeValue x₀ (coarseCube M a) (P.normal.translate (coarseCube M a)) := by
      intro x q b e
      obtain ⟨x₀, hx₀, hsub⟩ := (mem_refined hM _).1 x.2
      have ex : x₀ = edgeSquare P (coarseCube M a) q b := by
        have := ((isSubsquare_edgeSquare_iff hM x₀ q b).1 (e.symm ▸ hsub)).2
        simpa [hon] using this
      refine ⟨⟨x₀, hx₀⟩, ex, hsub, ?_⟩
      simp only [edgeValue, Detection.edgeSign,
        orientation_subsquare (refined_keep (L := L) hM hsub).1 hsub]
      rw [ex, ← e, boundary_edgeSquare, boundary_edgeSquare]
    obtain ⟨r₀, hr₀, hrsub, hrv⟩ := down r qr br er
    obtain ⟨s₀, hs₀, hssub, hsv⟩ := down s qs bs es
    obtain ⟨t₀, ht₀, htsub, htv⟩ := down t qt bt et
    have hdiff : ∀ {x y : (L.refined M).squares} {x₀ y₀ : L.squares} {q b q' b' : _}, x ≠ y →
        edgeSquare P a q b = x → edgeSquare P a q' b' = y →
        (x₀ : Square) = edgeSquare P (coarseCube M a) q b →
        (y₀ : Square) = edgeSquare P (coarseCube M a) q' b' → x₀ ≠ y₀ := by
      intro x y x₀ y₀ q b q' b' hxy ex ey ex₀ ey₀ e
      have := Detection.edgeSquare_injective (a₁ := (q, b)) (a₂ := (q', b'))
        (ex₀.symm.trans (e ▸ ey₀))
      simp only [Prod.mk.injEq] at this
      exact hxy (Subtype.ext (ex.symm.trans (this.1 ▸ this.2 ▸ ey)))
    rw [htv, hsv]
    refine h _ _ s₀ t₀ r₀ ?_ (hdiff hrs er es hr₀ hs₀) (hdiff hrt er et hr₀ ht₀)
      (hrv ▸ hr) (hsv ▸ hs) (htv ▸ ht) (hp s s₀ hssub hfs) (hp t t₀ htsub hft)
    rw [← Detection.curveChain_refined_of_piece hS (Detection.isPiece_of_onCoarse hM hon)]
    exact hc₀
  obtain ⟨P, rfl | rfl⟩ :=
    exists_axis_of_adjacent (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hr))
  · exact key P u hcv hr hs ht
  · simp only [hswap _ v, ne_eq, neg_eq_zero] at hr hs ht ⊢
    have hcv' : C v (P.normal.translate v) = 0 := by
      have e : C v (P.normal.translate v) = -C (P.normal.translate v) v := by
        simp [C, curveChain]
      rw [e, show C (P.normal.translate v) v = 0 from hcv, neg_zero]
    rw [key P v hcv' hr hs ht]

/-- **A collared region stays collared** when the lattice is refined. -/
theorem IsCollaredAt.refined (h : L.IsCollaredAt S next c₀) (hS : IsCurve S next) (hM : 0 < M)
    (hc : SameRegion L.sheets c₀ (coarseCube M c)) :
    (L.refined M).IsCollaredAt (refinedCurve M S next) (refinedNext M hS) c where
  noCorner := noCorner_refined hS hM (fun _ _ hs hf => (faces_refined_iff hM hc hs).1 hf) h.noCorner
  reach f hf := by
    let U : Set Square := {x | ∃ up, SameRegion L.sheets c₀ (x.cubeOn up)}
    obtain ⟨t, ht, hsub⟩ := (mem_refined hM _).1 f.2
    have out : ∀ (x : (L.refined M).squares),
        (∃ x₀ ∈ L.squares, x₀ ∉ U ∧ IsSubsquare M x₀ x) → ¬(L.refined M).Faces c x :=
      fun x ⟨x₀, hx₀, hU, hs⟩ hx => hU ((faces_refined_iff hM hc (s := ⟨x₀, hx₀⟩) hs).1 hx)
    obtain ⟨r, u, v, hcv, hr, hrU, hpath⟩ := reach_refine_off (S := refinedCurve M S next)
      (next := refinedNext M hS) hM (mem_refined hM)
      (fun s _ s' hs => (refined_keep (L := L) hM hs).1) (curveChain_refined_off hS)
      (curveChain_refined_subedge hS) U (fun s hs => h.reach s hs)
      (t := ⟨t, ht⟩) (fun hU => hf ((faces_refined_iff hM hc (s := ⟨t, ht⟩) hsub).2 hU)) hsub
    exact ⟨r, u, v, hcv, hr, out r hrU,
      ReflTransGen.mono (fun _ b hab => ⟨hab.1, out b hab.2⟩) _ _ hpath⟩

end FloerLinks.Lattice.Layout
