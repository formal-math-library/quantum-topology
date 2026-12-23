/-
Erasing the crossings in a disc whose strands are stacked, for the unoriented value.
-/
import Canon.Lemmas.LinkPoly.Mutation.InsideWrithe
import Canon.Lemmas.LinkPoly.KauffmanExistence

/-!
# The value of an unoriented diagram with stacked strands in a disc

The value computed for Kauffman's invariant of regular isotopy is multiplied by `a` to the sum of
the signs inside when all crossings in a disc with stacked strands are erased, provided that this
sum does not depend on the directions inside.  The proof switches the crossings outside towards
a stacking of the whole diagram, as for the oriented value.

## Main statements

* `LinkPoly.KauffmanDescent.value_switch_of_isCurlAt`: the value after changing a curl.
* `LinkPoly.KauffmanDescent.value_eq_of_erases_inside`: erasing all crossings inside the disc.
-/

namespace LinkPoly

namespace KauffmanDescent

open Diagram Diagram.PD

variable {R : Type*} [CommRing R] {κ : R} {a : Rˣ} {z δ : R}

/-- **Changing a curl.** -/
theorem value_switch_of_isCurlAt (hκ : κ * κ = 1)
    (hz : z * (δ - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) {D : PD} (hD : D.IsPlanar)
    {c : D.Crossing} (hc : D.IsCurlAt c) (o : D.Orientation) :
    value κ a z δ (switch D c) =
      ((a ^ (-2 * D.sign o c) : Rˣ) : R) * value κ a z δ D := by
  obtain ⟨j, hj⟩ := hc
  obtain ⟨X, he, hX⟩ := hD.exists_erases_curl (d := (c, j)) hj
  obtain ⟨f, r, hvia⟩ := he
  have G := good hκ hz D.numCrossings
  have hv : (switch D c).isOver (c, j) = !D.isOver (c, j) := if_pos rfl
  rw [D.sign_of_edge_eq_rot o (c, j) hj,
    G.curl (!D.isOver (c, j)) X D hX hD le_rfl ⟨(c, j), hj, (Bool.not_not _).symm, f, r, hvia⟩,
    G.curl (D.isOver (c, j)) X (switch D c) hX (switch_isPlanar hD c) le_rfl
      ⟨(c, j), hj, hv, f, r, erasesVia_switch_of_mem hvia (List.mem_singleton_self _)⟩]
  cases D.isOver (c, j)
  · show ((a⁻¹ : Rˣ) : R) * _ = ((a ^ (-2 * 1 : ℤ) : Rˣ) : R) * ((a : R) * _)
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add_one]
    norm_num
  · show (a : R) * _ = ((a ^ (-2 * -1 : ℤ) : Rˣ) : R) * (((a⁻¹ : Rˣ) : R) * _)
    rw [← mul_assoc, ← Units.val_mul, ← zpow_sub_one]
    norm_num

/-- **Stacked strands in a disc pulled straight.**  Let the strands in a disc whose ends are
curls be stacked by a layout, and let the sum of the signs inside be `w` for all directions
inside.  Then the value is `a ^ w` times the value of the diagram with the crossings inside
erased. -/
theorem value_eq_of_erases_inside (hκ : κ * κ = 1)
    (hz : z * (δ - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) {X Y : PD} (hX : X.IsPlanar)
    (hY : Y.IsPlanar) (Δ : CutDisc Y) (hΔ : Δ.IsCurled) {m : ZMod 4 → ZMod 4} {k₁ k₂ : ZMod 4}
    {h : Y.Dart → ℕ} {zone : Y.Dart → Fin 4} (hL : Δ.IsLayout m k₁ k₂ h zone)
    (hm : ∀ k, m (m k) = k ∧ m k ≠ k) (h21 : k₂ ≠ k₁) (h2m : k₂ ≠ m k₁)
    (hin : ∀ c, Δ.inside c = true → Y.oddOver c = target Y h c) {w : ℤ}
    (hw : ∀ χ : Y.Dart → Bool, (∀ d, Δ.inside d.1 = true → χ (Y.opp d) = !χ d) →
      (∀ d, Δ.inside d.1 = true → Δ.inside (Y.edge d).1 = true → χ (Y.edge d) = !χ d) →
      Δ.insideWrithe χ = w)
    {cs : List Y.Crossing} (hcs : cs.Nodup) (hmem : ∀ c, c ∈ cs ↔ Δ.inside c = true)
    (he : Y.Erases cs X) :
    value κ a z δ Y = ((a ^ w : Rˣ) : R) * value κ a z δ X := by
  classical
  induction hn : Y.numCrossings using Nat.strong_induction_on generalizing X Y with
  | _ n ih =>
  obtain ⟨H, hH, htarget⟩ := hL.exists_completion hY hm h21 h2m
  have hinH : ∀ c, Δ.inside c = true → Y.oddOver c = target Y H c := fun c hc =>
    (hin c hc).trans (htarget c hc).symm
  clear htarget
  induction hk : (badSet Y (target Y H)).card using Nat.strong_induction_on
    generalizing X Y with
  | _ k ih' =>
  obtain ⟨o⟩ := Y.nonempty_orientation
  obtain ⟨oX, f, r, hvia, hdir⟩ := he.exists_erasesCarrying o
  by_cases hb : (badSet Y (target Y H)).Nonempty
  · obtain ⟨c, hc⟩ := hb
    have hco : Δ.inside c = false := by
      cases hci : Δ.inside c
      · rfl
      · exact absurd (hinH c hci) (mem_badSet.1 hc)
    obtain ⟨x, rfl⟩ := hvia.exists_eq_of_notMem (y := c) fun hm' => by
      simp [(hmem c).1 hm'] at hco
    have hsign : X.sign oX x = Y.sign o (f x) :=
      (sign_eq_of_dart_eq oX o x (f x) (r x) (hvia.2.2.2.2 x) (hdir x)).symm
    have hne : ∀ c', Δ.inside c' = true → c' ≠ f x := fun c' hc' e => by
      rw [e, hco] at hc'
      simp at hc'
    have hinS : ∀ (g : Y.Dart → ℕ),
        (∀ c', Δ.inside c' = true → Y.oddOver c' = target Y g c') →
        ∀ c', Δ.inside c' = true → (switch Y (f x)).oddOver c' = target (switch Y (f x)) g c' :=
      fun g hg c' hc' => (if_neg (hne c' hc')).trans (hg c' hc')
    have eSw : value κ a z δ (switch Y (f x)) =
        ((a ^ w : Rˣ) : R) * value κ a z δ (switch X x) := by
      refine ih' _ (hk ▸ card_badSet_switch hc) (X := switch X x) (Y := switch Y (f x))
        (switch_isPlanar hX x) (switch_isPlanar hY (f x)) (Δ.crossingChange (f x))
        (fun c' hc' => hΔ c' hc')
        ⟨hL.opp, hL.injective, hL.lt_of_zone_lt, hL.zone_edge, hL.zone_innerEnd, hL.between₁,
          hL.between₂, hL.arc_cut, hL.circle_cut⟩
        (hinS h hin) (fun χ h1 h2 => ?_) hcs hmem ⟨f, r, hvia.crossingChange x⟩ hn H
        (hH.switch (f x)) (hinS H hinH) rfl
      refine Eq.trans (Finset.sum_congr rfl fun c' _ => if_ctx_congr Iff.rfl (fun hc' => ?_)
        fun _ => rfl) (hw χ h1 h2)
      exact congrArg (fun v : Bool => if (χ (c', 0) == χ (c', 1)) != v then (1 : ℤ) else -1)
        (if_neg (hne c' hc'))
    by_cases hce : Δ.IsEnd (f x)
    · -- an end: both changes are changes of curls
      have hcurl : X.IsCurlAt x := by
        obtain ⟨j, hj⟩ := hΔ _ hce
        refine ⟨j - r x, ?_⟩
        have he1 := hvia.2.2.2.1 x (j - r x)
        have hfx : f x ∉ cs := fun hm' => by simp [(hmem _).1 hm'] at hco
        rw [sub_add_cancel, straightened_eq_edge_of_notMem hcs (d := (f x, j)) hfx
          (by rw [hj]; exact hfx), hj] at he1
        simp only [Prod.mk.injEq] at he1
        refine Prod.ext (hvia.2.1 he1.1.symm) ?_
        rw [show j - r x + 1 = j + 1 - r x by ring, he1.2,
          show (X.edge (x, j - r x)).1 = x from hvia.2.1 he1.1.symm, add_sub_cancel_right]
      rw [value_switch_of_isCurlAt hκ hz hY (hΔ _ hce) o,
        value_switch_of_isCurlAt hκ hz hX hcurl oX, hsign, mul_left_comm] at eSw
      exact (Units.mul_right_inj _).1 eSw
    · have hcs' : ∀ c' ∈ cs, c' ≠ f x := fun c' hc' => hne c' ((hmem c').1 hc')
      have eRes : ∀ b, value κ a z δ (Y.resolve (f x) b) =
          ((a ^ w : Rˣ) : R) * value κ a z δ (X.resolve x b) := by
        intro b
        let cs₁ : List (Y.resolve (f x) b).Crossing :=
          cs.pmap (fun c' hc' => unskip (f x) c' hc') hcs'
        have hmap : cs₁.map (skip (f x)) = cs := by
          show (cs.pmap _ hcs').map _ = cs
          rw [List.map_pmap]
          exact (List.pmap_congr_left cs (g := fun c' (_ : c' ≠ f x) => c') (H₂ := hcs')
            fun _ _ _ _ => skip_unskip _ _ _).trans (List.pmap_eq_self.2 fun _ _ => rfl)
        have hcs₁ : cs₁.Nodup := List.Nodup.of_map _ (hmap.symm ▸ hcs)
        refine ih (Y.resolve (f x) b).numCrossings ?_ (hX.resolve x b) (hY.resolve (f x) b)
          (Δ.resolve hce b) (hΔ.resolve hce b) (hL.resolve hce hco b) (fun y hy => hin _ hy)
          (fun χ h1 h2 => ?_) hcs₁ (fun y => ?_) ⟨_, _, hvia.resolve x b hmap⟩ rfl
        · have := Fin.pos (f x)
          show Y.numCrossings - 1 < n
          omega
        · let χ₀ : Y.Dart → Bool := fun d =>
            if e : d.1 = f x then false else χ (CutDisc.keptDart b d e)
          have hχ : ∀ u, χ₀ (Y.resolveDart (f x) b u) = χ u := fun u => by
            simp only [χ₀, dif_neg (Y.resolveDart_fst_ne (f x) b u)]
            exact congrArg χ (Y.resolveDart_injective (f x) b (CutDisc.resolveDart_keptDart b _ _))
          have hins : ∀ d, Δ.inside d.1 = true → ∃ u, Y.resolveDart (f x) b u = d := fun d hd =>
            ⟨_, CutDisc.resolveDart_keptDart b d (hne _ hd)⟩
          refine Eq.trans ?_ (hw χ₀ (fun d hd => ?_) fun d hd hde => ?_)
          · refine Eq.trans ?_ (sum_skip (f x) _)
            rw [if_neg (by simp [hco]), zero_add]
            refine Finset.sum_congr rfl fun y _ => if_congr Iff.rfl ?_ rfl
            show (if (χ (y, 0) == χ (y, 1)) != (Y.resolve (f x) b).isOver (y, 1) then (1 : ℤ)
              else -1) = if (χ₀ (Y.resolveDart (f x) b (y, 0)) ==
                χ₀ (Y.resolveDart (f x) b (y, 1))) != Y.isOver (skip (f x) y, 1) then 1 else -1
            rw [hχ, hχ]
            rfl
          · obtain ⟨u, rfl⟩ := hins d hd
            rw [show Y.opp (Y.resolveDart (f x) b u) =
              Y.resolveDart (f x) b ((Y.resolve (f x) b).opp u) from rfl, hχ, hχ]
            exact h1 u hd
          · obtain ⟨u, rfl⟩ := hins d hd
            have e := Y.resolveDart_edge_of_ne (f x) b u (Δ.edge_fst_ne_of_inside hce hco hd)
            rw [← e, hχ, hχ]
            refine h2 u hd ?_
            show Δ.inside (skip (f x) ((Y.resolve (f x) b).edge u).1) = true
            rw [← e] at hde
            exact hde
        · show y ∈ cs₁ ↔ Δ.inside (skip (f x) y) = true
          rw [← hmem, ← hmap]
          exact (List.mem_map_of_injective (skip_injective (f x))).symm
      have sX := (good hκ hz X.numCrossings).skein hκ exists_isStacking _ X hX rfl le_rfl x
      have sY := (good hκ hz Y.numCrossings).skein hκ exists_isStacking _ Y hY rfl le_rfl (f x)
      rw [sY, sX, eSw, eRes false, eRes true]
      ring
  · -- both diagrams are stacked
    rw [Finset.not_nonempty_iff_eq_empty] at hb
    have hbX : badSet X (target X (H ∘ relabelDart f r)) = ∅ :=
      badSet_target_relabelDart_eq_empty hvia hH hb
    have hstd : ∀ c, Y.oddOver c = target Y H c := fun c => by
      by_contra hne
      exact Finset.notMem_empty c (hb ▸ mem_badSet.2 hne)
    have hstdX : ∀ x, X.oddOver x = target X (H ∘ relabelDart f r) x := fun x => by
      by_contra hne
      exact Finset.notMem_empty x (hbX ▸ mem_badSet.2 hne)
    have hHX := hH.of_erasesVia hcs hvia
    have hwr : Y.writhe o = X.writhe oX + w := by
      rw [writhe_eq_add_sum_of_erased oX o cs f r hvia.2.1 hvia.2.2.1 hvia.2.2.2.2 hdir,
        add_right_inj, ← hw o.out (fun d _ => o.out_opp d) fun d _ _ => o.out_edge d,
        CutDisc.insideWrithe, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun c _ => (signOf_out o c).symm
      ext c
      simp [hmem]
    rw [(good hκ hz Y.numCrossings).value_of_badSet_eq_empty hY le_rfl hH hb,
      (good hκ hz X.numCrossings).value_of_badSet_eq_empty hX le_rfl hHX hbX,
      ← writhe_eq_selfWrithe_of_standard hY hH hstd o,
      ← writhe_eq_selfWrithe_of_standard hX hHX hstdX oX, hwr,
      ErasesVia.numComponents_eq hcs hvia, zpow_add, Units.val_mul]
    ring

end KauffmanDescent

end LinkPoly
