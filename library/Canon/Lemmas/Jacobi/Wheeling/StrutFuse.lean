import Canon.Lemmas.Jacobi.Wheeling.FuseFlip
import Canon.Lemmas.Jacobi.Wheeling.GraftAt
import Canon.Lemmas.Jacobi.Wheeling.RecolourAll

/-!
# Merging legs into the ends of a strut

Single-vertex facts about the sum of all mergings `Jacobi.TangleSpace.fuseSum` on the product of
a diagram with one strut between two plain colours.

* Merging a leg into one end of the strut or into the other gives opposite classes, since the two
  new vertices differ by their orientation: `Jacobi.TangleSpace.fuseSum_mul_struts_symm`.
* Grafting a diagram with one root into an end of a strut gives the diagram in which the other
  end of the strut is merged into the root, the root then taking the colour of that end:
  `Jacobi.TangleSpace.graftAt_struts`.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- The legs at a colour of two stacked diagrams, when the first has one leg there and the second
none. -/
theorem stack_legs_eq_singleton_left (D E : TangleDiagram S) {c : S} {q : D.L}
    (hD : D.legs c = [q]) (hE : E.legs c = []) : (D.stack E).legs c = [Sum.inl q] := by
  change (D.legs c).map Sum.inl ++ (E.legs c).map Sum.inr = _
  rw [hD, hE]
  rfl

/-- The legs at a colour of two stacked diagrams, when the first has no leg there and the second
has one. -/
theorem stack_legs_eq_singleton_right (D E : TangleDiagram S) {c : S} {v : E.L}
    (hD : D.legs c = []) (hE : E.legs c = [v]) : (D.stack E).legs c = [Sum.inr v] := by
  change (D.legs c).map Sum.inl ++ (E.legs c).map Sum.inr = _
  rw [hD, hE]
  rfl

variable {k : Type*} [CommRing k] {κ : S → SiteKind} {s r : S}

/-- The sum of all mergings on a diagram with one leg of each of the two colours is the diagram
in which the two legs are merged. -/
theorem fuseSum_eq_of_legs_eq_singleton (X : TangleDiagram S) {p q : X.L} (hpq : p ≠ q)
    (hs : X.legs s = [p]) (hr : X.legs r = [q]) :
    fuseSum k κ s r X = TangleSpace.of k κ (X.fuse p q hpq) := by
  unfold fuseSum
  rw [Finset.sum_eq_single q
      (fun l _ hl => Finset.sum_eq_zero fun v _ =>
        fuseTerm_of_notMem_right X (by rw [hr]; simpa using hl))
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single p
      (fun v _ hv => fuseTerm_of_notMem_left X (by rw [hs]; simpa using hv))
      (fun h => absurd (Finset.mem_univ _) h)]
  exact fuseTerm_of_ne X hpq (by rw [hs]; exact List.mem_singleton_self _)
    (by rw [hr]; exact List.mem_singleton_self _)

/-- In a diagram whose only leg of colour `e` and whose only leg of colour `ρ` are the two ends
of one edge, the sum of all mergings of the legs of a third colour `r` into the first end is the
opposite of the sum of all mergings into the second end. -/
theorem fuseSum_eq_neg_of_strut (X : TangleDiagram S) {ρ e r : S} (hrρ : r ≠ ρ) (hre : r ≠ e)
    {p p' : X.L} (hle : X.legs e = [p]) (hlρ : X.legs ρ = [p'])
    (hpp' : X.graph.pair (Sum.inr p) = Sum.inr p') :
    fuseSum k κ e r X = - fuseSum k κ ρ r X := by
  unfold fuseSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single p
      (fun v _ hv => fuseTerm_of_notMem_left X (by rw [hle]; simpa using hv))
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single p'
      (fun v _ hv => fuseTerm_of_notMem_left X (by rw [hlρ]; simpa using hv))
      (fun h => absurd (Finset.mem_univ _) h)]
  by_cases hq : q ∈ X.legs r
  · have hqe : p ≠ q := fun h =>
      X.legs_disjoint e r (Ne.symm hre) (by rw [hle]; exact List.mem_singleton_self _) (h ▸ hq)
    have hqρ : p' ≠ q := fun h =>
      X.legs_disjoint ρ r (Ne.symm hrρ) (by rw [hlρ]; exact List.mem_singleton_self _) (h ▸ hq)
    rw [fuseTerm_of_ne X hqe (by rw [hle]; exact List.mem_singleton_self _) hq,
      fuseTerm_of_ne X hqρ (by rw [hlρ]; exact List.mem_singleton_self _) hq]
    exact of_fuse_strut X hqe hqρ hpp'
  · rw [fuseTerm_of_notMem_right X hq, fuseTerm_of_notMem_right X hq, neg_zero]

section

variable [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- The cross term of the sum of all mergings on two stacked diagrams, the first with one leg of
the merged colour and the second with one leg of the kept colour: the diagram in which the
former is merged into the latter. -/
theorem crossFuse_eq_of_legs_eq_singleton (D Y : TangleDiagram S) {q : D.L} {v : Y.L}
    (hD : D.legs r = [q]) (hY : Y.legs s = [v]) :
    crossFuse k κ s r D Y
      = TangleSpace.of k κ ((D.stack Y).fuse (Sum.inr v) (Sum.inl q) Sum.inr_ne_inl) := by
  unfold crossFuse
  have hq : ∀ l : D.L, l ≠ q → (Sum.inl l : D.L ⊕ Y.L) ∉ (D.stack Y).legs r := fun l hl h => by
    have := (inl_mem_stack_legs D Y r l).mp h
    rw [hD] at this
    exact hl (List.mem_singleton.mp this)
  have hv : ∀ w : Y.L, w ≠ v → (Sum.inr w : D.L ⊕ Y.L) ∉ (D.stack Y).legs s := fun w hw h => by
    have := (inr_mem_stack_legs D Y s w).mp h
    rw [hY] at this
    exact hw (List.mem_singleton.mp this)
  rw [Finset.sum_eq_single q
      (fun l _ hl => Finset.sum_eq_zero fun w _ => fuseTerm_of_notMem_right (D.stack Y) (hq l hl))
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single v
      (fun w _ hw => fuseTerm_of_notMem_left (D.stack Y) (hv w hw))
      (fun h => absurd (Finset.mem_univ _) h)]
  exact fuseTerm_of_ne (D.stack Y) Sum.inr_ne_inl
    ((inr_mem_stack_legs D Y s v).mpr (by rw [hY]; exact List.mem_singleton_self _))
    ((inl_mem_stack_legs D Y r q).mpr (by rw [hD]; exact List.mem_singleton_self _))

end

variable [DecidableEq S]

/-- In a diagram followed by one strut, the two ends of the strut are joined by an edge. -/
theorem stack_struts_pair_inr (D : TangleDiagram S) (ρ e : S) (hρe : ρ ≠ e) :
    (D.stack (struts ρ e hρe 1)).graph.pair (Sum.inr (Sum.inr (Sum.inr 0)))
      = Sum.inr (Sum.inr (Sum.inl 0)) :=
  Diagram.sum_pair_inr D.graph (struts ρ e hρe 1).graph (Sum.inr (Sum.inr 0))

/-- The legs of one strut at its first site. -/
theorem struts_one_legs_left {z x : S} (hzx : z ≠ x) :
    ((struts z x hzx 1).legs z : List (Fin 1 ⊕ Fin 1)) = [Sum.inl 0] :=
  struts_legs_left z x hzx 1

/-- Merging the first end of a strut into the only root `q` of a diagram and moving the root to
the colour of that end, or merging the root into that end, gives opposite classes. -/
theorem of_recolour_fuse_stack_struts (D : TangleDiagram S) {a r t : S}
    (hr : κ r = SiteKind.asterisk) (ht : κ t = SiteKind.asterisk) (hat : t ≠ a) (hrt : r ≠ t)
    (hra : r ≠ a) {q : D.L} (hq : D.legs r = [q]) (hDt : D.legs t = []) :
    TangleSpace.of k κ (((D.stack (struts t a hat 1)).fuse (Sum.inl q) (Sum.inr (Sum.inl 0))
        Sum.inl_ne_inr).recolour r t Finset.univ)
      = - TangleSpace.of k κ ((D.stack (struts t a hat 1)).fuse (Sum.inr (Sum.inl 0)) (Sum.inl q)
        Sum.inr_ne_inl) := by
  have hZr : (D.stack (struts t a hat 1)).legs r = [Sum.inl q] :=
    stack_legs_eq_singleton_left D _ hq (struts_legs_of_ne t a hat 1 hrt hra)
  have hZt : (D.stack (struts t a hat 1)).legs t = [Sum.inr (Sum.inl 0)] :=
    stack_legs_eq_singleton_right D _ hDt (struts_one_legs_left hat)
  exact of_recolour_fuse (k := k) (κ := κ) (D.stack (struts t a hat 1))
    (p := Sum.inr (Sum.inl 0)) (q := Sum.inl q) Sum.inr_ne_inl Sum.inl_ne_inr
    (cp := t) (cq := r) (by rw [hZt]; exact List.mem_singleton_self _)
    (by rw [hZr]; exact List.mem_singleton_self _) (Or.inl ht) (Or.inl hr)
    (Finset.univ : Finset ((D.stack (struts t a hat 1)).fuse (Sum.inl q) (Sum.inr (Sum.inl 0))
      Sum.inl_ne_inr).L)
    (fun b hb => by
      rw [hZr] at hb
      exact ⟨fun _ => List.mem_singleton.mp hb, fun _ => Finset.mem_univ
        (α := ((D.stack (struts t a hat 1)).fuse (Sum.inl q) (Sum.inr (Sum.inl 0))
          Sum.inl_ne_inr).L) b⟩)

/-- The diagram in which the first end of a strut is merged into a leg of another diagram does
not depend on the colour of that end. -/
theorem fuse_stack_struts_congr (D : TangleDiagram S) (q : D.L) {t t' e : S} (hte : t ≠ e)
    (ht'e : t' ≠ e) :
    (D.stack (struts t e hte 1)).fuse (Sum.inl q) (Sum.inr (Sum.inl 0)) Sum.inl_ne_inr
      = (D.stack (struts t' e ht'e 1)).fuse (Sum.inl q) (Sum.inr (Sum.inl 0)) Sum.inl_ne_inr := by
  have key : ∀ (c : S) (hce : c ≠ e) (s : S),
      (((struts c e hce 1).legs s).map
          (Sum.inr : Fin 1 ⊕ Fin 1 → D.L ⊕ (Fin 1 ⊕ Fin 1))).filterMap
        (fun a => if h : a ≠ Sum.inr (Sum.inl 0) then
          some (⟨a, h⟩ : {l : D.L ⊕ (Fin 1 ⊕ Fin 1) // l ≠ Sum.inr (Sum.inl 0)}) else none)
      = if s = e then [⟨Sum.inr (Sum.inr 0), fun h => Sum.inr_ne_inl (Sum.inr_injective h)⟩]
        else [] := by
    intro c hce s
    by_cases hsc : s = c
    · subst hsc
      rw [if_neg hce, struts_one_legs_left hce]
      exact List.filterMap_cons_none (dif_neg (not_not.mpr rfl))
    · by_cases hse : s = e
      · subst hse
        rw [if_pos rfl, struts_one_legs_right hce]
        exact List.filterMap_cons_some (dif_pos _)
      · rw [if_neg hse, struts_legs_of_ne c e hce 1 hsc hse]
        rfl
  have app : ∀ (f : D.L ⊕ (Fin 1 ⊕ Fin 1) →
        Option {l : D.L ⊕ (Fin 1 ⊕ Fin 1) // l ≠ Sum.inr (Sum.inl 0)})
      (l₀ m m' : List (D.L ⊕ (Fin 1 ⊕ Fin 1))), m.filterMap f = m'.filterMap f →
      (l₀ ++ m).filterMap f = (l₀ ++ m').filterMap f := fun f l₀ m m' h => by
    rw [List.filterMap_append, List.filterMap_append, h]
  refine mk_legs_congr _ (funext fun s => ?_) ..
  exact app _ _ _ _ ((key t hte s).trans (key t' ht'e s).symm)

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] {κ : S → SiteKind}
  [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- Merging the legs of a colour `r` into the two ends of a strut: on the product of a
combination of diagrams without legs of the colours `ρ` and `e` with the strut from `ρ` to `e`,
the sum of all mergings of the legs of colour `r` into the legs of colour `e` is the opposite of
the sum of all mergings into the legs of colour `ρ`. -/
theorem fuseSum_mul_struts_symm {e ρ r : S} (he : κ e = SiteKind.asterisk)
    (hρ : κ ρ = SiteKind.asterisk) (hr : κ r = SiteKind.asterisk) (hρe : ρ ≠ e) (her : e ≠ r)
    (hρr : ρ ≠ r) {T : TangleSpace k κ}
    (hT : T ∈ legSpan κ (fun n => n r = 1 ∧ n e = 0 ∧ n ρ = 0)) :
    fuseSum κ e r he hr (T * of k κ (struts ρ e hρe 1))
      = - fuseSum κ ρ r hρ hr (T * of k κ (struts ρ e hρe 1)) := by
  have key := map_mem_of_mem_legSpan
    ((fuseSum κ e r he hr + fuseSum κ ρ r hρ hr) ∘ₗ
      LinearMap.mulRight k (of k κ (struts ρ e hρe 1))) ⊥ (fun D hD => ?_) hT
  · exact eq_neg_of_add_eq_zero_left ((Submodule.mem_bot k).mp key)
  · rw [Submodule.mem_bot, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.add_apply,
      of_mul_of, fuseSum_of, fuseSum_of,
      fuseSum_eq_neg_of_strut (D.stack (struts ρ e hρe 1)) hρr.symm her.symm
        (stack_legs_eq_singleton_right D _ (List.length_eq_zero_iff.mp hD.2.1)
          (struts_one_legs_right hρe))
        (stack_legs_eq_singleton_right D _ (List.length_eq_zero_iff.mp hD.2.2)
          (struts_one_legs_left hρe))
        (stack_struts_pair_inr D ρ e hρe)]
    exact neg_add_cancel _

/-- The graft of a combination of diagrams with one root, of colour `r`, and no legs of colour
`t`, into the end of colour `a` of the strut from `t` to `a`: the end of colour `t` of the strut
is merged into the root, which is then moved to the colour `t`. -/
theorem graftAt_struts {a r t : S} (ha : κ a = SiteKind.asterisk) (hr : κ r = SiteKind.asterisk)
    (ht : κ t = SiteKind.asterisk) (hat : t ≠ a) (hrt : r ≠ t) (har : a ≠ r)
    {T : TangleSpace k κ} (hT : T ∈ legSpan κ (fun n => n r = 1 ∧ n t = 0)) :
    graftAt κ a r ha hr T (of k κ (struts t a hat 1))
      = recolourAll κ r t hr ht hrt (fuseSum κ r t hr ht (T * of k κ (struts t a hat 1))) := by
  have key := map_mem_of_mem_legSpan
    ((graftAt κ a r ha hr).flip (of k κ (struts t a hat 1))
      - recolourAll κ r t hr ht hrt ∘ₗ fuseSum κ r t hr ht ∘ₗ
        LinearMap.mulRight k (of k κ (struts t a hat 1))) ⊥ (fun D hD => ?_) hT
  · exact sub_eq_zero.mp ((Submodule.mem_bot k).mp key)
  · obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hD.1
    have hDt : D.legs t = [] := List.length_eq_zero_iff.mp hD.2
    have hXr : (struts t a hat 1).legs r = [] := struts_legs_of_ne t a hat 1 hrt har.symm
    rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero, LinearMap.flip_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, graftAt_apply,
      of_mul_of, fuseSum_of, fuseSum_of, fuseSum_of, fuseSum_stack_of_right D _ hXr,
      add_sub_cancel_left,
      crossFuse_eq_of_legs_eq_singleton D _ hq (struts_one_legs_right hat),
      fuseSum_eq_of_legs_eq_singleton (D.stack (struts t a hat 1)) Sum.inl_ne_inr
        (stack_legs_eq_singleton_left D _ hq hXr)
        (stack_legs_eq_singleton_right D _ hDt (struts_one_legs_left hat)),
      recolourAll_of, of_recolour_fuse_stack_struts D hr ht hat hrt har.symm hq hDt]
    exact of_fuse_strut (D.stack (struts t a hat 1)) Sum.inr_ne_inl Sum.inr_ne_inl
      (stack_struts_pair_inr D t a hat)

/-- Merging the free end of a strut into the root of a combination of diagrams whose root has
been moved to the colour `ρ`, or merging the root into the end of colour `ρ` of a strut: the
two sums of mergings are opposite. Here the combination has one root, of colour `r`, and no
legs of the colours `ρ` and `t`. -/
theorem fuseSum_recolourAll_mul_struts {e ρ r t : S} (hρ : κ ρ = SiteKind.asterisk)
    (hr : κ r = SiteKind.asterisk) (ht : κ t = SiteKind.asterisk) (hρe : ρ ≠ e) (hte : t ≠ e)
    (hrρ : r ≠ ρ) (hρt : ρ ≠ t) (hrt : r ≠ t) (hre : r ≠ e)
    {T : TangleSpace k κ} (hT : T ∈ legSpan κ (fun n => n r = 1 ∧ n ρ = 0 ∧ n t = 0)) :
    fuseSum κ ρ t hρ ht (recolourAll κ r ρ hr hρ hrρ T * of k κ (struts t e hte 1))
      = - fuseSum κ ρ r hρ hr (T * of k κ (struts ρ e hρe 1)) := by
  have key := map_mem_of_mem_legSpan
    (fuseSum κ ρ t hρ ht ∘ₗ LinearMap.mulRight k (of k κ (struts t e hte 1)) ∘ₗ
        recolourAll κ r ρ hr hρ hrρ
      + fuseSum κ ρ r hρ hr ∘ₗ LinearMap.mulRight k (of k κ (struts ρ e hρe 1))) ⊥
    (fun D hD => ?_) hT
  · exact eq_neg_of_add_eq_zero_left ((Submodule.mem_bot k).mp key)
  · obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hD.1
    have hDρ : D.legs ρ = [] := List.length_eq_zero_iff.mp hD.2.1
    have hDt : D.legs t = [] := List.length_eq_zero_iff.mp hD.2.2
    have hX'r : (struts t e hte 1).legs r = [] := struts_legs_of_ne t e hte 1 hrt hre
    have hX'ρ : (struts t e hte 1).legs ρ = [] := struts_legs_of_ne t e hte 1 hρt hρe
    have hXr : (struts ρ e hρe 1).legs r = [] := struts_legs_of_ne ρ e hρe 1 hrρ hre
    -- the strut from `t` to `e` has no legs of colour `r`
    have e1 : recolourAll κ r ρ hr hρ hrρ (of k κ (struts t e hte 1))
        = of k κ (struts t e hte 1) := by
      rw [recolourAll_of, recolour_of_legs_eq_nil _ ρ hX'r]
    -- no leg of colour `ρ` before the root is moved
    have e2 : (D.stack (struts t e hte 1)).fuseSum k κ ρ t = 0 :=
      Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun v _ =>
        fuseTerm_of_notMem_left _ fun hv => by
          have hZρ : (D.stack (struts t e hte 1)).legs ρ = [] := by
            change (D.legs ρ).map Sum.inl ++ ((struts t e hte 1).legs ρ).map Sum.inr = []
            rw [hDρ, hX'ρ]
            rfl
          rw [hZρ] at hv
          exact List.not_mem_nil hv
    rw [Submodule.mem_bot, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulRight_apply]
    conv_lhs => rw [← e1]
    rw [← recolourAll_mul, fuseSum_recolourAll_left hr hρ hrρ ht hrt.symm hρt.symm, of_mul_of,
      of_mul_of, fuseSum_of, fuseSum_of, fuseSum_of, e2, add_zero,
      fuseSum_eq_of_legs_eq_singleton (D.stack (struts t e hte 1)) Sum.inl_ne_inr
        (stack_legs_eq_singleton_left D _ hq hX'r)
        (stack_legs_eq_singleton_right D _ hDt (struts_one_legs_left hte)),
      fuseSum_eq_of_legs_eq_singleton (D.stack (struts ρ e hρe 1)) Sum.inr_ne_inl
        (stack_legs_eq_singleton_right D _ hDρ (struts_one_legs_left hρe))
        (stack_legs_eq_singleton_left D _ hq hXr),
      recolourAll_of, fuse_stack_struts_congr D q hte hρe,
      of_recolour_fuse_stack_struts D hr hρ hρe hrρ hre hq hDρ]
    exact neg_add_cancel _

end TangleSpace

end Jacobi

end
