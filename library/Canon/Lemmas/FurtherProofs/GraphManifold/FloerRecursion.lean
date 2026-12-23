/-
The recursion for closed graph manifolds that are no L-spaces.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.ClosedSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.FloerProperty

/-!
# The recursion of the Floer side

A property of closed trees with the laws of `IsFloerProperty` holds for a reduced tree exactly when
its tori have slopes that fit together.  By induction over the number of pairs of pants, the closed
hull of the filling slopes of a rooted tree is the set of its slopes, and no tree with a node looks
like a solid torus.

## Main definitions

* `IsSettled`: rooted trees for which this is known.

## Main results

* `IsFloerProperty.closure_fillingSlopes`: the hull of the filling slopes.
* `IsFloerProperty.iff_of_leaf`: the way to a pair of pants with two solid tori.
* `IsFloerProperty.isSettled_of_isReduced`: the induction.
* `IsFloerProperty.iff_hasSlopes`: closed trees.
-/

open Filter Set Topology
open scoped OnePoint

namespace FurtherProofs.GraphManifold

/-- A set of slopes whose points outside a closed set are accumulation points lies in the closed
set if its real points that are no integers do. -/
theorem subset_of_accPt {C E : Set (OnePoint ℝ)} (hC : IsClosed C)
    (hE : ∀ x ∈ E, x ≠ ∞ → (∀ n : ℤ, x ≠ ((n : ℝ) : OnePoint ℝ)) → x ∈ C)
    (h : ∀ x ∈ E, x ∈ C ∨ AccPt x (𝓟 E)) : E ⊆ C := by
  have key : ∀ x ∈ E, (∀ᶠ y in 𝓝[≠] x, y ∈ E → y ∈ C) → x ∈ C := fun x hx hy =>
    (h x hx).elim id fun h' => hC.mem_of_frequently_of_tendsto
      ((accPt_iff_frequently_nhdsNE.1 h').and_eventually hy |>.mono fun y hy => hy.2 hy.1)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hint : ∀ n : ℤ, ((n : ℝ) : OnePoint ℝ) ∈ E → ((n : ℝ) : OnePoint ℝ) ∈ C := fun n hn => by
    refine key _ hn ?_
    rw [OnePoint.nhdsWithin_coe, eventually_map]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (sub_one_lt (n : ℝ)) (lt_add_one (n : ℝ)))] with y hy hy' hyE
    refine hE _ hyE (OnePoint.coe_ne_infty y) fun m hm => hy ?_
    rw [OnePoint.coe_eq_coe] at hm
    subst hm
    have h1 : n - 1 < m := mod_cast hy'.1
    have h2 : m < n + 1 := mod_cast hy'.2
    rw [show m = n by omega]
    rfl
  have hreal : ∀ x ∈ E, x ≠ ∞ → x ∈ C := fun x hx hx' => by
    by_cases h' : ∃ n : ℤ, x = ((n : ℝ) : OnePoint ℝ)
    · obtain ⟨n, rfl⟩ := h'
      exact hint n hx
    · exact hE x hx hx' (not_exists.1 h')
  intro x hx
  by_cases hx' : x = ∞
  · subst hx'
    exact key _ hx (eventually_mem_nhdsWithin.mono fun y hy hyE => hreal y hyE hy)
  · exact hreal x hx hx'

namespace IsFloerProperty

variable {P : ClosedCode → Prop} {IsThin : Code → Prop} {A B C : Gluing} {c r s t : Code}

/-- If the values of the property on the fillings with an exceptional fibre are known, then the
closed hull of the filling slopes are the slopes of the tree. -/
theorem closure_fillingSlopes (h : IsFloerProperty P IsThin) (hc : c.IsReduced) (hc' : c ≠ .solid)
    (hfill : ∀ E : Gluing, 2 ≤ |E.1 0 0| →
      (P ⟨c, E, .solid⟩ ↔ (⟨c, E, .solid⟩ : ClosedCode).HasSlopes)) :
    closure (fillingSlopes P c) = c.slopes False := by
  have hwide : ∀ (x : OnePoint ℝ) (E : Gluing), E.toGL • x = ((0 : ℝ) : OnePoint ℝ) → x ≠ ∞ →
      (∀ n : ℤ, x ≠ ((n : ℝ) : OnePoint ℝ)) → (P ⟨c, E, .solid⟩ ↔ x ∈ c.slopes True) :=
    fun x E hE hx hx' => (hfill E ((Gluing.two_le_abs_iff hE).2 ⟨hx, hx'⟩)).trans
      (ClosedCode.hasSlopes_solid_iff hE)
  have hlon := h.longitude_mem hc hc'
  refine subset_antisymm (closure_minimal (subset_of_accPt c.isSlopeSet_slopes.isClosed
    (fun x ⟨E, hE, hP⟩ hx hx' => c.slopes_mono False.elim ((hwide x E hE hx hx').1 hP))
    fun x hx => ?_) c.isSlopeSet_slopes.isClosed) (subset_of_accPt isClosed_closure
      (fun x hx hx1 hx2 => ?_) fun x hx => ?_)
  · by_cases hacc : AccPt x (𝓟 (fillingSlopes P c))
    · exact Or.inr hacc
    · rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt] at hacc
      rw [h.eq_singleton hc hc' hx hacc, mem_singleton_iff] at hlon
      exact Or.inl (hlon ▸ c.longitude_mem_slopes False)
  · obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx1
    cases c with
    | solid => exact (hc' rfl).elim
    | node A s B t =>
      have h1 := mem_closure_iff_frequently.1 (Code.mem_closure_slopes A B s t hx)
      have h2 : ∀ᶠ y : ℝ in 𝓝 x, y ∉ range ((↑) : ℤ → ℝ) :=
        Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.mem_nhds (by
          rintro ⟨n, hn⟩
          exact hx2 n (congrArg _ hn.symm))
      refine mem_closure_of_frequently_of_tendsto ((h1.and_eventually h2).mono ?_)
        (OnePoint.continuous_coe.tendsto x)
      rintro _ ⟨⟨⟨q, rfl⟩, hq⟩, hq'⟩
      obtain ⟨E, hE⟩ := Gluing.exists_smul_eq_zero q
      exact ⟨E, hE, (hwide _ E hE (OnePoint.coe_ne_infty _) fun n hn => hq' ⟨n, by
        rwa [OnePoint.coe_eq_coe, eq_comm] at hn⟩).2 hq⟩
  · by_cases hx' : x = c.longitude
    · exact Or.inl (hx' ▸ subset_closure hlon)
    · exact Or.inr (c.accPt_slopes hx hx')

/-- The property and the slopes agree if they do after the two trees are exchanged. -/
theorem iff_of_symm (h : IsFloerProperty P IsThin)
    (h' : P ⟨t, A.symm, s⟩ ↔ (⟨t, A.symm, s⟩ : ClosedCode).HasSlopes) :
    P ⟨s, A, t⟩ ↔ (⟨s, A, t⟩ : ClosedCode).HasSlopes :=
  ⟨fun hp => A.symm_symm ▸ (h'.1 (h.symm hp)).symm, fun hp => A.symm_symm ▸ h.symm (h'.2 hp.symm)⟩

/-- The property and the slopes agree at a node if they do after a rotation of the subtrees. -/
theorem iff_of_rotate (h : IsFloerProperty P IsThin)
    (h' : P ⟨.node B t C r, A, s⟩ ↔ (⟨.node B t C r, A, s⟩ : ClosedCode).HasSlopes) :
    P ⟨.node A s B t, C, r⟩ ↔ (⟨.node A s B t, C, r⟩ : ClosedCode).HasSlopes :=
  ⟨fun hp => (h'.1 (h.rotate hp)).rotate.rotate, fun hp => h.rotate (h.rotate (h'.2 hp.rotate))⟩

/-- The property and the slopes agree at a node if they do after an exchange of the subtrees. -/
theorem iff_of_swap (h : IsFloerProperty P IsThin)
    (h' : P ⟨.node B t A s, C, r⟩ ↔ (⟨.node B t A s, C, r⟩ : ClosedCode).HasSlopes) :
    P ⟨.node A s B t, C, r⟩ ↔ (⟨.node A s B t, C, r⟩ : ClosedCode).HasSlopes :=
  ⟨fun hp => (h'.1 (h.swap hp)).swap, fun hp => h.swap (h'.2 hp.swap)⟩

/-- The property and the slopes agree for the trees with the property `J` if they do for those whose
left tree is a pair of pants times the circle with two solid tori: we walk through the left tree. -/
theorem iff_of_leaf (h : IsFloerProperty P IsThin) {J : ClosedCode → Prop}
    (hleaf : ∀ {A B C r}, J ⟨.node A .solid B .solid, C, r⟩ →
      (P ⟨.node A .solid B .solid, C, r⟩ ↔
        (⟨.node A .solid B .solid, C, r⟩ : ClosedCode).HasSlopes))
    (hstep : ∀ {A B C r s t}, J ⟨.node A s B t, C, r⟩ → J ⟨s, A.symm, .node B t C r⟩)
    (hswap : ∀ {A B C r s t}, J ⟨.node A s B t, C, r⟩ → J ⟨.node B t A s, C, r⟩)
    (hs : s ≠ .solid) (hJ : J ⟨s, A, t⟩) : P ⟨s, A, t⟩ ↔ (⟨s, A, t⟩ : ClosedCode).HasSlopes := by
  induction s generalizing A t with
  | solid => exact (hs rfl).elim
  | node B s C r ihs ihr =>
    by_cases hs' : s = .solid
    · by_cases hr : r = .solid
      · subst hs' hr
        exact hleaf hJ
      · exact h.iff_of_swap (h.iff_of_rotate (h.iff_of_symm (ihr hr (hstep (hswap hJ)))))
    · exact h.iff_of_rotate (h.iff_of_symm (ihs hs' (hstep hJ)))

end IsFloerProperty

/-- The number of pairs of pants of a rooted tree. -/
def Code.nodes : Code → ℕ
  | .solid => 0
  | .node _ s _ t => s.nodes + t.nodes + 1

/-- The three tori may be rotated. -/
private theorem isCoherent_rotate {F F' : Set (Fin 3)} {x y z : OnePoint ℝ}
    (h : IsCoherent F ![x, y, z]) (hF : F' ⊆ finRotate 3 ⁻¹' F) : IsCoherent F' ![y, z, x] := by
  convert (h.comp_perm (finRotate 3)).mono hF using 1
  ext j
  fin_cases j <;> rfl

/-- The slopes of the rooted tree on the right leave some room: all slopes occur, or there are two,
only one on the left, and there are slopes that fit together. -/
def ClosedCode.IsLoose (c : ClosedCode) : Prop :=
  c.right.slopes False = univ ∨ (c.right.slopes False).Nontrivial ∧
    (c.left.slopes False).Subsingleton ∧
      ∃ x ∈ c.left.slopes False, c.gluing.toGL • x ∈ c.right.slopes False

namespace ClosedCode.IsLoose

variable {A B C : Gluing} {r s t : Code}

/-- There are two slopes on the right. -/
theorem nontrivial {c : ClosedCode} (h : c.IsLoose) : (c.right.slopes False).Nontrivial :=
  h.elim (fun h => h ▸ nontrivial_univ) And.left

/-- The order of the subtrees does not matter. -/
theorem swap (h : IsLoose ⟨.node A s B t, C, r⟩) : IsLoose ⟨.node B t A s, C, r⟩ := by
  simpa only [IsLoose, Code.slopes_swap A s B t] using h

/-- The first subtree is cut off, the rest goes to the right. -/
theorem step (h : IsLoose ⟨.node A s B t, C, r⟩) : IsLoose ⟨s, A.symm, .node B t C r⟩ := by
  rcases h with h | ⟨hr, hst, x, ⟨a, b, ha, hb, hx⟩, hxr⟩
  · obtain ⟨z, hz⟩ := t.nonempty_slopes
    rw [← smul_inv_smul B.toGL z] at hz
    exact Or.inl (eq_univ_of_forall fun y => ⟨_, _, hz, h ▸ mem_univ _,
      isCoherent_rotate (isCoherent_neg_add univ y _) (subset_univ _)⟩)
  · have hinf : B.toGL • ∞ ∈ t.slopes False → C.toGL • ∞ ∈ r.slopes False := fun h' => by
      rwa [hst (Code.infty_mem_slopes_node (Or.inr h')) ⟨a, b, ha, hb, hx⟩]
    by_cases hs : (s.slopes False).Subsingleton
    · refine Or.inr ⟨Code.nontrivial_slopes_node hr hinf, hs, _, ha, ?_⟩
      rw [A.symm_smul_smul]
      have hr' : r ≠ .solid := by
        rintro rfl
        exact not_nontrivial_singleton hr
      exact ⟨b, x, hb, hxr, isCoherent_rotate hx fun j hj => hj.elim (fun h0 => h0.2.elim)
        (Or.elim · (fun h0 => Or.inr (Or.inr ⟨h0.1 ▸ rfl, h0.2⟩)) fun h0 => (hr' h0.2).elim)⟩
    · have hB : B.toGL • ∞ ∈ t.slopes False := by
        by_contra h'
        exact not_subsingleton_iff.2 (Code.nontrivial_slopes_node (not_subsingleton_iff.1 hs)
          fun h0 => (h' h0).elim) (Code.slopes_swap A s B t _ ▸ hst)
      exact Or.inl (eq_univ_of_forall fun y =>
        ⟨∞, ∞, hB, hinf hB, Or.inl ⟨1, 2, by decide, rfl, rfl⟩⟩)

end ClosedCode.IsLoose

/-- The rooted tree `c` is no solid torus, its manifolds do not look like solid tori, and if the
boundary torus is filled so that there is one more exceptional fibre, the property `P` says that
there are slopes that fit together. -/
structure IsSettled (P : ClosedCode → Prop) (IsThin : Code → Prop) (c : Code) : Prop where
  isReduced : c.IsReduced
  ne_solid : c ≠ .solid
  not_isThin : ¬ IsThin c
  iff_hasSlopes (E : Gluing) (hE : 2 ≤ |E.1 0 0|) :
    P ⟨c, E, .solid⟩ ↔ (⟨c, E, .solid⟩ : ClosedCode).HasSlopes

namespace IsFloerProperty

variable {P : ClosedCode → Prop} {IsThin : Code → Prop} {A B C : Gluing} {c r s t : Code}

/-- The gluing theorem for two settled trees. -/
theorem iff_of_isSettled (h : IsFloerProperty P IsThin) (hs : IsSettled P IsThin s)
    (ht : IsSettled P IsThin (.node B .solid C .solid)) :
    P ⟨s, A, .node B .solid C .solid⟩ ↔
      (⟨s, A, .node B .solid C .solid⟩ : ClosedCode).HasSlopes := by
  rw [h.glue hs.isReduced hs.ne_solid hs.not_isThin ht.isReduced ht.not_isThin,
    h.closure_fillingSlopes hs.isReduced hs.ne_solid hs.iff_hasSlopes,
    h.closure_fillingSlopes ht.isReduced ht.ne_solid ht.iff_hasSlopes,
    ClosedCode.hasSlopes_iff hs.ne_solid ht.ne_solid]

/-- A tree with more than one slope is settled if the values of the property on the fillings with an
exceptional fibre are known. -/
theorem isSettled (h : IsFloerProperty P IsThin) (hc : c.IsReduced) (hc' : c ≠ .solid)
    (hfill : ∀ E : Gluing, 2 ≤ |E.1 0 0| →
      (P ⟨c, E, .solid⟩ ↔ (⟨c, E, .solid⟩ : ClosedCode).HasSlopes))
    (hnt : (c.slopes False).Nontrivial) : IsSettled P IsThin c where
  isReduced := hc
  ne_solid := hc'
  not_isThin h' := by
    have h1 := h.closure_fillingSlopes hc hc' hfill
    rw [h.fillingSlopes_thin hc hc' h', closure_singleton] at h1
    exact not_nontrivial_singleton (h1 ▸ hnt)
  iff_hasSlopes := hfill

/-- A pair of pants times the circle with two solid tori whose slopes have no integral sum. -/
theorem isSettled_solid_of_ne (h : IsFloerProperty P IsThin) (hA : 2 ≤ |A.1 0 0|)
    (hB : 2 ≤ |B.1 0 0|) {r u : ℝ} (hr : A.toGL • (r : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ))
    (hu : B.toGL • (u : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ)) (hru : ∀ n : ℤ, r + u ≠ n) :
    IsSettled P IsThin (.node A .solid B .solid) :=
  h.isSettled ⟨fun _ => hA, trivial, fun _ => hB, trivial⟩ (by simp)
    (fun E hE => h.small hA hB fun h0 => by simp [h0] at hE)
    (Code.nontrivial_slopes_solid hA hB hr hu hru)

/-- A pair of pants times the circle with two solid tori. -/
theorem isSettled_solid (h : IsFloerProperty P IsThin) (hA : 2 ≤ |A.1 0 0|) (hB : 2 ≤ |B.1 0 0|) :
    IsSettled P IsThin (.node A .solid B .solid) := by
  obtain ⟨r, hr⟩ := Gluing.exists_rat_smul_eq_zero hA
  obtain ⟨u, hu⟩ := Gluing.exists_rat_smul_eq_zero hB
  by_cases hru : ∀ n : ℤ, (r + u : ℝ) ≠ n
  · exact h.isSettled_solid_of_ne hA hB hr hu hru
  push Not at hru
  obtain ⟨n, hn⟩ := hru
  have hred : (Code.node A .solid B .solid).IsReduced :=
    ⟨fun _ => hA, trivial, fun _ => hB, trivial⟩
  have hne : Code.node A .solid B .solid ≠ .solid := by simp
  refine ⟨hred, hne, fun hthin => ?_, fun E hE => h.small hA hB fun h0 => by simp [h0] at hE⟩
  have hf0 : (0 : ℝ) < Int.fract (r : ℝ) := (Int.fract_nonneg _).lt_of_ne' fun h0 =>
    ((Gluing.two_le_abs_iff hr).1 hA).2 ⌊(r : ℝ)⌋ (congrArg _ (by
      linarith [Int.self_sub_floor (r : ℝ)]))
  have hf1 := Int.fract_lt_one (r : ℝ)
  have hfr := Int.self_sub_floor (r : ℝ)
  obtain ⟨f, hf⟩ : ∃ f : ℚ, (f : ℝ) = Int.fract (r : ℝ) := ⟨Int.fract r, Rat.cast_fract r⟩
  rw [← hf] at hf0 hf1 hfr
  obtain ⟨C, hC⟩ := Gluing.exists_smul_eq_zero (-(f / 3))
  obtain ⟨D, hD⟩ := Gluing.exists_smul_eq_zero (f / 2 - n)
  push_cast at hC hD
  have hC' := (Gluing.two_le_abs_iff hC).2 ⟨OnePoint.coe_ne_infty _, fun m hm =>
    ne_intCast_of_lt (m := -1) (by push_cast; linarith) (by push_cast; linarith) m
      (OnePoint.coe_eq_coe.1 hm)⟩
  have hD' := (Gluing.two_le_abs_iff hD).2 ⟨OnePoint.coe_ne_infty _, fun m hm =>
    ne_intCast_of_lt (m := -n) (by push_cast; linarith) (by push_cast; linarith) m
      (OnePoint.coe_eq_coe.1 hm)⟩
  have h1 := h.isSettled_solid_of_ne hA hC' hr hC
    (ne_intCast_of_lt (m := ⌊(r : ℝ)⌋) (by linarith) (by linarith))
  have h2 := h.isSettled_solid_of_ne hB hD' hu hD
    (ne_intCast_of_lt (m := -⌊(r : ℝ)⌋ - 1) (by push_cast; linarith) (by push_cast; linarith))
  have hP : P ⟨.node A .solid C .solid, fibreGluing, .node B .solid D .solid⟩ := by
    refine (h.iff_of_isSettled h1 h2).2 ((ClosedCode.hasSlopes_iff h1.ne_solid h2.ne_solid).2
      ⟨_, Code.neg_floor_mem_slopes hA hC' hr hC, ?_⟩)
    rw [fibreGluing_smul]
    convert Code.neg_floor_mem_slopes hB hD' hu hD using 2
    have e1 : ⌊-(f / 3 : ℝ)⌋ = -1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by
      push_cast; linarith⟩
    have e2 : ⌊(u : ℝ)⌋ = n - ⌊(r : ℝ)⌋ - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by
      push_cast; linarith⟩
    have e3 : ⌊(f / 2 - n : ℝ)⌋ = -n := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by
      push_cast; linarith⟩
    rw [e1, e2, e3]
    push_cast
    ring
  have hred' : (Code.node C .solid D .solid).IsReduced :=
    ⟨fun _ => hC', trivial, fun _ => hD', trivial⟩
  obtain ⟨E, hE, hPE⟩ := (h.thin hred hne hthin hred').1 (h.exchange hP)
  have hlon : (Code.node A .solid B .solid).longitude = ((-(r + u) : ℝ) : OnePoint ℝ) := by
    have e : ∀ (A : Gluing) (x : OnePoint ℝ), A.toGL • x = ((0 : ℝ) : OnePoint ℝ) →
        A.toGL⁻¹ • Code.solid.longitude = x := fun A x hx => inv_smul_eq_iff.2 hx.symm
    rw [Code.longitude, e A _ hr, e B _ hu]
    rfl
  rw [hlon, fibreGluing_smul, neg_neg, hn] at hE
  have h3 := (Code.mem_slopes_solid_iff hC hD).1 ((ClosedCode.hasSlopes_solid_iff hE).1
    ((h.small hC' hD' (Gluing.apply_ne_zero hE)).1 hPE))
  simp only [implies_true, ofPred_true] at h3
  exact not_isCoherent_univ (by linarith) h3

/-- There is a settled tree with an integral slope that is no filling slope, for example the
exterior of a torus knot. -/
theorem exists_isSettled (h : IsFloerProperty P IsThin) :
    ∃ (A B : Gluing) (x : OnePoint ℝ), IsSettled P IsThin (.node A .solid A .solid) ∧
      ((Code.node A .solid A .solid).slopes False).Nontrivial ∧
        B.toGL • x = ((0 : ℝ) : OnePoint ℝ) ∧ x ∈ (Code.node A .solid A .solid).slopes False ∧
          x ∉ fillingSlopes P (.node A .solid A .solid) := by
  obtain ⟨A, hA⟩ := Gluing.exists_smul_eq_zero (1 / 3)
  obtain ⟨B, hB⟩ := Gluing.exists_smul_eq_zero (-1)
  push_cast at hA hB
  have hA' := (Gluing.two_le_abs_iff hA).2 ⟨OnePoint.coe_ne_infty _, fun m hm =>
    ne_intCast_of_lt (m := 0) (by norm_num) (by norm_num) m (OnePoint.coe_eq_coe.1 hm)⟩
  have hsum := ne_intCast_of_lt (x := 1 / 3 + 1 / 3) (m := 0) (by norm_num) (by norm_num)
  refine ⟨A, B, _, h.isSettled_solid_of_ne hA' hA' hA hA hsum,
    Code.nontrivial_slopes_solid hA' hA' hA hA hsum, hB, ?_, ?_⟩
  · convert Code.neg_floor_mem_slopes hA' hA' hA hA using 2
    norm_num
  · rintro ⟨E, hE, hPE⟩
    have h3 := (Code.mem_slopes_solid_iff hA hA).1 ((ClosedCode.hasSlopes_solid_iff hE).1
      ((h.small hA' hA' (Gluing.apply_ne_zero hE)).1 hPE))
    simp only [implies_true, ofPred_true] at h3
    have h4 := not_isCoherent_univ (n := -1) (r := 1 / 3) (u := 1 / 3) (by norm_num)
    push_cast at h4
    exact h4 h3

/-- The values of the property on closed trees, if all rooted trees with fewer pairs of pants are
settled. -/
theorem iff_hasSlopes_of_lt (h : IsFloerProperty P IsThin) {n : ℕ}
    (ih : ∀ c : Code, c.nodes < n → c.IsReduced → c ≠ .solid → IsSettled P IsThin c)
    (hs : s.IsReduced) (hs' : s ≠ .solid) (hA : A.IsReduced t) (ht : t.IsReduced)
    (hn : s.nodes + t.nodes ≤ n) : P ⟨s, A, t⟩ ↔ (⟨s, A, t⟩ : ClosedCode).HasSlopes := by
  refine h.iff_of_leaf (J := fun c => c.left.IsReduced ∧ c.gluing.IsReduced c.right ∧
    c.right.IsReduced ∧ c.left.nodes + c.right.nodes ≤ n) ?_ ?_ ?_ hs' ⟨hs, hA, ht, hn⟩
  · rintro A B C r ⟨⟨hA, -, hB, -⟩, hC, hr, hn⟩
    have h1 := h.isSettled_solid (hA rfl) (hB rfl)
    by_cases hr' : r = .solid
    · subst hr'
      exact h1.iff_hasSlopes C (hC rfl)
    · exact h.iff_of_symm (h.iff_of_isSettled (ih r (by simp [Code.nodes] at hn; omega) hr hr') h1)
  · rintro A B C r s t ⟨⟨hA, hs, hB, ht⟩, hC, hr, hn⟩
    exact ⟨hs, nofun, ⟨hB, ht, hC, hr⟩, by simp [Code.nodes] at hn ⊢; omega⟩
  · rintro A B C r s t ⟨⟨hA, hs, hB, ht⟩, hC, hr, hn⟩
    exact ⟨⟨hB, ht, hA, hs⟩, hC, hr, by simp [Code.nodes] at hn ⊢; omega⟩

/-- Every reduced tree with a node is settled. -/
theorem isSettled_of_isReduced (h : IsFloerProperty P IsThin) (hc : c.IsReduced)
    (hc' : c ≠ .solid) : IsSettled P IsThin c := by
  induction hn : c.nodes using Nat.strong_induction_on generalizing c with
  | _ n ih =>
  have hfill : ∀ c : Code, c.nodes ≤ n → c.IsReduced → c ≠ .solid → ∀ E : Gluing, 2 ≤ |E.1 0 0| →
      (P ⟨c, E, .solid⟩ ↔ (⟨c, E, .solid⟩ : ClosedCode).HasSlopes) := fun c hcn h1 h2 E hE =>
    h.iff_hasSlopes_of_lt (fun c hcn h1 h2 => ih _ hcn h1 h2 rfl) h1 h2 (fun _ => hE) trivial hcn
  refine ⟨hc, hc', fun hthin => ?_, hfill c hn.le hc hc'⟩
  obtain ⟨A, B', x, hK, hK', hx, hx', hxK⟩ := h.exists_isSettled
  obtain ⟨B₀, hB₀, -⟩ := h.longitude_mem hc hc'
  obtain ⟨G, hG⟩ := Gluing.exists_smul_eq hB₀ hx
  have hsub : (c.slopes False).Subsingleton := by
    rw [← h.closure_fillingSlopes hc hc' (hfill c hn.le hc hc'), h.fillingSlopes_thin hc hc' hthin,
      closure_singleton]
    exact subsingleton_singleton
  refine hxK (hG ▸ (h.thin hc hc' hthin hK.isReduced).1 ((h.iff_of_leaf (J := fun c =>
    c.left.IsReduced ∧ c.right.IsReduced ∧ c.right ≠ .solid ∧ c.left.nodes + c.right.nodes ≤ n + 1 ∧
      c.IsLoose) ?_ ?_ ?_ hc' ⟨hc, hK.isReduced, hK.ne_solid, ?_, ?_⟩).2
    ((ClosedCode.hasSlopes_iff hc' hK.ne_solid).2 ⟨_, Code.longitude_mem_slopes _ _, hG ▸ hx'⟩)))
  · rintro A B C r ⟨⟨hA, -, hB, -⟩, hr, hr', hn, hJ⟩
    exact h.iff_of_symm (h.iff_of_isSettled (h.isSettled hr hr'
      (hfill r (by simp [Code.nodes] at hn; omega) hr hr') hJ.nontrivial)
      (h.isSettled_solid (hA rfl) (hB rfl)))
  · rintro A B C r s t ⟨⟨hA, hs, hB, ht⟩, hr, hr', hn, hJ⟩
    exact ⟨hs, ⟨hB, ht, fun h0 => (hr' h0).elim, hr⟩, nofun, by simp [Code.nodes] at hn ⊢; omega,
      hJ.step⟩
  · rintro A B C r s t ⟨⟨hA, hs, hB, ht⟩, hr, hr', hn, hJ⟩
    exact ⟨⟨hB, ht, hA, hs⟩, hr, hr', by simp [Code.nodes] at hn ⊢; omega, hJ.swap⟩
  · simp [Code.nodes, hn]
  · exact Or.inr ⟨hK', hsub, _, Code.longitude_mem_slopes _ _, hG ▸ hx'⟩

/-- **The recursion of the Floer side.**  A property with these laws holds for a reduced closed tree
exactly when its tori have slopes that fit together. -/
theorem iff_hasSlopes (h : IsFloerProperty P IsThin) {c : ClosedCode} (hc : c.IsReduced) :
    P c ↔ c.HasSlopes := by
  obtain ⟨s, A, t⟩ := c
  rcases hc with ⟨hs, ht⟩ | ⟨hs, hs', hA, ht⟩
  · obtain rfl : s = .solid := hs
    obtain rfl : t = .solid := ht
    have h0 : A.toGL • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) ↔ A.1 1 0 = 0 := by
      rw [Gluing.smul_coe_eq_zero_iff, mul_zero, zero_add, Int.cast_eq_zero]
    rw [h.lens, ← h0]
    exact ⟨fun h1 => ⟨_, rfl, h1⟩, fun ⟨x, hx, h1⟩ => by rwa [show x = _ from hx] at h1⟩
  · exact h.iff_hasSlopes_of_lt (fun c _ => h.isSettled_of_isReduced) hs' hs hA ht le_rfl

end IsFloerProperty

end FurtherProofs.GraphManifold
