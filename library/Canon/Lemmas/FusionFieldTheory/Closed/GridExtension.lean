import Canon.Lemmas.EilenbergMacLane.Filling
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Extending maps into weakly contractible spaces over cubes

A continuous map into a space with trivial homotopy groups, given near a compact subset of a cube
of `ℝ^d`, extends to the cube: the cube is cut by a fine grid, the small cubes that meet the
compact set lie where the map is given, and the map extends over the remaining faces of the grid
by induction on their dimension.

## Main results

* `FusionFieldTheory.exists_extend_closedBall`: the extension.
-/

open Set Metric Topology

namespace FusionFieldTheory

variable {d N : ℕ} {Y : Type*} [TopologicalSpace Y]

/-- The face of the integral grid of `ℝ^d` with lower corner `a` and free coordinates `s`. -/
def gridFace (a : Fin d → ℕ) (s : Finset (Fin d)) : Set (Fin d → ℝ) :=
  {x | (∀ i ∈ s, (a i : ℝ) ≤ x i ∧ x i ≤ a i + 1) ∧ ∀ i ∉ s, x i = a i}

/-- The points of a face of the grid with a free coordinate at an end. -/
def gridBoundary (a : Fin d → ℕ) (s : Finset (Fin d)) : Set (Fin d → ℝ) :=
  {x | x ∈ gridFace a s ∧ ∃ i ∈ s, x i = a i ∨ x i = a i + 1}

/-- A face of the grid is closed. -/
theorem isClosed_gridFace (a : Fin d → ℕ) (s : Finset (Fin d)) : IsClosed (gridFace a s) := by
  have h : gridFace a s = (⋂ i ∈ s, {x : Fin d → ℝ | (a i : ℝ) ≤ x i} ∩ {x | x i ≤ a i + 1}) ∩
      ⋂ i ∈ (s : Set (Fin d))ᶜ, {x : Fin d → ℝ | x i = a i} := by
    ext x
    simp [gridFace]
  rw [h]
  refine (isClosed_biInter fun i _ => ?_).inter (isClosed_biInter fun i _ => ?_)
  · exact (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  · exact isClosed_eq (continuous_apply i) continuous_const

/-- The points of a face off its boundary have their free coordinates strictly between two
consecutive integers. -/
theorem lt_of_notMem_gridBoundary {a : Fin d → ℕ} {s : Finset (Fin d)} {x : Fin d → ℝ}
    (hx : x ∈ gridFace a s) (hb : x ∉ gridBoundary a s) {i : Fin d} (hi : i ∈ s) :
    (a i : ℝ) < x i ∧ x i < a i + 1 :=
  ⟨(hx.1 i hi).1.lt_of_ne fun h => hb ⟨hx, i, hi, Or.inl h.symm⟩,
    (hx.1 i hi).2.lt_of_ne fun h => hb ⟨hx, i, hi, Or.inr h⟩⟩

/-- A real number strictly between two consecutive integers determines them. -/
theorem eq_of_mem_Ioo_of_mem_Icc {m c : ℕ} {t : ℝ} (h₁ : (m : ℝ) < t ∧ t < m + 1)
    (h₂ : (c : ℝ) ≤ t ∧ t ≤ c + 1) : c = m := by
  have h3 : (c : ℝ) < m + 1 := h₂.1.trans_lt h₁.2
  have h4 : (m : ℝ) < c + 1 := h₁.1.trans_le h₂.2
  norm_cast at h3 h4
  omega

/-- A map of the boundary of a face of the grid into a space with trivial homotopy groups extends
to the face. -/
theorem exists_extend_gridFace
    (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y)) (a : Fin d → ℕ)
    (s : Finset (Fin d)) (f : (Fin d → ℝ) → Y) (hf : ContinuousOn f (gridBoundary a s)) :
    ∃ g, ContinuousOn g (gridFace a s) ∧ EqOn g f (gridBoundary a s) := by
  classical
  rcases eq_or_ne s ∅ with rfl | hs
  · refine ⟨f, Set.Subsingleton.continuousOn (fun x hx y hy => funext fun i => ?_) f, eqOn_refl _ _⟩
    rw [hx.2 i (Finset.notMem_empty i), hy.2 i (Finset.notMem_empty i)]
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 :=
    ⟨s.card - 1, by have := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hs); omega⟩
  let emb : (s → ℝ) → Fin d → ℝ := fun t i => if h : i ∈ s then t ⟨i, h⟩ else a i
  let res : (Fin d → ℝ) → s → ℝ := fun x i => x i
  have hemb : Continuous emb := continuous_pi fun i => by
    by_cases h : i ∈ s
    · simp only [emb, dif_pos h]
      exact continuous_apply _
    · simp only [emb, dif_neg h]
      exact continuous_const
  let K : Set (s → ℝ) := univ.pi fun i => Icc (a i : ℝ) (a i + 1)
  have hres : ∀ x ∈ gridFace a s, res x ∈ K ∧ emb (res x) = x := fun x hx =>
    ⟨fun i _ => hx.1 i i.2, funext fun i => by
      by_cases h : i ∈ s
      · simp [emb, res, h]
      · simp [emb, h, hx.2 i h]⟩
  have hK : ∀ t ∈ K, emb t ∈ gridFace a s ∧ res (emb t) = t := fun t ht => by
    refine ⟨⟨fun i hi => ?_, fun i hi => by simp [emb, hi]⟩, funext fun i => by simp [emb, res]⟩
    simp only [emb, dif_pos hi]
    exact ht ⟨i, hi⟩ trivial
  let B : Set K := {t | ∃ i, (t : s → ℝ) i = a i ∨ (t : s → ℝ) i = a i + 1}
  have hBmem : ∀ t : B, emb t.1.1 ∈ gridBoundary a s := fun t => by
    obtain ⟨i, hi⟩ := t.2
    exact ⟨(hK _ t.1.2).1, i, i.2, by simpa [emb] using hi⟩
  let fB : C(B, Y) := ⟨fun t => f (emb t.1.1),
    hf.comp_continuous (hemb.comp (continuous_subtype_val.comp continuous_subtype_val)) hBmem⟩
  obtain ⟨g, hg⟩ : ∃ g : C(K, Y), ∀ t : B, g t = fB t := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · -- an edge: a path between the values at its ends
      obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.1 hk
      have hjoin : ∀ y y' : Y, Joined y y' := fun y y' => by
        have := hπ 0 y
        have : Subsingleton (ZerothHomotopy Y) :=
          (HomotopyGroup.pi0EquivZerothHomotopy (X := Y) (x := y)).symm.subsingleton
        exact Quotient.exact (Subsingleton.elim (α := ZerothHomotopy Y) (Quotient.mk (pathSetoid Y) y)
          (Quotient.mk (pathSetoid Y) y'))
      obtain ⟨γ⟩ := hjoin (f (emb fun _ => (a i₀ : ℝ))) (f (emb fun _ => (a i₀ : ℝ) + 1))
      let i' : ({i₀} : Finset (Fin d)) := ⟨i₀, Finset.mem_singleton_self i₀⟩
      have hu : ∀ i : ({i₀} : Finset (Fin d)), i = i' := fun i =>
        Subtype.ext (Finset.mem_singleton.1 i.2)
      refine ⟨⟨fun t => γ (projIcc 0 1 zero_le_one ((t : _ → ℝ) i' - a i₀)),
        γ.continuous.comp (continuous_projIcc.comp
          (((continuous_apply i').comp continuous_subtype_val).sub continuous_const))⟩,
        fun t => ?_⟩
      obtain ⟨i, hi⟩ := t.2
      obtain rfl := hu i
      change γ (projIcc 0 1 zero_le_one ((t.1 : _ → ℝ) i' - a i₀)) = f (emb t.1.1)
      rcases hi with hi | hi
      · have ht : (t.1.1 : _ → ℝ) = fun _ => (a i₀ : ℝ) := funext fun j => by rw [hu j]; exact hi
        rw [ht]
        simp
      · have ht : (t.1.1 : _ → ℝ) = fun _ => (a i₀ : ℝ) + 1 :=
          funext fun j => by rw [hu j]; exact hi
        rw [ht]
        simp
    · have hint : interior K = univ.pi fun i : s => Ioo (a i : ℝ) (a i + 1) := by
        rw [interior_pi_set finite_univ]
        simp
      refine ContinuousMap.exists_extend_of_convex_body (E := s → ℝ) hkpos (by simp [hk])
        (fun y => hπ k y) (convex_pi fun i _ => convex_Icc _ _)
        (isCompact_univ_pi fun i => isCompact_Icc) ?_ (Homeomorph.refl K) B (fun t => ?_) fB
      · rw [hint]
        exact univ_pi_nonempty_iff.2 fun i => nonempty_Ioo.2 (lt_add_one _)
      · rw [(isClosed_set_pi fun i _ => isClosed_Icc).frontier_eq, mem_sdiff, hint]
        constructor
        · rintro ⟨i, hi⟩
          refine ⟨t.2, fun h => ?_⟩
          rcases hi with hi | hi
          · exact (h i trivial).1.ne' hi
          · exact (h i trivial).2.ne hi
        · rintro ⟨-, h⟩
          by_contra hb
          refine h fun i _ => ⟨(t.2 i trivial).1.lt_of_ne fun e => hb ⟨i, Or.inl e.symm⟩,
            (t.2 i trivial).2.lt_of_ne fun e => hb ⟨i, Or.inr e⟩⟩
  let g' : (Fin d → ℝ) → Y := fun x => if h : res x ∈ K then g ⟨res x, h⟩ else f x
  refine ⟨g', ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h : (gridFace a s).domRestrict g' = fun x => g ⟨res x.1, (hres x.1 x.2).1⟩ :=
      funext fun x => dif_pos (hres x.1 x.2).1
    rw [h]
    exact g.continuous.comp (((continuous_pi fun i => continuous_apply _).comp
      continuous_subtype_val).subtype_mk _)
  · obtain ⟨hx, i, hi, hie⟩ := hx
    simp only [g', dif_pos (hres x hx).1]
    refine (hg ⟨⟨res x, (hres x hx).1⟩, ⟨i, hi⟩, hie⟩).trans ?_
    exact congrArg f (hres x hx).2

/-- The set of cells `S` of the grid of `[0, N]^d` together with the faces of dimension at most
`k`. -/
def gridDomain (S : Finset (Fin d → Fin N)) (k : ℕ) : Set (Fin d → ℝ) :=
  (⋃ c ∈ S, gridFace (fun i => (c i : ℕ)) Finset.univ) ∪
    ⋃ q ∈ (Finset.univ.filter fun q : (Fin d → Fin (N + 1)) × Finset (Fin d) =>
      q.2.card ≤ k ∧ ∀ i ∈ q.2, (q.1 i : ℕ) < N), gridFace (fun i => (q.1 i : ℕ)) q.2

/-- A map on a union of cells of the grid into a space with trivial homotopy groups extends to
all faces of dimension at most `k`. -/
theorem exists_extend_gridDomain [Nonempty Y]
    (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y))
    (S : Finset (Fin d → Fin N)) (f : (Fin d → ℝ) → Y)
    (hf : ContinuousOn f (⋃ c ∈ S, gridFace (fun i => (c i : ℕ)) Finset.univ)) (k : ℕ) :
    ∃ g, ContinuousOn g (gridDomain S k) ∧
      EqOn g f (⋃ c ∈ S, gridFace (fun i => (c i : ℕ)) Finset.univ) := by
  classical
  set A := ⋃ c ∈ S, gridFace (fun i => (c i : ℕ)) Finset.univ with hA
  have hAc : IsClosed A := S.finite_toSet.isClosed_biUnion fun c _ => isClosed_gridFace _ _
  -- faces `T` of dimension at most `k`, once the boundary of each lies in what is already done
  suffices key : ∀ (k : ℕ) (D₀ : Set (Fin d → ℝ)) (g₀ : (Fin d → ℝ) → Y), IsClosed D₀ →
      A ⊆ D₀ → ContinuousOn g₀ D₀ → EqOn g₀ f A →
      ∀ T : Finset ((Fin d → Fin (N + 1)) × Finset (Fin d)),
        (∀ q ∈ T, q.2.card = k ∧ (∀ i ∈ q.2, (q.1 i : ℕ) < N) ∧
          gridBoundary (fun i => (q.1 i : ℕ)) q.2 ⊆ D₀ ∧
          gridFace (fun i => (q.1 i : ℕ)) q.2 ∩ D₀ ⊆
            A ∪ gridBoundary (fun i => (q.1 i : ℕ)) q.2) →
        ∃ g, ContinuousOn g (D₀ ∪ ⋃ q ∈ T, gridFace (fun i => (q.1 i : ℕ)) q.2) ∧ EqOn g g₀ D₀ by
    let Φ : ℕ → Finset ((Fin d → Fin (N + 1)) × Finset (Fin d)) := fun j =>
      Finset.univ.filter fun q => q.2.card = j ∧ ∀ i ∈ q.2, (q.1 i : ℕ) < N
    have hclosed : ∀ j, IsClosed (gridDomain S j) := fun j =>
      hAc.union ((Finset.finite_toSet _).isClosed_biUnion fun q _ => isClosed_gridFace _ _)
    induction k with
    | zero =>
      obtain ⟨g, hg, hgf⟩ := key 0 A f hAc subset_rfl hf (eqOn_refl _ _) (Φ 0) fun q hq => by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hq).2
        refine ⟨h1, h2, ?_, fun x hx => Or.inl hx.2⟩
        rintro x ⟨-, i, hi, -⟩
        rw [Finset.card_eq_zero.1 h1] at hi
        exact absurd hi (Finset.notMem_empty i)
      refine ⟨g, hg.mono ?_, hgf⟩
      simp only [gridDomain, Φ, Nat.le_zero]
      exact subset_rfl
    | succ j ih =>
      obtain ⟨g₀, hg₀, hg₀f⟩ := ih
      obtain ⟨g, hg, hgf⟩ := key (j + 1) (gridDomain S j) g₀ (hclosed j) subset_union_left hg₀
          hg₀f (Φ (j + 1)) fun q hq => by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hq).2
        refine ⟨h1, h2, ?_, ?_⟩
        · -- a point of the boundary lies in a face with one free coordinate fewer
          rintro x ⟨hx, i, hi, hie⟩
          refine Or.inr ?_
          obtain ⟨e, he, hxe⟩ : ∃ e : Fin (N + 1), (q.1 i : ℕ) ≤ e ∧ x i = (e : ℕ) := by
            rcases hie with h | h
            · exact ⟨q.1 i, le_rfl, h⟩
            · exact ⟨⟨q.1 i + 1, by have := h2 i hi; omega⟩, Nat.le_succ _, by simpa using h⟩
          simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(Function.update q.1 i e, q.2.erase i), ⟨?_, fun l hl => ?_⟩, ?_, fun l hl => ?_⟩
          · simp only [Finset.card_erase_of_mem hi]
            omega
          · obtain ⟨hl, hl'⟩ := Finset.mem_erase.1 hl
            simpa [Function.update_of_ne hl] using h2 l hl'
          · intro l hl
            obtain ⟨hl, hl'⟩ := Finset.mem_erase.1 hl
            simpa [Function.update_of_ne hl] using hx.1 l hl'
          · rcases eq_or_ne l i with rfl | hl'
            · simpa using hxe
            · simpa [Function.update_of_ne hl'] using
                hx.2 l fun h => hl (Finset.mem_erase.2 ⟨hl', h⟩)
        · -- a point off the boundary lies in no face of smaller dimension
          rintro x ⟨hx, hxA | hxF⟩
          · exact Or.inl hxA
          refine Or.inr ?_
          by_contra hb
          simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hxF
          obtain ⟨q', ⟨hcard, -⟩, hx'⟩ := hxF
          have hsub : q.2 ⊆ q'.2 := fun l hl => by
            by_contra hl'
            have h := lt_of_notMem_gridBoundary hx hb hl
            rw [hx'.2 l hl'] at h
            have h3 := h.1
            have h4 := h.2
            norm_cast at h3 h4
            omega
          have := Finset.card_le_card hsub
          omega
      refine ⟨g, hg.mono ?_, fun x hx => (hgf (Or.inl hx)).trans (hg₀f hx)⟩
      rintro x (hx | hx)
      · exact Or.inl (Or.inl hx)
      · simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨q, ⟨hq, hq'⟩, hx⟩ := hx
        rcases hq.lt_or_eq with h | h
        · refine Or.inl (Or.inr ?_)
          simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨q, ⟨Nat.lt_succ_iff.1 h, hq'⟩, hx⟩
        · refine Or.inr ?_
          simp only [mem_iUnion, Φ, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨q, ⟨h, hq'⟩, hx⟩
  intro k D₀ g₀ hD₀ hAD hg₀ hg₀f T
  induction T using Finset.induction with
  | empty => exact fun _ => ⟨g₀, by simpa using hg₀, eqOn_refl _ _⟩
  | insert q T hq ih =>
    intro hT
    obtain ⟨h, hh, hhg⟩ := ih fun q' hq' => hT q' (Finset.mem_insert_of_mem hq')
    obtain ⟨hcard, hlt, hbd, hmeet⟩ := hT q (Finset.mem_insert_self q T)
    set F := gridFace (fun i => (q.1 i : ℕ)) q.2 with hF
    set D := D₀ ∪ ⋃ q ∈ T, gridFace (fun i => (q.1 i : ℕ)) q.2 with hD
    have hDeq : D₀ ∪ ⋃ q' ∈ insert q T, gridFace (fun i => (q'.1 i : ℕ)) q'.2 = D ∪ F := by
      rw [Finset.set_biUnion_insert, hD, ← union_assoc, union_right_comm]
    rw [hDeq]
    by_cases hFA : F ⊆ A
    · exact ⟨h, hh.mono (union_subset subset_rfl ((hFA.trans hAD).trans subset_union_left)), hhg⟩
    have hDc : IsClosed D :=
      hD₀.union (T.finite_toSet.isClosed_biUnion fun q _ => isClosed_gridFace _ _)
    -- the face meets what is done in its boundary
    have hinter : D ∩ F ⊆ gridBoundary (fun i => (q.1 i : ℕ)) q.2 := by
      rintro x ⟨hxD, hxF⟩
      by_contra hb
      have hint := fun {i} hi => lt_of_notMem_gridBoundary hxF hb (i := i) hi
      rcases hxD with hxD | hxT
      · rcases hmeet ⟨hxF, hxD⟩ with hxA | hxb
        · simp only [A, mem_iUnion] at hxA
          obtain ⟨c, hc, hxc⟩ := hxA
          refine hFA fun y hy => mem_iUnion₂.2
            ⟨c, hc, fun i _ => ?_, fun i hi => absurd (Finset.mem_univ i) hi⟩
          by_cases hi : i ∈ q.2
          · have := eq_of_mem_Ioo_of_mem_Icc (hint hi) (hxc.1 i (Finset.mem_univ i))
            rw [this]
            exact hy.1 i hi
          · rw [hy.2 i hi, ← hxF.2 i hi]
            exact hxc.1 i (Finset.mem_univ i)
        · exact hb hxb
      · simp only [mem_iUnion] at hxT
        obtain ⟨q', hq', hx'⟩ := hxT
        obtain ⟨hcard', -⟩ := hT q' (Finset.mem_insert_of_mem hq')
        have hsub : q.2 ⊆ q'.2 := fun l hl => by
          by_contra hl'
          have h := hint hl
          rw [hx'.2 l hl'] at h
          have h3 := h.1
          have h4 := h.2
          norm_cast at h3 h4
          omega
        have hs : q.2 = q'.2 := Finset.eq_of_subset_of_card_le hsub (by omega)
        refine hq (?_ : q ∈ T)
        have : q = q' := by
          refine Prod.ext (funext fun i => Fin.ext ?_) hs
          by_cases hi : i ∈ q.2
          · exact (eq_of_mem_Ioo_of_mem_Icc (hint hi) (hx'.1 i (hs ▸ hi))).symm
          · have e := (hxF.2 i hi).symm.trans (hx'.2 i (hs ▸ hi))
            exact_mod_cast e
        exact this ▸ hq'
    obtain ⟨e, he, heh⟩ := exists_extend_gridFace hπ _ q.2 h
      (hh.mono (hbd.trans subset_union_left))
    refine ⟨D.piecewise h e, ?_, fun x hx => ?_⟩
    · refine (hh.congr (piecewise_eqOn _ _ _)).union_of_isClosed (he.congr fun x hx => ?_) hDc
        (isClosed_gridFace _ _)
      by_cases hxD : x ∈ D
      · rw [piecewise_eq_of_mem _ _ _ hxD]
        exact (heh (hinter ⟨hxD, hx⟩)).symm
      · exact piecewise_eq_of_notMem _ _ _ hxD
    · exact (piecewise_eq_of_mem D h e (Or.inl hx)).trans (hhg hx)

/-- A continuous map into a space with trivial homotopy groups given near a compact set extends
over a closed cube, agreeing with the given map near the compact set. -/
theorem exists_extend_closedBall [Nonempty Y]
    (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y))
    (z : Fin d → ℝ) {R : ℝ} (hR : 0 < R) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {W : Set (Fin d → ℝ)} (hW : IsOpen W) (hKW : K ⊆ W)
    {u₀ : (Fin d → ℝ) → Y} (hu₀ : ContinuousOn u₀ W) :
    ∃ (u : (Fin d → ℝ) → Y) (O : Set (Fin d → ℝ)), IsOpen O ∧ K ⊆ O ∧ O ⊆ W ∧
      ContinuousOn u (closedBall z R) ∧ EqOn u u₀ (O ∩ closedBall z R) := by
  classical
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_thickening_subset_open hW hKW
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  set m : ℝ := N / (2 * R) with hm
  have hm0 : 0 < m := by positivity
  have hmδ : 1 < δ * m := by
    rw [div_lt_iff₀ hδ] at hN
    rw [hm, mul_div, one_lt_div (by positivity)]
    linarith
  let T : (Fin d → ℝ) → Fin d → ℝ := fun x i => (x i - (z i - R)) * m
  let T' : (Fin d → ℝ) → Fin d → ℝ := fun y i => y i / m + (z i - R)
  have hTT' : ∀ y, T (T' y) = y := fun y => funext fun i => by simp [T, T', hm0.ne']
  have hT'T : ∀ x, T' (T x) = x := fun x => funext fun i => by simp [T, T', hm0.ne']
  have hT : Continuous T := by fun_prop
  have hT' : Continuous T' := by fun_prop
  have hcell : ∀ x ∈ closedBall z R, ∃ c : Fin d → Fin N,
      T x ∈ gridFace (fun i => (c i : ℕ)) Finset.univ := by
    intro x hx
    have hb : ∀ i, 0 ≤ T x i ∧ T x i ≤ N := fun i => by
      have h := abs_le.1 ((Real.dist_eq _ _).symm.le.trans
        ((dist_le_pi_dist x z i).trans (mem_closedBall.1 hx)))
      refine ⟨mul_nonneg (by linarith) hm0.le, ?_⟩
      calc (x i - (z i - R)) * m ≤ 2 * R * m := mul_le_mul_of_nonneg_right (by linarith) hm0.le
        _ = N := by rw [hm]; field_simp
    have hN1 : 1 ≤ N := by exact_mod_cast hN0
    refine ⟨fun i => ⟨min ⌊T x i⌋₊ (N - 1), by omega⟩, fun i _ => ⟨?_, ?_⟩,
      fun i hi => absurd (Finset.mem_univ i) hi⟩
    · exact le_trans (Nat.cast_le.2 (min_le_left _ _)) (Nat.floor_le (hb i).1)
    · dsimp only
      rcases le_total ⌊T x i⌋₊ (N - 1) with h | h
      · rw [min_eq_left h]
        exact (Nat.lt_floor_add_one _).le
      · rw [min_eq_right h]
        have : ((N - 1 : ℕ) : ℝ) + 1 = N := by
          rw [Nat.cast_sub hN1]
          simp
        rw [this]
        exact (hb i).2
  let S : Finset (Fin d → Fin N) := Finset.univ.filter fun c =>
    ∃ x ∈ K, T x ∈ gridFace (fun i => (c i : ℕ)) Finset.univ
  set A := ⋃ c ∈ S, gridFace (fun i => (c i : ℕ)) Finset.univ with hA
  have hAW : ∀ y ∈ A, T' y ∈ W := by
    intro y hy
    simp only [A, mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨c, ⟨x, hxK, hxc⟩, hyc⟩ := hy
    refine hδW (mem_thickening_iff.2 ⟨x, hxK, (dist_pi_lt_iff hδ).2 fun i => ?_⟩)
    rw [Real.dist_eq]
    have h1 := hyc.1 i (Finset.mem_univ i)
    have h2 := hxc.1 i (Finset.mem_univ i)
    have e : T' y i - x i = (y i - T x i) / m := by
      simp only [T, T']
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hm0, div_lt_iff₀ hm0, abs_lt]
    constructor <;> linarith
  obtain ⟨g, hg, hgf⟩ := exists_extend_gridDomain hπ S (fun y => u₀ (T' y))
    (hu₀.comp hT'.continuousOn hAW) d
  let Z := ⋃ c ∈ (Sᶜ : Finset (Fin d → Fin N)), gridFace (fun i => (c i : ℕ)) Finset.univ
  have hZ : IsClosed Z := (Finset.finite_toSet _).isClosed_biUnion fun c _ => isClosed_gridFace _ _
  refine ⟨g ∘ T, W ∩ T ⁻¹' Zᶜ, hW.inter (hZ.isOpen_compl.preimage hT),
    fun x hx => ⟨hKW hx, fun hxZ => ?_⟩, inter_subset_left,
    hg.comp hT.continuousOn fun x hx => ?_, ?_⟩
  · simp only [Z, mem_iUnion, Finset.mem_compl] at hxZ
    obtain ⟨c, hc, hxc⟩ := hxZ
    exact hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, hxc⟩)
  · obtain ⟨c, hc⟩ := hcell x hx
    refine Or.inr ?_
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(fun i => ⟨c i, (c i).2.trans (Nat.lt_succ_self N)⟩, Finset.univ),
      ⟨by simp, fun i _ => (c i).2⟩, ?_⟩
    exact hc
  · rintro x ⟨⟨-, hxZ⟩, hxB⟩
    obtain ⟨c, hc⟩ := hcell x hxB
    have hcS : c ∈ S := by
      by_contra h
      exact hxZ (mem_iUnion₂.2 ⟨c, Finset.mem_compl.2 h, hc⟩)
    refine (hgf (mem_iUnion₂.2 ⟨c, hcS, hc⟩)).trans ?_
    exact congrArg u₀ (hT'T x)

end FusionFieldTheory
