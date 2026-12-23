/-
Innermost returning pieces of a curve system: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.NormalCurve.UTurn.Defs
import Canon.Published2.NormalCurve.InnermostReturn

/-!
# Innermost returning pieces

The proofs cut a closed curve of a triangulated surface at its points on the edges and say which of
the pieces are innermost returning pieces: those that return to a side and leave the part of the
side between their ends free.  Officially an innermost returning arc is a simple piece of a curve
between any two times, and no curve meets the disc that it cuts off the face.  For a curve that can
be cut, the official innermost returning arcs are the innermost returning pieces of the proofs with
this further property.

## Main results

* `Published2.Links.NormalCurve.isInnermostReturn_iff`: for a piece of a curve.
* `Published2.Links.NormalCurve.exists_isInnermostReturn_iff`: for all arcs of a curve.
-/

open Set Surface

namespace Published2.Links.NormalCurve

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {T : IdealTriangulation S F E} {n : ℕ}
  {γ : Fin n → ℝ → S} {i : Fin n} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
  {y : ℤ → ℝ → Fin 3 → ℝ}

/-- What the proofs do not ask for: the arc `η` at the side `k` of the face `g` is simple, and no
curve of the family meets the disc that it cuts off the face, also not away from the side. -/
def CutsFreeDisc (T : IdealTriangulation S F E) (γ : Fin n → ℝ → S) (g : F) (k : Fin 3) (u v : ℝ)
    (η : ℝ → idealTriangle) : Prop :=
  InjOn η (Icc u v) ∧ ∀ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 →
    (x : Fin 3 → ℝ) k ∈ uIoo ((η u : Fin 3 → ℝ) k) ((η v : Fin 3 → ℝ) k) →
    ∀ y ∈ connectedComponentIn (η '' Icc u v)ᶜ x, ∀ i s, γ i s ≠ T.faceMap g y

/-- On a side of the ideal triangle the two other barycentric coordinates add up to one. -/
private theorem apply_eq_one_sub (x : idealTriangle) {k : Fin 3}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) : (x : Fin 3 → ℝ) k = 1 - (x : Fin 3 → ℝ) (k + 1) := by
  have h := x.2.1.2
  rw [Fin.sum_univ_three] at h
  fin_cases k <;> simp at hx ⊢ <;> linarith

/-- **Innermost returning pieces.**  Let the curve `γ i` of a family be cut at its points on the
edges of an ideal triangulation, and let `η` be the `j`-th piece, as a path of the ideal triangle.
The piece is an official innermost returning arc at the side on which it starts exactly when it is
an innermost returning piece in the sense of the proofs and cuts off a disc that no curve meets. -/
theorem isInnermostReturn_iff (hc : T.IsCutStructure (γ i) m t f a b y) {j : ℤ}
    {η : ℝ → idealTriangle} (hη : ∀ s ∈ Icc (t j) (t (j + 1)), (η s : Fin 3 → ℝ) = y j s) :
    Published2.NormalCurve.IsInnermostReturn T γ i (f j) (a j) (t j) (t (j + 1)) η ↔
      T.IsInnermostReturn γ i m t f a b y j ∧
        CutsFreeDisc T γ (f j) (a j) (t j) (t (j + 1)) η := by
  have hlt : t j < t (j + 1) := hc.strictMono (lt_add_one j)
  have hl := hη _ (left_mem_Icc.2 hlt.le)
  have hr := hη _ (right_mem_Icc.2 hlt.le)
  have hstart := hc.start j
  have hstop := hc.stop j
  rw [← hl] at hstart
  rw [← hr] at hstop
  constructor
  · rintro ⟨⟨-, -, -, hpos, -, hk⟩, hfree⟩
    have hab : a j = b j := side_unique (η (t (j + 1))).2 hk hstop
    refine ⟨⟨hc, hab, fun x hx h1 h2 hx' => ?_⟩, hfree⟩
    obtain ⟨i', s, hs⟩ := mem_iUnion.1 hx'
    -- the position along the side, read from either end
    have hx'' : (x : Fin 3 → ℝ) (a j) ∈ uIoo ((η (t j) : Fin 3 → ℝ) (a j))
        ((η (t (j + 1)) : Fin 3 → ℝ) (a j)) := by
      rw [← hl, ← hr] at h1 h2
      rw [apply_eq_one_sub x hx, apply_eq_one_sub (η (t j)) hstart,
        apply_eq_one_sub (η (t (j + 1))) hk]
      simp only [uIoo, mem_Ioo, min_lt_iff, lt_max_iff, sub_lt_sub_iff_left] at h1 h2 ⊢
      exact ⟨h2, h1⟩
    refine hfree.2 x hx hx'' x (mem_connectedComponentIn ?_) i' s hs
    rintro ⟨u, hu, rfl⟩
    rcases hu.1.eq_or_lt with rfl | h3
    · exact left_notMem_uIoo hx''
    rcases hu.2.eq_or_lt with rfl | h4
    · exact right_notMem_uIoo hx''
    · exact (hpos u ⟨h3, h4⟩ _).ne' hx
  · rintro ⟨h, hfree⟩
    refine ⟨⟨hlt, ?_, fun s hs => ?_, fun s hs l => ?_, hstart, ?_⟩, hfree⟩
    · exact Topology.IsInducing.subtypeVal.continuousOn_iff.2
        ((hc.contDiffOn j).continuousOn.congr hη)
    · obtain ⟨h1, h2⟩ := hc.lift j s hs
      rw [← h2]
      exact congrArg _ (Subtype.ext (hη s hs))
    · rw [hη s (Ioo_subset_Icc_self hs)]
      exact hc.pos_of_mem_Ioo j s hs l
    · rw [h.side_eq]; exact hstop

/-- **Innermost returning arcs.**  The official innermost returning arcs of a curve that is cut at
its points on the edges are exactly those of its innermost returning pieces, in the sense of the
proofs, that cut off a disc that no curve meets. -/
theorem exists_isInnermostReturn_iff (hc : T.IsCutStructure (γ i) m t f a b y) {g : F} {k : Fin 3}
    {u v : ℝ} {η : ℝ → idealTriangle} :
    Published2.NormalCurve.IsInnermostReturn T γ i g k u v η ↔
      (∃ j, T.IsInnermostReturn γ i m t f a b y j ∧ f j = g ∧ a j = k ∧ t j = u ∧ t (j + 1) = v ∧
        ∀ s ∈ Icc u v, (η s : Fin 3 → ℝ) = y j s) ∧ CutsFreeDisc T γ g k u v η := by
  constructor
  · intro h
    obtain ⟨⟨huv, hη, hγ, hpos, hu, hv⟩, hfree⟩ := id h
    have hedge (s : ℝ) (hs : s ∈ Icc u v) (h0 : (η s : Fin 3 → ℝ) (k + 2) = 0) : s ∈ range t :=
      (hc.mem_edgeSet_iff s).1 ⟨_, hγ s hs ▸ T.faceMap_mem_edgeSet h0⟩
    obtain ⟨j, rfl⟩ := hedge u (left_mem_Icc.2 huv.le) hu
    obtain ⟨l, rfl⟩ := hedge v (right_mem_Icc.2 huv.le) hv
    obtain rfl : l = j + 1 := by
      have hjl := hc.strictMono.lt_iff_lt.1 huv
      by_contra hne
      have hj : t (j + 1) ∈ Ioo (t j) (t l) :=
        ⟨hc.strictMono (lt_add_one j), hc.strictMono (by omega)⟩
      obtain ⟨e, he⟩ := (hc.mem_edgeSet_iff _).2 ⟨j + 1, rfl⟩
      rw [← hγ _ (Ioo_subset_Icc_self hj)] at he
      exact T.faceMap_notMem_edgeSet_of_pos (hpos _ hj) e he
    have hin (s : ℝ) (hs : s ∈ Ioo (t j) (t (j + 1))) : f j = g ∧ (η s : Fin 3 → ℝ) = y j s := by
      obtain ⟨h1, h2⟩ := hc.lift j s (Ioo_subset_Icc_self hs)
      rw [← hγ s (Ioo_subset_Icc_self hs)] at h2
      obtain ⟨h3, h4⟩ := T.eq_of_faceMap_eq_of_pos (hpos s hs) h2.symm
      exact ⟨h3.symm, congrArg Subtype.val h4⟩
    obtain ⟨s, hs⟩ := exists_between huv
    obtain rfl := (hin s hs).1
    have heq : EqOn (fun s => (η s : Fin 3 → ℝ)) (y j) (Icc (t j) (t (j + 1))) :=
      EqOn.of_subset_closure (fun s hs => (hin s hs).2)
        (continuous_subtype_val.comp_continuousOn hη) (hc.contDiffOn j).continuousOn
        Ioo_subset_Icc_self (closure_Ioo huv.ne).ge
    obtain rfl : a j = k := side_unique (η (t j)).2
      ((congrFun (heq (left_mem_Icc.2 huv.le)) _).trans (hc.start j)) hu
    exact ⟨⟨j, ((isInnermostReturn_iff hc heq).1 h).1, rfl, rfl, rfl, rfl, heq⟩, hfree⟩
  · rintro ⟨⟨j, h, rfl, rfl, rfl, rfl, hη⟩, hfree⟩
    exact (isInnermostReturn_iff hc hη).2 ⟨h, hfree⟩

end Published2.Links.NormalCurve
