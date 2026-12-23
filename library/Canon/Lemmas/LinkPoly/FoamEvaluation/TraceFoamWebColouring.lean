/-
The colourings of a web and of a subdivision of it.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsWeb
import Canon.LinkPoly.MOYEvaluation

/-!
# Colourings of a subdivision

The pieces of a segment carry the pigments of the segment, so the colourings of a subdivision are
those of the web, and they have the same degrees, as the direction does not turn at a new point.

* `GlFoam.IsSubdivision.pushforward`: the map of labellings back to the web.
* `GlFoam.IsSubdivision.colouringDegree_pullback`: the degree is kept.
-/

namespace GlFoam

variable {N : ℕ} {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges}

/-- The passage does not change when the directions are stretched. -/
theorem passage_smul (u v : ℝ × ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    passage (a • u) (b • v) = passage u v := by
  have hdown : ∀ (c : ℝ) (w : ℝ × ℝ), 0 < c → (PointsDown (c • w) ↔ PointsDown w) := fun c w hc =>
    by simp [PointsDown, mul_neg_iff, hc, hc.ne', hc.not_gt]
  have hcross : planeCross (a • u) (b • v) = a * b * planeCross u v := by
    simp [planeCross]; ring
  have hneg : a * b * planeCross u v < 0 ↔ planeCross u v < 0 := by
    have := mul_pos ha hb
    constructor <;> intro h <;> nlinarith
  classical
  simp only [passage, hdown a u ha, hdown b v hb, hcross,
    mul_pos_iff_of_pos_left (mul_pos ha hb), hneg]

/-- Parallel directions do not pass. -/
theorem passage_self (u : ℝ × ℝ) : passage u u = 0 := by
  have : planeCross u u = 0 := by unfold planeCross; ring
  simp [passage, this]

namespace IsSubdivision

variable (h : IsSubdivision Γ Γ' parent)

include h

/-- A piece that ends at an end of a segment does so as its segment does. -/
theorem ends_role {e : Fin Γ.numEdges} {p : ℝ × ℝ} (he : Γ.tail e = p ∨ Γ.head e = p)
    (f : Fin Γ'.numEdges) :
    (Γ'.tail f = p → Γ.tail (parent f) = p) ∧ (Γ'.head f = p → Γ.head (parent f) = p) := by
  have hends : p ∈ segment ℝ (Γ.tail (parent f)) (Γ.head (parent f)) →
      Γ.tail (parent f) = p ∨ Γ.head (parent f) = p := by
    intro hseg
    rcases eq_or_ne (parent f) e with e' | hne
    · rw [e']; exact he
    · have hmem : p ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
        rcases he with e' | e' <;> rw [← e']
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      rcases (Γ.meet _ _ hne ⟨hseg, hmem⟩).1 with e' | e'
      exacts [Or.inl e'.symm, Or.inr (Set.mem_singleton_iff.1 e').symm]
  obtain ⟨l0, l1, l2⟩ := h.along_lt f
  obtain ⟨a0, a1⟩ := Γ.along_ends (parent f)
  constructor
  · intro hf
    refine (hends (hf ▸ h.tail_mem f)).resolve_right fun e' => ?_
    rw [hf, ← e', a1] at l1
    linarith
  · intro hf
    refine (hends (hf ▸ h.head_mem f)).resolve_left fun e' => ?_
    rw [hf, ← e', a0] at l1
    exact l0.not_gt l1

/-- Segments that follow one another at a new point are pieces of one segment. -/
theorem parent_eq_of_new {f g : Fin Γ'.numEdges} (hfg : Γ'.head f = Γ'.tail g)
    (hne : Γ'.tail g ≠ Γ.tail (parent g)) : parent f = parent g := by
  by_contra hp
  rcases (h.mem_ends_of_parent_ne hp (hfg ▸ right_mem_segment ℝ _ _)
    (left_mem_segment ℝ (Γ'.tail g) _)).2 with e | e
  · exact hne e
  · have := h.along_lt g
    rw [Set.mem_singleton_iff.1 e, (Γ.along_ends _).2] at this
    exact this.2.1.not_ge this.2.2

/-- The labelling of the web by the first pieces of its segments. -/
noncomputable def pushforward (γ' : Fin Γ'.numEdges → Finset (Fin N)) :
    Fin Γ.numEdges → Finset (Fin N) :=
  fun e => γ' (h.exists_first e).choose

/-- A labelling is recovered from its pullback. -/
theorem pushforward_pullback (γ : Fin Γ.numEdges → Finset (Fin N)) :
    h.pushforward (γ ∘ parent) = γ :=
  funext fun e => congrArg γ (h.exists_first e).choose_spec.1

/-- The pieces of a segment carry one set of pigments. -/
theorem pullback_pushforward {γ' : Fin Γ'.numEdges → Finset (Fin N)} (hγ : Γ'.IsColouring γ') :
    (h.pushforward γ' ∘ parent) = γ' := by
  funext f
  refine h.induction f (motive := fun f => (h.pushforward γ' ∘ parent) f = γ' f) ?_ ?_
  · intro f hf
    obtain ⟨h1, h2⟩ := (h.exists_first (parent f)).choose_spec
    exact congrArg γ' (h.tail_unique h1 (h2.trans hf.symm))
  · intro g f hg hgf ih
    have e : (h.pushforward γ' ∘ parent) f = (h.pushforward γ' ∘ parent) g :=
      (congrArg (h.pushforward γ') hg).symm
    rw [e, ih]
    ext i
    have hnew : Γ'.tail f ≠ Γ.tail (parent f) := fun e => by
      obtain ⟨-, l, -⟩ := h.along_lt g
      obtain ⟨l0, -, -⟩ := h.along_lt g
      rw [hgf, e, hg, (Γ.along_ends _).1] at l
      rw [hg] at l0
      linarith
    constructor <;> intro hi
    · obtain ⟨x, hx, hix⟩ := (hγ.2.2.2 (Γ'.tail f) i).1 ⟨g, hgf, hi⟩
      obtain rfl : x = f := by
        have hmem : Γ'.tail f ∈ segment ℝ (Γ'.tail g) (Γ'.head g) :=
          hgf.symm ▸ right_mem_segment ℝ _ _
        have hmem' : Γ'.tail f ∈ segment ℝ (Γ'.tail x) (Γ'.head x) :=
          hx.symm ▸ left_mem_segment ℝ _ _
        refine h.tail_unique (Eq.trans ?_ hg) hx
        by_contra hp
        obtain ⟨l0, l, l1⟩ := h.along_lt f
        rcases (h.mem_ends_of_parent_ne (Ne.symm hp) hmem hmem').1 with e | e
        · exact hnew (e.trans (congrArg Γ.tail hg))
        · rw [Set.mem_singleton_iff.1 e, hg, (Γ.along_ends _).2] at l
          linarith
      exact hix
    · obtain ⟨x, hx, hix⟩ := (hγ.2.2.2 (Γ'.tail f) i).2 ⟨f, rfl, hi⟩
      obtain rfl : x = g :=
        h.head_unique ((h.parent_eq_of_new hx hnew).trans hg.symm) (hx.trans hgf.symm)
      exact hix

/-- The labelling of a web by the first pieces of a colouring of a subdivision is a colouring. -/
theorem isColouring_pushforward {γ' : Fin Γ'.numEdges → Finset (Fin N)}
    (hγ : Γ'.IsColouring γ') : Γ.IsColouring (h.pushforward γ') := by
  have hval : ∀ f, h.pushforward γ' (parent f) = γ' f :=
    congrFun (h.pullback_pushforward hγ)
  have hout : ∀ {e p i}, Γ.tail e = p → i ∈ h.pushforward γ' e →
      ∃ f, parent f = e ∧ Γ'.tail f = p ∧ i ∈ γ' f := fun {e p i} he hi => by
    obtain ⟨f, h1, h2⟩ := h.exists_first e
    exact ⟨f, h1, h2.trans he, by rwa [← hval f, h1]⟩
  have hin : ∀ {e p i}, Γ.head e = p → i ∈ h.pushforward γ' e →
      ∃ f, parent f = e ∧ Γ'.head f = p ∧ i ∈ γ' f := fun {e p i} he hi => by
    obtain ⟨f, h1, h2⟩ := h.exists_last e
    exact ⟨f, h1, h2.trans he, by rwa [← hval f, h1]⟩
  refine ⟨fun e => ?_, fun e e' hne he => ?_, fun e e' hne he => ?_, fun p i => ?_⟩
  · rw [← (h.exists_first e).choose_spec.1, ← h.thickness_eq]
    exact (congrArg Finset.card (hval _)).trans (hγ.1 _)
  · refine Finset.disjoint_left.2 fun i hi hi' => ?_
    obtain ⟨f, rfl, h2, hf⟩ := hin he hi
    obtain ⟨g, rfl, g2, hg⟩ := hin rfl hi'
    exact Finset.disjoint_left.1 (hγ.2.1 f g (fun e => hne (e ▸ rfl)) (h2.trans g2.symm)) hf hg
  · refine Finset.disjoint_left.2 fun i hi hi' => ?_
    obtain ⟨f, rfl, h2, hf⟩ := hout he hi
    obtain ⟨g, rfl, g2, hg⟩ := hout rfl hi'
    exact Finset.disjoint_left.1 (hγ.2.2.1 f g (fun e => hne (e ▸ rfl)) (h2.trans g2.symm)) hf hg
  · constructor <;> rintro ⟨e, he, hi⟩
    · obtain ⟨f, rfl, h2, hf⟩ := hin he hi
      obtain ⟨g, g2, hg⟩ := (hγ.2.2.2 p i).1 ⟨f, h2, hf⟩
      exact ⟨parent g, (h.ends_role (Or.inr he) g).1 g2, by rwa [hval]⟩
    · obtain ⟨f, rfl, h2, hf⟩ := hout he hi
      obtain ⟨g, g2, hg⟩ := (hγ.2.2.2 p i).2 ⟨f, h2, hf⟩
      exact ⟨parent g, (h.ends_role (Or.inl he) g).2 g2, by rwa [hval]⟩

open Classical in
/-- The rotation numbers of two pigments are kept. -/
theorem bichromeRotation_pullback (γ : Fin Γ.numEdges → Finset (Fin N)) (i j : Fin N) :
    Γ'.bichromeRotation (γ ∘ parent) i j = Γ.bichromeRotation γ i j := by
  set γ' := γ ∘ parent with hγ'
  set s := Γ.bichromeSource γ i
  set t := Γ.bichromeTarget γ i
  set s' := Γ'.bichromeSource γ' i
  set t' := Γ'.bichromeTarget γ' i
  have hdir : ∀ f, ∃ a : ℝ, 0 < a ∧ t' f - s' f = a • (t (parent f) - s (parent f)) := fun f => by
    obtain ⟨a, ha, hd⟩ := h.forward f
    refine ⟨a, ha, ?_⟩
    by_cases hi : i ∈ γ (parent f)
    · simpa [t', s', t, s, PlaneWeb.bichromeTarget, PlaneWeb.bichromeSource, γ', hi]
    · simp [t', s', t, s, PlaneWeb.bichromeTarget, PlaneWeb.bichromeSource, γ', hi]
      rw [← neg_sub, hd, ← smul_neg, neg_sub]
  have hsame : ∀ f g, parent f = parent g →
      passage (t' f - s' f) (t' g - s' g) = 0 := fun f g e => by
    obtain ⟨a, ha, ea⟩ := hdir f
    obtain ⟨b, hb, eb⟩ := hdir g
    rw [ea, eb, e, passage_smul _ _ ha hb, passage_self]
  have hrole : ∀ f (e : Fin Γ.numEdges) p, (Γ.tail e = p ∨ Γ.head e = p) →
      (t' f = p → t (parent f) = p) ∧ (s' f = p → s (parent f) = p) := fun f e p he => by
    obtain ⟨r1, r2⟩ := h.ends_role he f
    by_cases hi : i ∈ γ (parent f)
    · simpa [t', s', t, s, PlaneWeb.bichromeTarget, PlaneWeb.bichromeSource, γ', hi]
        using And.intro r2 r1
    · simpa [t', s', t, s, PlaneWeb.bichromeTarget, PlaneWeb.bichromeSource, γ', hi]
        using And.intro r1 r2
  have hex : ∀ e, ∃ f g, parent f = e ∧ parent g = e ∧ t' f = t e ∧ s' g = s e := fun e => by
    obtain ⟨f, f1, f2⟩ := h.exists_first e
    obtain ⟨g, g1, g2⟩ := h.exists_last e
    by_cases hi : i ∈ γ e
    · exact ⟨g, f, g1, f1, by simp [t', t, PlaneWeb.bichromeTarget, γ', g1, hi, g2],
        by simp [s', s, PlaneWeb.bichromeSource, γ', f1, hi, f2]⟩
    · exact ⟨f, g, f1, g1, by simp [t', t, PlaneWeb.bichromeTarget, γ', f1, hi, f2],
        by simp [s', s, PlaneWeb.bichromeSource, γ', g1, hi, g2]⟩
  have huniq : ∀ f g, parent f = parent g → (t' f = t' g ∨ s' f = s' g) → f = g := fun f g e he => by
    by_cases hi : i ∈ γ (parent g) <;>
      simp [t', s', PlaneWeb.bichromeTarget, PlaneWeb.bichromeSource, γ', e, hi] at he
    · exact he.elim (h.head_unique e) (h.tail_unique e)
    · exact he.elim (h.tail_unique e) (h.head_unique e)
  unfold PlaneWeb.bichromeRotation
  rw [← Finset.sum_fiberwise Finset.univ parent]
  refine Finset.sum_congr rfl fun a _ => ?_
  have inner : ∀ f ∈ Finset.univ.filter (fun f => parent f = a), (∑ g,
      if f ≠ g ∧ Γ'.IsBichrome γ' i j f ∧ Γ'.IsBichrome γ' i j g ∧ t' f = s' g
      then passage (t' f - s' f) (t' g - s' g) else 0) = ∑ b, if t' f = t a then
      (if a ≠ b ∧ Γ.IsBichrome γ i j a ∧ Γ.IsBichrome γ i j b ∧ t a = s b
      then passage (t a - s a) (t b - s b) else 0) else 0 := by
    intro f hf
    obtain rfl := (Finset.mem_filter.1 hf).2
    rw [← Finset.sum_fiberwise Finset.univ parent]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : parent f = b
    · rw [if_neg (show ¬(parent f ≠ b ∧ _) from fun h => h.1 hab), ite_self]
      refine Finset.sum_eq_zero fun g hg => ?_
      split_ifs
      · exact hsame f g (hab.trans (Finset.mem_filter.1 hg).2.symm)
      · rfl
    by_cases hend : t' f = t (parent f) ∧ t (parent f) = s b
    · obtain ⟨he1, he2⟩ := hend
      obtain ⟨-, g, -, g1, -, g2⟩ := hex b
      rw [Finset.sum_eq_single_of_mem g (by simp [g1])]
      · obtain ⟨x, hx, ex⟩ := hdir f
        obtain ⟨y, hy, ey⟩ := hdir g
        rw [g1] at ey
        rw [ex, ey, passage_smul _ _ hx hy, if_pos he1]
        congr 1
        simp only [PlaneWeb.IsBichrome, γ', Function.comp_apply, g1, ne_eq, eq_iff_iff]
        have hfg : f ≠ g := fun e => hab (e ▸ g1)
        simp [hfg, hab, g2, he1, he2]
      · intro g' hg' hne
        rw [if_neg]
        rintro ⟨-, -, -, e⟩
        exact hne (huniq g' g ((Finset.mem_filter.1 hg').2.trans g1.symm)
          (Or.inr (by rw [← e, he1, he2, g2])))
    · rw [Finset.sum_eq_zero fun g hg => if_neg ?_]
      · split_ifs with h1 h2
        · exact absurd ⟨h1, h2.2.2.2⟩ hend
        all_goals rfl
      rintro ⟨-, -, -, e⟩
      have hgb := (Finset.mem_filter.1 hg).2
      set p := t' f
      have hp' : p ∈ ({Γ.tail (parent f), Γ.head (parent f)} : Set (ℝ × ℝ)) :=
        (h.mem_ends_of_parent_ne (e' := f) (e'' := g) (hgb ▸ hab)
          (by
            simp only [p, t', PlaneWeb.bichromeTarget]
            split_ifs
            exacts [right_mem_segment ℝ _ _, left_mem_segment ℝ _ _])
          (by
            rw [e]
            simp only [s', PlaneWeb.bichromeSource]
            split_ifs
            exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _])).1
      have hp : Γ.tail (parent f) = p ∨ Γ.head (parent f) = p := by
        rcases hp' with e' | e'
        exacts [Or.inl e'.symm, Or.inr (Set.mem_singleton_iff.1 e').symm]
      have r1 := (hrole f _ p hp).1 rfl
      have r2 := (hrole g _ p hp).2 e.symm
      rw [hgb] at r2
      exact hend ⟨r1.symm, r1.trans r2.symm⟩
  rw [Finset.sum_congr rfl inner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨f, -, f1, -, f2, -⟩ := hex a
  rw [Finset.sum_eq_single_of_mem f (by simp [f1]) fun f' hf' hne => if_neg fun e =>
    hne (huniq f' f ((Finset.mem_filter.1 hf').2.trans f1.symm) (Or.inl (e.trans f2.symm))),
    if_pos f2]

/-- The degree of a colouring is kept. -/
theorem colouringDegree_pullback (γ : Fin Γ.numEdges → Finset (Fin N)) :
    Γ'.colouringDegree (γ ∘ parent) = Γ.colouringDegree γ := by
  simp only [PlaneWeb.colouringDegree, h.bichromeRotation_pullback]

end IsSubdivision

end GlFoam
