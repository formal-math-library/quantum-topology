import Canon.Lemmas.Links2.Paragroup.EssentialPath
import Canon.Lemmas.Links2.Paragroup.StringTrace

/-!
# Essential paths and Jones projections

The paths of one length from a vertex of a graph are permuted by the Jones projections of its string
algebra. The essential paths are the combinations of paths that all of them send to zero.

## Main result

* `Published2.Paragroup.EssentialPath.mem_iff_jonesProj`
-/

open Matrix
open BipartiteMultigraph

namespace Published2.Paragroup.EssentialPath

variable {V : Type} {Γ : StringGraph V}

/-- The steps of a path. -/
def steps : ∀ {n : ℕ} {v : V}, Γ.Path n v → List Γ.graph.Dart
  | _, _, .start _ => []
  | _, v, .snoc e p => steps p ++ [⟨e.source, v, e.index⟩]

/-- The inclusion in the next level acts on the paths without their last step. -/
theorem incl_mulVec_eq_zero_iff {n : ℕ} (x : Γ.Level n) {w : V} (ζ : Γ.Path (n + 1) w → ℂ) :
    (Γ.incl n x w).mulVec ζ = 0 ↔
      ∀ e : EdgeTo Γ.graph w, (x e.source).mulVec (fun p => ζ (.snoc e p)) = 0 := by
  have h (e : EdgeTo Γ.graph w) (p : Γ.Path n e.source) :
      (Γ.incl n x w).mulVec ζ (.snoc e p) = (x e.source).mulVec (fun p => ζ (.snoc e p)) p := by
    simp only [mulVec, dotProduct]
    rw [← (Γ.pathSuccEquiv n w).symm.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single e]
    · exact Finset.sum_congr rfl fun q _ => congrArg (· * _) (Γ.incl_apply n x e p q)
    · intro f _ hf
      exact Finset.sum_eq_zero fun q _ =>
        mul_eq_zero_of_left (StringGraph.incl_apply_of_ne x (Ne.symm hf) p q) _
    · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨fun h' e => funext fun p => (h e p).symm.trans (congrFun h' _),
    fun h' => funext fun q => ?_⟩
  cases q with
  | snoc e p => exact (h e p).trans (congrFun (h' e) p)

/-- The vectors that a Jones projection sends to zero. -/
theorem jonesProj_mulVec_eq_zero_iff {n : ℕ} {v : V} (ζ : Γ.Path (n + 2) v → ℂ) :
    (Γ.jonesProj n v).mulVec ζ = 0 ↔ ∀ p : Γ.Path n v,
      ∑ e : EdgeTo Γ.graph v, (√(Γ.weight e.source) : ℂ) * ζ (p.detour e) = 0 := by
  have h0 : √(Γ.eigenvalue * Γ.weight v) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos Γ.eigenvalue_pos (Γ.weight_pos v))).ne'
  have h (p : Γ.Path n v) : (Γ.cup n v)ᴴ.mulVec ζ p = (√(Γ.eigenvalue * Γ.weight v) : ℂ)⁻¹ *
      ∑ e : EdgeTo Γ.graph v, (√(Γ.weight e.source) : ℂ) * ζ (p.detour e) := by
    simp only [mulVec, dotProduct, conjTranspose_apply, Γ.star_cup, Γ.sum_cup_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    push_cast
    ring
  rw [Γ.jonesProj_eq, ← mulVec_mulVec]
  have h1 : (Γ.cup n v).mulVec ((Γ.cup n v)ᴴ.mulVec ζ) = 0 ↔ (Γ.cup n v)ᴴ.mulVec ζ = 0 := by
    refine ⟨fun h => ?_, fun h => by rw [h, mulVec_zero]⟩
    rw [← one_mulVec ((Γ.cup n v)ᴴ.mulVec ζ), ← Γ.conjTranspose_cup_mul_cup, ← mulVec_mulVec, h,
      mulVec_zero]
  rw [h1, funext_iff]
  refine forall_congr' fun p => ?_
  rw [h, Pi.zero_apply, mul_eq_zero, or_iff_right]
  exact inv_ne_zero (Complex.ofReal_ne_zero.2 h0)

/-- An edge path with a last step. -/
theorem isPath_concat_iff {G : BipartiteMultigraph V} {u w : V} {l : List G.Dart} {d : G.Dart} :
    IsPath u (l ++ [d]) w ↔ IsPath u l d.src ∧ d.dst = w := by
  induction l generalizing u with
  | nil => exact and_congr_left' eq_comm
  | cons e l ih => exact (and_congr_right' ih).trans and_assoc.symm

/-- An edge path through a vertex. -/
theorem isPath_append_cons_iff {G : BipartiteMultigraph V} {u w : V} {l l' : List G.Dart}
    {d : G.Dart} : IsPath u (l ++ d :: l') w ↔ IsPath u l d.src ∧ IsPath d.dst l' w := by
  induction l generalizing u with
  | nil => exact and_congr_left' eq_comm
  | cons e l ih => exact (and_congr_right' ih).trans and_assoc.symm

variable {a b : V}

/-- Every edge path from a vertex that is joined to `⋆` consists of the steps of a path from `⋆`. -/
theorem exists_steps_eq (s : Γ.Start a) {n : ℕ} {l : List Γ.graph.Dart} {v : V}
    (hn : l.length = n) (hl : IsPath a l v) : ∃ p : Γ.Path n v, steps p = l := by
  induction n generalizing l v with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hn
    obtain rfl : a = v := hl
    exact ⟨.start s, rfl⟩
  | succ n ih =>
    obtain rfl | ⟨l, d, rfl⟩ := l.eq_nil_or_concat
    · simp at hn
    · rw [List.concat_eq_append] at hn hl ⊢
      obtain ⟨hl', rfl⟩ := isPath_concat_iff.1 hl
      obtain ⟨p, rfl⟩ := ih (by simpa using hn) hl'
      exact ⟨.snoc ⟨d.src, d.index⟩ p, rfl⟩

variable [Fintype V]

/-- The contraction of two steps at a vertex, as a sum over the edges that end there. -/
theorem contract_eq_sum_edgeTo (v : V) (ξ : List Γ.graph.Dart → ℂ) (l : List Γ.graph.Dart) :
    (√(Γ.weight v) : ℂ) * contract Γ.weight v ξ l =
      ∑ e : EdgeTo Γ.graph v, (√(Γ.weight e.source) : ℂ) *
        ξ (⟨v, e.source, e.rev.index⟩ :: ⟨e.source, v, e.index⟩ :: l) := by
  let f : EdgeTo Γ.graph v ≃ Σ w, Fin (Γ.graph.adj v w) :=
    { toFun e := ⟨e.source, e.rev.index⟩
      invFun e := ⟨e.1, e.2.cast (Γ.graph.adj_comm _ _)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have h0 : √(Γ.weight v) ≠ 0 := (Real.sqrt_pos.2 (Γ.weight_pos v)).ne'
  rw [contract, Finset.mul_sum, ← f.sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_assoc, ← Complex.ofReal_mul, Real.sqrt_div (Γ.weight_pos _).le, mul_div_cancel₀ _ h0]
  rfl

/-- A Jones projection of a lower level and the contractions at one place. -/
theorem inclOfLE_mulVec_eq_zero_iff {i n : ℕ} (hi : i + 2 ≤ n) {v : V}
    (ξ : List Γ.graph.Dart → ℂ) (m : List Γ.graph.Dart) :
    (Γ.inclOfLE hi (Γ.jonesProj i) v).mulVec (fun p => ξ (steps p ++ m)) = 0 ↔
      ∀ (u : V) (p : Γ.Path i u) (l : List Γ.graph.Dart), i + 2 + l.length = n → IsPath u l v →
        contract Γ.weight u (fun k => ξ (steps p ++ k)) (l ++ m) = 0 := by
  induction hi generalizing v m with
  | refl =>
    rw [Γ.inclOfLE_self]
    refine (jonesProj_mulVec_eq_zero_iff _).trans ?_
    have h (p : Γ.Path i v) : ∑ e : EdgeTo Γ.graph v, (√(Γ.weight e.source) : ℂ) *
        ξ (steps (p.detour e) ++ m) =
          √(Γ.weight v) * contract Γ.weight v (fun k => ξ (steps p ++ k)) m := by
      rw [contract_eq_sum_edgeTo]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [steps, StringGraph.Path.detour]
    have h0 : (√(Γ.weight v) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Γ.weight_pos v)).ne'
    constructor
    · intro h' u p l hl hl'
      obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
      obtain rfl : u = v := hl'
      exact (mul_eq_zero.1 ((h p).symm.trans (h' p))).resolve_left h0
    · intro h' p
      exact (h p).trans (mul_eq_zero_of_right _ (h' v p [] rfl rfl))
  | @step n hi ih =>
    rw [Γ.inclOfLE_succ hi]
    have hm (e : EdgeTo Γ.graph v) :
        (fun p : Γ.Path n e.source => ξ (steps (StringGraph.Path.snoc e p) ++ m)) =
          fun p => ξ (steps p ++ ⟨e.source, v, e.index⟩ :: m) :=
      funext fun p => by simp [steps]
    refine (incl_mulVec_eq_zero_iff _ _).trans ⟨fun h u p l hl hl' => ?_, fun h e => ?_⟩
    · obtain rfl | ⟨l, d, rfl⟩ := l.eq_nil_or_concat
      · have : i + 2 ≤ n := hi
        simp at hl
        omega
      · rw [List.concat_eq_append] at hl hl' ⊢
        obtain ⟨hl1, rfl⟩ := isPath_concat_iff.1 hl'
        have h1 := h ⟨d.src, d.index⟩
        rw [hm] at h1
        rw [List.append_assoc]
        exact (ih _).1 h1 u p l (by simp at hl; omega) hl1
    · rw [hm]
      refine (ih _).2 fun u p l hl hl' => ?_
      have h1 := h u p (l ++ [⟨e.source, v, e.index⟩]) (by simp; omega)
        (isPath_concat_iff.2 ⟨hl', rfl⟩)
      rwa [List.append_assoc] at h1

/-- **Essential paths and Jones projections.** A combination of paths is essential exactly when all
Jones projections of the string algebra send it to zero. -/
theorem mem_iff_jonesProj (s : Γ.Start a) {k : ℕ} {ξ : List Γ.graph.Dart → ℂ}
    (hξ : ∀ l, ξ l ≠ 0 → l.length = k ∧ IsPath a l b) :
    ξ ∈ essentialPaths Γ.graph Γ.weight k a b ↔ ∀ (i : ℕ) (hi : i + 2 ≤ k),
      (Γ.inclOfLE hi (Γ.jonesProj i) b).mulVec (fun p => ξ (steps p)) = 0 := by
  have hnil {i : ℕ} (hi : i + 2 ≤ k) := inclOfLE_mulVec_eq_zero_iff (v := b) hi ξ []
  simp only [List.append_nil] at hnil
  rw [mem_iff, and_iff_right hξ]
  constructor
  · exact fun h i hi => (hnil hi).2 fun u p l _ _ => h (steps p) l u
  · intro h l l' v
    by_contra h0
    obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    obtain ⟨h1, h2⟩ := hξ _ (right_ne_zero_of_mul he)
    obtain ⟨h3, h4⟩ := isPath_append_cons_iff.1 h2
    obtain ⟨p, hp⟩ := exists_steps_eq s rfl h3
    have h5 : l.length + 2 + l'.length = k := by
      simp at h1
      omega
    refine h0 ?_
    rw [← hp]
    exact (hnil (by omega)).1 (h l.length (by omega)) v p l' h5 h4.2

end Published2.Paragroup.EssentialPath
