/-
Foams on one strand labelled 1.
-/
import Canon.Lemmas.FoamCategories.Foam.Homogeneous
import Canon.Lemmas.FoamCategories.FoamCalculus.Pieces

/-!
# Foams on one `1`-facet

The foams from the straight strand `1` to itself are the combinations of powers of the dot.  So in
degree zero only the multiples of the identity are left, in negative degree nothing, and in
`nFoam•` at `n = 1`, where a dot is a relation, nothing outside degree zero.

* `FoamCat.eq_nil_of_wordAct_one`: the only web on the strand.
* `FoamCat.mem_span_dots_of_mem_cells`: the diagrams on it.
* `FoamCat.exists_smul_one_of_mem_cells`, `FoamCat.eq_zero_of_one_strand_deg_neg`,
  `FoamCat.mem_bulletIdeal_of_one_strand_deg_ne_zero`: degree zero, negative degree, and `nFoam•`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The only web from the sequence `1` to itself is the straight strand. -/
theorem eq_nil_of_wordAct_one {w : List WebStep}
    (h : wordAct (webAct n) w (some [1]) = some [1]) : w = [] := by
  rcases List.eq_nil_or_concat w with rfl | ⟨w, l, rfl⟩
  · rfl
  have hl : webAct n l (some [1]) = none := by
    rcases l with p | ⟨p, a⟩ <;> cases p <;>
      simp [webAct, WebStep.apply, WebStep.mergeLabels, WebStep.splitLabels]; omega
  have hn : ∀ w : List WebStep, wordAct (webAct n) w none = none := fun w => by
    induction w with
    | nil => rfl
    | cons v w ih => rw [PresentedBicategory.wordAct_cons, ih]; rfl
  rw [List.concat_eq_append, wordAct_append, wordAct_cons, wordAct_nil, hl, hn] at h
  cases h

/-- The diagrams from the straight strand `1` to itself consist of dots. -/
theorem eq_replicate_of_isDiag_one {d : List (Layer WebStep FoamGen)}
    (h : IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some [1]) [] [] d) :
    d = List.replicate d.length ([], ⟨[], .dot 1 0, []⟩, []) := by
  induction d with
  | nil => rfl
  | cons l d ih =>
    obtain ⟨u, ⟨L, π, R⟩, v⟩ := l
    obtain ⟨h₁, -, h₃, h₄⟩ := h
    obtain ⟨h₃, rfl⟩ := List.append_eq_nil_iff.1 h₃.symm
    obtain ⟨rfl, hdom⟩ := List.append_eq_nil_iff.1 h₃
    have hw := eq_nil_of_wordAct_one (n := n) (h₄.wordAct_eq.trans (wordAct_nil _))
    rw [List.nil_append, List.append_nil] at hw h₄
    rw [hw] at h₄
    have hlab : L ++ π.source ++ R = [1] := Option.some.inj h₁
    obtain ⟨a, j, rfl⟩ : ∃ a j, π = .dot a j := by
      cases π with
      | dot a j => exact ⟨a, j, rfl⟩
      | cup a b => simp [FoamGen.cod, FoamPiece.top] at hw
      | zip a b => simp [FoamGen.cod, FoamPiece.top] at hw
      | _ => simp [FoamGen.dom, FoamPiece.bottom] at hdom
    obtain ⟨hL, rfl, hR⟩ : L = [] ∧ a = 1 ∧ R = [] := by
      rcases L with _ | ⟨x, L⟩ <;> simp [FoamPiece.source] at hlab ⊢
      · exact hlab
    subst hL hR
    rw [Subsingleton.elim j 0, List.length_cons, List.replicate_succ]
    exact congrArg _ (ih h₄)

/-- **The foams from the straight strand `1` to itself are spanned by the powers of the dot.** -/
theorem mem_span_dots_of_mem_cells {m : FoamCell k}
    (h : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some [1]) [] []) :
    m ∈ Submodule.span k
      (Set.range fun d : ℕ => (pieceCell k [] (.dot 1 0) [] : FoamCell k) ^ d) := by
  induction h using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    refine Submodule.subset_span ⟨d.length, ?_⟩
    conv_rhs => rw [eq_replicate_of_isDiag_one hd]
    simp [pieceCell, FoamPiece.labels, eraseZeros]
  | zero => exact zero_mem _
  | add m m' _ _ hm hm' => exact add_mem hm hm'
  | smul c m _ hm => exact Submodule.smul_mem _ c hm

/-- Among them those of degree zero are the multiples of the empty foam. -/
theorem exists_smul_one_of_mem_cells {m : FoamCell k}
    (h : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some [1]) [] [])
    (hd : m ∈ PreCell.homogeneousPart k FoamGen.degree 0) : ∃ c : k, c • 1 = m := by
  rw [← Submodule.mem_span_singleton]
  have hp : PresentedBicategory.proj k FoamGen.degree 0 m = m := by
    rw [proj_of_mem hd, if_pos rfl]
  rw [← hp]
  refine (Submodule.span_le (p := Submodule.comap (PresentedBicategory.proj k FoamGen.degree 0)
    (Submodule.span k {(1 : FoamCell k)}))).2 ?_ (mem_span_dots_of_mem_cells h)
  rintro x ⟨j, rfl⟩
  have hj := pow_mem_homogeneousPart
    (FoamHomogeneous.isDeg_pieceCell (k := k) [] (.dot 1 0) []).mem j
  rw [SetLike.mem_coe, Submodule.mem_comap, proj_of_mem hj]
  split_ifs with he
  · obtain rfl : j = 0 := by
      simpa [FoamGen.degree] using he
    simp
  · exact zero_mem _

/-- Nothing on the strand has negative degree. -/
theorem eq_zero_of_one_strand_deg_neg {m : FoamCell k} {e : ℤ} (he : e < 0)
    (h : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some [1]) [] [])
    (hd : m ∈ PreCell.homogeneousPart k FoamGen.degree e) : m = 0 := by
  suffices h' : PresentedBicategory.proj k FoamGen.degree e m ∈ (⊥ : Submodule k (FoamCell k)) by
    rwa [proj_of_mem hd, if_pos rfl, Submodule.mem_bot] at h'
  refine (Submodule.span_le (p := Submodule.comap (PresentedBicategory.proj k FoamGen.degree e)
    ⊥)).2 ?_ (mem_span_dots_of_mem_cells h)
  rintro x ⟨j, rfl⟩
  have hj := pow_mem_homogeneousPart
    (FoamHomogeneous.isDeg_pieceCell (k := k) [] (.dot 1 0) []).mem j
  rw [SetLike.mem_coe, Submodule.mem_comap, proj_of_mem hj]
  split_ifs with he'
  · simp [FoamGen.degree] at he'
    omega
  · exact zero_mem _

/-- In `nFoam•` at `n = 1` nothing on the strand has non-zero degree. -/
theorem mem_bulletIdeal_of_one_strand_deg_ne_zero {m : FoamCell k} {e : ℤ} (he : e ≠ 0)
    (h : m ∈ cells k (webAct 1) FoamGen.reg FoamGen.dom FoamGen.cod (some [1]) [] [])
    (hd : m ∈ PreCell.homogeneousPart k FoamGen.degree e) :
    m ∈ ideal k (webAct 1) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k 1) (some [1])
      [] [] := by
  suffices h' : PresentedBicategory.proj k FoamGen.degree e m ∈ ideal k (webAct 1) FoamGen.reg
      FoamGen.dom FoamGen.cod (bulletFoamRel k 1) (some [1]) [] [] by
    rwa [proj_of_mem hd, if_pos rfl] at h'
  refine (Submodule.span_le (p := Submodule.comap (PresentedBicategory.proj k FoamGen.degree e)
    (ideal k (webAct 1) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k 1) (some [1])
      [] []))).2 ?_ (mem_span_dots_of_mem_cells h)
  rintro x ⟨j, rfl⟩
  have hj := pow_mem_homogeneousPart
    (FoamHomogeneous.isDeg_pieceCell (k := k) [] (.dot 1 0) []).mem j
  rw [SetLike.mem_coe, Submodule.mem_comap, proj_of_mem hj]
  split_ifs with he'
  · obtain _ | j := j
    · simp [FoamGen.degree] at he'
      exact absurd he' he
    · have hdot := pieceCell_dot_mem (k := k) (n := 1) [] 1 0 []
      show pieceCell k [] (.dot 1 0) [] ^ (j + 1) ∈ _
      rw [pow_succ']
      exact mul_mem_ideal_of_mem_cells
        (mem_ideal_of_mem (.inr ⟨[], [], rfl, rfl, rfl, (pow_one _).symm⟩) hdot)
        (pow_mem_cells hdot j)
  · exact zero_mem _

end FoamCat
