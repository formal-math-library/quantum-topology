/-
The values of the resolutions of small example diagrams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegerWebs
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionPieces

/-!
# Values of resolutions of small diagrams

A web with half integer vertices falls into runs of segments between trivalent points, along which
the colours are constant.  So its MOY evaluation is found from the colours of the runs, by a
computation.  This gives the values of the webs that resolve a curl, of colour `1` for `gl_2` and
`gl_3` and of colour `2` for `gl_3`, and two circles that cross twice.

* `GlFoam.ResolutionValues.value_runs`: the evaluation from the runs.
* `GlFoam.ResolutionValues.curl_value`, `GlFoam.ResolutionValues.pair_value`: for the resolutions.
-/

namespace GlFoam

namespace ResolutionValues

open Witness DrawnDiagram LaurentPolynomial ResolutionPieces IntegerWebs

section Relabel

variable {n N : ℕ} (Γ : PlaneWeb) (e : Fin n ≃ Fin Γ.numEdges) (t h : Fin n → ℝ × ℝ)
  (w : Fin n → ℕ) (ht : ∀ i, Γ.tail (e i) = t i) (hh : ∀ i, Γ.head (e i) = h i)
  (hw : ∀ i, Γ.thickness (e i) = w i)

/-- A web with its segments listed in another order. -/
abbrev relabel : PlaneWeb where
  numEdges := n
  tail := t
  head := h
  thickness := w
  thickness_pos i := hw i ▸ Γ.thickness_pos _
  tail_ne_head i := ht i ▸ hh i ▸ Γ.tail_ne_head _
  meet i j hij := by
    rw [← ht i, ← hh i, ← ht j, ← hh j]
    exact Γ.meet _ _ (e.injective.ne hij)
  degree p hp := by
    have hmem : p ∈ Set.range Γ.tail ∪ Set.range Γ.head := by
      rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact .inl ⟨e i, ht i⟩
      · exact .inr ⟨e i, hh i⟩
    convert Γ.degree p hmem using 1
    rw [Finset.card_filter, Finset.card_filter, ← e.sum_comp]
    simp only [ht, hh]
  flow p := by
    classical
    convert Γ.flow p using 1 <;> rw [Finset.sum_filter, Finset.sum_filter, ← e.sum_comp] <;>
      simp only [ht, hh, hw]

/-- The colourings of a web are its admissible colourings. -/
theorem mem_colourings (Γ : PlaneWeb) (c : Fin Γ.numEdges → Finset (Fin N)) :
    c ∈ Γ.colourings N ↔ Γ.IsColouring c := by
  simp [PlaneWeb.colourings]

/-- Renumbering the segments does not change the MOY evaluation. -/
theorem moyEvaluation_relabel :
    Γ.moyEvaluation N = (relabel Γ e t h w ht hh hw).moyEvaluation N := by
  classical
  unfold PlaneWeb.moyEvaluation
  refine Finset.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl _)) (fun c => ?_) fun c _ => ?_
  · rw [mem_colourings, mem_colourings]
    unfold PlaneWeb.IsColouring
    simp only [e.symm.forall_congr_left, ← e.exists_congr_right, Equiv.symm_symm, ht, hh, hw,
      Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, e.injective.ne_iff]
  · congr 1
    unfold PlaneWeb.colouringDegree
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    unfold PlaneWeb.bichromeRotation
    simp only [← e.sum_comp, PlaneWeb.IsBichrome, PlaneWeb.bichromeSource,
      PlaneWeb.bichromeTarget, ht, hh, Equiv.arrowCongr_apply, Equiv.coe_refl,
      Function.comp_apply, id_eq, Equiv.symm_symm, e.injective.ne_iff]

/-- An injective choice of as many present pieces as segments numbers the segments of a
resolution. -/
theorem exists_numbering (D : DrawnDiagram) (r : D.State) {n : ℕ} (sel : Fin n → D.Piece)
    (hinj : Function.Injective sel) (hpres : ∀ i, D.pieceThickness r (sel i) ≠ 0)
    (hcard : (D.resolution r).numEdges = n) :
    ∃ e : Fin n ≃ Fin (D.resolution r).numEdges, ∀ i,
      (D.resolution r).tail (e i) = D.pieceTail (sel i) ∧
      (D.resolution r).head (e i) = D.pieceHead (sel i) ∧
      (D.resolution r).thickness (e i) = D.pieceThickness r (sel i) := by
  have hex : ∀ i, ∃ j : Fin (D.present r).card, D.pieceAt r j = sel i := fun i => by
    have hr : D.pieceNumber (sel i) ∈ Set.range ((D.present r).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      simp [present, hpres i]
    obtain ⟨j, hj⟩ := hr
    exact ⟨j, by simp [pieceAt, hj]⟩
  choose f hf using hex
  have hfi : Function.Injective f := fun a b hab => hinj (by rw [← hf a, ← hf b, hab])
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨hfi, by simpa [resolution] using hcard.symm⟩
  refine ⟨Equiv.ofBijective f hb, fun i => ?_⟩
  exact ⟨congrArg D.pieceTail (hf i), congrArg D.pieceHead (hf i),
    congrArg (D.pieceThickness r) (hf i)⟩

/-- The degree of a colouring at half integer points is computed on the integral doubles. -/
theorem colouringDegree_relabel (tz hz : Fin n → ℤ × ℤ)
    (ht : ∀ i, Γ.tail (e i) = halfPoint (tz i)) (hh : ∀ i, Γ.head (e i) = halfPoint (hz i))
    (c : Fin n → Finset (Fin N)) :
    (relabel Γ e _ _ w ht hh hw).colouringDegree c = intDegree tz hz c :=
  colouringDegree_int (relabel Γ e _ _ w ht hh hw) tz hz (fun _ => rfl) (fun _ => rfl) c

/-- Admissibility of a colouring at half integer points is decided on the integral doubles. -/
theorem isColouring_relabel (tz hz : Fin n → ℤ × ℤ)
    (ht : ∀ i, Γ.tail (e i) = halfPoint (tz i)) (hh : ∀ i, Γ.head (e i) = halfPoint (hz i))
    (c : Fin n → Finset (Fin N)) :
    (relabel Γ e _ _ w ht hh hw).IsColouring c ↔ IntIsColouring tz hz w c :=
  isColouring_int (relabel Γ e _ _ w ht hh hw) tz hz (fun _ => rfl) (fun _ => rfl) c

end Relabel

section Runs

variable {n m N : ℕ}

/-- The colouring given by the colours of the runs, the segments of thickness `N` having all. -/
def assign (w : Fin n → ℕ) (idx : Fin n → Fin m) (x : Fin m → Finset (Fin N)) (b : Fin n) :
    Finset (Fin N) :=
  if w b = N then Finset.univ else x (idx b)

/-- The runs are right: `par` leads back along each to its first segment, the runs of thickness
less than `N` are numbered by `idx` and have the thicknesses `W`. -/
def IsRuns (N : ℕ) (tz hz : Fin n → ℤ × ℤ) (w : Fin n → ℕ) (par : Fin n → Fin n) (k : ℕ)
    (idx : Fin n → Fin m) (W : Fin m → ℕ) : Prop :=
  (∀ b, w b ≤ N) ∧
    (∀ b, par b = b ∨ (∀ x, hz x = tz b ↔ x = par b) ∧ ∀ x, tz x = tz b ↔ x = b) ∧
    (∀ a b, w a < N → w b < N → idx a = idx b → par^[k] a = par^[k] b) ∧
    ∀ j, ∃ b, w b < N ∧ idx b = j ∧ w b = W j

instance (tz hz : Fin n → ℤ × ℤ) (w : Fin n → ℕ) (par : Fin n → Fin n) (k : ℕ)
    (idx : Fin n → Fin m) (W : Fin m → ℕ) : Decidable (IsRuns N tz hz w par k idx W) := by
  unfold IsRuns
  infer_instance

/-- The degrees of the colourings, from the colours of the runs. -/
def runDegrees (N : ℕ) (tz hz : Fin n → ℤ × ℤ) (w : Fin n → ℕ) (idx : Fin n → Fin m)
    (W : Fin m → ℕ) : Multiset ℤ :=
  ((Fintype.piFinset fun j => (Finset.univ : Finset (Fin N)).powersetCard (W j)).filter fun x =>
    IntIsColouring tz hz w (assign w idx x)).val.map fun x => intDegree tz hz (assign w idx x)

/-- The colour is constant along a run, back to its first segment. -/
theorem colour_eq_root {tz hz : Fin n → ℤ × ℤ} {w : Fin n → ℕ}
    {c : Fin n → Finset (Fin N)} (h : IntIsColouring tz hz w c) (par : Fin n → Fin n)
    (hpar : ∀ b, par b = b ∨ (∀ x, hz x = tz b ↔ x = par b) ∧ ∀ x, tz x = tz b ↔ x = b)
    (k : ℕ) (b : Fin n) : c (par^[k] b) = c b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    rcases hpar b with hb | ⟨hin, hout⟩
    · rw [hb]
    ext i
    simpa [hin, hout] using h.2.2.2.1 b i

/-- The value of a web from the colours of its runs. -/
theorem value_runs (Γ : PlaneWeb) (e : Fin n ≃ Fin Γ.numEdges) (tz hz : Fin n → ℤ × ℤ)
    (w : Fin n → ℕ) (ht : ∀ i, Γ.tail (e i) = halfPoint (tz i))
    (hh : ∀ i, Γ.head (e i) = halfPoint (hz i)) (hw : ∀ i, Γ.thickness (e i) = w i)
    (par : Fin n → Fin n) (k : ℕ) (idx : Fin n → Fin m) (W : Fin m → ℕ) (L : List ℤ)
    (cert : IsRuns N tz hz w par k idx W)
    (hL : runDegrees N tz hz w idx W = (L : Multiset ℤ)) :
    Γ.moyEvaluation N = (L.map T).sum := by
  classical
  obtain ⟨hle, hpar, hidx, hsurj⟩ := cert
  choose rep hrep using hsurj
  have hset : (relabel Γ e _ _ w ht hh hw).colourings N =
      ((Fintype.piFinset fun j => (Finset.univ : Finset (Fin N)).powersetCard (W j)).filter fun x =>
        IntIsColouring tz hz w (assign w idx x)).image (assign w idx) := by
    ext c
    refine (mem_colourings _ c).trans
      ((isColouring_relabel Γ e w hw tz hz ht hh c).trans ?_)
    simp only [Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powersetCard]
    constructor
    · intro hc
      have hcx : assign w idx (fun j => c (rep j)) = c := by
        funext b
        by_cases hb : w b = N
        · rw [assign, if_pos hb]
          exact (Finset.eq_univ_of_card _ (by rw [hc.1 b, hb, Fintype.card_fin])).symm
        · rw [assign, if_neg hb, ← colour_eq_root hc par hpar k (rep _),
            hidx _ _ (hrep _).1 (lt_of_le_of_ne (hle b) hb) (hrep _).2.1,
            colour_eq_root hc par hpar k]
      exact ⟨fun j => c (rep j), ⟨fun j => ⟨Finset.subset_univ _, (hc.1 _).trans (hrep j).2.2⟩,
        by rwa [hcx]⟩, hcx⟩
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx
  rw [moyEvaluation_relabel Γ e _ _ w ht hh hw, PlaneWeb.moyEvaluation, hset, Finset.sum_image]
  · simp only [colouringDegree_relabel]
    rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe, ← hL, runDegrees,
      Multiset.map_map]
    rfl
  · intro x _ y _ h
    funext j
    have hj := congrFun h (rep j)
    simpa [assign, (hrep j).1.ne, (hrep j).2.1] using hj

end Runs

section Curl

variable {n m N : ℕ} {pos : Bool} {k : ℕ} {hk : 0 < k}

/-- Twice the points of the ladder at the crossing of a curl. -/
def curlNode : Fin 8 → ℤ × ℤ :=
  ![(0, 0), (4, 0), (4, 4), (0, 4), (1, 1), (3, 1), (3, 3), (1, 3)]

/-- Twice the starts of the pieces of the resolutions of a curl. -/
def curlStart : Fin 6 ⊕ Fin 1 × Fin 8 → ℤ × ℤ :=
  Sum.elim ![(0, 0), (4, 4), (6, 2), (4, 0), (0, 4), (-2, 2)] fun x => curlNode (ladderSource x.2)

/-- Twice the ends of the pieces of the resolutions of a curl. -/
def curlEnd : Fin 6 ⊕ Fin 1 × Fin 8 → ℤ × ℤ :=
  Sum.elim ![(4, 4), (6, 2), (4, 0), (0, 4), (-2, 2), (0, 0)] fun x => curlNode (ladderTarget x.2)

/-- The thicknesses of the pieces of the resolution `v` of a curl of colour `k`. -/
def curlThickness (k v : ℕ) : Fin 6 ⊕ Fin 1 × Fin 8 → ℕ :=
  Sum.elim ![0, k, k, 0, k, k] fun x => ladderLabel k k v x.2

/-- At a crossing of either sign the strand from the lower left is the same segment. -/
theorem curl_strand (c : Fin 1) :
    (curl pos k hk).leftStrand c = 0 ∧ (curl pos k hk).rightStrand c = 3 := by
  cases pos <;> simp [leftStrand, rightStrand, DrawnDiagram.IsPositive, det2]

/-- The ends of the pieces of a curl are the listed half integer points. -/
theorem curl_piece_ends (x : Fin 6 ⊕ Fin 1 × Fin 8) :
    (curl pos k hk).pieceTail x = halfPoint (curlStart x) ∧
      (curl pos k hk).pieceHead x = halfPoint (curlEnd x) := by
  rcases x with e | ⟨c, i⟩
  · fin_cases e <;> simp [pieceTail, pieceHead, curlStart, curlEnd, halfPoint] <;> norm_num
  · have hn : ∀ j, (curl pos k hk).node c j = halfPoint (curlNode j) := by
      intro j
      rw [node, (curl_strand c).1, (curl_strand c).2]
      fin_cases j <;>
        simp [curlNode, halfPoint, ladderNode, ladderCentre, halfway, Prod.ext_iff] <;> norm_num
    simp [pieceTail, pieceHead, curlStart, curlEnd, hn]

/-- The thicknesses of the pieces of a curl are the listed ones. -/
theorem curl_piece_thickness (r : (curl pos k hk).State) (x : Fin 6 ⊕ Fin 1 × Fin 8) :
    (curl pos k hk).pieceThickness r x = curlThickness k (r 0) x := by
  rcases x with e | ⟨c, i⟩
  · fin_cases e <;> cases pos <;> simp [pieceThickness, curlThickness, IsPlain]
  · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim _ _
    simp [pieceThickness, curlThickness, rung, leftColour, rightColour]

/-- The value of a resolution of a curl, from a certificate. -/
theorem curl_value (r : (curl pos k hk).State) (v : ℕ) (hv : (r 0 : ℕ) = v)
    (sel : Fin n → Fin 6 ⊕ Fin 1 × Fin 8) (par : Fin n → Fin n) (s : ℕ) (idx : Fin n → Fin m)
    (W : Fin m → ℕ) (L : List ℤ)
    (hsel : (∀ i j, sel i = sel j → i = j) ∧ (∀ i, curlThickness k v (sel i) ≠ 0) ∧
      ∑ x, (if curlThickness k v x ≠ 0 then 1 else 0) = n)
    (cert : IsRuns N (fun i => curlStart (sel i)) (fun i => curlEnd (sel i))
      (fun i => curlThickness k v (sel i)) par s idx W)
    (hL : runDegrees N (fun i => curlStart (sel i)) (fun i => curlEnd (sel i))
      (fun i => curlThickness k v (sel i)) idx W = (L : Multiset ℤ)) :
    ((curl pos k hk).resolution r).moyEvaluation N = (L.map T).sum := by
  subst hv
  obtain ⟨hinj, hpres, hcard⟩ := hsel
  obtain ⟨e, he⟩ := exists_numbering (curl pos k hk) r sel hinj
    (fun i => by rw [curl_piece_thickness]; exact hpres i)
    (by rw [numEdges_eq_sum]; simp only [curl_piece_thickness]; exact hcard)
  exact value_runs _ e _ _ _ (fun i => (he i).1.trans (curl_piece_ends _).1)
    (fun i => (he i).2.1.trans (curl_piece_ends _).2)
    (fun i => (he i).2.2.trans (curl_piece_thickness r _)) par s idx W L cert hL

/-- The smoothing of a curl of colour `1` for `gl_2` is worth two circles. -/
theorem curl_smoothing (r : (curl pos 1 one_pos).State) (hr : (r 0 : ℕ) = 0) :
    ((curl pos 1 one_pos).resolution r).moyEvaluation 2 =
      ([-2, 0, 0, 2].map T).sum :=
  curl_value r _ hr
    (![.inl 1, .inl 2, .inl 4, .inl 5, .inr (0, 0), .inr (0, 1), .inr (0, 2), .inr (0, 3),
        .inr (0, 6), .inr (0, 7)] : Fin 10 → Fin 6 ⊕ Fin 1 × Fin 8)
    ![0, 0, 2, 2, 3, 1, 4, 5, 7, 6] 4
    (![0, 0, 1, 1, 1, 0, 1, 0, 0, 1] : Fin 10 → Fin 2) ![1, 1] _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The thick resolution of a curl of colour `1` for `gl_2` has the degrees `-1` and `1`. -/
theorem curl_thick (r : (curl pos 1 one_pos).State) (hr : (r 0 : ℕ) = 1) :
    ((curl pos 1 one_pos).resolution r).moyEvaluation 2 =
      ([-1, 1].map T).sum :=
  curl_value r _ hr
    (![.inl 1, .inl 2, .inl 4, .inl 5, .inr (0, 0), .inr (0, 1), .inr (0, 2), .inr (0, 4),
        .inr (0, 5), .inr (0, 6), .inr (0, 7)] : Fin 11 → Fin 6 ⊕ Fin 1 × Fin 8)
    ![9, 0, 10, 2, 3, 1, 6, 5, 8, 8, 10] 5
    (![0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1] : Fin 11 → Fin 2) ![1, 1] _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The smoothing of a curl of colour `1` for `gl_3` is worth two circles. -/
theorem curl_smoothing_three (r : (curl pos 1 one_pos).State) (hr : (r 0 : ℕ) = 0) :
    ((curl pos 1 one_pos).resolution r).moyEvaluation 3 =
      ([-4, -2, -2, 0, 0, 0, 2, 2, 4].map T).sum :=
  curl_value r _ hr
    (![.inl 1, .inl 2, .inl 4, .inl 5, .inr (0, 0), .inr (0, 1), .inr (0, 2), .inr (0, 3),
        .inr (0, 6), .inr (0, 7)] : Fin 10 → Fin 6 ⊕ Fin 1 × Fin 8)
    ![0, 0, 2, 2, 3, 1, 4, 5, 7, 6] 4
    (![0, 0, 1, 1, 1, 0, 1, 0, 0, 1] : Fin 10 → Fin 2) ![1, 1] _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The thick resolution of a curl of colour `1` for `gl_3` has the listed six degrees. -/
theorem curl_thick_three (r : (curl pos 1 one_pos).State) (hr : (r 0 : ℕ) = 1) :
    ((curl pos 1 one_pos).resolution r).moyEvaluation 3 =
      ([-3, -1, -1, 1, 1, 3].map T).sum :=
  curl_value r _ hr
    (![.inl 1, .inl 2, .inl 4, .inl 5, .inr (0, 0), .inr (0, 1), .inr (0, 2), .inr (0, 4),
        .inr (0, 5), .inr (0, 6), .inr (0, 7)] : Fin 11 → Fin 6 ⊕ Fin 1 × Fin 8)
    ![9, 0, 10, 2, 3, 1, 6, 5, 8, 8, 10] 5
    (![0, 0, 1, 1, 1, 0, 2, 0, 0, 0, 1] : Fin 11 → Fin 3) ![1, 1, 2] _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The first resolution of a curl of colour `2` for `gl_3` has the listed nine degrees. -/
theorem curl_two_smoothing (r : (curl pos 2 two_pos).State) (hr : (r 0 : ℕ) = 0) :
    ((curl pos 2 two_pos).resolution r).moyEvaluation 3 =
      ([-4, -2, -2, 0, 0, 0, 2, 2, 4].map T).sum :=
  curl_value r _ hr
    (![.inl 1, .inl 2, .inl 4, .inl 5, .inr (0, 0), .inr (0, 1), .inr (0, 2), .inr (0, 3),
        .inr (0, 6), .inr (0, 7)] : Fin 10 → Fin 6 ⊕ Fin 1 × Fin 8)
    ![0, 0, 2, 2, 3, 1, 4, 5, 7, 6] 4
    (![0, 0, 1, 1, 1, 0, 1, 0, 0, 1] : Fin 10 → Fin 2) ![2, 2] _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The middle resolution of a curl of colour `2` for `gl_3` has the listed six degrees. -/
theorem curl_two_middle (r : (curl pos 2 two_pos).State) (hr : (r 0 : ℕ) = 1) :
    ((curl pos 2 two_pos).resolution r).moyEvaluation 3 =
      ([-3, -1, -1, 1, 1, 3].map T).sum :=
  curl_value r _ hr
    (![.inl 1, .inl 2, .inl 4, .inl 5, .inr (0, 0), .inr (0, 1), .inr (0, 2), .inr (0, 3),
        .inr (0, 4), .inr (0, 5), .inr (0, 6), .inr (0, 7)] : Fin 12 → Fin 6 ⊕ Fin 1 × Fin 8)
    ![10, 0, 11, 2, 3, 1, 6, 7, 8, 9, 10, 11] 3
    (![3, 3, 4, 4, 4, 3, 0, 0, 1, 2, 3, 4] : Fin 12 → Fin 5) ![1, 1, 1, 2, 2] _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Curl

section Pair

variable {n m N : ℕ}

/-- The segments of the two strands at the crossings of two circles. -/
def pairStrand : Fin 2 → Fin 10 × Fin 10 :=
  ![(0, 5), (8, 2)]

/-- Twice the points of the ladders at the crossings of two circles. -/
def pairNode : Fin 2 → Fin 8 → ℤ × ℤ :=
  ![![(0, 0), (4, 0), (4, 4), (0, 4), (1, 1), (3, 1), (3, 3), (1, 3)],
    ![(16, 4), (12, 4), (12, 0), (16, 0), (15, 3), (13, 3), (13, 1), (15, 1)]]

/-- Twice the starts of the pieces of the resolutions of two circles. -/
def pairStart : Fin 10 ⊕ Fin 2 × Fin 8 → ℤ × ℤ :=
  Sum.elim (fun e => (2 * (overlapTail e).1, 2 * (overlapTail e).2))
    fun x => pairNode x.1 (ladderSource x.2)

/-- Twice the ends of the pieces of the resolutions of two circles. -/
def pairEnd : Fin 10 ⊕ Fin 2 × Fin 8 → ℤ × ℤ :=
  Sum.elim (fun e => (2 * (overlapHead e).1, 2 * (overlapHead e).2))
    fun x => pairNode x.1 (ladderTarget x.2)

/-- The thicknesses of the pieces of the resolution `v` of circles of colours `a` and `b`. -/
def pairThickness (a b : ℕ) (v : Fin 2 → ℕ) : Fin 10 ⊕ Fin 2 × Fin 8 → ℕ :=
  Sum.elim (fun e => if e ∈ [0, 2, 5, 8] then 0 else if (e : ℕ) < 5 then a else b)
    fun x => ladderLabel (![a, b] x.1) (![b, a] x.1)
      ((![b, a] x.1 - ![a, b] x.1) + v x.1) x.2

variable {l : Bool} {a b : ℕ} {ha : 0 < a} {hb : 0 < b}

/-- The first crossing is positive, the second exactly if the circles are linked. -/
theorem pair_positive (c : Fin 2) :
    (twoCircles l a b ha hb).IsPositive c ↔ c = 0 ∨ l = true := by
  fin_cases c <;> cases l <;>
    simp [DrawnDiagram.IsPositive, det2, intPoint, overlapTail, overlapHead] <;> norm_num

/-- The strands at the crossings of the two circles are the listed ones. -/
theorem pair_strands (c : Fin 2) :
    (twoCircles l a b ha hb).leftStrand c = (pairStrand c).1 ∧
      (twoCircles l a b ha hb).rightStrand c = (pairStrand c).2 := by
  fin_cases c <;> cases l <;>
    simp [leftStrand, rightStrand, pair_positive, pairStrand]

/-- The colours at the crossings of the two circles are those of the circles. -/
theorem pair_colours (c : Fin 2) :
    (twoCircles l a b ha hb).leftColour c = ![a, b] c ∧
      (twoCircles l a b ha hb).rightColour c = ![b, a] c := by
  fin_cases c <;> simp [leftColour, rightColour, pair_strands, pairStrand]

/-- The nodes of the two circles are the listed half integer points. -/
theorem pair_node (c : Fin 2) (i : Fin 8) :
    (twoCircles l a b ha hb).node c i = halfPoint (pairNode c i) := by
  rw [node, (pair_strands c).1, (pair_strands c).2]
  fin_cases c <;> fin_cases i <;>
    simp [ladderNode, ladderCentre, halfway, halfPoint, pairStrand, pairNode, intPoint,
      overlapTail, overlapHead, Prod.ext_iff] <;> norm_num

/-- The tails of the pieces of the two circles are the listed points. -/
theorem pair_start (x : Fin 10 ⊕ Fin 2 × Fin 8) :
    (twoCircles l a b ha hb).pieceTail x = halfPoint (pairStart x) := by
  rcases x with e | x
  · simp [pieceTail, pairStart, intPoint, halfPoint]
  · simp [pieceTail, pairStart, pair_node]

/-- The heads of the pieces of the two circles are the listed points. -/
theorem pair_end (x : Fin 10 ⊕ Fin 2 × Fin 8) :
    (twoCircles l a b ha hb).pieceHead x = halfPoint (pairEnd x) := by
  rcases x with e | x
  · simp [pieceHead, pairEnd, intPoint, halfPoint]
  · simp [pieceHead, pairEnd, pair_node]

/-- The thicknesses of the pieces of the two circles are the listed ones. -/
theorem pair_thickness (r : (twoCircles l a b ha hb).State) (x : Fin 10 ⊕ Fin 2 × Fin 8) :
    (twoCircles l a b ha hb).pieceThickness r x = pairThickness a b (fun c => r c) x := by
  rcases x with e | x
  · fin_cases e <;> cases l <;> simp [pieceThickness, pairThickness, IsPlain, Fin.forall_fin_two]
  · simp [pieceThickness, pairThickness, rung, pair_colours]

/-- The value of a resolution of two circles, from a certificate. -/
theorem pair_value (r : (twoCircles l a b ha hb).State) (v : Fin 2 → ℕ)
    (hv : (fun c => (r c : ℕ)) = v) (sel : Fin n → Fin 10 ⊕ Fin 2 × Fin 8)
    (par : Fin n → Fin n) (k : ℕ) (idx : Fin n → Fin m) (W : Fin m → ℕ) (L : List ℤ)
    (hsel : (∀ i j, sel i = sel j → i = j) ∧ (∀ i, pairThickness a b v (sel i) ≠ 0) ∧
      ∑ x, (if pairThickness a b v x ≠ 0 then 1 else 0) = n)
    (cert : IsRuns N (fun i => pairStart (sel i)) (fun i => pairEnd (sel i))
      (fun i => pairThickness a b v (sel i)) par k idx W)
    (hL : runDegrees N (fun i => pairStart (sel i)) (fun i => pairEnd (sel i))
      (fun i => pairThickness a b v (sel i)) idx W = (L : Multiset ℤ)) :
    ((twoCircles l a b ha hb).resolution r).moyEvaluation N = (L.map T).sum := by
  subst hv
  obtain ⟨hinj, hpres, hcard⟩ := hsel
  obtain ⟨e, he⟩ := exists_numbering (twoCircles l a b ha hb) r sel hinj
    (fun i => by rw [pair_thickness]; exact hpres i)
    (by rw [numEdges_eq_sum]; simp only [pair_thickness]; exact hcard)
  exact value_runs _ e _ _ _ (fun i => (he i).1.trans (pair_start _))
    (fun i => (he i).2.1.trans (pair_end _))
    (fun i => (he i).2.2.trans (pair_thickness r _)) par k idx W L cert hL

/-- Both crossings smoothed, the two circles are worth two circles. -/
theorem pair_smoothing (r : (twoCircles l 1 1 one_pos one_pos).State)
    (hr : (fun c => (r c : ℕ)) = ![0, 0]) :
    ((twoCircles l 1 1 one_pos one_pos).resolution r).moyEvaluation 2 =
      ([-2, 0, 0, 2].map T).sum :=
  pair_value r _ hr
    (![.inl 1, .inl 3, .inl 4, .inl 6, .inl 7, .inl 9, .inr (0, 0), .inr (0, 1), .inr (0, 2),
        .inr (0, 3), .inr (0, 6), .inr (0, 7), .inr (1, 0), .inr (1, 1), .inr (1, 2), .inr (1, 3),
        .inr (1, 6), .inr (1, 7)] : Fin 18 → Fin 10 ⊕ Fin 2 × Fin 8)
    ![0, 1, 1, 11, 3, 16, 2, 5, 6, 7, 9, 8, 4, 0, 12, 13, 15, 14] 9
    (![0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1] : Fin 18 → Fin 2) ![1, 1] _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- With the first crossing thick the two circles have the degrees `-1` and `1`. -/
theorem pair_thick_first (r : (twoCircles l 1 1 one_pos one_pos).State)
    (hr : (fun c => (r c : ℕ)) = ![1, 0]) :
    ((twoCircles l 1 1 one_pos one_pos).resolution r).moyEvaluation 2 =
      ([-1, 1].map T).sum :=
  pair_value r _ hr
    (![.inl 1, .inl 3, .inl 4, .inl 6, .inl 7, .inl 9, .inr (0, 0), .inr (0, 1), .inr (0, 2),
        .inr (0, 4), .inr (0, 5), .inr (0, 6), .inr (0, 7), .inr (1, 0), .inr (1, 1), .inr (1, 2),
        .inr (1, 3), .inr (1, 6), .inr (1, 7)] : Fin 19 → Fin 10 ⊕ Fin 2 × Fin 8)
    ![11, 18, 1, 12, 3, 17, 2, 5, 8, 7, 10, 10, 12, 4, 0, 13, 14, 16, 15] 8
    (![0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1] : Fin 19 → Fin 2) ![1, 1] _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- With the second crossing thick the two circles have the degrees `-1` and `1`. -/
theorem pair_thick_second (r : (twoCircles l 1 1 one_pos one_pos).State)
    (hr : (fun c => (r c : ℕ)) = ![0, 1]) :
    ((twoCircles l 1 1 one_pos one_pos).resolution r).moyEvaluation 2 =
      ([-1, 1].map T).sum :=
  pair_value r _ hr
    (![.inl 1, .inl 3, .inl 4, .inl 6, .inl 7, .inl 9, .inr (0, 0), .inr (0, 1), .inr (0, 2),
        .inr (0, 3), .inr (0, 6), .inr (0, 7), .inr (1, 0), .inr (1, 1), .inr (1, 2), .inr (1, 4),
        .inr (1, 5), .inr (1, 6), .inr (1, 7)] : Fin 19 → Fin 10 ⊕ Fin 2 × Fin 8)
    ![10, 18, 1, 11, 3, 17, 2, 5, 6, 7, 9, 8, 4, 0, 14, 13, 16, 16, 18] 8
    (![0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1] : Fin 19 → Fin 2) ![1, 1] _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- With both crossings thick the two circles have the degrees `-2, 0, 0, 2`. -/
theorem pair_thick_both (r : (twoCircles l 1 1 one_pos one_pos).State)
    (hr : (fun c => (r c : ℕ)) = ![1, 1]) :
    ((twoCircles l 1 1 one_pos one_pos).resolution r).moyEvaluation 2 =
      ([-2, 0, 0, 2].map T).sum :=
  pair_value r _ hr
    (![.inl 1, .inl 3, .inl 4, .inl 6, .inl 7, .inl 9, .inr (0, 0), .inr (0, 1), .inr (0, 2),
        .inr (0, 4), .inr (0, 5), .inr (0, 6), .inr (0, 7), .inr (1, 0), .inr (1, 1), .inr (1, 2),
        .inr (1, 4), .inr (1, 5), .inr (1, 6), .inr (1, 7)] : Fin 20 → Fin 10 ⊕ Fin 2 × Fin 8)
    ![11, 19, 1, 12, 3, 18, 2, 5, 8, 7, 10, 10, 12, 4, 0, 15, 14, 17, 17, 19] 4
    (![0, 3, 3, 1, 1, 2, 3, 2, 0, 2, 0, 0, 1, 1, 0, 0, 0, 2, 2, 3] : Fin 20 → Fin 4) ![1, 1, 1, 1] _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Circles of colours `1` and `2` have the degrees `-1` and `1` in the first resolution. -/
theorem pair_mixed (r : (twoCircles l 1 2 one_pos two_pos).State)
    (hr : (fun c => (r c : ℕ)) = ![0, 0]) :
    ((twoCircles l 1 2 one_pos two_pos).resolution r).moyEvaluation 2 =
      ([-1, 1].map T).sum :=
  pair_value r _ hr
    (![.inl 1, .inl 3, .inl 4, .inl 6, .inl 7, .inl 9, .inr (0, 0), .inr (0, 1), .inr (0, 2),
        .inr (0, 3), .inr (0, 4), .inr (0, 6), .inr (0, 7), .inr (1, 0), .inr (1, 1), .inr (1, 2),
        .inr (1, 3), .inr (1, 5), .inr (1, 6), .inr (1, 7)] : Fin 20 → Fin 10 ⊕ Fin 2 × Fin 8)
    ![11, 19, 1, 12, 3, 18, 2, 5, 8, 9, 10, 9, 8, 4, 0, 13, 14, 17, 18, 19] 5
    (![0, 3, 3, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3] : Fin 20 → Fin 4) ![1, 1, 1, 1] _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Where one of the colours is `1`, a state of two circles is a pair of choices out of two. -/
noncomputable def pairState (hm : min a b = 1) :
    (twoCircles l a b ha hb).State ≃ Fin 2 × Fin 2 :=
  (Equiv.piCongrRight fun c : Fin 2 => finCongr (show
    min ((twoCircles l a b ha hb).leftColour c) ((twoCircles l a b ha hb).rightColour c) + 1 = 2 by
    fin_cases c <;> simp [pair_colours, min_comm, hm])).trans (finTwoArrowEquiv _)

/-- The state of a pair of choices takes these choices at the two crossings. -/
theorem pairState_symm (hm : min a b = 1) (u v : Fin 2) :
    (fun c => (((pairState (l := l) (ha := ha) (hb := hb) hm).symm (u, v) c : Fin _) : ℕ)) =
      ![(u : ℕ), v] := by
  funext c
  fin_cases c <;> simp [pairState]

end Pair

end ResolutionValues

end GlFoam
