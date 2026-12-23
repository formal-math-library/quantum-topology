import Canon.Lemmas.Khovanov.SpringerFibre.Matched
import Canon.Lemmas.Khovanov.SpringerFibre.Shift

/-!
# Flags of a word of lines

A word of lines of `ℂ²` determines a flag of subspaces, each step being the line of
`steps L` over the given line. Every flag that is lowered by one step arises from exactly one
word (Cautis–Kamnitzer), and the flag ends in `low N n` exactly when the word of length `2n`
cancels for `l ↦ lᗮ` (Wehrli's homeomorphism of the Springer fibre with a union of tori).
-/

noncomputable section

open Module

namespace Khovanov.SpringerFibre

/-- A line of `ℂ²`: a point of the sphere `ℂP¹`. -/
@[ext]
structure Line where
  /-- The line as a subspace. -/
  carrier : Submodule ℂ Plane
  finrank_eq : finrank ℂ carrier = 1

/-- The orthogonal line: the antipodal point of the sphere `ℂP¹`. -/
def perp (l : Line) : Line :=
  ⟨l.1ᗮ, by
    have h := Submodule.finrank_add_finrank_orthogonal l.1
    rw [l.2, finrank_euclideanSpace_fin] at h
    omega⟩

/-- Taking the orthogonal line is an involution. -/
theorem perp_involutive : Function.Involutive perp := fun l =>
  Line.ext (Submodule.orthogonal_orthogonal l.1)

variable {N : ℕ}

/-- The line of `steps L` over the line `l` of `ℂ²`. -/
def piece (L : Submodule ℂ (Amb N)) (l : Line) : Submodule ℂ (Amb N) :=
  steps L ⊓ l.1.comap (eval N)

/-- The flag of a word: the head of the list is the last step. -/
def flag (N : ℕ) : List Line → Submodule ℂ (Amb N)
  | [] => ⊥
  | l :: x => flag N x ⊔ piece (flag N x) l

/-- The head of a word adds its piece to the flag. -/
theorem flag_cons (l : Line) (x : List Line) :
    flag N (l :: x) = flag N x ⊔ piece (flag N x) l := rfl

/-- The piece over `l` is a line. -/
theorem finrank_piece {k : ℕ} (hk : k < N) {L : Submodule ℂ (Amb N)} (hL : L ≤ low N k)
    (hinv : L ≤ L.comap (lower N)) (l : Line) : finrank ℂ (piece L l) = 1 := by
  let e := LinearEquiv.ofBijective _ (evalSteps_bijective hk hL hinv)
  have h : piece L l = (l.1.comap (e : steps L →ₗ[ℂ] Plane)).map (steps L).subtype := by
    ext w
    simp only [piece, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_map]
    exact ⟨fun hw => ⟨⟨w, hw.1⟩, hw.2, rfl⟩, fun ⟨v, hv, e⟩ => e ▸ ⟨v.2, hv⟩⟩
  rw [h, Submodule.finrank_map_subtype_eq, Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.finrank_map_eq, l.2]

/-- The piece over `l` evaluates onto `l`. -/
theorem map_eval_piece {k : ℕ} (hk : k < N) {L : Submodule ℂ (Amb N)} (hL : L ≤ low N k)
    (hinv : L ≤ L.comap (lower N)) (l : Line) : (piece L l).map (eval N) = l.1 := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_right) fun v hv => ?_
  obtain ⟨w, rfl⟩ := (evalSteps_bijective hk hL hinv).2 v
  exact ⟨w, ⟨w.2, hv⟩, rfl⟩

/-- A piece is orthogonal to the subspace below it. -/
theorem piece_isOrtho (L : Submodule ℂ (Amb N)) (l : Line) : piece L l ≤ Lᗮ :=
  inf_le_left.trans inf_le_right

/-- A step contains the piece as the orthogonal complement of the previous subspace. -/
theorem sup_piece_inf (L : Submodule ℂ (Amb N)) (l : Line) :
    (L ⊔ piece L l) ⊓ Lᗮ = piece L l := by
  rw [sup_comm, sup_inf_assoc_of_le _ (piece_isOrtho L l), Submodule.inf_orthogonal_eq_bot,
    sup_bot_eq]

/-- The flag of a word of length `k` is `k`-dimensional, below `low k`, and lowered by a step. -/
theorem flag_spec : ∀ {x : List Line}, x.length ≤ N → flag N x ≤ low N x.length ∧
    flag N x ≤ (flag N x).comap (lower N) ∧ finrank ℂ (flag N x) = x.length
  | [], _ => ⟨bot_le, bot_le, finrank_bot ℂ _⟩
  | l :: x, h => by
    obtain ⟨h1, h2, h3⟩ := flag_spec (x := x) (Nat.le_of_succ_le h)
    have hle : flag N (l :: x) ≤ (flag N x).comap (lower N) :=
      sup_le h2 (inf_le_left.trans inf_le_left)
    refine ⟨hle.trans ?_, hle.trans (Submodule.comap_mono le_sup_left), ?_⟩
    · rw [List.length_cons, ← comap_low]
      exact Submodule.comap_mono h1
    · have hd : flag N x ⊓ piece (flag N x) l = ⊥ := eq_bot_iff.2 ((inf_le_inf_left _
        (piece_isOrtho _ l)).trans (Submodule.inf_orthogonal_eq_bot _).le)
      have h4 := Submodule.finrank_sup_add_finrank_inf_eq (flag N x) (piece (flag N x) l)
      rw [hd, finrank_bot, finrank_piece h h1 h2 l, h3, ← flag_cons] at h4
      simpa using h4

/-- A flag lies below `low` of the length of its word. -/
theorem flag_le_low {x : List Line} (h : x.length ≤ N) : flag N x ≤ low N x.length :=
  (flag_spec h).1

/-- The step map sends a flag into itself. -/
theorem flag_le_comap_self {x : List Line} (h : x.length ≤ N) :
    flag N x ≤ (flag N x).comap (lower N) :=
  (flag_spec h).2.1

/-- The dimension of a flag is the length of its word. -/
theorem finrank_flag {x : List Line} (h : x.length ≤ N) : finrank ℂ (flag N x) = x.length :=
  (flag_spec h).2.2

/-- One step is lowered into the previous subspace. -/
theorem flag_cons_le_comap {l : Line} {x : List Line} (h : (l :: x).length ≤ N) :
    flag N (l :: x) ≤ (flag N x).comap (lower N) :=
  sup_le (flag_le_comap_self (Nat.le_of_succ_le h)) (inf_le_left.trans inf_le_left)

/-- Two opposite steps give the full preimage under lowering. -/
theorem flag_perp_cons {l : Line} {x : List Line} (h : x.length + 2 ≤ N) :
    flag N (perp l :: l :: x) = (flag N x).comap (lower N) := by
  have h1 : x.length + 1 ≤ N := by omega
  have h0 : x.length < N := by omega
  have hle : flag N (perp l :: l :: x) ≤ (flag N x).comap (lower N) := by
    refine sup_le (flag_cons_le_comap h1) fun v hv => ?_
    obtain ⟨⟨hv1, hv2⟩, hv3⟩ := hv
    obtain ⟨w, hw⟩ := (evalSteps_bijective h0 (flag_le_low (by omega))
      (flag_le_comap_self (by omega))).2 (eval N v)
    have hw' : (w : Amb N) ∈ steps (flag N (l :: x)) := by
      refine ⟨Submodule.mem_comap.2 (le_sup_left (α := Submodule ℂ (Amb N)) w.2.1), ?_⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal, flag_cons]
      intro u hu
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
      rw [inner_add_left, Submodule.inner_right_of_mem_orthogonal ha w.2.2, zero_add,
        ← inner_eval_of_mem_steps (flag_le_comap_self (by omega)) hb.1 w.2]
      rw [show eval N (w : Amb N) = eval N v from hw]
      exact Submodule.inner_right_of_mem_orthogonal hb.2 hv3
    have e : (⟨v, hv1, hv2⟩ : steps (flag N (l :: x))) = ⟨w, hw'⟩ :=
      (evalSteps_bijective (k := x.length + 1) (by omega) (flag_le_low h1)
        (flag_le_comap_self h1)).1 hw.symm
    have hvw : v = (w : Amb N) := congrArg Subtype.val e
    rw [hvw]
    exact w.2.1
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_flag h, finrank_comap_lower h0 (flag_le_low (by omega)), finrank_flag (by omega)]
  simp

/-- Raising commutes with the steps: a step over a preimage is the preimage of the step. -/
theorem flag_cons_of_eq_comap {x' x : List Line} (hlen : x'.length = x.length + 2)
    (hN : x'.length + 1 ≤ N) (h : flag N x' = (flag N x).comap (lower N)) (l : Line) :
    flag N (l :: x') = (flag N (l :: x)).comap (lower N) := by
  have h0 : (l :: x).length ≤ N := by simp; omega
  have hle : (flag N (l :: x)).comap (lower N) ≤ flag N (l :: x') := by
    intro w hw
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hw
    have hblow : b ∈ low N (x.length + 1) :=
      flag_le_low h0 (le_sup_right (α := Submodule ℂ (Amb N)) hb)
    have hlr : lower N (raise N b) = b := lower_raise (by omega) hblow
    rw [flag_cons, h]
    refine Submodule.mem_sup.2 ⟨w - raise N b, ?_, raise N b, ?_, sub_add_cancel _ _⟩
    · rw [Submodule.mem_comap, map_sub, hlr, ← hab, add_sub_cancel_right]
      exact ha
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_comap, hlr]
        exact hb.1.1
      · rw [SetLike.mem_coe, Submodule.mem_orthogonal]
        intro u hu
        rw [inner_raise]
        exact Submodule.inner_right_of_mem_orthogonal hu hb.1.2
      · rw [SetLike.mem_coe, Submodule.mem_comap, eval_raise (by omega) hblow]
        exact hb.2
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_flag (by simpa using hN), finrank_comap_lower (k := x.length + 1) (by omega)
    (flag_le_low h0), finrank_flag h0]
  simp [hlen]

/-- Deleting an opposite adjacent pair. -/
theorem flag_insert : ∀ {y : List Line} {l : Line} {x : List Line},
    y.length + x.length + 2 ≤ N →
    flag N (y ++ perp l :: l :: x) = (flag N (y ++ x)).comap (lower N)
  | [], l, x, h => flag_perp_cons (by simpa using h)
  | c :: y, l, x, h => by
    simp only [List.length_cons] at h
    exact flag_cons_of_eq_comap (by simp; omega) (by simp; omega) (flag_insert (by omega)) c

/-- A word with the flag of a shorter word is determined by its last step. -/
theorem flag_cons_injective {l l' : Line} {x : List Line} (h : x.length < N)
    (e : flag N (l :: x) = flag N (l' :: x)) : l = l' := by
  have hp : piece (flag N x) l = piece (flag N x) l' := by
    rw [← sup_piece_inf (flag N x) l, ← sup_piece_inf (flag N x) l', ← flag_cons, ← flag_cons, e]
  refine Line.ext ?_
  rw [← map_eval_piece h (flag_le_low h.le) (flag_le_comap_self h.le) l, hp,
    map_eval_piece h (flag_le_low h.le) (flag_le_comap_self h.le) l']

/-- Every subspace one step above a flag is the flag of a longer word. -/
theorem exists_flag_cons {x : List Line} (h : x.length < N) {L : Submodule ℂ (Amb N)}
    (h1 : flag N x ≤ L) (h2 : L ≤ (flag N x).comap (lower N))
    (h3 : finrank ℂ L = x.length + 1) : ∃ l, flag N (l :: x) = L := by
  have hp : finrank ℂ (L ⊓ (flag N x)ᗮ : Submodule ℂ (Amb N)) = 1 := by
    have := Submodule.finrank_add_inf_finrank_orthogonal h1
    rw [finrank_flag h.le, h3, inf_comm] at this
    omega
  have hsteps : L ⊓ (flag N x)ᗮ ≤ steps (flag N x) := inf_le_inf_right _ h2
  have hl : finrank ℂ ((L ⊓ (flag N x)ᗮ).map (eval N)) = 1 := by
    rw [← hp]
    have hr : LinearMap.range ((eval N).domRestrict (L ⊓ (flag N x)ᗮ)) =
        (L ⊓ (flag N x)ᗮ).map (eval N) := LinearMap.range_domRestrict _ _
    rw [← hr]
    exact LinearMap.finrank_range_of_inj fun v w e => by
      have := (evalSteps_bijective h (flag_le_low h.le) (flag_le_comap_self h.le)).1
        (a₁ := ⟨v, hsteps v.2⟩) (a₂ := ⟨w, hsteps w.2⟩) e
      exact Subtype.ext (congrArg (fun u : steps (flag N x) => (u : Amb N)) this)
  refine ⟨⟨_, hl⟩, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · rw [flag_cons]
    intro v hv
    rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h1] at hv
    have hle : (flag N x)ᗮ ⊓ L ≤ piece (flag N x) ⟨_, hl⟩ := by
      rw [inf_comm]
      exact le_inf hsteps (Submodule.le_comap_map _ _)
    exact (sup_le le_sup_left (le_sup_of_le_right hle) :
      flag N x ⊔ (flag N x)ᗮ ⊓ L ≤ flag N x ⊔ piece (flag N x) ⟨_, hl⟩) hv
  · rw [h3, finrank_flag (by simpa using h)]
    simp

/-- A word without two opposite neighbours gives a flag that misses part of the bottom plane. -/
theorem ker_not_le_flag (hN : 0 < N) : ∀ {x : List Line}, x.length ≤ N →
    (∀ y l z, x ≠ y ++ perp l :: l :: z) → ¬ LinearMap.ker (lower N) ≤ flag N x
  | [], h, _, hle => by
    have := Submodule.finrank_mono hle
    rw [finrank_ker_lower hN, flag, finrank_bot] at this
    omega
  | [l], h, _, hle => by
    have := Submodule.finrank_mono hle
    rw [finrank_ker_lower hN, finrank_flag h] at this
    simp at this
  | l :: m :: x, h, hred, hle => by
    simp only [List.length_cons] at h
    have hih : ¬ LinearMap.ker (lower N) ≤ flag N (m :: x) :=
      ker_not_le_flag hN (by simp; omega) fun y l' z e => hred (l :: y) l' z (by rw [e]; rfl)
    have d1 := finrank_flag (N := N) (x := l :: m :: x) (by simp; omega)
    have d2 := finrank_flag (N := N) (x := m :: x) (by simp; omega)
    have d3 := finrank_flag (N := N) (x := x) (by omega)
    simp only [List.length_cons] at d1 d2
    have hk := finrank_ker_lower (N := N) (by omega)
    -- lowering the long flag lands in the middle one, and the middle one onto the short one
    have hrn : ∀ L : Submodule ℂ (Amb N), finrank ℂ (L.map (lower N)) +
        finrank ℂ (L ⊓ LinearMap.ker (lower N) : Submodule ℂ (Amb N)) = finrank ℂ L := fun L => by
      have := ((lower N).domRestrict L).finrank_range_add_finrank_ker
      rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
        ← Submodule.finrank_map_subtype_eq L (Submodule.comap _ _),
        Submodule.map_comap_subtype] at this
      exact this
    have r1 := hrn (flag N (l :: m :: x))
    rw [inf_of_le_right hle, hk, d1] at r1
    have r2 := hrn (flag N (m :: x))
    have hlt : finrank ℂ (flag N (m :: x) ⊓ LinearMap.ker (lower N) : Submodule ℂ (Amb N)) < 2 :=
      (Submodule.finrank_lt_finrank_of_lt
        (inf_le_right.lt_of_ne fun e => hih (inf_eq_right.1 e))).trans_eq hk
    have m1 : (flag N (m :: x)).map (lower N) ≤ flag N x :=
      Submodule.map_le_iff_le_comap.2 (flag_cons_le_comap (by simp; omega))
    have eq1 : (flag N (m :: x)).map (lower N) = flag N x := by
      refine Submodule.eq_of_le_of_finrank_eq m1 (le_antisymm (Submodule.finrank_mono m1) ?_)
      omega
    have eq2 : (flag N (m :: x)).map (lower N) = (flag N (l :: m :: x)).map (lower N) := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono le_sup_left) ?_
      rw [eq1]
      omega
    have e : flag N (l :: m :: x) = flag N (perp m :: m :: x) := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [flag_perp_cons (by omega), ← eq1, eq2]
        exact Submodule.le_comap_map _ _
      · rw [d1, finrank_flag (by simp; omega)]
        simp
    exact hred [] m x (by rw [flag_cons_injective (by simp; omega) e]; rfl)

/-- The flag of a word of length `2n` ends in the bottom `2n`-dimensional subspace exactly when
the word cancels. -/
theorem flag_eq_low_iff : ∀ {n : ℕ} {x : List Line}, x.length = 2 * n → 2 * n ≤ N →
    (flag N x = low N n ↔ Cancels perp x) := by
  intro n
  induction n with
  | zero =>
    intro x hx _
    rw [List.length_eq_zero_iff.1 hx]
    exact iff_of_true low_zero.symm Cancels.nil
  | succ n ih =>
    intro x hx hN
    constructor
    · intro e
      obtain ⟨y, l, z, rfl⟩ : ∃ y l z, x = y ++ perp l :: l :: z := by
        by_contra hne
        push Not at hne
        refine ker_not_le_flag (N := N) (x := x) (by omega) (by omega) hne ?_
        rw [e]
        intro w hw
        exact low_mono (by omega) (mem_ker_lower.1 hw)
      simp only [List.length_append, List.length_cons] at hx
      refine Cancels.insert y z l ((ih (by simp; omega) (by omega)).1 ?_)
      rw [flag_insert (by omega), ← comap_low] at e
      exact comap_lower_injective (k := 2 * n) (by omega)
        ((flag_le_low (by simp; omega)).trans (low_mono (by simp; omega))) (low_mono (by omega)) e
    · intro h
      cases h with
      | nil => simp at hx
      | insert y z l h =>
        simp only [List.length_append, List.length_cons] at hx
        rw [flag_insert (by omega), (ih (by simp; omega) (by omega)).2 h, comap_low]

end Khovanov.SpringerFibre
