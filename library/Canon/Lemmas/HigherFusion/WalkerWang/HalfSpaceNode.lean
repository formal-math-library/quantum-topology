/-
Nodes of the resolved half space and unitaries that spoil their admissibility.
-/
import Canon.HigherFusion.WalkerWang.HalfSpace
import Canon.Lemmas.Quantum.Lattice.LimitStateExistence
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Canon.Lemmas.Quantum.Lattice.QuasiLocalAlgebra
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet

/-!
# The first node of a vertex of the half space

At the first node of a vertex two cubic edges enter and the segment leaves. So the vertex term
there is a nonzero projection, and in a theory in which a triple of labels has at most one
splitting, a unitary of the node alone can take every admissible configuration to an inadmissible
one.

## Main results

* `HigherFusion.WalkerWang.HalfSpaceLattice.exists_ends_firstNode`: three ends with the odd one
  first, in counterclockwise order.
* `HigherFusion.WalkerWang.vertexTerm_ne_zero`: the vertex term is not zero.
* `HigherFusion.WalkerWang.exists_unitary_mul_vertexTerm_eq_zero`: the spoiling unitary.
-/

open Quantum.Lattice

namespace HigherFusion.WalkerWang

/-- The first node of a vertex. -/
def firstNode (p : Point) : Node :=
  ⟨p, ⟨0, by have := two_lt_nodeCount p; omega⟩⟩

/-- The lattice point of a site: of a node its vertex, of a cubic edge its least end. -/
def sitePoint : Site → Point
  | Sum.inl (Sum.inl e) => e.1
  | Sum.inl (Sum.inr e) => e.1
  | Sum.inr x => x.1

namespace HalfSpaceLattice

variable (S : HalfSpaceLattice)

/-- The component along `f` of an axis end. -/
theorem sum_endVec_axis (d : Fin 3 × Bool) :
    ∑ i, S.endVec (Sum.inl d) i * S.f i = if d.2 then S.f d.1 else -S.f d.1 := by
  obtain ⟨i, s⟩ := d
  fin_cases i <;> cases s <;> simp [endVec, axisVec]

/-- At the first node of a vertex the segment leaves and two cubic edges enter; in one of the two
orders the three follow each other counterclockwise. -/
theorem exists_ends_firstNode (p : Point) :
    ∃ r a b : End, r ∈ S.ends (firstNode p) ∧ a ∈ S.ends (firstNode p) ∧
      b ∈ S.ends (firstNode p) ∧ S.IsCounterclockwise (S.endVec r) (S.endVec a) (S.endVec b) ∧
      S.leaves a = S.leaves b ∧ S.leaves r ≠ S.leaves a := by
  classical
  set g := fun d : Fin 3 × Bool => ∑ i, S.endVec (Sum.inl d) i * S.f i with hg
  set P := Finset.univ.filter (HasAxis p) with hP
  -- the edges in the boundary plane against `f`
  let h0 : Fin 3 → Fin 3 × Bool := fun i => (i, decide (S.f i < 0))
  have hneg : ∀ i, g (h0 i) < 0 := by
    intro i
    simp only [hg, sum_endVec_axis, h0]
    rcases lt_or_gt_of_ne (S.f_ne_zero i) with h | h
    · simp [h]
    · simp [not_lt.2 h.le, h]
  have hmem : ∀ i : Fin 3, i ≠ 2 → h0 i ∈ P := fun i hi => by
    simp [hP, HasAxis, h0, Prod.ext_iff, hi]
  obtain ⟨d₀, hd₀, hmin₀⟩ := P.exists_min_image g ⟨_, hmem 0 (by decide)⟩
  have hne : ∃ i : Fin 3, i ≠ 2 ∧ h0 i ≠ d₀ := by
    by_contra hc
    push Not at hc
    exact absurd (congrArg Prod.fst ((hc 0 (by decide)).trans (hc 1 (by decide)).symm))
      (by simp [h0])
  obtain ⟨i, hi, hid⟩ := hne
  obtain ⟨d₁, hd₁, hmin₁⟩ :=
    (P.erase d₀).exists_min_image g ⟨_, Finset.mem_erase.2 ⟨hid, hmem i hi⟩⟩
  obtain ⟨hd₁₀, hd₁⟩ := Finset.mem_erase.1 hd₁
  have hg₁ : g d₁ < 0 := (hmin₁ _ (Finset.mem_erase.2 ⟨hid, hmem i hi⟩)).trans_lt (hneg i)
  have hg₀ : g d₀ < 0 := (hmin₀ _ hd₁).trans_lt hg₁
  have hnode : ∀ d, d ∈ P → (P.filter fun d' => g d' < g d).card ≤ 1 →
      Sum.inl d ∈ S.ends (firstNode p) := by
    intro d hd hc
    simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(Finset.mem_filter.1 hd).2, Fin.ext ?_⟩
    rw [hP, Finset.filter_filter] at hc
    simp only [nodeOf, firstNode]
    refine le_antisymm ((min_le_left _ _).trans (Nat.sub_le_iff_le_add.2 ?_)) (Nat.zero_le _)
    simp only [hg] at hc
    convert hc using 4
    refine Finset.ext fun _ => ⟨fun h => ?_, fun h => ?_⟩ <;>
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩
  have h₀ : Sum.inl d₀ ∈ S.ends (firstNode p) := hnode d₀ hd₀ <| by
    rw [Finset.filter_false_of_mem fun d hd => not_lt.2 (hmin₀ d hd)]
    exact Nat.zero_le _
  have h₁ : Sum.inl d₁ ∈ S.ends (firstNode p) := hnode d₁ hd₁ <| by
    refine le_trans (Finset.card_le_card (t := {d₀}) fun d hd => ?_)
        (le_of_eq (Finset.card_singleton _))
    obtain ⟨hd, hlt⟩ := Finset.mem_filter.1 hd
    refine Finset.mem_singleton.2 (by_contra fun hne => ?_)
    exact absurd (hmin₁ d (Finset.mem_erase.2 ⟨hne, hd⟩)) (not_le.2 hlt)
  have hr : Sum.inr true ∈ S.ends (firstNode p) := by
    have := two_lt_nodeCount p
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, show (0 : ℕ) + 1 < nodeCount p by omega⟩
  have hlr : S.leaves (Sum.inr true) = true := by
    simp only [leaves, endVec, if_true, decide_eq_true_eq]
    exact Finset.sum_pos (fun j _ => mul_self_pos.2 (S.f_ne_zero j)) Finset.univ_nonempty
  have hl : ∀ d, g d < 0 → S.leaves (Sum.inl d) = false := fun d h => by
    simp only [leaves, decide_eq_false_iff_not, not_lt]
    exact h.le
  have hp : d₀.1 ≠ d₁.1 := by
    intro h
    obtain ⟨j, s⟩ := d₀
    obtain ⟨k, t⟩ := d₁
    obtain rfl : j = k := h
    have hst : s ≠ t := fun h' => hd₁₀ (by rw [h'])
    simp only [hg, sum_endVec_axis] at hg₀ hg₁
    cases s <;> cases t <;> simp at hg₀ hg₁ hst <;> linarith
  -- the three turns are proper
  have key : ∀ d : Fin 3 × Bool, det3 (S.endVec (Sum.inr true)) (S.endVec (Sum.inl d)) (-S.n) ≠ 0 :=
      by
    intro d h
    refine S.f_transverse d ?_
    simp only [det3, endVec, if_true, Pi.neg_apply] at h ⊢
    linarith
  have key' : det3 (S.endVec (Sum.inl d₀)) (S.endVec (Sum.inl d₁)) (-S.n) ≠ 0 := by
    intro h
    let v : Fin 3 → ℤ := fun m =>
      axisVec d₀ (m + 1) * axisVec d₁ (m + 2) - axisVec d₀ (m + 2) * axisVec d₁ (m + 1)
    refine S.n_generic v ?_ ?_
    · intro hv
      obtain ⟨j, s⟩ := d₀
      obtain ⟨k, t⟩ := d₁
      have h0 := congrFun hv 0
      have h1 := congrFun hv 1
      have h2 := congrFun hv 2
      fin_cases j <;> fin_cases k <;> cases s <;> cases t <;>
        simp [v, axisVec] at h0 h1 h2 hp
    · simp only [det3, endVec, Pi.neg_apply] at h
      simp only [v, Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl,
        show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl, Int.cast_sub, Int.cast_mul]
      linarith
  have hswap : ∀ x y : Fin 3 → ℝ, det3 y x (-S.n) = -det3 x y (-S.n) := fun x y => by
    simp only [det3, Pi.neg_apply]
    ring
  set x := S.endVec (Sum.inr true)
  set y := S.endVec (Sum.inl d₀)
  set z := S.endVec (Sum.inl d₁)
  by_cases hc : S.IsCounterclockwise x y z
  · exact ⟨_, _, _, hr, h₀, h₁, hc, by rw [hl _ hg₀, hl _ hg₁], by rw [hlr, hl _ hg₀]; decide⟩
  · refine ⟨_, _, _, hr, h₁, h₀, ?_, by rw [hl _ hg₀, hl _ hg₁], by rw [hlr, hl _ hg₁]; decide⟩
    change S.IsCounterclockwise x z y
    have a := (key d₀ : det3 x y (-S.n) ≠ 0)
    have b : det3 z x (-S.n) ≠ 0 := by
      rw [hswap x z, neg_ne_zero]
      exact key d₁
    have hxz : det3 x z (-S.n) = -det3 z x (-S.n) := hswap z x
    simp only [IsCounterclockwise] at hc ⊢
    rw [hxz, hswap y z, hswap x y]
    simp only [neg_pos]
    push Not at hc
    obtain ⟨h₁, h₂, h₃⟩ := hc
    rcases lt_or_gt_of_ne a with a | a <;> rcases lt_or_gt_of_ne b with b | b <;>
      rcases lt_or_gt_of_ne key' with c | c <;>
      first
        | exact Or.inl ⟨b, c⟩
        | exact Or.inr (Or.inl ⟨c, a⟩)
        | exact Or.inr (Or.inr ⟨a, b⟩)
        | exact absurd (h₁ a) (not_le.2 c)
        | exact absurd (h₂ c) (not_le.2 b)
        | exact absurd (h₃ b) (not_le.2 a)

end HalfSpaceLattice

/-- The sites of a node are based within one step of its vertex, componentwise. -/
theorem sitePoint_nodeSites (S : HalfSpaceLattice) (x : Node) {s : Site} (hs : s ∈ nodeSites S x) :
    |(sitePoint s).1 - x.1.1| ≤ 1 ∧ |(sitePoint s).2.1 - x.1.2.1| ≤ 1 ∧
      |((sitePoint s).2.2 : ℤ) - x.1.2.2| ≤ 1 := by
  obtain ⟨⟨a, b, c⟩, k⟩ := x
  simp only [nodeSites, Finset.mem_insert, Finset.mem_image] at hs
  rcases hs with rfl | ⟨e, -, rfl⟩
  · simp [sitePoint]
  · rcases e with ⟨i, s⟩ | s
    · simp only [sitePoint, endEdge]
      refine ⟨?_, ?_, ?_⟩ <;> (fin_cases i <;> cases s <;> simp <;> rw [abs_le] <;> omega)
    · simp [sitePoint, endEdge]

variable (S : HalfSpaceLattice) {M : Type} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The vertex term is a projection. -/
theorem isStarProjection_vertexTerm (x : Node) : IsStarProjection (vertexTerm S T x) := by
  classical
  refine ⟨?_, ?_⟩
  · simp [IsIdempotentElem, vertexTerm, ← map_mul, Matrix.diagonal_mul_diagonal]
  · rw [isSelfAdjoint_iff, vertexTerm, ← map_star]
    refine congrArg _ ((Matrix.diagonal_conjTranspose _).trans ?_)
    simp [Pi.star_def, apply_ite]

/-- A configuration of the node whose labels are the vacuum is admissible, so the vertex term is
not zero. -/
theorem vertexTerm_ne_zero (x : Node) : vertexTerm S T x ≠ 0 := by
  classical
  let g : ∀ s : Site, SiteState T s := fun s => match s with
    | Sum.inl _ => T.one
    | Sum.inr _ => ⟨T.one, T.one, T.one, T.unitL T.one⟩
  let c : ∀ s : nodeSites S x, Fin (localDim T s) := fun s => Fintype.equivFin _ (g s.1)
  have hflow : ∀ e, flowLabel S T c e = T.one := fun e => by
    have hone : T.dual T.one = T.one := (T.eq_dual_of_V_one (T.unitL T.one)).symm
    have h0 : ∀ h, stateOn T c (Sum.inl e) h = T.one := fun h => Equiv.symm_apply_apply _ _
    simp only [flowLabel]
    split_ifs <;> simp only [h0, hone, ite_self]
  have hadm : IsAdmissibleAt S T c x := by
    refine ⟨g (Sum.inr x), ?_, fun r a b _ _ _ _ _ _ => ?_⟩
    · exact (dif_pos (Finset.mem_insert_self _ _)).trans
        (congrArg some (Equiv.symm_apply_apply _ _))
    · simp only [hflow, g, ite_self]
  intro h
  have := congrFun (congrFun (congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm h) c) c
  simp [vertexTerm, hadm] at this

/-- In a theory with at most one splitting for each triple of labels and at least two splittings,
a unitary of the first node takes every admissible configuration to an inadmissible one. -/
theorem exists_unitary_mul_vertexTerm_eq_zero [∀ a b c, Subsingleton (T.V a b c)]
    [Nontrivial (Σ a b c, T.V a b c)] (p : Point) :
    ∃ u ∈ unitary (VolumeOp (localDim T) (nodeSites S (firstNode p))),
      vertexTerm S T (firstNode p) *
        (star u * vertexTerm S T (firstNode p) * u) = 0 := by
  classical
  set x := firstNode p
  have : Nontrivial (SiteState T (Sum.inr x)) :=
    inferInstanceAs (Nontrivial (Σ a b c, T.V a b c))
  let X := nodeSites S x
  let n : X := ⟨Sum.inr x, Finset.mem_insert_self _ _⟩
  -- a permutation of the node states that moves every one of them
  have h2 : 2 ≤ localDim T n := Fintype.one_lt_card (α := SiteState T (Sum.inr x))
  let π : Equiv.Perm (Fin (localDim T n)) := finRotate _
  have hπ : ∀ k, π k ≠ k := fun k h => by
    have : NeZero (localDim T n) := ⟨by omega⟩
    rw [show π k = k + 1 from finRotate_apply k] at h
    have h1 : (1 : Fin (localDim T n)) = 0 := by simpa using h
    rw [Fin.ext_iff, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h1
    omega
  let σ : (∀ s : X, Fin (localDim T s)) → ∀ s : X, Fin (localDim T s) :=
    fun c => Function.update c n (π (c n))
  have hσ : Function.Bijective σ := by
    refine Finite.injective_iff_bijective.1 fun c c' h => funext fun s => ?_
    by_cases hs : s = n
    · subst hs
      have := congrFun h n
      simp only [σ, Function.update_self] at this
      exact π.injective this
    · have := congrFun h s
      simpa [σ, Function.update_of_ne hs] using this
  let e := Equiv.ofBijective σ hσ
  let Q : Matrix (∀ s : X, Fin (localDim T s)) (∀ s : X, Fin (localDim T s)) ℂ :=
    Matrix.of fun c' c => if c' = σ c then 1 else 0
  have hQ : star Q * Q = 1 := by
    ext c c'
    simp only [Q, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, apply_ite (star (R := ℂ)), star_one, star_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ c) (fun d _ hd => by simp [hd]) (by simp), if_pos rfl, one_mul]
    exact if_congr hσ.injective.eq_iff rfl rfl
  have hQ' : Q * star Q = 1 := mul_eq_one_comm.1 hQ
  let D : Matrix (∀ s : X, Fin (localDim T s)) (∀ s : X, Fin (localDim T s)) ℂ :=
    Matrix.diagonal fun c => if IsAdmissibleAt S T c x then 1 else 0
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) Q, ⟨by rw [← map_star, ← map_mul, hQ, map_one],
    by rw [← map_star, ← map_mul, hQ', map_one]⟩, ?_⟩
  have hnot : ∀ c, IsAdmissibleAt S T c x → ¬ IsAdmissibleAt S T (σ c) x := by
    rintro c ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    obtain ⟨r, a, b, hr, ha, hb, hc, hab, hra⟩ := S.exists_ends_firstNode p
    have h₁ := h r a b hr ha hb hc hab hra
    have h₂ := h' r a b hr ha hb hc hab hra
    have hflow : ∀ e, flowLabel S T (σ c) e = flowLabel S T c e := fun e => by
      simp only [flowLabel, stateOn]
      split_ifs with hmem <;> rfl
    simp only [hflow, ← h₁] at h₂
    have hss : s' = s := by
      obtain ⟨a₁, b₁, c₁, v⟩ := s
      obtain ⟨a₂, b₂, c₂, w⟩ := s'
      simp only [Prod.mk.injEq] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := h₂
      obtain rfl := Subsingleton.elim w v
      rfl
    rw [nodeState, dif_pos n.2] at hs hs'
    refine hπ (c n) ?_
    have := ((Option.some.inj hs').trans (hss.trans (Option.some.inj hs).symm))
    simp only [stateOn, σ] at this
    have h' := Equiv.injective _ this
    simp only [n, Function.update_self] at h' ⊢
    exact h'
  have : D * (star Q * D * Q) = 0 := by
    ext c c'
    simp only [D, Matrix.diagonal_mul, mul_assoc, Matrix.zero_apply]
    by_cases hc : IsAdmissibleAt S T c x
    · rw [if_pos hc, one_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun d _ => ?_
      simp only [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.diagonal_mul]
      by_cases hd : d = σ c
      · simp [hd, hnot c hc]
      · simp [hd]
    · rw [if_neg hc, zero_mul]
  rw [vertexTerm, ← map_star, ← map_mul, ← map_mul, ← map_mul, this, map_zero]

end HigherFusion.WalkerWang
