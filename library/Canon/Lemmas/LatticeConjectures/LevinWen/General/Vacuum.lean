import Canon.Lemmas.LatticeConjectures.LevinWen.Corner.Units
import Canon.Lemmas.LatticeConjectures.LevinWen.General.CornerProducts
import Canon.Lemmas.LatticeConjectures.LevinWen.General.VertexFactor

/-!
# The vacuum in families of vertex states

Two vacuum labels at a vertex force the third, and three of them force the vacuum state. Strings
that all carry the vacuum label only test that the labels at the two ends of each glued edge
agree.

## Main results

* `LatticeConjectures.LevinWenNet.stateLabel_eq_one_of_rot`: two of three.
* `LatticeConjectures.LevinWenNet.eq_vacuumState`: a vertex with three vacuum labels.
* `LatticeConjectures.LevinWenNet.loopNet_vacuum_apply`: strings with the vacuum label.
-/

-- the sums over bonds need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- Two vacuum labels of a state force the third. -/
theorem state_two_of_three (y : State T) :
    (y.1 = T.one → y.2.1 = T.one → y.2.2.1 = T.one) ∧
      (y.1 = T.one → y.2.2.1 = T.one → y.2.1 = T.one) ∧
      (y.2.1 = T.one → y.2.2.1 = T.one → y.1 = T.one) := by
  obtain ⟨a, b, c, ψ⟩ := y
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl rfl
  · exact (T.vacuum_left _ _ ψ).symm
  · exact T.vacuum_left _ _ ψ
  · exact T.vacuum_right _ _ ψ

/-- A state with three vacuum labels is the vacuum state. -/
theorem state_eq_vacuum {y : State T} (ha : y.1 = T.one) (hb : y.2.1 = T.one)
    (hc : y.2.2.1 = T.one) : y = ⟨T.one, T.one, T.one, T.unitR T.one⟩ := by
  obtain ⟨a, b, c, ψ⟩ := y
  dsimp only at ha hb hc
  subst ha hb hc
  obtain rfl := T.unitR_unique T.one ψ
  rfl

/-- A bond with vacuum strings on both sides that meet is the unit bond of its old label. -/
theorem eq_unitBond {m : Bond T} {x : M} (hl : m.1.1 = T.one) (hr : m.2.2.1 = T.one)
    (hx : m.1.2.1 = x) (hmid : m.1.2.2.1 = m.2.1) : m = unitBond T x := by
  obtain ⟨⟨a, b, c, ψ⟩, ⟨p, q, e, χ⟩⟩ := m
  dsimp only at hl hr hx hmid
  subst hl hr hx hmid
  obtain rfl := T.vacuum_left _ _ ψ
  obtain rfl := T.vacuum_right _ _ χ
  obtain rfl := T.unitR_unique _ ψ
  obtain rfl := T.unitL_unique _ χ
  rfl

/-- The three corners of vacuum strings, at the unit bonds of the labels of the old state, keep
that state. -/
theorem vertexCore_unitBond (y' y : State T) :
    vertexCore T (T.one, T.one, T.one) (unitBond T y.1) (unitBond T y.2.1) (unitBond T y.2.2.1)
      y' y = if y' = y then 1 else 0 := by
  have key : ∀ x, ∃ χ : T.V x (T.dual T.one) x,
      (unitBond T x).2 = ⟨x, T.dual T.one, x, χ⟩ := by
    intro x
    rw [dual_vacuum T]
    exact ⟨T.unitL x, rfl⟩
  obtain ⟨χa, ha⟩ := key y.1
  obtain ⟨χb, hb⟩ := key y.2.1
  obtain ⟨χc, hc⟩ := key y.2.2.1
  rw [vertexCore, ha, hb, hc, cornerR_apply, show (unitBond T y.2.1).1 =
      ⟨T.one, y.2.1, y.2.1, T.unitR y.2.1⟩ from rfl, cornerMid_apply,
    show (unitBond T y.1).1 = ⟨T.one, y.1, y.1, T.unitR y.1⟩ from rfl,
    show (unitBond T y.2.2.1).1 = ⟨T.one, y.2.2.1, y.2.2.1, T.unitR y.2.2.1⟩ from rfl,
    cornerL_apply, LevinWen.moveR_one, LevinWen.moveMid_one, LevinWen.moveL_one,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases h : y' = y
  · subst h
    simp
  · simp [h]

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {dir : E → D}
  (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent)
include hb hΓ

/-- Vacuum labels at two darts of a vertex force one at the third. -/
theorem stateLabel_eq_one_of_rot (y : State T) {d : D}
    (h₁ : stateLabel Γ dir y (Γ.rot d) = T.one)
    (h₂ : stateLabel Γ dir y (Γ.rot (Γ.rot d)) = T.one) : stateLabel Γ dir y d = T.one := by
  obtain ⟨r, ⟨hv, hr⟩, -⟩ := hb.existsUnique_isRoot hΓ (Γ.vert d)
  obtain ⟨e0, e1, e2⟩ := stateLabel_root hb hΓ hr y
  obtain ⟨v1, v2⟩ := vert_legs (Γ := Γ) (dir := dir) r
  obtain ⟨n1, n2, n3⟩ := legs_ne hΓ dir r
  have key : ∀ x, Γ.vert x = Γ.vert r → x ≠ d → stateLabel Γ dir y x = T.one := by
    intro x hx hne
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq (hx.trans hv) with rfl | rfl | rfl
    exacts [absurd rfl hne, h₁, h₂]
  obtain ⟨t1, t2, t3⟩ := state_two_of_three y
  rcases eq_root_or_leg hΓ (dir := dir) hv.symm with rfl | rfl | rfl
  · rw [e1]
    exact t3 (e2 ▸ key _ v2 n1.symm) (e0 ▸ key _ rfl n2.symm)
  · rw [e2]
    exact t2 (e1 ▸ key _ v1 n1) (e0 ▸ key _ rfl n3.symm)
  · rw [e0]
    exact t1 (e1 ▸ key _ v1 n2) (e2 ▸ key _ v2 n3)

/-- A vertex whose darts all show the vacuum label is in the vacuum state. -/
theorem eq_vacuumState (y : State T) {v : V}
    (h : ∀ d, Γ.vert d = v → stateLabel Γ dir y d = T.one) :
    y = ⟨T.one, T.one, T.one, T.unitR T.one⟩ := by
  obtain ⟨r, ⟨hv, hr⟩, -⟩ := hb.existsUnique_isRoot hΓ v
  obtain ⟨e0, e1, e2⟩ := stateLabel_root hb hΓ hr y
  obtain ⟨v1, v2⟩ := vert_legs (Γ := Γ) (dir := dir) r
  exact state_eq_vacuum (e1 ▸ h _ (v1.trans hv)) (e2 ▸ h _ (v2.trans hv)) (e0 ▸ h _ hv)

/-- A vertex with vacuum strings at all three corners and the unit bonds of the labels of its
old state keeps this state. -/
theorem rootMatrix_unitBond {σ : D → M} {r : D} (hr : Γ.IsRoot dir r) {g : D → Bond T}
    {y' y : State T} (hσ : ∀ d, Γ.vert d = Γ.vert r → σ d = T.one)
    (hg : ∀ d, Γ.vert d = Γ.vert r → g d = unitBond T (stateLabel Γ dir y d)) :
    rootMatrix T Γ dir σ g r y' y = if y' = y then 1 else 0 := by
  obtain ⟨e0, e1, e2⟩ := stateLabel_root hb hΓ hr y
  obtain ⟨v1, v2⟩ := vert_legs (Γ := Γ) (dir := dir) r
  have hlab : cornerLabels Γ dir σ r = (T.one, T.one, T.one) := by
    unfold cornerLabels
    rw [hσ r rfl, hσ _ v1, hσ _ v2, ite_self]
  have hcore : vertexCore T (cornerLabels Γ dir σ r) (g (Γ.firstLeg dir r))
      (g (Γ.secondLeg dir r)) (g r) y' y = if y' = y then 1 else 0 := by
    rw [hlab, hg _ v1, hg _ v2, hg _ rfl, e0, e1, e2, vertexCore_unitBond]
  unfold rootMatrix
  split_ifs with ho h h
  · rw [Matrix.map_apply, hcore, if_pos h, star_one]
  · rw [Matrix.map_apply, hcore, if_neg h, star_zero]
  · rw [hcore, if_pos h]
  · rw [hcore, if_neg h]

variable [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- In a non-zero term of vacuum strings the bond at each dart of the region is the unit bond of
the label there, old and new. -/
theorem eq_unitBond_of_term_ne_zero {W : Finset V} {g : D → Bond T} {y' y : V → State T}
    (h : ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W),
      rootMatrix T Γ dir (fun _ => T.one) g r (y' (Γ.vert r)) (y (Γ.vert r)) ≠ 0)
    {d : D} (hd : Γ.vert d ∈ W) :
    g d = unitBond T (stateLabel Γ dir (y (Γ.vert d)) d) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := bondFits_of_term_ne_zero hb hΓ h hd
  exact eq_unitBond f1 (f2.trans (dual_vacuum T)) f3 f4

omit [Fintype V] in
/-- In a non-zero term of vacuum strings the states of the region do not change. -/
theorem eq_of_term_ne_zero {W : Finset V} {g : D → Bond T} {y' y : V → State T}
    (h : ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W),
      rootMatrix T Γ dir (fun _ => T.one) g r (y' (Γ.vert r)) (y (Γ.vert r)) ≠ 0)
    {v : V} (hv : v ∈ W) : y' v = y v := by
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := hb.existsUnique_isRoot hΓ v
  subst hrv
  have hr' := Finset.prod_ne_zero_iff.1 h r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, hv⟩)
  rw [rootMatrix_unitBond hb hΓ hr (fun _ _ => rfl) fun d hd => by
    rw [eq_unitBond_of_term_ne_zero hb hΓ h (hd ▸ hv), hd]] at hr'
  by_contra hy
  exact hr' (if_neg hy)

omit [Fintype V] in
/-- A term of vacuum strings with unit bonds at the region of an unchanged state is one. -/
theorem term_eq_one {W : Finset V} {g : D → Bond T} {y' y : V → State T}
    (hy : ∀ v ∈ W, y' v = y v)
    (hg : ∀ d, Γ.vert d ∈ W → g d = unitBond T (stateLabel Γ dir (y (Γ.vert d)) d)) :
    ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W),
      rootMatrix T Γ dir (fun _ => T.one) g r (y' (Γ.vert r)) (y (Γ.vert r)) = 1 := by
  refine Finset.prod_eq_one fun r hr => ?_
  obtain ⟨-, hr, hv⟩ := Finset.mem_filter.1 hr
  rw [rootMatrix_unitBond hb hΓ hr (fun _ _ => rfl) fun d hd => by rw [hg d (hd ▸ hv), hd],
    if_pos (hy _ hv)]

/-- **Vacuum strings**: they change nothing, and they ask the labels at the two ends of each
glued edge to agree. -/
theorem loopNet_vacuum_apply {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl)
    (y' y : V → State T) :
    loopNet T Γ dir W gl (fun _ => T.one) y' y =
      if y' = y ∧ ∀ d ∈ gl, stateLabel Γ dir (y (Γ.vert (Γ.flip d))) (Γ.flip d) =
          stateLabel Γ dir (y (Γ.vert d)) d then 1 else 0 := by
  classical
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : D → Bond T, ∀ d, g₀ d =
      if Γ.vert d ∈ W then unitBond T (stateLabel Γ dir (y (Γ.vert d)) d) else unitBond T T.one :=
    ⟨_, fun _ => rfl⟩
  set Φ : (D → Bond T) → ℂ := fun g =>
    ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W),
      rootMatrix T Γ dir (fun _ => T.one) g r (y' (Γ.vert r)) (y (Γ.vert r)) with hΦ
  have hterm : ∀ g, Φ g ≠ 0 → (∀ d, Γ.vert d ∈ W → g d = g₀ d) ∧ ∀ v ∈ W, y' v = y v :=
    fun g hne => ⟨fun d hd => by rw [hg₀, if_pos hd, eq_unitBond_of_term_ne_zero hb hΓ hne hd],
      fun _ hv => eq_of_term_ne_zero hb hΓ hne hv⟩
  have hnet : ∀ β : D → Bond T, net T Γ dir W gl (fun _ => T.one) β y' y =
      if ∀ v, v ∉ W → y' v = y v then
        ∑ g : D → Bond T, if (∀ d ∈ gl, g (Γ.flip d) = g d) ∧ ∀ d, d ∉ gl → g d = β d then Φ g
          else 0
      else 0 := fun _ => rfl
  simp only [loopNet, Matrix.sum_apply]
  -- the bonds of a term that does not vanish
  have heq : ∀ (β g : D → Bond T),
      (∀ d, d ∉ freeDarts Γ W gl → β d = unitBond T T.one) →
      (∀ d, d ∉ gl → g d = β d) → Φ g ≠ 0 → g = g₀ := by
    intro β g hβ hg hne
    funext d
    by_cases hd : Γ.vert d ∈ W
    · exact (hterm g hne).1 d hd
    · rw [hg d fun h => hd (hR.vert_mem d h),
        hβ d fun h => hd (Finset.mem_filter.1 h).2.1, hg₀, if_neg hd]
  by_cases h : y' = y ∧ ∀ d ∈ gl, stateLabel Γ dir (y (Γ.vert (Γ.flip d))) (Γ.flip d) =
      stateLabel Γ dir (y (Γ.vert d)) d
  · obtain ⟨rfl, hcons⟩ := h
    rw [if_pos ⟨rfl, hcons⟩]
    obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : D → Bond T, ∀ d, β₀ d =
        if d ∈ freeDarts Γ W gl then g₀ d else unitBond T T.one := ⟨_, fun _ => rfl⟩
    rw [Finset.sum_eq_single β₀]
    · rw [if_pos ⟨fun d hd => ⟨stateLabel Γ dir (y' (Γ.vert d)) d, by
          rw [hβ₀, if_pos hd, hg₀, if_pos (Finset.mem_filter.1 hd).2.1]⟩,
        fun d hd => by rw [hβ₀, if_neg hd]⟩, hnet, if_pos fun _ _ => rfl,
        Finset.sum_eq_single g₀]
      · rw [if_pos ⟨fun d hd => by
            simp only [hg₀, if_pos (hR.vert_mem d hd), if_pos (hR.vert_mem _ (hR.flip_mem d hd)),
              hcons d hd],
          fun d hd => by
            by_cases hW : Γ.vert d ∈ W
            · rw [hβ₀, if_pos (show d ∈ freeDarts Γ W gl from
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hW, hd⟩)]
            · rw [hβ₀, if_neg fun h => hW (Finset.mem_filter.1 h).2.1, hg₀, if_neg hW]⟩,
          hΦ]
        exact term_eq_one hb hΓ (fun _ _ => rfl) fun d hd => by rw [hg₀, if_pos hd]
      · intro g _ hne
        split_ifs with hg
        · by_contra hΦ0
          exact hne (heq β₀ g (fun d hd => by rw [hβ₀, if_neg hd]) hg.2 hΦ0)
        · rfl
      · simp
    · intro β _ hne
      split_ifs with hβ
      · rw [hnet]
        split_ifs
        · refine Finset.sum_eq_zero fun g _ => ?_
          split_ifs with hg
          · by_contra hΦ0
            refine hne (funext fun d => ?_)
            by_cases hd : d ∈ freeDarts Γ W gl
            · rw [hβ₀, if_pos hd, ← hg.2 d (Finset.mem_filter.1 hd).2.2,
                heq β g hβ.2 hg.2 hΦ0]
            · rw [hβ.2 d hd, hβ₀, if_neg hd]
          · rfl
        · rfl
      · rfl
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun β _ => ?_
    split_ifs with hβ
    · rw [hnet]
      split_ifs with hW
      · refine Finset.sum_eq_zero fun g _ => ?_
        split_ifs with hg
        · by_contra hne
          obtain ⟨hg', hy⟩ := hterm g hne
          refine h ⟨funext fun v => if hv : v ∈ W then hy v hv else hW v hv, fun d hd => ?_⟩
          have he := hg.1 d hd
          rw [hg' d (hR.vert_mem d hd), hg' _ (hR.vert_mem _ (hR.flip_mem d hd))] at he
          rw [hg₀, hg₀, if_pos (hR.vert_mem d hd), if_pos (hR.vert_mem _ (hR.flip_mem d hd))]
            at he
          exact congrArg (fun m : Bond T => m.1.2.1) he
        · rfl
      · rfl
    · rfl

end LatticeConjectures.LevinWenNet
