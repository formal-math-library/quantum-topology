/-
States of a turn seen from a turned mark and from the component run the other way.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ReversedStates
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ShiftCarried
import Canon.Lemmas.FoamCategories.Kirby.Windows.SoloMovie

/-!
# States of turned marks carried to the component run the other way

A turn alone that starts at a later point `p` of its component and reaches the mark is, in the
diagram with the component run the other way, a turn alone from the mark.  The two states differ
by the place of the shift of the component alone, so carrying it from the level of the point to
that of the mark is an isomorphism between them; so it is between the cables.

## Main definitions

* `FoamCat.TangleMarking.IsTurnedBy`: the mark of one component moved along by some segments.
* `FoamCat.TangleMarking.otherShift`: the shifts of the other components.
* `FoamCat.TangleMarking.IsTurnedBy.carriedState`,
  `FoamCat.TangleMarking.IsTurnedBy.carriedCable`: the isomorphisms.

## Main results

* `FoamCat.TangleMarking.IsTurnedBy.eqUpToUnit_step`: one step of either way.
* `FoamCat.TangleMarking.IsTurnedBy.eqUpToUnit_cableStep`: one step of the mark of the cable.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}

/-- `N` is `M` with the mark of `c` moved along `p` segments. -/
structure IsTurnedBy (M N : TangleMarking T) (c : Fin r) (p : ℕ) : Prop where
  /-- The way of `c` is rotated. -/
  path_eq : N.path c = (M.path c).rotate p
  /-- The other ways stay. -/
  path_other : ∀ i, i ≠ c → N.path i = M.path i

/-- The shifts of the components other than `c` at their marks. -/
def otherShift (M : TangleMarking T) (c : Fin r) (τ : Fin r → ℤ) : ℕ → ℤ :=
  M.levelShift fun i => if i = c then 0 else -τ i

/-- The mark lies at a level of the diagram. -/
theorem point_le (N : TangleMarking T) (c : Fin r) : (N.point c).1 ≤ T.layers.length :=
  (N.exists_point_strand c).1

variable {M N N' : TangleMarking T} {c : Fin r} {p : ℕ}

/-- The mark unmoved. -/
theorem IsTurnedBy.refl (M : TangleMarking T) (c : Fin r) : IsTurnedBy M M c 0 :=
  ⟨(List.rotate_zero _).symm, fun _ _ => rfl⟩

/-- A mark moved by one more segment. -/
theorem IsTurnedBy.turn (h : IsTurnedBy M N c p) (h' : IsMarkTurn N N' c) :
    IsTurnedBy M N' c (p + 1) := by
  refine ⟨?_, fun i hi => (h'.path_other i hi).trans (h.path_other i hi)⟩
  have := N.one_lt_length_path c
  rw [← List.rotate_rotate, ← h.path_eq, List.rotate_eq_drop_append_take (by omega),
    List.drop_one]
  exact h'.path_eq

variable (h : IsTurnedBy M N c p)

include h

theorem IsTurnedBy.length_path : (N.path c).length = (M.path c).length := by simp [h.path_eq]

/-- Its shifts are those of the others and that of `c` at its point. -/
theorem IsTurnedBy.levelShift_eq (τ : Fin r → ℤ) :
    N.levelShift (fun i => -τ i) = shiftBump (-τ c) (M.otherShift c τ) (N.point c).1 := by
  funext J
  simp only [otherShift, shiftBump, levelShift]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    Finset.sum_congr rfl fun i hi => show (if (N.point i).1 = J then -τ i else 0) =
      if (M.point i).1 = J then (if i = c then 0 else -τ i) else 0 by
      simp [Finset.ne_of_mem_erase hi,
        show N.point i = M.point i by simp [point, h.path_other i (Finset.ne_of_mem_erase hi)]]]
  simp [eq_comm (a := J)]
  ring

/-- The segments of a turn that reaches the mark of `M`. -/
theorem IsTurnedBy.take_eq {n : ℕ} (hn : p + n = (M.path c).length) :
    (N.path c).take n = (((M.path c).reverse).take n).reverse := by
  rw [h.path_eq, List.rotate_eq_drop_append_take (by omega), List.take_left' (by simp; omega),
    List.take_reverse, List.reverse_reverse, show (M.path c).length - n = p by omega]

omit h

variable {m : Fin r → ℕ} {a a' : ℕ}

section

variable (k) (z : ℤ) (q : ℕ → ℤ)

/-- Raises of a turn alone exist. -/
theorem exists_soloRaise (N : TangleMarking T) (ha : a ≤ m c) (n : ℕ) :
    ∃ e, IsShiftRaise k z (N.turnMultiplicity m (N.soloPairs m c a a n).1 (N.soloPairs m c a a n).2)
      (configPieces u T.layers (cableBase m)
        (N.turnMultiplicity m (N.soloPairs m c a a n).1 (N.soloPairs m c a a n).2)
        (N.turnWords (N.soloPairs m c a a n).1 (N.soloPairs m c a a n).2)) q
      (fun q' => (N.isConfig_turns (N.isTurnOn_soloPairs (i := c) ha ha n).1
        (N.isTurnOn_soloPairs (i := c) ha ha n).2).towerAfter_stateTower T.isPath
          (rfl : cableBase m none = 1) q') e :=
  IsConfig.exists_isShiftRaise _

/-- Raises of a cable of colours exist. -/
theorem exists_cableRaise (M : TangleMarking T) (m : Fin r → ℕ) :
    ∃ e, IsShiftRaise k z (segmentBase T.layers m)
      (configPieces u T.layers (cableBase m) (segmentBase T.layers m) fun _ => []) q
      (fun q' => (M.colourTower_eq_state 0 m).2.towerAfter_stateTower T.isPath
        (rfl : cableBase m none = 1) q') e :=
  IsConfig.exists_isShiftRaise _

end

/-- The shift of `c` in the tower of a turn from a moved mark. -/
theorem IsTurnedBy.turnTower_eq (h : IsTurnedBy M N c p) (α β : Turn r) (τ : Fin r → ℤ) :
    N.turnTower α β m τ = stateTower T.layers (cableBase m) (N.turnMultiplicity m α β)
      (configPieces u T.layers (cableBase m) (N.turnMultiplicity m α β) (N.turnWords α β))
      (shiftBump (-τ c) (M.otherShift c τ) (N.point c).1) := by
  rw [turnTower, h.levelShift_eq]

/-- The tower of a turn that runs the other way from the mark. -/
theorem IsTurnedBy.turnTower_reverseComponent (h : IsTurnedBy M N c p) (ha : a ≤ m c)
    (ha' : a' = m c - a) {n : ℕ} (hn : n < (M.path c).length)
    (hpn : p + n = (M.path c).length) (τ : Fin r → ℤ) :
    (M.reverseComponent c).turnTower ((M.reverseComponent c).soloPairs m c a' a' n).1
        ((M.reverseComponent c).soloPairs m c a' a' n).2 m τ =
      stateTower T.layers (cableBase m)
        (N.turnMultiplicity m (N.soloPairs m c a a n).1 (N.soloPairs m c a a n).2)
        (configPieces u T.layers (cableBase m)
          (N.turnMultiplicity m (N.soloPairs m c a a n).1 (N.soloPairs m c a a n).2)
          (N.turnWords (N.soloPairs m c a a n).1 (N.soloPairs m c a a n).2))
        (shiftBump (-τ c) (M.otherShift c τ) (M.point c).1) := by
  rw [turnTower, levelShift_reverseComponent, (IsTurnedBy.refl M c).levelShift_eq]
  exact M.stateTower_reverseComponent N ha hn (h.take_eq hpn) ha' _

/-- **The state carried** to the component run the other way. -/
def IsTurnedBy.carriedState (h : IsTurnedBy M N c p) (ha : a ≤ m c) (ha' : a' = m c - a) {n : ℕ}
    (hn : n < (M.path c).length) (hpn : p + n = (M.path c).length) (τ : Fin r → ℤ) :
    N.soloObj k ha n τ ≅
      (M.reverseComponent c).soloObj k (show a' ≤ m c by omega) n τ :=
  eqToIso (towerArrow_congr (h.turnTower_eq _ _ τ) _ _) ≪≫
    (exists_soloRaise k (-τ c) (M.otherShift c τ) N ha n).choose_spec.carryIso (N.point_le c)
      (M.point_le c) ≪≫
      eqToIso (towerArrow_congr (h.turnTower_reverseComponent ha ha' hn hpn τ).symm _ _)

/-- The cable of colours of a moved mark. -/
theorem IsTurnedBy.colourTower_eq (h : IsTurnedBy M N c p) (t : Fin r → ℤ) :
    N.colourTower t m = stateTower T.layers (cableBase m) (segmentBase T.layers m)
      (configPieces u T.layers (cableBase m) (segmentBase T.layers m) fun _ => [])
      (shiftBump (-t c) (M.otherShift c t) (N.point c).1) := by
  rw [(N.colourTower_eq_state t m).1, h.levelShift_eq]

/-- **The cable carried** to the component run the other way. -/
def IsTurnedBy.carriedCable (h : IsTurnedBy M N c p) (t : Fin r → ℤ) :
    N.colourArrow k t m ≅ (M.reverseComponent c).colourArrow k t m :=
  eqToIso (towerArrow_congr (h.colourTower_eq t) _ _) ≪≫
    (exists_cableRaise k (-t c) (M.otherShift c t) M m).choose_spec.carryIso (N.point_le c)
      (M.point_le c) ≪≫
      eqToIso (towerArrow_congr
        ((colourTower_reverseComponent c M t m).trans
          ((IsTurnedBy.refl M c).colourTower_eq t)).symm _ _)

/-- The mark unmoved, nothing is carried. -/
theorem IsTurnedBy.carriedCable_refl (t : Fin r → ℤ) :
    ((IsTurnedBy.refl M c).carriedCable (k := k) (m := m) t).hom =
      eqToHom (towerArrow_congr (colourTower_reverseComponent c M t m).symm _ _) := by
  simp [IsTurnedBy.carriedCable, IsShiftRaise.carryIso_self]

/-- **Carried states next to the mark** are isomorphisms of the window there. -/
theorem IsTurnedBy.isWindowIso_carriedState (h : IsTurnedBy M N c p) (ha : a ≤ m c)
    (ha' : a' = m c - a) {n : ℕ} (hn : n < (M.path c).length)
    (hpn : p + n = (M.path c).length) (τ : Fin r → ℤ) {j : ℕ} (hj : j < T.layers.length)
    (hl : (N.point c).1 = j ∨ (N.point c).1 = j + 1)
    (hl' : (M.point c).1 = j ∨ (M.point c).1 = j + 1) :
    IsWindowIso (2 * j) 3 3 (h.carriedState (k := k) ha ha' hn hpn τ).hom := by
  simp only [IsTurnedBy.carriedState, Iso.trans_hom, eqToIso.hom]
  exact ((exists_soloRaise k (-τ c) (M.otherShift c τ) N ha n).choose_spec.isWindowIso_carryIso hj
    hl
    hl').conj_eqToHom (h.turnTower_eq _ _ τ)
      (h.turnTower_reverseComponent ha ha' hn hpn τ).symm _ _

/-- Carried cables next to the mark are isomorphisms of the window there. -/
theorem IsTurnedBy.isWindowIso_carriedCable (h : IsTurnedBy M N c p) (t : Fin r → ℤ) {j : ℕ}
    (hj : j < T.layers.length) (hl : (N.point c).1 = j ∨ (N.point c).1 = j + 1)
    (hl' : (M.point c).1 = j ∨ (M.point c).1 = j + 1) :
    IsWindowIso (2 * j) 3 3 (h.carriedCable (k := k) (m := m) t).hom := by
  simp only [IsTurnedBy.carriedCable, Iso.trans_hom, eqToIso.hom]
  exact ((exists_cableRaise k (-t c) (M.otherShift c t) M m).choose_spec.isWindowIso_carryIso hj hl
    hl').conj_eqToHom (h.colourTower_eq t)
      ((colourTower_reverseComponent c M t m).trans
        ((IsTurnedBy.refl M c).colourTower_eq t)).symm _ _

/-- The segments of the turn that runs the other way, seen from the moved mark. -/
theorem IsTurnedBy.stepLevel_reverseComponent (h : IsTurnedBy M N c p) {n : ℕ}
    (hpn : p + (n + 1) = (M.path c).length) :
    (M.reverseComponent c).stepLevel c n = N.stepLevel c 0 := by
  simp only [stepLevel, path_reverseComponent, if_true, h.path_eq, List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse (by omega), List.getElem?_rotate (by omega),
    show (0 + p) % (M.path c).length = (M.path c).length - 1 - n by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega]

/-- A conjugated square. -/
theorem eqUpToUnit_conj_square {C : Type*} [Category C] [Preadditive C] [Linear k C]
    {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : C} {g : A₂ ⟶ B₂} {K : B₂ ⟶ C₂} {K' : A₂ ⟶ D₂} {g' : D₂ ⟶ C₂}
    {a : A₁ = A₂} {b : B₁ = B₂} {c₀ : C₂ = C₁} {d : D₂ = D₁} {f : A₁ ⟶ B₁} {f' : D₁ ⟶ C₁}
    (hg : eqToHom a.symm ≫ f ≫ eqToHom b = g)
    (hg' : eqToHom d ≫ f' ≫ eqToHom c₀.symm = g') (hK : EqUpToUnit k (g ≫ K) (K' ≫ g')) :
    EqUpToUnit k (f ≫ eqToHom b ≫ K ≫ eqToHom c₀)
      ((eqToHom a ≫ K' ≫ eqToHom d) ≫ f') := by
  subst a b c₀ d
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg hg' ⊢
  subst hg hg'
  exact hK

/-- **One step of either way**: a change of states of the moved mark, carried, is the slide of
the turn run the other way. -/
theorem IsTurnedBy.eqUpToUnit_step (h : IsTurnedBy M N c p) (h' : IsMarkTurn N N' c)
    (ha : a ≤ m c) (ha' : a' = m c - a) {n : ℕ} (hn₁ : 1 ≤ n)
    (hn : n + 1 < (M.path c).length) (hpn : p + (n + 1) = (M.path c).length) (τ : Fin r → ℤ)
    {V : N'.soloObj k ha n τ ⟶ N.soloObj k ha (n + 1) τ}
    (hV : IsStageMove (2 * N.stepLevel c 0) _ _
      (N'.towerAfter_turnTower (N'.isTurnOn_soloPairs ha ha n).1
        (N'.isTurnOn_soloPairs ha ha n).2 τ)
      (N.towerAfter_turnTower (N.isTurnOn_soloPairs ha ha (n + 1)).1
        (N.isTurnOn_soloPairs ha ha (n + 1)).2 τ) V)
    {g : (M.reverseComponent c).soloObj k (show a' ≤ m c by omega) n τ ⟶
      (M.reverseComponent c).soloObj k (show a' ≤ m c by omega) (n + 1) τ}
    (hg : IsStageMove (2 * (M.reverseComponent c).stepLevel c n) _ _
      ((M.reverseComponent c).towerAfter_turnTower
        ((M.reverseComponent c).isTurnOn_soloPairs (show a' ≤ m c by omega) (by omega) n).1
        ((M.reverseComponent c).isTurnOn_soloPairs (show a' ≤ m c by omega) (by omega) n).2 τ)
      ((M.reverseComponent c).towerAfter_turnTower
        ((M.reverseComponent c).isTurnOn_soloPairs (show a' ≤ m c by omega) (by omega) (n + 1)).1
        ((M.reverseComponent c).isTurnOn_soloPairs (show a' ≤ m c by omega) (by omega) (n + 1)).2
        τ) g) :
    EqUpToUnit k (V ≫ (h.carriedState ha ha' hn hpn τ).hom)
      (((h.turn h').carriedState ha ha' (show n < (M.path c).length by omega)
        (show p + 1 + n = (M.path c).length by omega) τ).hom ≫ g) := by
  have hlen := h.length_path
  obtain ⟨s, σ, l, e₀, ht, hh, hl, hw, hword, hfree⟩ :=
    h'.exists_windowChange (m := m) ha hn₁ (show n < (N.path c).length by omega) fun i => -τ i
  have hlev := h.stepLevel_reverseComponent hpn
  rw [hlev] at hg
  obtain ⟨-, -, -, -, -, -, -, -, -, hj₀, hj₁⟩ := h'.exists_segment
  simp only [IsTurnedBy.carriedState, Iso.trans_hom, eqToIso.hom]
  refine eqUpToUnit_conj_square rfl rfl ?_
  refine IsWindowChange.eqUpToUnit_carry T.isPath rfl
    (fun q₁ q₂ hq => ⟨hw.config, hw.config', hw.segment, hw.words_eq, hw.mult_eq, hq⟩) hl
    (.of_eq hword.symm) .refl hfree
    (exists_soloRaise k (-τ c) (M.otherShift c τ) N' ha n).choose_spec
    (exists_soloRaise k (-τ c) (M.otherShift c τ) N ha (n + 1)).choose_spec (Or.inr ⟨hj₁, hj₀⟩)
    (N'.point_le c)
    (N.point_le c) (M.point_le c) ?_ ?_
  · exact (hV.comp_eqToHom (h.turnTower_eq _ _ τ) _).eqToHom_comp
      ((h.turn h').turnTower_eq _ _ τ).symm _
  · exact (hg.comp_eqToHom (h.turnTower_reverseComponent ha ha' hn hpn τ) _).eqToHom_comp
      ((h.turn h').turnTower_reverseComponent ha ha' (show n < (M.path c).length by omega)
        (show p + 1 + n = (M.path c).length by omega) τ).symm _

/-- **One step of the mark of the cable.** -/
theorem IsTurnedBy.eqUpToUnit_cableStep (h : IsTurnedBy M N c p) (h' : IsMarkTurn N N' c)
    (t : Fin r → ℤ) {E : N.colourArrow k t m ⟶ N'.colourArrow k t m}
    (hE : IsWindowIso (2 * N.stepLevel c 0) 3 3 E) :
    EqUpToUnit k (E ≫ ((h.turn h').carriedCable t).hom) (h.carriedCable t).hom := by
  obtain ⟨-, -, l, hl, -, -, -, -, -, hj₀, hj₁⟩ := h'.exists_segment
  have hj := (List.getElem?_eq_some_iff.1 hl).1
  have hR := (exists_cableRaise k (-t c) (M.otherShift c t) M m).choose_spec
  have hK : IsWindowIso (2 * N.stepLevel c 0) 3 3
      (eqToHom (towerArrow_congr (h.colourTower_eq t) _ _) ≫
        (hR.carryIso (N.point_le c) (N'.point_le c)).hom ≫
          eqToHom (towerArrow_congr ((h.turn h').colourTower_eq t).symm _ _) :
        N.colourArrow k t m ⟶ N'.colourArrow k t m) :=
    (hR.isWindowIso_carryIso hj hj₀ hj₁).conj_eqToHom (h.colourTower_eq t)
      ((h.turn h').colourTower_eq t).symm _ _
  refine ((h'.eqUpToUnit_windowIso t m hE hK).comp_right _).trans (.of_eq ?_)
  simp [IsTurnedBy.carriedCable, reassoc_of% (IsShiftRaise.carryIso_trans hR (N.point_le c)
    (N'.point_le c) (M.point_le c))]

end TangleMarking

end FoamCat

end
