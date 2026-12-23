/-
The products of the elements on the components of a tangle diagram.
-/
import Canon.Lemmas.Hennings.BasePoints
import Canon.Lemmas.Hennings.PassageCount
import Canon.Lemmas.Hopf.UniversalInvariant
import Canon.Lemmas.Links3.Hopf.BeadProduct
import Canon.Published3.Hopf.BeadDecoration

/-!
# The elements on the components of a tangle diagram

The universal invariant of a tangle is computed from the tensor of the products of the elements on
its components.  For a sliced link diagram with one starting point on each component, the walks from
the starting points pass every strand of every crossing once.  Hence the tensor of products can be
compared with the tensors obtained from other starting points and from a bottom tangle whose closure
is the diagram, by looking at pure tensors at the crossings
(`Published3.Links.BeadProduct.map_eq_map`).

* `Published3.Links.BeadDecoration.componentProducts`: the tensor of products.
* `Published3.Links.BeadDecoration.universalTangleInvariant_arcs`,
  `Published3.Links.BeadDecoration.universalTangleInvariant_circles`: the universal invariant of a
  tangle without closed components and of one without arcs.
* `Published3.Links.BeadDecoration.map_eq_map_of_mem_orbit`: a trace in every factor makes the
  starting points irrelevant.
* `Published3.Links.BeadDecoration.closure_eq`: closing a bottom tangle multiplies the tensor by the
  balancing element in every factor.
-/

open TensorProduct Diagram Diagram.Sliced Hopf

namespace Published3.Links.BeadDecoration

open BeadProduct

/-- A leg of a crossing at an end of a piece belongs to that piece, which is a crossing. -/
theorem of_mem_tangleBeadAt {w : List (List Elementary)} {i : ℕ} {s₁ s₂ : List Elementary}
    {e : Elementary} (hrow : w[i]? = some (s₁ ++ e :: s₂)) {side : Bool} {loc : ℕ}
    (hloc : loc < e.ends side) {c : ℕ × ℕ} {s inv anti : Bool}
    (h : Sum.inl (c, s, inv, anti) ∈ tangleBeadAt w (i, side, simpleEnds s₁ side + loc)) :
    e.isCross = true ∧ c = (i, s₁.length) ∧ inv = decide (e = Elementary.crossNeg) := by
  rw [tangleBeadAt, pieceAt_eq w i s₁ s₂ e hrow side loc hloc] at h
  cases e
  case id => simp at h
  case crossPos => simp at h; simp [h.1, h.2.2.1, Elementary.isCross]
  case crossNeg => simp at h; simp [h.1, h.2.2.1, Elementary.isCross]
  case max => rcases loc with _ | _ <;> simp at h
  case min => rcases loc with _ | _ <;> simp at h

/-- The first or the second leg of a crossing sits at the two ends of one of its strands. -/
theorem exists_countP_tangleBeadAt {w : List (List Elementary)} {i : ℕ} {s₁ s₂ : List Elementary}
    {e : Elementary} (hrow : w[i]? = some (s₁ ++ e :: s₂)) (he : e.isCross = true) (s : Bool) :
    ∃ y, IsEnd w y ∧ ∀ x, IsEnd w x → ∀ j : ℕ,
      (tangleBeadAt w x).countP (fun b => isLeg (i, s₁.length) s (j, b)) =
        if x = y ∨ x = Sliced.exit w y then 1 else 0 := by
  -- the strand through the bottom left end is the second leg at a `crossPos`
  obtain ⟨a₀, ha, hov⟩ : ∃ a₀ : ℕ, a₀ < 2 ∧ e.over (false, a₀) = s := by
    cases e <;> simp [Elementary.isCross] at he <;> cases s
    exacts [⟨1, by omega, rfl⟩, ⟨0, by omega, rfl⟩, ⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩]
  have h2 : ∀ side, a₀ < e.ends side ∧ 1 - a₀ < e.ends side := fun side => by
    rw [ends_of_isCross he]
    omega
  refine ⟨(i, false, simpleEnds s₁ false + a₀), isEnd_of_row hrow false (h2 false).1,
    fun x hx j => ?_⟩
  rw [exit_bottom_of_isCross hrow he ha]
  have hpy := pieceAt_eq w i s₁ s₂ e hrow false a₀ (h2 false).1
  have hpy' := pieceAt_eq w i s₁ s₂ e hrow true (1 - a₀) (h2 true).2
  obtain ⟨s₁', s₂', e', loc', hrow', hxeq, hloc'⟩ := hx.exists_row
  obtain ⟨i', side, a⟩ := x
  simp only at hrow' hxeq hloc'
  subst hxeq
  have hp := pieceAt_eq w i' s₁' s₂' e' hrow' side loc' hloc'
  by_cases hcc : i' = i ∧ s₁'.length = s₁.length
  · obtain ⟨rfl, hlen⟩ := hcc
    obtain ⟨rfl, h3⟩ := List.append_inj (Option.some.inj (hrow'.symm.trans hrow)) hlen
    obtain ⟨rfl, rfl⟩ := List.cons.inj h3
    rw [ends_of_isCross he] at hloc'
    subst hov
    rw [tangleBeadAt, hp]
    obtain rfl | rfl : loc' = 0 ∨ loc' = 1 := by omega
    all_goals obtain rfl | rfl : a₀ = 0 ∨ a₀ = 1 := by omega
    all_goals cases side <;> cases e' <;> simp_all [Elementary.isCross, Elementary.over, isLeg]
  · rw [if_neg]
    · rw [List.countP_eq_zero]
      intro b hb
      rcases b with ⟨c, s', inv, anti⟩ | b
      · obtain ⟨-, rfl, -⟩ := of_mem_tangleBeadAt hrow' hloc' hb
        simp only [isLeg, decide_eq_true_eq, not_and, Prod.mk.injEq]
        exact fun h => absurd h hcc
      · simp [isLeg]
    · rintro (h | h)
      · have h1 := congrArg Prod.fst h
        rw [h, hpy] at hp
        exact hcc ⟨h1, (Prod.mk.inj (Option.some.inj hp)).1.symm⟩
      · have h1 := congrArg Prod.fst h
        rw [h, hpy'] at hp
        exact hcc ⟨h1, (Prod.mk.inj (Option.some.inj hp)).1.symm⟩

/-- The beads at a list of ends, in the order opposite to that of the list. -/
def code (w : List (List Elementary)) (o : List (ℕ × Bool × ℕ)) : List Bead :=
  (o.flatMap (tangleBeadAt w)).reverse

/-- The slots of the beads of several strands, strand after strand. -/
theorem beadSlots_ofFn {n : ℕ} (c : Fin n → List Bead) :
    beadSlots (List.ofFn c) =
      (List.ofFn fun i : Fin n => (c i).map fun b => ((i : ℕ), b)).flatten := by
  rw [beadSlots, List.flatMap_def]
  exact congrArg List.flatten (List.ext_getElem (by simp) fun j h₁ h₂ => by simp)

section ComponentProducts

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The tensor `∑ x₁ ⊗ ⋯ ⊗ xₙ` of the products of the beads on the components of a diagram that are
read from the ends `g i`. -/
noncomputable def componentProducts (R : A ⊗[k] A) (v : A) (w : List (List Elementary)) {n : ℕ}
    (g : Fin n → ℕ × Bool × ℕ) : PiTensorProduct k (fun _ : Fin n => A) :=
  beadProduct k R (balancingElement k R v) n (List.ofFn fun i => code w (orbit w (g i)))

/-- The products along the same strands, numbered by another copy of `Fin n`. -/
theorem strandProducts_cast (R : A ⊗[k] A) (v : A) (w : List (List Elementary)) {n n' : ℕ}
    (h : n = n') (g : Fin n' → ℕ × Bool × ℕ) :
    strandProducts k R v w (g ∘ Fin.cast h) =
      TensorPower.cast k A h.symm (strandProducts k R v w g) := by
  subst h
  rw [TensorPower.cast_refl]
  rfl

/-- **Tangles without closed components**: the universal invariant is the tensor of the products of
the elements on the arcs. -/
theorem universalTangleInvariant_arcs (R : A ⊗[k] A) (v : A) (w : List (List Elementary)) {l : ℕ}
    (g : Fin l → ℕ × Bool × ℕ) (c : Fin 0 → ℕ × Bool × ℕ) :
    universalTangleInvariant k R v w g c =
      strandProducts k R v w g ⊗ₜ PiTensorProduct.tprod k fun i => i.elim0 := by
  have h : TensorPower.mulEquiv.symm (strandProducts k R v w (Fin.append g c)) =
      strandProducts k R v w g ⊗ₜ[k] PiTensorProduct.tprod k (@Fin.elim0 A) := by
    rw [LinearEquiv.symm_apply_eq, ← TensorPower.gMul_def, ← TensorPower.gOne_def,
      Fin.append_right_nil g c rfl, strandProducts_cast]
    exact (LinearEquiv.symm_apply_eq _).2 (TensorPower.mul_one _).symm
  refine (congrArg _ h).trans ?_
  rw [TensorProduct.map_tmul, PiTensorProduct.map_tprod, LinearMap.id_apply]
  exact congrArg (fun f => _ ⊗ₜ PiTensorProduct.tprod k f) (Subsingleton.elim _ _)

/-- **Tangles without arcs**: the universal invariant comes from the tensor of the products of the
elements on the closed components, by the universal quantum trace of `κ⁻¹ x` in every factor. -/
theorem universalTangleInvariant_circles (R : A ⊗[k] A) (v : A) (w : List (List Elementary))
    {m : ℕ} (g : Fin 0 → ℕ × Bool × ℕ) (c : Fin m → ℕ × Bool × ℕ) :
    universalTangleInvariant k R v w g c = (PiTensorProduct.tprod k fun i => i.elim0) ⊗ₜ
      PiTensorProduct.map (fun _ => universalQuantumTrace k A ∘ₗ
        LinearMap.mulLeft k (Ring.inverse (balancingElement k R v)))
        (strandProducts k R v w c) := by
  have h : TensorPower.mulEquiv.symm (strandProducts k R v w (Fin.append g c)) =
      PiTensorProduct.tprod k (@Fin.elim0 A) ⊗ₜ[k] strandProducts k R v w c := by
    rw [LinearEquiv.symm_apply_eq, ← TensorPower.gMul_def, ← TensorPower.gOne_def,
      Fin.append_left_nil g c rfl, strandProducts_cast]
    exact (LinearEquiv.symm_apply_eq _).2 (TensorPower.one_mul _).symm
  exact (congrArg _ h).trans (TensorProduct.map_tmul _ _ _ _)

end ComponentProducts

/-- When walks pass every strand once, each crossing has one first and one second leg. -/
theorem countP_isLeg_eq_one {w : List (List Elementary)} {n : ℕ}
    {o : Fin n → List (ℕ × Bool × ℕ)} (ho : ∀ i, ∀ x ∈ o i, IsEnd w x)
    (hone : ∀ y, IsEnd w y →
      (List.ofFn o).flatten.countP (fun x => decide (x = y ∨ x = Sliced.exit w y)) = 1)
    {i : ℕ} {s₁ s₂ : List Elementary} {e : Elementary} (hrow : w[i]? = some (s₁ ++ e :: s₂))
    (he : e.isCross = true) (s : Bool) :
    (beadSlots (List.ofFn fun i => code w (o i))).countP (isLeg (i, s₁.length) s) = 1 := by
  obtain ⟨y, hy, hcount⟩ := exists_countP_tangleBeadAt hrow he s
  rw [← hone y hy, beadSlots_ofFn, List.countP_flatten, List.countP_flatten, List.map_ofFn,
    List.map_ofFn]
  refine congrArg List.sum (congrArg List.ofFn (funext fun j => ?_))
  simp only [Function.comp_apply, code]
  rw [List.countP_map, List.countP_reverse, List.countP_flatMap]
  have h1 : ∀ l : List (ℕ × Bool × ℕ), (∀ x ∈ l, IsEnd w x) →
      (l.map (List.countP (isLeg (i, s₁.length) s ∘ fun b => ((j : ℕ), b)) ∘ tangleBeadAt w)).sum =
        l.countP (fun x => decide (x = y ∨ x = Sliced.exit w y)) := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro hl
      rw [List.map_cons, List.sum_cons, ih fun z hz => hl z (List.mem_cons_of_mem _ hz),
        List.countP_cons, add_comm]
      congr 1
      rw [Function.comp_apply]
      refine (hcount x (hl x List.mem_cons_self) j).trans ?_
      simp
  exact h1 _ (ho j)

/-- Whether the piece at the place `c.2` of the row `c.1` is a `crossNeg`. -/
def isNeg (w : List (List Elementary)) (c : ℕ × ℕ) : Bool :=
  decide ((w[c.1]?.bind fun s => s[c.2]?) = some Elementary.crossNeg)

/-- The legs among the beads of walks come from crossings of the word. -/
theorem exists_row_of_mem_beadSlots {w : List (List Elementary)} {n : ℕ}
    {o : Fin n → List (ℕ × Bool × ℕ)} (ho : ∀ i, ∀ x ∈ o i, IsEnd w x) {j : ℕ} {c : ℕ × ℕ}
    {s inv anti : Bool}
    (h : (j, Sum.inl (c, s, inv, anti)) ∈ beadSlots (List.ofFn fun i => code w (o i))) :
    ∃ i s₁ s₂ e, w[i]? = some (s₁ ++ e :: s₂) ∧ e.isCross = true ∧ c = (i, s₁.length) ∧
      inv = isNeg w c := by
  rw [beadSlots_ofFn, List.mem_flatten] at h
  obtain ⟨l, hl, hb⟩ := h
  obtain ⟨j', rfl⟩ := List.mem_ofFn.1 hl
  obtain ⟨b, hb, hb'⟩ := List.mem_map.1 hb
  rw [code, List.mem_reverse, List.mem_flatMap] at hb
  obtain ⟨x, hx, hb⟩ := hb
  obtain rfl : b = Sum.inl (c, s, inv, anti) := (Prod.mk.inj hb').2
  obtain ⟨s₁, s₂, e, loc, hrow, hxeq, hloc⟩ := (ho j' x hx).exists_row
  obtain ⟨i, side, a⟩ := x
  simp only at hrow hxeq hloc
  subst hxeq
  obtain ⟨he, rfl, hinv⟩ := of_mem_tangleBeadAt hrow hloc hb
  refine ⟨i, s₁, s₂, e, hrow, he, rfl, hinv.trans ?_⟩
  simp [isNeg, hrow]

/-- Two linear expressions in the elements along walks that pass every strand of a word once agree
if they agree when every crossing carries a pure tensor. -/
theorem map_eq_map {k A M : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] [AddCommGroup M]
    [Module k M] (R : A ⊗[k] A) (g : A) {w : List (List Elementary)} {n n' : ℕ}
    {o : Fin n → List (ℕ × Bool × ℕ)} (ho : ∀ i, ∀ x ∈ o i, IsEnd w x)
    (hone : ∀ y, IsEnd w y →
      (List.ofFn o).flatten.countP (fun x => decide (x = y ∨ x = Sliced.exit w y)) = 1)
    {o' : Fin n' → List (ℕ × Bool × ℕ)} (ho' : ∀ i, ∀ x ∈ o' i, IsEnd w x)
    (hone' : ∀ y, IsEnd w y →
      (List.ofFn o').flatten.countP (fun x => decide (x = y ∨ x = Sliced.exit w y)) = 1)
    (L : PiTensorProduct k (fun _ : Fin n => A) →ₗ[k] M)
    (L' : PiTensorProduct k (fun _ : Fin n' => A) →ₗ[k] M)
    (hL : ∀ φ : ℕ × ℕ → A × A,
      L (PiTensorProduct.tprod k fun i =>
          ((code w (o i)).map (value k g (Ring.inverse g) φ)).prod) =
        L' (PiTensorProduct.tprod k fun i =>
          ((code w (o' i)).map (value k g (Ring.inverse g) φ)).prod)) :
    L (beadProduct k R g n (List.ofFn fun i => code w (o i))) =
      L' (beadProduct k R g n' (List.ofFn fun i => code w (o' i))) := by
  refine BeadProduct.map_eq_map R g _ _ (isNeg w) (fun i c s inv anti hb => ?_) L L' hL
  have hb' : ∃ i s₁ s₂ e, w[i]? = some (s₁ ++ e :: s₂) ∧ e.isCross = true ∧ c = (i, s₁.length) ∧
      inv = isNeg w c := by
    rcases List.mem_append.1 hb with hb | hb
    exacts [exists_row_of_mem_beadSlots ho hb, exists_row_of_mem_beadSlots ho' hb]
  obtain ⟨i, s₁, s₂, e, hrow, he, rfl, hinv⟩ := hb'
  exact ⟨hinv, fun s' => ⟨countP_isLeg_eq_one ho hone hrow he s',
    countP_isLeg_eq_one ho' hone' hrow he s'⟩⟩

/-- In a link diagram with one starting point on each component, other starting points on the same
components lead through ends of pieces, and past every strand of a piece once. -/
theorem countP_of_mem_orbit {w : List (List Elementary)} {n : ℕ} {g g' : Fin n → ℕ × Bool × ℕ}
    (hg : Hennings.closureBracket.IsBasePoints w (List.ofFn g)) (hg' : ∀ i, g' i ∈ orbit w (g i)) :
    (∀ i, ∀ x ∈ orbit w (g' i), IsEnd w x) ∧
      ∀ y, IsEnd w y → (List.ofFn fun i => orbit w (g' i)).flatten.countP
        (fun x => decide (x = y ∨ x = Sliced.exit w y)) = 1 := by
  have hend : ∀ i, IsEnd w (g i) := fun i => hg.isEnd (List.mem_ofFn.2 ⟨i, rfl⟩)
  have hperm : ∀ i, (orbit w (g' i)).Perm (orbit w (g i)) := fun i =>
    (hend i).orbit_perm hg.1 (hg' i)
  refine ⟨fun i x hx => ((hend i).orbit_closed hg.1).2.1 x ((hperm i).mem_iff.1 hx), fun y hy => ?_⟩
  rw [← hg.countP_orbit hy, List.flatMap_def, List.map_ofFn, List.countP_flatten,
    List.countP_flatten, List.map_ofFn, List.map_ofFn]
  exact congrArg List.sum (congrArg List.ofFn (funext fun i => (hperm i).countP_eq _))

/-- In a link diagram with one starting point on each component, a linear map that is a trace in
every factor takes the same value on the elements of the components for all starting points on the
same components. -/
theorem map_eq_map_of_mem_orbit {k A M : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    [AddCommGroup M] [Module k M] (R : A ⊗[k] A) (v : A) {w : List (List Elementary)} {n : ℕ}
    {g g' : Fin n → ℕ × Bool × ℕ} (hg : Hennings.closureBracket.IsBasePoints w (List.ofFn g))
    (hg' : ∀ i, g' i ∈ orbit w (g i)) (t : A →ₗ[k] M) (ht : ∀ x y, t (x * y) = t (y * x)) :
    PiTensorProduct.map (fun _ => t) (componentProducts k R v w g') =
      PiTensorProduct.map (fun _ => t) (componentProducts k R v w g) := by
  have hend : ∀ i, IsEnd w (g i) := fun i => hg.isEnd (List.mem_ofFn.2 ⟨i, rfl⟩)
  obtain ⟨ho', hone'⟩ := countP_of_mem_orbit hg hg'
  obtain ⟨ho, hone⟩ := countP_of_mem_orbit hg fun i => ((hend i).orbit_closed hg.1).2.2.2.2
  refine map_eq_map R _ ho' hone' ho hone _ _ fun φ => ?_
  rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
  refine congrArg _ (funext fun i => ?_)
  obtain ⟨hnd, -, hout, hlast, -⟩ := (hend i).orbit_closed hg.1
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (hg' i)
  rw [orbit_rotate w l₁ l₂ (g i) (g' i) hl hnd hout hlast, hl]
  simp only [code, List.flatMap_append, List.reverse_append, List.map_append, List.prod_append]
  exact ht _ _

/-- The beads of a bottom tangle are those of its closure without the bead of the closing
minimum. -/
theorem code_closure {T : List (List Elementary)} {m : ℕ} (hT : IsBottomTangle T m) (i : Fin m) :
    code (closure T m) (orbit (closure T m) (T.length - 1, false, 2 * i.val + 1)) =
      Sum.inr false :: code T (orbit T (T.length - 1, false, 2 * i.val + 1)) := by
  have hscan := chainInv_scan T (2 * m) hT.1
  obtain ⟨path, -, -, -, -, -, -, hpath, -⟩ := hT.exists_pathOK_of_scan hscan.1 hscan.2
  have h1 := ((hpath i).1.orbit_closure_eq hT.1 i.isLt (hpath i).2).1
  have h2 := ((hpath i).1.orbit_eq hT.1 (hpath i).2).1
  have hmin : tangleBeadAt (closure T m) (T.length, true, 2 * i.val) = [Sum.inr false] := by
    have hrow : (closure T m)[T.length]? = some (List.replicate i.val Elementary.min ++
        Elementary.min :: List.replicate (m - i.val - 1) Elementary.min) := by
      have hi := i.isLt
      rw [closure_getElem?_length]
      conv_lhs =>
        rw [show m = i.val + ((m - i.val - 1) + 1) by omega, List.replicate_add,
          List.replicate_succ]
    have h := pieceAt_eq (closure T m) T.length _ _ Elementary.min hrow true 0 (by decide)
    rw [simpleEnds_replicate_min_true, add_zero] at h
    rw [tangleBeadAt, h]
    rfl
  have hsame : ∀ x ∈ (path i).map Prod.fst, tangleBeadAt (closure T m) x = tangleBeadAt T x := by
    intro x hx
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hx
    have hlt := ((hpath i).1.2.2.2 ev hev).row_lt
    have hl : layer (closure T m) ev.1.1 = layer T ev.1.1 := by
      unfold layer
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, closure_getElem?_of_lt T m hlt]
    simp only [tangleBeadAt, pieceAt, hl]
  rw [h1, h2, code, code, List.flatMap_append, List.reverse_append, List.flatMap_singleton, hmin,
    List.flatMap_def, List.flatMap_def, List.map_congr_left hsame]
  rfl

/-- The crossings of a bottom tangle, which are those of its closure, have one first and one second
leg in both. -/
theorem countP_isLeg_of_isBottomTangle {T : List (List Elementary)} {m : ℕ}
    (hT : IsBottomTangle T m) {i : ℕ} {c : ℕ × ℕ} {s inv anti : Bool}
    (h : (i, Sum.inl (c, s, inv, anti)) ∈
      beadSlots (List.ofFn fun i : Fin m => code (closure T m)
        (orbit (closure T m) (T.length - 1, false, 2 * i.val + 1))) ++
      beadSlots (List.ofFn fun i : Fin m =>
        code T (orbit T (T.length - 1, false, 2 * i.val + 1)))) :
    inv = isNeg (closure T m) c ∧ ∀ s',
      (beadSlots (List.ofFn fun i : Fin m => code (closure T m)
        (orbit (closure T m) (T.length - 1, false, 2 * i.val + 1)))).countP (isLeg c s') = 1 ∧
      (beadSlots (List.ofFn fun i : Fin m =>
        code T (orbit T (T.length - 1, false, 2 * i.val + 1)))).countP (isLeg c s') = 1 := by
  set g : Fin m → ℕ × Bool × ℕ := fun i => (T.length - 1, false, 2 * i.val + 1) with hgdef
  have hbase : Hennings.closureBracket.IsBasePoints (closure T m) (List.ofFn g) := by
    have h := Hennings.closureBracket.isBasePoints_closure hT
    rwa [← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map] at h
  obtain ⟨hend, hone⟩ := countP_of_mem_orbit hbase fun i =>
    ((hbase.isEnd (List.mem_ofFn.2 ⟨i, rfl⟩)).orbit_closed hbase.1).2.2.2.2
  have hcode : (fun i => code (closure T m) (orbit (closure T m) (g i))) =
      fun i => Sum.inr false :: code T (orbit T (g i)) := funext fun i => code_closure hT i
  -- the legs of the crossings are the same in the tangle and in its closure
  have hb : (i, Sum.inl (c, s, inv, anti)) ∈
      beadSlots (List.ofFn fun i => code (closure T m) (orbit (closure T m) (g i))) := by
    rcases List.mem_append.1 h with h | h
    · exact h
    · rw [hcode]
      rw [beadSlots_ofFn, List.mem_flatten] at h ⊢
      obtain ⟨l, hl, hb⟩ := h
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
      exact ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, List.mem_cons_of_mem _ hb⟩
  have hcount : ∀ s', (beadSlots (List.ofFn fun i => code T (orbit T (g i)))).countP (isLeg c s') =
      (beadSlots (List.ofFn fun i =>
        code (closure T m) (orbit (closure T m) (g i)))).countP (isLeg c s') := by
    intro s'
    rw [hcode, beadSlots_ofFn, beadSlots_ofFn, List.countP_flatten, List.countP_flatten,
      List.map_ofFn, List.map_ofFn]
    refine congrArg List.sum (congrArg List.ofFn (funext fun j => ?_))
    simp [isLeg]
  obtain ⟨i', s₁, s₂, e, hrow, he, rfl, hinv⟩ := exists_row_of_mem_beadSlots hend hb
  have h1 := countP_isLeg_eq_one hend hone hrow he
  exact ⟨hinv, fun s' => ⟨h1 s', (hcount s').trans (h1 s')⟩⟩

/-- Closing a bottom tangle multiplies the elements on its components from the left by the
balancing element, which sits at the closing minima. -/
theorem closure_eq {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] (R : A ⊗[k] A) (v : A)
    {T : List (List Elementary)} {m : ℕ} (hT : IsBottomTangle T m) :
    componentProducts k R v (closure T m) (fun i : Fin m => (T.length - 1, false, 2 * i.val + 1)) =
      PiTensorProduct.map (fun _ => LinearMap.mulLeft k (balancingElement k R v))
        (universalInvariant k R v T m) := by
  have htangle : tangleBeads T m = List.ofFn fun i : Fin m =>
      code T (orbit T (T.length - 1, false, 2 * i.val + 1)) := by
    rw [tangleBeads, ← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map]
    rfl
  rw [universalInvariant_of_isBottomTangle R v hT, htangle]
  refine BeadProduct.map_eq_map (M := PiTensorProduct k fun _ : Fin m => A) R _
    (fun i => code (closure T m) (orbit (closure T m) _)) _ (isNeg (closure T m))
    (fun i c s inv anti hb => countP_isLeg_of_isBottomTangle hT hb) LinearMap.id _ fun φ => ?_
  rw [PiTensorProduct.map_tprod, LinearMap.id_apply]
  refine congrArg _ (funext fun i => ?_)
  rw [code_closure hT i, List.map_cons, List.prod_cons]
  rfl

end Published3.Links.BeadDecoration
