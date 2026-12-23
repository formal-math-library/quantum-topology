/-
The products of the elements on the strands of a tangle diagram are products of beads.
-/
import Canon.Lemmas.Diagram.BottomLinkingSymm
import Canon.Lemmas.Links3.Hopf.BeadDecoration

/-!
# The elements on strands are beads

The universal invariant of a tangle is made from the products of the elements on its strands,
`Published3.strandProducts`.  For strands that pass each of their crossings once under and once over
these are the products of beads from which the universal invariant of bottom tangles is made.

* `Published3.Links.StrandProducts.strandProducts_eq`: the comparison.
* `Published3.Links.StrandProducts.strandProducts_eq_of_countP`: the comparison for strands that
  pass every strand of a diagram once.
* `Published3.Links.StrandProducts.strandProducts_eq_universalInvariant`,
  `Published3.Links.StrandProducts.strandProducts_closure`: the products for a bottom tangle and for
  its closure.
* `Published3.Links.StrandProducts.map_eq_map_of_mem_orbit`: a trace in every factor makes the
  starting points irrelevant.
-/

open TensorProduct Diagram Diagram.Sliced Hopf

namespace Published3.Links.StrandProducts

open BeadProduct BeadDecoration

section Beads

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The linear map `a ⊗ b ↦ a_p b_q` that puts two factors at two places. -/
noncomputable def place (k : Type*) {A : Type*} [CommRing k] [Ring A] [Algebra k A] {N : ℕ}
    (p q : Fin N) : A ⊗[k] A →ₗ[k] PiTensorProduct k (fun _ : Fin N => A) :=
  LinearMap.mul' k _ ∘ₗ TensorProduct.map
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p).toLinearMap
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) q).toLinearMap

variable (k) in
/-- The antipode on a strand that is directed upwards. -/
noncomputable def turn {A : Type*} [Ring A] [HopfAlgebra k A] (up : Bool) : A →ₗ[k] A :=
  if up then HopfAlgebra.antipode k else LinearMap.id

/-- The two-tensor `Z c` put at the passages `p` and `q` if these are the first and the second leg
of the crossing `c`. -/
noncomputable def factor (Z : ℕ × ℕ → A ⊗[k] A) {N : ℕ} (b : Fin N → List Bead) (p q : Fin N) :
    PiTensorProduct k (fun _ : Fin N => A) :=
  match b p, b q with
  | [Sum.inl (c, false, _, up)], [Sum.inl (c', true, _, up')] =>
    if c = c' then place k p q (TensorProduct.map (turn k up) (turn k up') (Z c)) else 1
  | _, _ => 1

/-- Whether the passage `p` is the first (`o = false`) or the second leg of the crossing `c`. -/
def IsLegAt {N : ℕ} (b : Fin N → List Bead) (c : ℕ × ℕ) (o : Bool) (p : Fin N) : Prop :=
  ∃ inv up, b p = [Sum.inl (c, o, inv, up)]

theorem factor_of_isLegAt (Z : ℕ × ℕ → A ⊗[k] A) {N : ℕ} {b : Fin N → List Bead} {p q : Fin N}
    {c : ℕ × ℕ} {inv up inv' up' : Bool} (hp : b p = [Sum.inl (c, false, inv, up)])
    (hq : b q = [Sum.inl (c, true, inv', up')]) :
    factor Z b p q = place k p q (TensorProduct.map (turn k up) (turn k up') (Z c)) := by
  simp [factor, hp, hq]

theorem factor_eq_one_or {N : ℕ} (b : Fin N → List Bead) (p q : Fin N) :
    (∀ Z : ℕ × ℕ → A ⊗[k] A, factor Z b p q = 1) ∨
      ∃ c, IsLegAt b c false p ∧ IsLegAt b c true q := by
  by_contra! h
  obtain ⟨⟨Z, hZ⟩, h⟩ := h
  refine hZ ?_
  rw [factor]
  split
  · rename_i c i up c' i' up' hp hq
    rw [if_neg]
    rintro rfl
    exact h c ⟨_, _, hp⟩ ⟨_, _, hq⟩
  · rfl

/-- The product of the two-tensors at the crossings is linear at each crossing with one leg of each
kind. -/
theorem exists_prod_factor_update (Z : ℕ × ℕ → A ⊗[k] A) {N : ℕ} {b : Fin N → List Bead}
    {c : ℕ × ℕ} (hc : ∀ o, ∃! p, IsLegAt b c o p) :
    ∃ L : A ⊗[k] A →ₗ[k] PiTensorProduct k (fun _ : Fin N => A), ∀ z,
      (List.ofFn fun p => (List.ofFn fun q => factor (Function.update Z c z) b p q).prod).prod =
        L z := by
  obtain ⟨p₀, ⟨inv, up, hp₀⟩, hp⟩ := hc false
  obtain ⟨q₀, ⟨inv', up', hq₀⟩, hq⟩ := hc true
  let L₀ : A ⊗[k] A →ₗ[k] PiTensorProduct k (fun _ : Fin N => A) :=
    place k p₀ q₀ ∘ₗ TensorProduct.map (turn k up) (turn k up')
  refine ⟨(MultilinearMap.mkPiAlgebraFin k N (PiTensorProduct k (fun _ : Fin N => A))).toLinearMap
    (fun p => (List.ofFn fun q => factor Z b p q).prod) p₀ ∘ₗ L₀, fun z => ?_⟩
  rw [LinearMap.comp_apply, MultilinearMap.toLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
  refine congrArg List.prod (congrArg List.ofFn (funext fun p => ?_))
  by_cases h : p = p₀
  · subst h
    rw [Function.update_self, prod_ofFn_eq _ q₀ fun q hqq => ?_, factor_of_isLegAt _ hp₀ hq₀,
      Function.update_self]
    · rfl
    · rcases factor_eq_one_or (k := k) (A := A) b p q with h1 | ⟨c', ⟨i, u, h1⟩, h2⟩
      · exact h1 _
      · obtain rfl : c' = c := by
          rw [hp₀] at h1
          simp at h1
          exact h1.1.symm
        exact absurd (hq q h2) hqq
  · rw [Function.update_of_ne h]
    refine congrArg List.prod (congrArg List.ofFn (funext fun q => ?_))
    rcases factor_eq_one_or (k := k) (A := A) b p q with h1 | ⟨c', ⟨i, u, h1⟩, ⟨i', u', h2⟩⟩
    · rw [h1, h1]
    · have hne : c' ≠ c := fun e => h (hp p ⟨i, u, e ▸ h1⟩)
      rw [factor_of_isLegAt _ h1 h2, factor_of_isLegAt _ h1 h2, Function.update_of_ne hne]

/-- The element of a leg when the crossing `c` carries the pure tensor of the pair `φ c`. -/
noncomputable def legValue (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    (φ : ℕ × ℕ → A × A) : List Bead → A
  | [Sum.inl (c, o, _, up)] => turn k up (if o then (φ c).2 else (φ c).1)
  | _ => 1

/-- When every crossing carries a pure tensor and has one leg of each kind, the product of the
two-tensors at the crossings is the pure tensor of the elements of the legs. -/
theorem prod_factor_tmul (φ : ℕ × ℕ → A × A) {N : ℕ} {b : Fin N → List Bead}
    (hc : ∀ c o p, IsLegAt b c o p → ∀ o', ∃! q, IsLegAt b c o' q) :
    (List.ofFn fun p => (List.ofFn fun q =>
      factor (k := k) (fun c => (φ c).1 ⊗ₜ (φ c).2) b p q).prod).prod =
      PiTensorProduct.tprod k fun r => legValue k φ (b r) := by
  classical
  let f : Fin N → Fin N → Fin N → A := fun p q =>
    if ∃ c, IsLegAt b c false p ∧ IsLegAt b c true q then
      Pi.mulSingle p (legValue k φ (b p)) * Pi.mulSingle q (legValue k φ (b q))
    else 1
  have hf : ∀ p q, factor (k := k) (fun c => (φ c).1 ⊗ₜ (φ c).2) b p q =
      PiTensorProduct.tprodMonoidHom k (f p q) := by
    intro p q
    by_cases h : ∃ c, IsLegAt b c false p ∧ IsLegAt b c true q
    · simp only [f, if_pos h]
      obtain ⟨c, ⟨i, u, hp⟩, ⟨i', u', hq⟩⟩ := h
      rw [factor_of_isLegAt _ hp hq, hp, hq, map_mul]
      simp [place, legValue]
    · simp only [f, if_neg h, map_one]
      exact ((factor_eq_one_or b p q).resolve_right h) _
  simp only [hf]
  have h1 : (List.ofFn fun p => (List.ofFn fun q =>
      PiTensorProduct.tprodMonoidHom k (f p q)).prod) =
      (List.ofFn fun p => (List.ofFn fun q => f p q).prod).map
        (PiTensorProduct.tprodMonoidHom k) := by
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun p => ?_)
    rw [Function.comp_apply, map_list_prod, List.map_ofFn]
    rfl
  rw [h1, ← map_list_prod, PiTensorProduct.tprodMonoidHom_apply]
  refine congrArg _ (funext fun r => ?_)
  change Pi.evalMonoidHom (fun _ : Fin N => A) r (List.ofFn _).prod = _
  rw [map_list_prod, List.map_ofFn]
  have h2 : (Pi.evalMonoidHom (fun _ : Fin N => A) r ∘ fun p => (List.ofFn fun q => f p q).prod) =
      fun p => (List.ofFn fun q => f p q r).prod := by
    funext p
    rw [Function.comp_apply, map_list_prod, List.map_ofFn]
    rfl
  rw [h2]
  -- a factor that is not `1` at the place `r` belongs to the crossing of `r`
  have hother : ∀ p q, f p q r ≠ 1 → ∃ c, IsLegAt b c false p ∧ IsLegAt b c true q ∧
      (p = r ∨ q = r) := by
    intro p q hne
    by_cases h : ∃ c, IsLegAt b c false p ∧ IsLegAt b c true q
    · obtain ⟨c, hp, hq⟩ := h
      refine ⟨c, hp, hq, ?_⟩
      by_contra! hr
      refine hne ?_
      simp only [f]
      split_ifs
      · simp [Pi.mulSingle_eq_of_ne hr.1.symm, Pi.mulSingle_eq_of_ne hr.2.symm]
      · rfl
    · exact absurd (by simp only [f]; rw [if_neg h]; rfl) hne
  have hkey : ∀ {c o inv up}, b r = [Sum.inl (c, o, inv, up)] →
      (List.ofFn fun p => (List.ofFn fun q => f p q r).prod).prod = legValue k φ (b r) := by
    intro c o inv up hr
    have hleg : IsLegAt b c o r := ⟨_, _, hr⟩
    obtain ⟨p₀, hp₀, hp⟩ := hc c o r hleg false
    obtain ⟨q₀, hq₀, hq⟩ := hc c o r hleg true
    have hpq : ∀ p q, f p q r ≠ 1 → p = p₀ ∧ q = q₀ := by
      intro p q hne
      obtain ⟨c', hp', hq', hor⟩ := hother p q hne
      obtain rfl : c' = c := by
        rcases hor with rfl | rfl
        · obtain ⟨i, u, h⟩ := hp'
          rw [hr] at h
          simp at h
          exact h.1.symm
        · obtain ⟨i, u, h⟩ := hq'
          rw [hr] at h
          simp at h
          exact h.1.symm
      exact ⟨hp p hp', hq q hq'⟩
    rw [prod_ofFn_eq _ p₀ fun p hpp => List.prod_eq_one fun x hx => ?_,
      prod_ofFn_eq _ q₀ fun q hqq => by
        by_contra hne
        exact hqq (hpq _ _ hne).2]
    · have hne : p₀ ≠ q₀ := by
        rintro rfl
        obtain ⟨_, _, h₁⟩ := hp₀
        obtain ⟨_, _, h₂⟩ := hq₀
        rw [h₁] at h₂
        simp at h₂
      simp only [f, if_pos (⟨c, hp₀, hq₀⟩ : ∃ c, IsLegAt b c false p₀ ∧ IsLegAt b c true q₀)]
      cases o
      · obtain rfl := hp r hleg
        simp [Pi.mulSingle_eq_of_ne hne]
      · obtain rfl := hq r hleg
        simp [Pi.mulSingle_eq_of_ne hne.symm]
    · obtain ⟨q, rfl⟩ := List.mem_ofFn.1 hx
      by_contra hne
      exact hpp (hpq _ _ hne).1
  by_cases hr : ∃ c o, IsLegAt b c o r
  · obtain ⟨c, o, i, u, h⟩ := hr
    exact hkey h
  · have h3 : legValue k φ (b r) = 1 := by
      rcases h : b r with _ | ⟨⟨c, o, i, u⟩ | x, _ | ⟨y, l⟩⟩
      · rfl
      · exact absurd ⟨c, o, i, u, h⟩ hr
      · rfl
      · rfl
      · rfl
    rw [h3]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hx
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨q, rfl⟩ := List.mem_ofFn.1 hx
    by_contra hne
    obtain ⟨c, hp, hq, rfl | rfl⟩ := hother p q hne
    · exact hr ⟨c, false, hp⟩
    · exact hr ⟨c, true, hq⟩

end Beads

section Strands

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- A passage has at most one bead. -/
theorem tangleBeadAt_eq_nil_or (w : List (List Elementary)) (e : ℕ × Bool × ℕ) :
    tangleBeadAt w e = [] ∨ ∃ x, tangleBeadAt w e = [x] := by
  rw [tangleBeadAt]
  split
  exacts [Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inl rfl]

/-- The piece of an end stands at its place in its row. -/
theorem getElem?_bind_of_pieceAt {w : List (List Elementary)} {e : ℕ × Bool × ℕ} {i a : ℕ}
    {piece : Elementary} (h : pieceAt w e = some (i, piece, a)) :
    (w[e.1]?.bind fun s => s[i]?) = some piece := by
  have h1 := simplePiece_getElem? h
  rw [layer, List.getD_eq_getElem?_getD] at h1
  rcases h2 : w[e.1]? with _ | s
  · simp [h2] at h1
  · simpa [h2] using h1

/-- A leg tells whether its crossing is a `crossNeg`. -/
theorem eq_isNeg_of_mem {w : List (List Elementary)} {e : ℕ × Bool × ℕ} {c : ℕ × ℕ}
    {o inv up : Bool} (h : Sum.inl (c, o, inv, up) ∈ tangleBeadAt w e) : inv = isNeg w c := by
  rw [tangleBeadAt] at h
  split at h
  all_goals simp at h
  all_goals
    rename_i h'
    rw [h.1, h.2.2.1, isNeg, getElem?_bind_of_pieceAt h']
    rfl

/-- The beads of a passage through a crossing and of one through another piece. -/
private theorem tangleBeadAt_of_isCross {w : List (List Elementary)} {e : ℕ × Bool × ℕ} {i a : ℕ}
    {x : Elementary} (h : pieceAt w e = some (i, x, a)) :
    (x.isCross = true → tangleBeadAt w e = [Sum.inl ((e.1, i), x.over (e.2.1, a),
      decide (x = Elementary.crossNeg), !e.2.1)]) ∧
      (x.isCross = false → ∀ c o inv up, tangleBeadAt w e ≠ [Sum.inl (c, o, inv, up)]) := by
  cases x <;> rcases a with _ | a <;> simp [tangleBeadAt, h, Elementary.isCross]

/-- The elements on two passages are those of the beads of a crossing. -/
theorem place_passageCrossingBeads (R : A ⊗[k] A) (w : List (List Elementary)) {N : ℕ}
    (e : Fin N → ℕ × Bool × ℕ) (p q : Fin N) :
    place k p q (passageCrossingBeads k R w (e p) (e q)) =
      factor (fun c => if isNeg w c then Ring.inverse R else R) (fun p => tangleBeadAt w (e p))
        p q := by
  have hone : place k p q (1 : A ⊗[k] A) = 1 := by
    simp [place, Algebra.TensorProduct.one_def]
    rfl
  rw [passageCrossingBeads, factor]
  rcases hp : pieceAt w (e p) with _ | ⟨i, x, a⟩
  · simp [tangleBeadAt, hp, hone]
  rcases hq : pieceAt w (e q) with _ | ⟨j, y, b⟩
  · simp [tangleBeadAt, hq, hone]
  have hx := getElem?_bind_of_pieceAt hp
  have hy := getElem?_bind_of_pieceAt hq
  simp only
  rcases hxc : x.isCross with _ | _
  · rw [if_neg, hone]
    · split
      · rename_i h _
        exact absurd h ((tangleBeadAt_of_isCross hp).2 hxc _ _ _ _)
      · rfl
    · rintro ⟨h1, -, h2⟩
      cases x <;> simp [Elementary.isCross, Elementary.over] at hxc h2
  rw [(tangleBeadAt_of_isCross hp).1 hxc]
  by_cases hc : ((e p).1, i) = ((e q).1, j)
  · have hxy : x = y := by
      rw [← (Prod.mk.inj hc).1, ← (Prod.mk.inj hc).2, hx] at hy
      exact Option.some.inj hy
    subst hxy
    rw [(tangleBeadAt_of_isCross hq).1 hxc]
    rcases x.over ((e p).2.1, a) with _ | _ <;> rcases x.over ((e q).2.1, b) with _ | _
    · simp [hone]
    · have hneg : isNeg w ((e p).1, i) = !decide (x = Elementary.crossPos) := by
        rw [isNeg, hx]
        cases x <;> simp [Elementary.isCross] at hxc <;> rfl
      simp only [hc, Bool.false_eq_true, not_false_eq_true, and_self, if_true]
      rw [← hc, hneg]
      cases x <;> simp [Elementary.isCross] at hxc <;> rfl
    · simp [hone]
    · simp [hone]
  · rw [if_neg fun h => hc h.1, hone]
    split
    · rename_i h1 h2
      rcases hyc : y.isCross with _ | _
      · exact absurd h2 ((tangleBeadAt_of_isCross hq).2 hyc _ _ _ _)
      · rw [(tangleBeadAt_of_isCross hq).1 hyc] at h2
        simp only [List.cons.injEq, Sum.inl.injEq, Prod.mk.injEq, and_true] at h1 h2
        rw [if_neg]
        rintro rfl
        exact hc (h1.1.trans h2.1.symm)
    · rfl

/-- The elements at the extrema and at the legs of the crossings are the values of the beads. -/
theorem legValue_mul_passageExtremumBead (R : A ⊗[k] A) (v : A) (φ : ℕ × ℕ → A × A)
    (w : List (List Elementary)) (e : ℕ × Bool × ℕ) :
    legValue k φ (tangleBeadAt w e) * passageExtremumBead k R v w e = ((tangleBeadAt w e).map
      (value k (balancingElement k R v) (Ring.inverse (balancingElement k R v)) φ)).prod := by
  rw [passageExtremumBead, tangleBeadAt]
  rcases pieceAt w e with _ | ⟨i, x, a⟩
  · simp [legValue]
  · cases x <;> rcases a with _ | a <;> rcases e.2.1 with _ | _ <;>
      simp [legValue, value, rawValue, extremumBead, turn]

/-- The beads of the passages of strands. -/
def passageBeads (w : List (List Elementary)) {n : ℕ} (start : Fin n → ℕ × Bool × ℕ)
    (p : Fin (strandPassages w start).length) : List Bead :=
  tangleBeadAt w (strandPassages w start)[p].2

/-- The products along the strands, with the two-tensor `Z c` at the crossing `c`. -/
noncomputable def productsWith (R : A ⊗[k] A) (v : A) (w : List (List Elementary)) {n : ℕ}
    (start : Fin n → ℕ × Bool × ℕ) (Z : ℕ × ℕ → A ⊗[k] A) :
    PiTensorProduct k (fun _ : Fin n => A) :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebraFin k (strandPassages w start).length
      (PiTensorProduct k fun _ : Fin n => A)).compLinearMap fun p =>
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A)
          (strandPassages w start)[p].1).toLinearMap)
    ((List.ofFn fun p => (List.ofFn fun q => factor Z (passageBeads w start) p q).prod).prod *
        PiTensorProduct.tprod k fun p => passageExtremumBead k R v w (strandPassages w start)[p].2)

/-- The universal invariant puts `R` or its inverse at every crossing. -/
theorem strandProducts_eq_productsWith (R : A ⊗[k] A) (v : A) (w : List (List Elementary)) {n : ℕ}
    (start : Fin n → ℕ × Bool × ℕ) :
    strandProducts k R v w start =
      productsWith R v w start fun c => if isNeg w c then Ring.inverse R else R := by
  refine congrArg (fun X => PiTensorProduct.lift _ (X * _)) (congrArg List.prod
    (congrArg List.ofFn (funext fun p => congrArg List.prod (congrArg List.ofFn
      (funext fun q => ?_)))))
  exact place_passageCrossingBeads R w (fun p => (strandPassages w start)[p].2) p q

/-- The product of the beads at a list of ends, in the order opposite to that of the list. -/
private theorem prod_code {M : Type*} [Monoid M] (f : Bead → M) (w : List (List Elementary))
    (o : List (ℕ × Bool × ℕ)) :
    ((code w o).map f).prod = (o.reverse.map fun e => ((tangleBeadAt w e).map f).prod).prod := by
  rw [code]
  induction o with
  | nil => rfl
  | cons e o ih =>
    rw [List.flatMap_cons, List.reverse_append, List.map_append, List.prod_append, ih,
      List.reverse_cons, List.map_append, List.prod_append]
    congr 1
    rcases tangleBeadAt_eq_nil_or w e with h | ⟨x, h⟩ <;> simp [h]

/-- When every crossing carries a pure tensor and has one leg of each kind, the products along the
strands are those of the values of the beads. -/
theorem productsWith_tmul (R : A ⊗[k] A) (v : A) (w : List (List Elementary)) {n : ℕ}
    (start : Fin n → ℕ × Bool × ℕ) (φ : ℕ × ℕ → A × A)
    (hc : ∀ c o p, IsLegAt (passageBeads w start) c o p →
      ∀ o', ∃! q, IsLegAt (passageBeads w start) c o' q) :
    productsWith R v w start (fun c => (φ c).1 ⊗ₜ (φ c).2) = PiTensorProduct.tprod k fun i =>
      ((code w (orbit w (start i))).map
        (value k (balancingElement k R v) (Ring.inverse (balancingElement k R v)) φ)).prod := by
  simp only [prod_code, productsWith, prod_factor_tmul φ hc, PiTensorProduct.tprod_mul_tprod]
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, ← prod_single]
  have h : ∀ (s : List (Fin n × ℕ × Bool × ℕ)) (a : Fin s.length → A)
      (f : ℕ × Bool × ℕ → A), (∀ p, a p = f s[p].2) → (List.ofFn fun p =>
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) s[p].1).toLinearMap (a p)) =
      s.map fun x => PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) x.1 (f x.2) :=
    fun s a f h => List.ext_getElem (by simp) fun j h₁ h₂ => by simp [h]
  refine (congrArg List.prod (h _ _ (fun e => ((tangleBeadAt w e).map (value k
    (balancingElement k R v) (Ring.inverse (balancingElement k R v)) φ)).prod) fun p =>
      legValue_mul_passageExtremumBead R v φ w (strandPassages w start)[p].2)).trans ?_
  rw [strandPassages, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map,
    List.ofFn_eq_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  simp [List.map_map, Function.comp_def]

/-- The slots of the beads, passage after passage. -/
theorem beadSlots_eq (w : List (List Elementary)) {n : ℕ} (start : Fin n → ℕ × Bool × ℕ) :
    beadSlots (List.ofFn fun i => code w (orbit w (start i))) =
      (strandPassages w start).flatMap fun x =>
        (tangleBeadAt w x.2).map fun b => ((x.1 : ℕ), b) := by
  have h1 : ∀ o : List (ℕ × Bool × ℕ), code w o = o.reverse.flatMap (tangleBeadAt w) := by
    intro o
    rw [code]
    induction o with
    | nil => rfl
    | cons e o ih =>
      rw [List.flatMap_cons, List.reverse_append, ih, List.reverse_cons, List.flatMap_append]
      rcases tangleBeadAt_eq_nil_or w e with h | ⟨x, h⟩ <;> simp [h]
  rw [beadSlots, strandPassages, List.flatMap_assoc, List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.ext_getElem (by simp) fun j h₁ h₂ => ?_)
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, List.getElem_finRange, h1,
    List.map_flatMap, List.flatMap_map, zero_add]
  rfl

/-- A leg that is counted once belongs to one passage. -/
theorem existsUnique_isLegAt {w : List (List Elementary)} {n : ℕ} {start : Fin n → ℕ × Bool × ℕ}
    {c : ℕ × ℕ} {o : Bool}
    (h : (beadSlots (List.ofFn fun i => code w (orbit w (start i)))).countP (isLeg c o) = 1) :
    ∃! p, IsLegAt (passageBeads w start) c o p := by
  let P : Fin n × ℕ × Bool × ℕ → Bool := fun x =>
    (tangleBeadAt w x.2).any fun b => isLeg c o (0, b)
  have h1 : (strandPassages w start).countP P = 1 := by
    rw [← h, beadSlots_eq, List.countP_flatMap]
    generalize strandPassages w start = s
    induction s with
    | nil => rfl
    | cons x s ih =>
      rw [List.countP_cons, ih, List.map_cons, List.sum_cons, add_comm]
      congr 1
      rcases tangleBeadAt_eq_nil_or w x.2 with h | ⟨b, h⟩
      · simp [P, h]
      · rcases b with ⟨c', o', inv, up⟩ | b <;> simp [P, h, isLeg, List.countP_cons]
  have h2 : ∀ x, (∃ inv up, tangleBeadAt w x.2 = [Sum.inl (c, o, inv, up)]) ↔ P x = true := by
    intro x
    rcases tangleBeadAt_eq_nil_or w x.2 with h | ⟨b, h⟩
    · simp [P, h]
    · rcases b with ⟨c', o', inv, up⟩ | b <;> simp [P, h, isLeg]
  obtain ⟨x, hx, hP⟩ := List.countP_pos_iff.1 (h1 ▸ Nat.one_pos)
  obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 hx
  refine ⟨⟨p, hp⟩, (h2 _).2 hP, fun q hq => Fin.ext ?_⟩
  exact index_unique h1 q.isLt hp ((h2 _).1 hq) hP

/-- A leg of a passage is among the slots. -/
private theorem exists_mem_beadSlots {w : List (List Elementary)} {n : ℕ}
    {start : Fin n → ℕ × Bool × ℕ} {c : ℕ × ℕ} {o : Bool} {p : Fin (strandPassages w start).length}
    (h : IsLegAt (passageBeads w start) c o p) : ∃ i inv anti,
      (i, Sum.inl (c, o, inv, anti)) ∈
        beadSlots (List.ofFn fun i => code w (orbit w (start i))) := by
  obtain ⟨inv, up, hp⟩ := h
  refine ⟨((strandPassages w start)[p].1 : ℕ), inv, up, ?_⟩
  rw [beadSlots_eq]
  have hp' : tangleBeadAt w (strandPassages w start)[(p : ℕ)].2 = _ := hp
  exact List.mem_flatMap.2 ⟨_, List.getElem_mem p.isLt, List.mem_map.2 ⟨_, by
    rw [hp']
    exact List.mem_singleton_self _, rfl⟩⟩

/-- **The products of the elements on the strands are products of beads**, for strands that pass
every crossing that they meet once under and once over. -/
theorem strandProducts_eq (R : A ⊗[k] A) (v : A) {w : List (List Elementary)} {n : ℕ}
    {start : Fin n → ℕ × Bool × ℕ}
    (h : ∀ x ∈ beadSlots (List.ofFn fun i => code w (orbit w (start i))), x.2.isLeft = true →
      ∀ s, (beadSlots (List.ofFn fun i => code w (orbit w (start i)))).countP
        (isLeg (keyOf (some x)) s) = 1) :
    strandProducts k R v w start = componentProducts k R v w start := by
  obtain ⟨K, hK⟩ := exists_finset_crossings
    (beadSlots (List.ofFn fun i => code w (orbit w (start i))))
  let Z : ℕ × ℕ → A ⊗[k] A := fun c =>
    if c ∈ K then if isNeg w c then Ring.inverse R else R else 0 ⊗ₜ 0
  have h1 : strandProducts k R v w start = productsWith R v w start Z := by
    rw [strandProducts_eq_productsWith]
    refine congrArg (fun X => PiTensorProduct.lift _ (X * _)) (congrArg List.prod
      (congrArg List.ofFn (funext fun p => congrArg List.prod (congrArg List.ofFn
        (funext fun q => ?_)))))
    rcases factor_eq_one_or (k := k) (A := A) (passageBeads w start) p q with h1 | ⟨c, hp, hq⟩
    · rw [h1, h1]
    · obtain ⟨i, inv, anti, hb⟩ := exists_mem_beadSlots hp
      obtain ⟨_, _, hp⟩ := hp
      obtain ⟨_, _, hq⟩ := hq
      rw [factor_of_isLegAt _ hp hq, factor_of_isLegAt _ hp hq]
      simp only [Z, if_pos ((hK c).2 ⟨i, _, inv, anti, hb⟩)]
  have h2 : componentProducts k R v w start = total n Z (balancingElement k R v)
      (Ring.inverse (balancingElement k R v))
        (beadSlots (List.ofFn fun i => code w (orbit w (start i)))) := by
    refine beadProduct_eq_total R _ n _ Z fun i c s inv anti hb => ?_
    simp only [Z, if_pos ((hK c).2 ⟨i, s, inv, anti, hb⟩)]
    rw [beadSlots_eq] at hb
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 hb
    obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hx
    obtain rfl := (Prod.mk.inj hxy).2
    rw [eq_isNeg_of_mem hy]
  rw [h1, h2]
  have hone : ∀ c ∈ K, ∀ s, (beadSlots (List.ofFn fun i =>
      code w (orbit w (start i)))).countP (isLeg c s) = 1 := fun c hc => by
    obtain ⟨i, s, inv, anti, hb⟩ := (hK c).1 hc
    exact h _ hb rfl
  refine eq_of_pure (F := productsWith R v w start) (F' := fun Z => total n Z _ _ _) K
    (fun c hc Z => ?_) (fun c hc Z => exists_total_update_eq n Z _ _ (hone c hc)) (fun φ => ?_) Z
    fun c hc => ⟨0, 0, if_neg hc⟩
  · obtain ⟨L, hL⟩ := exists_prod_factor_update (k := k) (A := A) Z fun o =>
      existsUnique_isLegAt (hone c hc o)
    obtain ⟨M, T, hMT⟩ : ∃ (M : PiTensorProduct k (fun _ : Fin (strandPassages w start).length => A)
        →ₗ[k] PiTensorProduct k fun _ : Fin n => A) (T : _), ∀ Z, productsWith R v w start Z =
          M ((List.ofFn fun p => (List.ofFn fun q =>
            factor Z (passageBeads w start) p q).prod).prod * T) := ⟨_, _, fun _ => rfl⟩
    exact ⟨M ∘ₗ LinearMap.mulRight k T ∘ₗ L, fun z => by
      rw [hMT, hL, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulRight_apply]⟩
  · refine (productsWith_tmul R v w start φ fun c o p hp o' => ?_).trans
      (total_tmul _ _ φ _ fun i c s inv anti hb => h _ hb rfl).symm
    obtain ⟨i, inv, anti, hb⟩ := exists_mem_beadSlots hp
    exact existsUnique_isLegAt (h _ hb rfl o')

/-- The products of the elements are products of beads for strands that pass every strand of the
pieces of a diagram once. -/
theorem strandProducts_eq_of_countP (R : A ⊗[k] A) (v : A) {w : List (List Elementary)} {n : ℕ}
    {start : Fin n → ℕ × Bool × ℕ} (ho : ∀ i, ∀ x ∈ orbit w (start i), IsEnd w x)
    (hone : ∀ y, IsEnd w y → (List.ofFn fun i => orbit w (start i)).flatten.countP
      (fun x => decide (x = y ∨ x = Sliced.exit w y)) = 1) :
    strandProducts k R v w start = componentProducts k R v w start := by
  refine strandProducts_eq R v fun x hx hleft => ?_
  obtain ⟨j, ⟨c, s, inv, anti⟩ | b⟩ := x
  · obtain ⟨i, s₁, s₂, e, hrow, he, rfl, -⟩ := exists_row_of_mem_beadSlots ho hx
    exact countP_isLeg_eq_one ho hone hrow he
  · simp at hleft

/-- The products of the elements from the slots of the beads of a diagram. -/
theorem strandProducts_eq_of_slots (R : A ⊗[k] A) (v : A) {w : List (List Elementary)} {n : ℕ}
    {start : Fin n → ℕ × Bool × ℕ} {slots : List (ℕ × Bead)}
    (hslots : beadSlots (List.ofFn fun i =>
      ((orbit w (start i)).flatMap (tangleBeadAt w)).reverse) = slots)
    (h : ∀ x ∈ slots, x.2.isLeft = true → ∀ s, slots.countP (isLeg (keyOf (some x)) s) = 1) :
    strandProducts k R v w start =
      PiTensorProduct.lift (beadMul k (HopfAlgebra.antipode k) n slots.length slots)
        (List.ofFn (slotElement k R (Ring.inverse R) (balancingElement k R v)
          (Ring.inverse (balancingElement k R v)) slots.length slots)).prod := by
  subst hslots
  exact strandProducts_eq R v h

/-- For a bottom tangle whose components are entered at their right end points, the products of the
elements on the components form the universal invariant of the bottom tangle. -/
theorem strandProducts_eq_universalInvariant (R : A ⊗[k] A) (v : A) {w : List (List Elementary)}
    {n : ℕ} (hw : IsBottomTangle w n) :
    strandProducts k R v w (fun i : Fin n => (w.length - 1, false, 2 * i.val + 1)) =
      universalInvariant k R v w n := by
  rw [universalInvariant_of_isBottomTangle R v hw, tangleBeads, ← List.map_coe_finRange_eq_range,
    List.map_map, ← List.ofFn_eq_map]
  refine strandProducts_eq R v fun x hx hleft s => ?_
  obtain ⟨j, ⟨c, s, inv, anti⟩ | b⟩ := x
  · exact ((countP_isLeg_of_isBottomTangle hw (List.mem_append_right _ hx)).2 _).2
  · simp at hleft

/-- Closing a bottom tangle multiplies the products of the elements on its components from the left
by the balancing element, which sits at the closing minima. -/
theorem strandProducts_closure (R : A ⊗[k] A) (v : A) {w : List (List Elementary)} {n : ℕ}
    (hw : IsBottomTangle w n) :
    strandProducts k R v (closure w n) (fun i : Fin n => (w.length - 1, false, 2 * i.val + 1)) =
      PiTensorProduct.map (fun _ => LinearMap.mulLeft k (balancingElement k R v))
        (universalInvariant k R v w n) := by
  rw [← closure_eq R v hw]
  refine strandProducts_eq R v fun x hx hleft s => ?_
  obtain ⟨j, ⟨c, s, inv, anti⟩ | b⟩ := x
  · exact ((countP_isLeg_of_isBottomTangle hw (List.mem_append_left _ hx)).2 _).1
  · simp at hleft

/-- In a link diagram with one starting point on each component, a linear map that is a trace in
every factor takes the same value on the products along the components for all starting points on
the same components. -/
theorem map_eq_map_of_mem_orbit {M : Type*} [AddCommGroup M] [Module k M] (R : A ⊗[k] A) (v : A)
    {w : List (List Elementary)} {n : ℕ} {g g' : Fin n → ℕ × Bool × ℕ}
    (hg : Hennings.closureBracket.IsBasePoints w (List.ofFn g)) (hg' : ∀ i, g' i ∈ orbit w (g i))
    (t : A →ₗ[k] M) (ht : ∀ x y, t (x * y) = t (y * x)) :
    PiTensorProduct.map (fun _ => t) (strandProducts k R v w g') =
      PiTensorProduct.map (fun _ => t) (strandProducts k R v w g) := by
  obtain ⟨ho', hone'⟩ := countP_of_mem_orbit hg hg'
  obtain ⟨ho, hone⟩ := countP_of_mem_orbit hg fun i =>
    ((hg.isEnd (List.mem_ofFn.2 ⟨i, rfl⟩)).orbit_closed hg.1).2.2.2.2
  rw [strandProducts_eq_of_countP R v ho' hone', strandProducts_eq_of_countP R v ho hone]
  exact BeadDecoration.map_eq_map_of_mem_orbit R v hg hg' t ht

end Strands

end Published3.Links.StrandProducts
