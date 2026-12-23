/-
Crossings next to the ray in lanes: they leave the top annular degree alone.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.StrandCode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic

/-!
# Crossings in lanes next to the ray

Let the strand code `S'` arise from `S` by crossings that the strands pass after their meetings
with the ray, every segment between them keeping one of `n` lanes, while the oriented smoothing
of such a crossing keeps every lane.  In a state that smooths one of these crossings the other way
two meetings share a circle, so it carries no generator of annular degree `n`; in the other states
the circles are those of `S`.  Hence the two codes have the same complex in degree `n`.

## Main results

* `FloerLinks.GrigsbyNi.Seam.Lanes`: the hypotheses.
* `FloerLinks.GrigsbyNi.Seam.Lanes.topDim_eq`: the equality of the top dimensions.
-/

open KhovanovB KhovanovB.CircleWeight Function

noncomputable section

namespace FloerLinks.GrigsbyNi.Seam

open StrandCode

variable {n m M : ℕ}

/-- A node of the smaller code among the nodes of the larger one. -/
def emb : Node n m → Node n (m + M) := Sum.map id (Prod.map (Fin.castAdd M) id)

/-- A node of the larger code on the smaller one: a passage at an added crossing goes to the
meeting of its lane. -/
def proj (lane : Fin M × Bool → Fin n) : Node n (m + M) → Node n m :=
  Sum.elim Sum.inl fun q => Fin.addCases (fun c => Sum.inr (c, q.2))
    (fun e => Sum.inl (lane (e, q.2))) q.1

/-- The added crossings lie in lanes. -/
structure Lanes (S : StrandCode n m) (S' : StrandCode n (m + M)) where
  /-- The lane of the segment that leaves an added crossing. -/
  lane : Fin M × Bool → Fin n
  /-- The order of the added crossings along the lanes. -/
  height : Fin M → ℝ
  lane_ne : ∀ e, lane (e, true) ≠ lane (e, false)
  oriented_old : ∀ c, S'.oriented (Fin.castAdd M c) = S.oriented c
  succ_new : ∀ y e b, S'.succ y = Sum.inr (Fin.natAdd m e, b) →
    proj lane y = Sum.inl (lane (e, !b))
  succ_old : ∀ y z, S'.succ y = emb z → S.succ (proj lane y) = z
  height_lt : ∀ e b e' b',
    S'.succ (Sum.inr (Fin.natAdd m e', b')) = Sum.inr (Fin.natAdd m e, b) → height e' < height e

namespace Lanes

variable {S : StrandCode n m} {S' : StrandCode n (m + M)} (L : Lanes S S')

/-- An old node projects to itself. -/
theorem proj_emb (z : Node n m) : proj L.lane (emb z) = z := by
  rcases z with j | ⟨c, b⟩ <;> simp [proj, emb]

/-- A new node projects to the slot of its lane. -/
theorem proj_new (e : Fin M) (b : Bool) :
    proj L.lane (Sum.inr (Fin.natAdd m e, b) : Node n (m + M)) = Sum.inl (L.lane (e, b)) := by
  simp [proj]

/-- The state of the larger code that smooths every added crossing along the strands. -/
def ext (S' : StrandCode n (m + M)) (s : Fin m → Bool) : Fin (m + M) → Bool :=
  Fin.addCases s fun e => S'.oriented (Fin.natAdd m e)

/-- The added crossings below a height are smoothed along the strands. -/
def OrientedBelow (s' : Fin (m + M) → Bool) (h : ℝ) : Prop :=
  ∀ e, L.height e < h → s' (Fin.natAdd m e) = S'.oriented (Fin.natAdd m e)

/-- **A segment that enters an added crossing comes from the meeting of its lane**, if all added
crossings below are smoothed along the strands. -/
theorem rel_inSeg_new (s' : Fin (m + M) → Bool) : ∀ e b, L.OrientedBelow s' (L.height e) →
    S'.Rel s' (S'.inSeg (Sum.inr (Fin.natAdd m e, b))) (Sum.inl (L.lane (e, !b))) := by
  classical
  suffices h : ∀ k e b, (Finset.univ.filter fun e' => L.height e' < L.height e).card = k →
      L.OrientedBelow s' (L.height e) →
        S'.Rel s' (S'.inSeg (Sum.inr (Fin.natAdd m e, b))) (Sum.inl (L.lane (e, !b))) from
    fun e b => h _ e b rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro e b hk hor
    have hy : S'.succ (S'.inSeg (Sum.inr (Fin.natAdd m e, b))) = Sum.inr (Fin.natAdd m e, b) :=
      S'.succ_inSeg _
    generalize hye : S'.inSeg (Sum.inr (Fin.natAdd m e, b)) = y at hy ⊢
    have hp := L.succ_new y e b hy
    rcases y with j | ⟨c', b'⟩
    · obtain rfl : j = L.lane (e, !b) := Sum.inl_injective hp
      exact Relation.EqvGen.refl _
    · revert hy hp hye
      induction c' using Fin.addCases with
      | left c => intro _ _ hp; simp [proj] at hp
      | right e' =>
        intro hye hy hp
        rw [L.proj_new, Sum.inl.injEq] at hp
        have hlt := L.height_lt e b e' b' hy
        have hsub : (Finset.univ.filter fun x => L.height x < L.height e').card < k := by
          rw [← hk]
          refine Finset.card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            linarith
          · have := h (Finset.mem_filter.2 ⟨Finset.mem_univ e', hlt⟩)
            simp at this
        have hrec := ih _ hsub e' (!b') rfl fun x hx => hor x (hx.trans hlt)
        rw [Bool.not_not, hp] at hrec
        have hst := Link.straight (S := S') (s := s') (Fin.natAdd m e') (!b') (hor e' hlt)
        rw [Bool.not_not] at hst
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hst))
          hrec

include L in
/-- **A state that smooths an added crossing the other way has two meetings on one circle.** -/
theorem not_injective_of_turned (s' : Fin (m + M) → Bool) {e : Fin M}
    (he : s' (Fin.natAdd m e) ≠ S'.oriented (Fin.natAdd m e)) :
    ¬ Injective fun j : Fin n => S'.circ s' (Sum.inl j) := by
  classical
  obtain ⟨e₀, he₀, hmin⟩ := (Finset.univ.filter fun e =>
    s' (Fin.natAdd m e) ≠ S'.oriented (Fin.natAdd m e)).exists_min_image L.height
      ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
  rw [Finset.mem_filter] at he₀
  have hor : L.OrientedBelow s' (L.height e₀) := fun x hx => by
    by_contra hne
    have := hmin x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
    linarith
  intro hinj
  refine L.lane_ne e₀ (hinj ?_).symm
  rw [S'.circ_eq_iff]
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (L.rel_inSeg_new s' e₀ true hor))
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Link.turnedIn _ he₀.2))
      (L.rel_inSeg_new s' e₀ false hor))

/-- Every segment lies with the copy of its image in a state that smooths along the strands. -/
theorem rel_emb_proj (s : Fin m → Bool) (y : Node n (m + M)) :
    S'.Rel (ext S' s) y (emb (proj L.lane y)) := by
  rcases y with j | ⟨c, b⟩
  · exact Relation.EqvGen.refl _
  · induction c using Fin.addCases with
    | left c => simp only [proj, emb, Sum.elim_inr, Fin.addCases_left]; exact Relation.EqvGen.refl _
    | right e =>
      rw [L.proj_new]
      have hst := Link.straight (S := S') (s := ext S' s) (Fin.natAdd m e) (!b) (by simp [ext])
      rw [Bool.not_not] at hst
      have h := L.rel_inSeg_new (ext S' s) e (!b) fun x _ => by simp [ext]
      rw [Bool.not_not] at h
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hst)) h

/-- The segment that ends at an old node goes to the segment of the smaller code ending there. -/
theorem proj_inSeg_emb (z : Node n m) : proj L.lane (S'.inSeg (emb z)) = S.inSeg z :=
  (S.succ.eq_symm_apply).2 (L.succ_old _ z (S'.succ_inSeg _))

/-- Joined segments have joined images. -/
theorem rel_proj {s : Fin m → Bool} {y y' : Node n (m + M)} (h : S'.Rel (ext S' s) y y') :
    S.Rel s (proj L.lane y) (proj L.lane y') := by
  induction h with
  | rel a b hab =>
    cases hab with
    | hit j =>
      rw [show (Sum.inl j : Node n (m + M)) = emb (Sum.inl j : Node n m) from rfl, L.proj_inSeg_emb,
        L.proj_emb]
      exact Relation.EqvGen.rel _ _ (Link.hit j)
    | straight c b h =>
      induction c using Fin.addCases with
      | left c =>
        rw [show (Sum.inr (Fin.castAdd M c, b) : Node n (m + M)) = emb (Sum.inr (c, b) : Node n m)
            from rfl,
          show (Sum.inr (Fin.castAdd M c, !b) : Node n (m + M)) = emb (Sum.inr (c, !b) : Node n m)
            from rfl, L.proj_inSeg_emb, L.proj_emb]
        exact Relation.EqvGen.rel _ _ (Link.straight c b (by simpa [ext, L.oriented_old] using h))
      | right e =>
        rw [L.proj_new, L.succ_new _ e b (S'.succ_inSeg _)]
        exact Relation.EqvGen.refl _
    | turnedIn c h =>
      induction c using Fin.addCases with
      | left c =>
        rw [show (Sum.inr (Fin.castAdd M c, true) : Node n (m + M)) =
            emb (Sum.inr (c, true) : Node n m) from rfl,
          show (Sum.inr (Fin.castAdd M c, false) : Node n (m + M)) =
            emb (Sum.inr (c, false) : Node n m) from rfl, L.proj_inSeg_emb, L.proj_inSeg_emb]
        exact Relation.EqvGen.rel _ _ (Link.turnedIn c (by simpa [ext, L.oriented_old] using h))
      | right e => simp [ext] at h
    | turnedOut c h =>
      induction c using Fin.addCases with
      | left c =>
        rw [show (Sum.inr (Fin.castAdd M c, true) : Node n (m + M)) =
            emb (Sum.inr (c, true) : Node n m) from rfl,
          show (Sum.inr (Fin.castAdd M c, false) : Node n (m + M)) =
            emb (Sum.inr (c, false) : Node n m) from rfl, L.proj_emb, L.proj_emb]
        exact Relation.EqvGen.rel _ _ (Link.turnedOut c (by simpa [ext, L.oriented_old] using h))
      | right e => simp [ext] at h
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

include L in
/-- Joined segments of the smaller code are joined in the larger one. -/
theorem rel_emb {s : Fin m → Bool} {u v : Node n m} (h : S.Rel s u v) :
    S'.Rel (ext S' s) (emb u) (emb v) := by
  have hin : ∀ z, S'.Rel (ext S' s) (emb (S.inSeg z)) (S'.inSeg (emb z)) := fun z => by
    have := L.rel_emb_proj s (S'.inSeg (emb z))
    rw [L.proj_inSeg_emb] at this
    exact Relation.EqvGen.symm _ _ this
  induction h with
  | rel a b hab =>
    cases hab with
    | hit j =>
      exact Relation.EqvGen.trans _ _ _ (hin _) (Relation.EqvGen.rel _ _ (Link.hit (S := S') j))
    | straight c b h =>
      exact Relation.EqvGen.trans _ _ _ (hin _) (Relation.EqvGen.rel _ _
        (Link.straight (S := S') (Fin.castAdd M c) b (by simpa [ext, L.oriented_old] using h)))
    | turnedIn c h =>
      exact Relation.EqvGen.trans _ _ _ (hin _) (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _
          (Link.turnedIn (S := S') (Fin.castAdd M c) (by simpa [ext, L.oriented_old] using h)))
        (Relation.EqvGen.symm _ _ (hin _)))
    | turnedOut c h =>
      exact Relation.EqvGen.rel _ _
        (Link.turnedOut (S := S') (Fin.castAdd M c) (by simpa [ext, L.oriented_old] using h))
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- The circles of a state of the smaller code are those of the state that smooths the added
crossings along the strands. -/
def circleEquiv (s : Fin m → Bool) : S'.Circle (ext S' s) ≃ S.Circle s where
  toFun := Quotient.map (proj L.lane) fun _ _ h => L.rel_proj h
  invFun := Quotient.map emb fun _ _ h => L.rel_emb h
  left_inv C := by
    induction C using Quotient.inductionOn with
    | h y => exact Quotient.sound (Relation.EqvGen.symm _ _ (L.rel_emb_proj s y))
  right_inv C := by
    induction C using Quotient.inductionOn with
    | h z => exact congrArg (Quotient.mk _) (L.proj_emb z)

/-- Corresponding circles of an extended smoothing pass through corresponding nodes. -/
theorem circleEquiv_circ (s : Fin m → Bool) (y : Node n (m + M)) :
    L.circleEquiv s (S'.circ (ext S' s) y) = S.circ s (proj L.lane y) := rfl

/-- Corresponding circles have the same weight. -/
theorem circleWeight_circleEquiv (s : Fin m → Bool) (C : S'.Circle (ext S' s)) :
    circleWeight (S.circ s) weight (L.circleEquiv s C) =
      circleWeight (S'.circ (ext S' s)) weight C := by
  rw [S.circleWeight_eq_sum, S'.circleWeight_eq_sum]
  refine Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl
  rw [← (L.circleEquiv s).injective.eq_iff (b := C), L.circleEquiv_circ]
  rfl

/-- The generator of the larger code over a generator of the smaller one. -/
def lift (x : S.Gen) : S'.Gen := ⟨ext S' x.1, fun C => x.2 (L.circleEquiv x.1 C)⟩

/-- A lifted generator keeps its degree. -/
theorem deg_lift (x : S.Gen) : S'.deg (L.lift x) = S.deg x := by
  refine Fintype.sum_equiv (L.circleEquiv x.1) _ _ fun C => ?_
  rw [L.circleWeight_circleEquiv]
  rfl

/-- Extension of smoothings is injective. -/
theorem ext_injective : Injective (ext (m := m) S') := fun s t h => funext fun c => by
  simpa [ext] using congrFun h (Fin.castAdd M c)

/-- Lifting of generators is injective. -/
theorem lift_injective : Injective L.lift := by
  rintro ⟨s, l⟩ ⟨t, l'⟩ h
  obtain rfl : s = t := ext_injective (congrArg Sigma.fst h)
  have h2 : (fun C => l (L.circleEquiv s C)) = fun C => l' (L.circleEquiv s C) :=
    eq_of_heq (Sigma.mk.inj h).2
  refine congrArg (Sigma.mk s) (funext fun C => ?_)
  simpa using congrFun h2 ((L.circleEquiv s).symm C)

/-- **With bounded weights every generator of degree `n` lies over one of the smaller code.** -/
theorem exists_lift_eq (hS' : S'.IsBounded) {x : S'.Gen} (hx : S'.deg x = n) :
    ∃ y, L.lift y = x := by
  obtain ⟨s', l⟩ := x
  have hs : s' = ext S' (fun c => s' (Fin.castAdd M c)) := funext fun c => by
    induction c using Fin.addCases with
    | left c => simp [ext]
    | right e =>
      by_contra h
      exact L.not_injective_of_turned s' (by simpa [ext] using h)
        (S'.injective_of_deg_eq hS' hx)
  revert l hx
  rw [hs]
  intro l _
  refine ⟨⟨_, fun C => l ((L.circleEquiv _).symm C)⟩, ?_⟩
  exact congrArg (Sigma.mk _) (funext fun C => by simp)

/-- The incidences over two generators of the smaller code are those of the two generators. -/
theorem cubeIncidence_lift (x y : S.Gen) :
    CubeCommutes.cubeIncidence S'.circ (fun c => S'.inSeg (Sum.inr (c, false)))
        (fun c => Sum.inr (c, false)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
        (L.lift x) (L.lift y) =
      CubeCommutes.cubeIncidence S.circ (fun c => S.inSeg (Sum.inr (c, false)))
        (fun c => Sum.inr (c, false)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff x y := by
  classical
  unfold CubeCommutes.cubeIncidence
  rw [Fin.sum_univ_add]
  have hnew : ∀ e : Fin M, ¬ ((L.lift y).1 = update (L.lift x).1 (Fin.natAdd m e) true ∧
      (L.lift x).1 (Fin.natAdd m e) = false) := fun e h => by
    have h1 := congrFun h.1 (Fin.natAdd m e)
    have h2 := h.2
    simp [lift, ext] at h1 h2
    simp [h2] at h1
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun e : Fin M => _) fun e _ =>
    if_neg fun h => hnew e ⟨h.2.1, h.1⟩, add_zero]
  have hupd : ∀ c, ext S' (update x.1 c true) = update (ext S' x.1) (Fin.castAdd M c) true :=
    fun c => funext fun d => by
      induction d using Fin.addCases with
      | left d =>
        rcases eq_or_ne d c with rfl | hd
        · simp [ext]
        · simp [ext, hd]
      | right e =>
        rw [update_of_ne (Fin.ne_of_val_ne (by simp only [Fin.val_natAdd, Fin.val_castAdd]; omega))]
        simp [ext]
  have hin : ∀ c, proj L.lane (S'.inSeg (Sum.inr (Fin.castAdd M c, false))) =
      S.inSeg (Sum.inr (c, false)) := fun c => L.proj_inSeg_emb (Sum.inr (c, false))
  have hout : ∀ c, proj L.lane (Sum.inr (Fin.castAdd M c, false) : Node n (m + M)) =
      Sum.inr (c, false) := fun c => L.proj_emb (Sum.inr (c, false))
  have hlab : ∀ (z : S.Gen) (u : Node n (m + M)),
      (L.lift z).2 (S'.circ (L.lift z).1 u) = z.2 (S.circ z.1 (proj L.lane u)) := fun z u => rfl
  have heq : ∀ (z : S.Gen) (u v : Node n (m + M)),
      S'.circ (L.lift z).1 u = S'.circ (L.lift z).1 v ↔
        S.circ z.1 (proj L.lane u) = S.circ z.1 (proj L.lane v) := fun z u v =>
    ((L.circleEquiv z.1).injective.eq_iff).symm
  refine Finset.sum_congr rfl fun c _ => ?_
  have hcond : ((L.lift x).1 (Fin.castAdd M c) = false ∧
      (L.lift y).1 = update (L.lift x).1 (Fin.castAdd M c) true ∧
      ∀ z, S'.circ (L.lift x).1 z ≠
          S'.circ (L.lift x).1 (S'.inSeg (Sum.inr (Fin.castAdd M c, false))) →
        S'.circ (L.lift x).1 z ≠ S'.circ (L.lift x).1 (Sum.inr (Fin.castAdd M c, false)) →
          (L.lift y).2 (S'.circ (L.lift y).1 z) = (L.lift x).2 (S'.circ (L.lift x).1 z)) ↔
      (x.1 c = false ∧ y.1 = update x.1 c true ∧
        ∀ z, S.circ x.1 z ≠ S.circ x.1 (S.inSeg (Sum.inr (c, false))) →
          S.circ x.1 z ≠ S.circ x.1 (Sum.inr (c, false)) →
            y.2 (S.circ y.1 z) = x.2 (S.circ x.1 z)) := by
    refine and_congr (by simp [lift, ext]) (and_congr ?_ ⟨fun h z h1 h2 => ?_, fun h z h1 h2 => ?_⟩)
    · show ext S' y.1 = update (ext S' x.1) (Fin.castAdd M c) true ↔ _
      rw [← hupd, (ext_injective (m := m) (S' := S')).eq_iff]
    · have := h (emb z) (by rw [Ne, heq, L.proj_emb, hin]; exact h1)
        (by rw [Ne, heq, L.proj_emb, hout]; exact h2)
      rwa [hlab, hlab, L.proj_emb] at this
    · rw [hlab, hlab]
      exact h _ (by rwa [Ne, heq, hin] at h1) (by rwa [Ne, heq, hout] at h2)
  have hsign : CubeCommutes.edgeSign (L.lift x).1 (Fin.castAdd M c) =
      CubeCommutes.edgeSign x.1 c := by
    unfold CubeCommutes.edgeSign
    congr 1
    rw [← Finset.card_map (Fin.castAddEmb M)
      (s := Finset.univ.filter fun k : Fin m => k < c ∧ x.1 k = true)]
    refine congrArg Finset.card (Finset.ext fun d => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hd, hs⟩
      induction d using Fin.addCases with
      | left d => exact ⟨d, ⟨Fin.lt_def.2 (Fin.lt_def.1 hd :), by simpa [lift, ext] using hs⟩, rfl⟩
      | right e =>
        simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hd
        omega
    · rintro ⟨d, ⟨hd, hs⟩, rfl⟩
      exact ⟨Fin.lt_def.2 (Fin.lt_def.1 hd :), by simpa [lift, ext] using hs⟩
  refine if_congr hcond ?_ rfl
  rw [hsign]
  simp only [hlab, heq, hin, hout]

include L in
/-- **Crossings in lanes next to the ray keep the top dimension.** -/
theorem topDim_eq (hS' : S'.IsBounded) (K : Type*) [Field K] : S'.topDim K = S.topDim K := by
  let f : S.TopGen → S'.TopGen := fun x => ⟨L.lift x.1, (L.deg_lift x.1).trans x.2⟩
  have hf : Bijective f := by
    refine ⟨fun a b h => Subtype.ext (L.lift_injective (congrArg Subtype.val h)), fun x => ?_⟩
    obtain ⟨y, hy⟩ := L.exists_lift_eq hS' x.2
    exact ⟨⟨y, (L.deg_lift y).symm.trans (hy ▸ x.2)⟩, Subtype.ext hy⟩
  let e := Equiv.ofBijective f hf
  have hM : S'.topMatrix.submatrix e e = S.topMatrix :=
    Matrix.ext fun x y => L.cubeIncidence_lift x.1 y.1
  unfold topDim
  rw [← Fintype.card_congr e, ← hM, ← Matrix.submatrix_map, Matrix.rank_submatrix]

end Lanes

end FloerLinks.GrigsbyNi.Seam
