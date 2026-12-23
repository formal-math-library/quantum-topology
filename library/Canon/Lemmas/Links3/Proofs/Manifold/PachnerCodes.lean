import Canon.Lemmas.Links3.Proofs.Manifold.GluingTables
import Canon.Lemmas.Topology.TetrahedralGluing.MoveSequences
import Canon.Published2.GluingMoves
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TableKernel

/-!
# Pachner moves given by lists of codes

The proofs replace the first tetrahedra of a table by others according to lists of codes:
`twoThreeCode` cuts two tetrahedra into three, `threeTwoCode` and `unstarCode` undo the cuts into
three and into four. These are the official 2–3 and 1–4 moves: two gluings are related by such a
move exactly when they have tables related by the codes.

## Main definitions

* `Published3.Links.PachnerCodes.Describes`: the table describes the gluing up to isomorphism.
* `Published3.Links.PachnerCodes.Replaces`: tables related by a list of codes.

## Main results

* `Published3.Links.PachnerCodes.isTwoThreeMove_iff_twoThreeCode`
* `Published3.Links.PachnerCodes.isTwoThreeMove_iff_threeTwoCode`
* `Published3.Links.PachnerCodes.isOneFourMove_iff_unstarCode`
-/

universe u v w

noncomputable section

open Canon.GluedTetrahedra VolumeConjecture.Expansion.TableKernel
open Published2.GluingMoves (IsOneFourMove IsStarring outerFace)
open Published3.Links.GluingTable (IsTableOf)

namespace Published3.Links.PachnerCodes

/-- The table describes the gluing, up to isomorphism of gluings; some corners may be marked. -/
def Describes (A : Table) {σ : Type u} (K : TetrahedralGluing σ) : Prop :=
  ∃ (g : TetrahedralGluing (Fin A.length)) (I : Fin A.length → Fin 4 → Prop),
    K.IsIso g ∧ IsTableOf A g I (Equiv.refl _)

/-- The table `B` is `A` with its first `s` tetrahedra replaced by `t` others, by the rule that the
list `C` of codes encodes. -/
def Replaces (C : BlockCode) (s t : ℕ) (A B : Table) : Prop :=
  s ≤ A.length ∧ ∃ R : Block, C.IsCodeOf R ∧ R.oldSize = s ∧ R.newSize = t ∧ R.rebuild A = B

/-! ### Tables -/

theorem describes_of_isTableOf {A : Table} {σ : Type u} {K : TetrahedralGluing σ}
    {I : σ → Fin 4 → Prop} {e : σ ≃ Fin A.length} (h : IsTableOf A K I e) : Describes A K := by
  refine ⟨K.reindex e, fun n => I (e.symm n), K.isIso_reindex e, fun n a => ?_, fun n a => ?_,
    fun n a => ?_⟩ <;> obtain ⟨t, rfl⟩ := e.surjective n
  · simpa [TetrahedralGluing.reindex] using h.target_eq t a
  · simpa [TetrahedralGluing.reindex] using h.across_eq t a
  · simpa using h.isIdeal_iff t a

/-- Every gluing of finitely many numbered tetrahedra has a table without marked corners. -/
theorem exists_table {σ : Type u} {n : ℕ} (K : TetrahedralGluing σ) (ε : σ ≃ Fin n) :
    ∃ (A : Table) (hl : n = A.length), IsTableOf A K (fun _ _ => False) (ε.trans (finCongr hl)) ∧
      ∀ i, (A.getD i default).ideal = 0 := by
  let c : Fin n → Cell := fun i => Cell.mk'
    (fun a => entry (ε (K.partner (ε.symm i, a)).1) (K.vertexMap (ε.symm i, a))) 0
  have hc (t : σ) : (List.ofFn c).getD (ε t) default = c (ε t) := by
    simp [List.getD_eq_getElem?_getD]
  have hf (t : σ) (a : Fin 4) : ((List.ofFn c).getD (ε t) default).face a =
      entry (ε (K.partner (t, a)).1) (K.vertexMap (t, a)) := by
    rw [hc, Cell.face_mk', Equiv.symm_apply_apply]
  have h0 (i : ℕ) : ((List.ofFn c).getD i default).ideal = 0 := by
    rw [List.getD_eq_getElem?_getD]
    by_cases hi : i < n
    · simp [hi, c]
    · rw [List.getElem?_eq_none (by simpa using hi)]
      rfl
  refine ⟨List.ofFn c, List.length_ofFn.symm, ⟨fun t a => target_eq _ (hf t a),
    fun t a => across_eq _ (hf t a), fun t a => ?_⟩, h0⟩
  rw [isIdeal, h0]
  simp

/-- The gluing that a table describes, with its tetrahedra named in any way. -/
theorem Describes.exists_isTableOf {A : Table} {σ : Type u} {K : TetrahedralGluing σ}
    (h : Describes A K) {τ : Type v} (e : τ ≃ Fin A.length) :
    ∃ (K₀ : TetrahedralGluing τ) (I : τ → Fin 4 → Prop), K.IsIso K₀ ∧ IsTableOf A K₀ I e := by
  obtain ⟨g, I, hK, hg⟩ := h
  refine ⟨g.reindex e.symm, fun t => I (e t), hK.trans (g.isIso_reindex _), fun t a => ?_,
    fun t a => hg.across_eq (e t) a, fun t a => hg.isIdeal_iff (e t) a⟩
  simpa [TetrahedralGluing.reindex] using hg.target_eq (e t) a

/-- The tetrahedra numbered with the ones to be replaced first. -/
def numbering (τ : Type u) [Finite τ] (s : ℕ) {n : ℕ} (h : n = s + Nat.card τ) :
    τ ⊕ Fin s ≃ Fin n :=
  (Equiv.sumComm τ (Fin s)).trans
    ((Equiv.sumCongr (Equiv.refl _) (Finite.equivFin τ)).trans
      (finSumFinEquiv.trans (finCongr h.symm)))

theorem numbering_inr (τ : Type u) [Finite τ] {s n : ℕ} (h : n = s + Nat.card τ) (i : Fin s) :
    (numbering τ s h (.inr i) : ℕ) = i := by
  simp [numbering]

theorem numbering_inl (τ : Type u) [Finite τ] {s n : ℕ} (h : n = s + Nat.card τ) (t : τ) :
    (numbering τ s h (.inl t) : ℕ) = s + Finite.equivFin τ t := by
  simp [numbering]

/-! ### Replacements -/

variable {R R' : Block} {A : Table}

/-- Outer faces are glued as before. -/
theorem face_outer (hR : R.IsBlock) {s n n' : ℕ} {c : Fin 4} {r r' : Fin 4 → Fin 4}
    (hn : n < (R.rebuild A).length) (h : R.backFace s c = some (n, r))
    (h' : R.backFace (target A s c) (across A s c c) = some (n', r')) :
    target (R.rebuild A) n (r c) = n' ∧
      ∀ d, across (R.rebuild A) n (r c) (r d) = r' (across A s c d) := by
  obtain ⟨p, hp, hpr, -⟩ := hR.backFace_spec h
  have he : ((R.rebuild A).getD n default).face (r c) = entry n' (r' ∘ across A s c ∘ p) := by
    rw [Block.face_rebuild hn, Block.newEntry, hp]
    simp [Block.remap, show p (r c) = c from congrFun hpr c, h']
  refine ⟨target_eq _ he, fun d => ?_⟩
  rw [across_eq _ he]
  simp [show p (r d) = d from congrFun hpr d]

/-- Inner faces are glued as the rule says. -/
theorem face_inner {n : ℕ} {b : Fin 4} (hn : n < R.newSize) (h : R.pull n b = none) :
    ((R.rebuild A).getD n default).face b = R.inner n b := by
  rw [Block.face_rebuild (by rw [Block.length_rebuild]; omega), Block.newEntry, Block.pullFace,
    if_pos hn, h]

theorem faceCode_injective : Function.Injective faceCode := by
  rintro (_ | ⟨u, f⟩) (_ | ⟨v, g⟩) h
  · rfl
  · simp [faceCode] at h
  · simp [faceCode] at h
  · have h : entry u f = entry v g := by simpa [faceCode] using h
    have h1 := congrArg (· / 256) h
    have h2 := congrArg (fun z => permOf (z % 256)) h
    simp only [entry_div, entry_mod] at h1 h2
    rw [h1, h2]

/-- Rules with the same codes lead to the same gluings. -/
theorem face_rebuild_eq {C : BlockCode} (hR : C.IsCodeOf R) (hR' : C.IsCodeOf R')
    (ho : R.oldSize = R'.oldSize) (hs : R.newSize = R'.newSize) {n : ℕ}
    (hn : n < (R.rebuild A).length) (b : Fin 4) :
    ((R.rebuild A).getD n default).face b = ((R'.rebuild A).getD n default).face b := by
  have hback : R.backFace = R'.backFace := by
    funext s c
    unfold Block.backFace
    rw [ho, hs]
    split_ifs with h
    · exact faceCode_injective ((hR.back_eq s (ho ▸ h) c).symm.trans (hR'.back_eq s h c))
    · rfl
  have hpull : R.pullFace n b = R'.pullFace n b := by
    unfold Block.pullFace
    rw [ho, hs]
    split_ifs with h
    · exact faceCode_injective ((hR.pull_eq n (hs ▸ h) b).symm.trans (hR'.pull_eq n h b))
    · rfl
  rw [Block.face_rebuild hn, Block.face_rebuild (by rwa [Block.length_rebuild, ← ho, ← hs,
    ← Block.length_rebuild]), Block.newEntry, Block.newEntry, hpull]
  rcases h : R'.pullFace n b with _ | ⟨s, p⟩
  · have hn' : n < R'.newSize := by
      by_contra hn'
      rw [Block.pullFace, if_neg hn'] at h
      cases h
    exact (hR.inner_eq n (hs ▸ hn') b).symm.trans (hR'.inner_eq n hn' b)
  · simp only [Block.remap, hback]

/-- Two tables of the same gluings describe the same gluings. -/
theorem Describes.congr {A B : Table} {σ : Type u} {K : TetrahedralGluing σ} (h : Describes A K)
    (hl : A.length = B.length)
    (hf : ∀ n < A.length, ∀ b, (A.getD n default).face b = (B.getD n default).face b) :
    Describes B K := by
  obtain ⟨g, I, hK, hg⟩ := h
  have ht (t : Fin A.length) (a : Fin 4) : target A t a = target B t a := by
    rw [target, hf t t.isLt, target]
  have ha (t : Fin A.length) (a : Fin 4) : across A t a = across B t a := by
    rw [across, hf t t.isLt, across]
  obtain ⟨g', I', hg', h'⟩ : Describes B g :=
    describes_of_isTableOf (I := fun n a => isIdeal B n a) (e := finCongr hl)
      ⟨fun t a => (ht t a).symm.trans (hg.target_eq t a),
        fun t a => (ha t a).symm.trans (hg.across_eq t a), fun t a => Iff.rfl⟩
  exact ⟨g', I', hK.trans hg', h'⟩

/-! ### Cutting a tetrahedron into four -/

/-- The table of a gluing with its first tetrahedron cut into four. -/
theorem isStarring_iff {τ : Type u} {K : TetrahedralGluing (τ ⊕ Unit)}
    {L : TetrahedralGluing (τ ⊕ Fin 4)} {I : τ ⊕ Unit → Fin 4 → Prop} {e : τ ⊕ Unit ≃ Fin A.length}
    (hA : IsTableOf A K I e) {e' : τ ⊕ Fin 4 ≃ Fin (starBlock.rebuild A).length}
    (he : (e (.inr ()) : ℕ) = 0) (he' : ∀ i, (e' (.inr i) : ℕ) = i)
    (hee : ∀ t, (e' (.inl t) : ℕ) + 1 = e (.inl t) + 4) :
    IsStarring K L ↔ IsTableOf (starBlock.rebuild A) L
      (fun n a => isIdeal (starBlock.rebuild A) (e' n) a) e' := by
  have hsnd (f : (τ ⊕ Unit) × Fin 4) : (outerFace f).2 = f.2 := by
    obtain ⟨t | i, a⟩ := f <;> rfl
  have hback (f : (τ ⊕ Unit) × Fin 4) :
      starBlock.backFace (e f.1) f.2 = some ((e' (outerFace f).1 : ℕ), id) := by
    obtain ⟨t | i, a⟩ := f
    · have := hee t
      have h0 : (e (.inl t) : ℕ) ≠ 0 := fun h => by
        simpa using e.injective (Fin.ext (h.trans he.symm))
      rw [Block.backFace, if_neg (by simpa [starBlock] using h0)]
      simp [starBlock, outerFace]
      omega
    · rw [Block.backFace, if_pos (by simp [starBlock, he])]
      simpa [starBlock, outerFace] using (he' a).symm
  have hout (f : (τ ⊕ Unit) × Fin 4) :
      target (starBlock.rebuild A) (e' (outerFace f).1) (outerFace f).2 =
          e' (outerFace (K.partner f)).1 ∧
        across (starBlock.rebuild A) (e' (outerFace f).1) (outerFace f).2 = K.vertexMap f := by
    have h := face_outer isBlock_starBlock (A := A) (e' (outerFace f).1).isLt (hback f)
      (by rw [hA.target_eq f.1 f.2, hA.across_eq f.1 f.2, K.vertexMap_self]; exact hback _)
    rw [hsnd f]
    exact ⟨h.1, funext fun d => (h.2 d).trans (congrFun (hA.across_eq f.1 f.2) d)⟩
  have hin (k l : Fin 4) (hkl : k ≠ l) :
      target (starBlock.rebuild A) (e' (.inr k)) l = e' (.inr l) ∧
        across (starBlock.rebuild A) (e' (.inr k)) l = Equiv.swap k l := by
    have h : ((starBlock.rebuild A).getD (e' (.inr k)) default).face l =
        entry l (Equiv.swap l k) := by
      rw [he', face_inner (R := starBlock) k.isLt (by simp [starBlock, Fin.val_inj, Ne.symm hkl])]
      simp [starBlock, cornerIndex, Nat.mod_eq_of_lt k.isLt]
    exact ⟨(target_eq _ h).trans (he' l).symm, (across_eq _ h).trans (by rw [Equiv.swap_comm])⟩
  constructor
  · rintro ⟨h1, h2⟩
    have key (x : (τ ⊕ Fin 4) × Fin 4) :
        target (starBlock.rebuild A) (e' x.1) x.2 = e' (L.partner x).1 ∧
          across (starBlock.rebuild A) (e' x.1) x.2 = L.vertexMap x := by
      have key' (f : (τ ⊕ Unit) × Fin 4) (hx : outerFace f = x) :
          target (starBlock.rebuild A) (e' x.1) x.2 = e' (L.partner x).1 ∧
            across (starBlock.rebuild A) (e' x.1) x.2 = L.vertexMap x := by
        rw [← hx, (h2 f).1, (h2 f).2]
        exact hout f
      obtain ⟨t | k, l⟩ := x
      · exact key' (.inl t, l) rfl
      obtain rfl | hkl := eq_or_ne k l
      · exact key' (.inr (), k) rfl
      · rw [(h1 k l hkl).1, (h1 k l hkl).2]
        exact hin k l hkl
    exact ⟨fun t a => (key (t, a)).1, fun t a => (key (t, a)).2, fun _ _ => Iff.rfl⟩
  · intro h
    have key {x y : (τ ⊕ Fin 4) × Fin 4} {π : Equiv.Perm (Fin 4)}
        (h1 : target (starBlock.rebuild A) (e' x.1) x.2 = e' y.1)
        (h2 : across (starBlock.rebuild A) (e' x.1) x.2 = π) (h3 : π x.2 = y.2) :
        L.partner x = y ∧ L.vertexMap x = π := by
      have h4 : L.vertexMap x = π :=
        Equiv.ext fun b => congrFun ((h.across_eq x.1 x.2).symm.trans h2) b
      refine ⟨Prod.ext (e'.injective (Fin.ext ((h.target_eq x.1 x.2).symm.trans h1))) ?_, h4⟩
      rw [← L.vertexMap_self, h4, h3]
    refine ⟨fun k l hkl => ?_, fun f => ?_⟩
    · exact key (hin k l hkl).1 (hin k l hkl).2 (Equiv.swap_apply_right _ _)
    · exact key (hout f).1 (hout f).2 (by rw [hsnd, hsnd, K.vertexMap_self])

/-! ### Cutting two tetrahedra into three -/

open TetrahedralGluing (move23Face IsMove23)

section TwoThree

variable {τ : Type u} {K : TetrahedralGluing (τ ⊕ Fin 2)} {I : τ ⊕ Fin 2 → Fin 4 → Prop}
  {e : τ ⊕ Fin 2 ≃ Fin A.length} (hA : IsTableOf A K I e) (he : ∀ i, (e (.inr i) : ℕ) = i)
include hA he

/-- The first two tetrahedra are glued along their last faces with the corners in order. -/
theorem isPyramidPair_iff :
    IsPyramidPair A ↔ K.partner (.inr 0, 3) = (.inr 1, 3) ∧ K.vertexMap (.inr 0, 3) = 1 := by
  have h1 (i : Fin 2) := hA.target_eq (.inr i) 3
  have h2 (i : Fin 2) := hA.across_eq (.inr i) 3
  simp only [he] at h1 h2
  constructor
  · intro hp
    have h3 : K.vertexMap (.inr 0, 3) = 1 :=
      Equiv.ext fun b => congrFun ((h2 0).symm.trans hp.across_zero) b
    refine ⟨Prod.ext (e.injective (Fin.ext ?_)) ?_, h3⟩
    · exact ((h1 0).symm.trans hp.target_zero).trans (he 1).symm
    · rw [← K.vertexMap_self, h3]
      rfl
  · rintro ⟨h3, h4⟩
    have h5 : K.partner (.inr 1, 3) = (.inr 0, 3) := by rw [← h3, K.partner_partner]
    have h6 : K.vertexMap (.inr 1, 3) = 1 := by rw [← h3, K.vertexMap_partner, h4, inv_one]
    refine ⟨by have := (e (.inr 1)).isLt; rw [he] at this; exact this, ?_, ?_, ?_, ?_⟩
    · exact (h1 0).trans (by rw [h3, he]; rfl)
    · exact (h1 1).trans (by rw [h5, he]; rfl)
    · exact (h2 0).trans (by rw [h4]; rfl)
    · exact (h2 1).trans (by rw [h6]; rfl)

/-- A face other than the common one is glued to another such face. -/
theorem partner_outer (hp : IsPyramidPair A) {f : (τ ⊕ Fin 2) × Fin 4}
    (hf : f.1.isRight → f.2 ≠ 3) : (K.partner f).1.isRight → (K.partner f).2 ≠ 3 := by
  intro hr h3
  have h01 := ((isPyramidPair_iff hA he).1 hp).1
  obtain ⟨i, hi⟩ := Sum.isRight_iff.1 hr
  have hf' : f = K.partner (.inr i, 3) := by
    rw [← hi, ← h3, Prod.mk.eta, K.partner_partner]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [h01] at hf'
    exact hf (by rw [hf']; rfl) (by rw [hf'])
  · rw [← h01, K.partner_partner] at hf'
    exact hf (by rw [hf']; rfl) (by rw [hf'])

omit hA in
theorem isRight_iff (t : τ ⊕ Fin 2) : t.isRight ↔ (e t : ℕ) < 2 := by
  obtain t | i := t
  · have h0 (i : Fin 2) : (e (.inl t) : ℕ) ≠ i := fun h => by
      simpa using e.injective (Fin.ext (h.trans (he i).symm))
    have h2 := h0 0
    have h3 := h0 1
    simp at h2 h3 ⊢
    omega
  · simp [he, i.isLt]

/-- No outer face is glued to the common one. -/
theorem isClean_twoThreeBlock (hp : IsPyramidPair A) : twoThreeBlock.IsClean A := by
  have key (s : ℕ) (c : Fin 4) : (twoThreeBlock.backFace s c).isSome ↔ (s < 2 → c ≠ 3) := by
    rw [Block.backFace]
    split_ifs with h <;> simp only [twoThreeBlock] at h ⊢
    · by_cases hc : (c : ℕ) = 3
      · simp [show c = 3 from Fin.ext hc, h]
      · have : c ≠ 3 := fun h => hc (by rw [h]; rfl)
        simp only [if_neg hc]
        split_ifs <;> simp [this]
    · simp [h]
  refine ⟨hp.two_le, fun s hs c hsome => ?_⟩
  obtain ⟨t, ht⟩ := e.surjective ⟨s, hs⟩
  obtain rfl : (e t : ℕ) = s := by rw [ht]
  rw [key, ← isRight_iff he] at hsome
  rw [key, hA.target_eq, hA.across_eq, ← isRight_iff he, K.vertexMap_self (t, c)]
  exact partner_outer hA he hp (f := (t, c)) hsome

omit hA in
/-- The face after the cut that an outer face becomes. -/
theorem backFace_twoThree {e' : τ ⊕ Fin 3 ≃ Fin (twoThreeBlock.rebuild A).length}
    (he' : ∀ i, (e' (.inr i) : ℕ) = i) (hee : ∀ t, (e' (.inl t) : ℕ) + 2 = e (.inl t) + 3)
    {f : (τ ⊕ Fin 2) × Fin 4} (hf : f.1.isRight → f.2 ≠ 3) :
    twoThreeBlock.backFace (e f.1) f.2 =
        some ((e' (move23Face f).1.1 : ℕ), ⇑(move23Face f).2) ∧
      (move23Face f).1.2 = (move23Face f).2 f.2 := by
  obtain ⟨t | i, a⟩ := f
  · have h1 := hee t
    have h2 : ¬ (e (.inl t) : ℕ) < 2 := (isRight_iff he (.inl t)).not.1 (by simp)
    refine ⟨?_, rfl⟩
    rw [Block.backFace, if_neg (show ¬ (e (.inl t) : ℕ) < twoThreeBlock.oldSize from h2)]
    simp [twoThreeBlock, move23Face]
    omega
  · have ha : (a : ℕ) ≠ 3 := fun h => hf rfl (Fin.ext h)
    have ha' : (a : ℕ) % 3 = a := Nat.mod_eq_of_lt (by omega)
    rw [Block.backFace, if_pos (by rw [he]; exact i.isLt)]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simpa [twoThreeBlock, move23Face, he, ha, ha'] using (he' ⟨a, by omega⟩).symm
    · simpa [twoThreeBlock, move23Face, he, ha, ha'] using (he' ⟨a, by omega⟩).symm

/-- The table of a gluing with its first two tetrahedra cut into three. -/
theorem isMove23_iff {L : TetrahedralGluing (τ ⊕ Fin 3)} (hp : IsPyramidPair A)
    {e' : τ ⊕ Fin 3 ≃ Fin (twoThreeBlock.rebuild A).length}
    (he' : ∀ i, (e' (.inr i) : ℕ) = i) (hee : ∀ t, (e' (.inl t) : ℕ) + 2 = e (.inl t) + 3) :
    IsMove23 K L ↔ IsTableOf (twoThreeBlock.rebuild A) L
      (fun n a => isIdeal (twoThreeBlock.rebuild A) (e' n) a) e' := by
  have h01 := (isPyramidPair_iff hA he).1 hp
  have hout (f : (τ ⊕ Fin 2) × Fin 4) (hf : f.1.isRight → f.2 ≠ 3) :
      target (twoThreeBlock.rebuild A) (e' (move23Face f).1.1) (move23Face f).1.2 =
          e' (move23Face (K.partner f)).1.1 ∧
        across (twoThreeBlock.rebuild A) (e' (move23Face f).1.1) (move23Face f).1.2 =
          ((move23Face (K.partner f)).2 * K.vertexMap f * (move23Face f).2⁻¹ :
            Equiv.Perm (Fin 4)) := by
    obtain ⟨h1, h2⟩ := backFace_twoThree he he' hee hf
    have h := face_outer isBlock_twoThreeBlock (A := A) (e' (move23Face f).1.1).isLt h1
      (by rw [hA.target_eq f.1 f.2, hA.across_eq f.1 f.2, K.vertexMap_self]
          exact (backFace_twoThree he he' hee (partner_outer hA he hp hf)).1)
    rw [h2]
    refine ⟨h.1, funext fun d => ?_⟩
    obtain ⟨d, rfl⟩ := (move23Face f).2.surjective d
    rw [h.2 d, hA.across_eq f.1 f.2]
    simp
  have hin (k l : Fin 3) (hkl : k ≠ l) :
      target (twoThreeBlock.rebuild A) (e' (.inr k)) l.castSucc = e' (.inr l) ∧
        across (twoThreeBlock.rebuild A) (e' (.inr k)) l.castSucc =
          Equiv.swap k.castSucc l.castSucc := by
    have h : ((twoThreeBlock.rebuild A).getD (e' (.inr k)) default).face l.castSucc =
        entry l (Equiv.swap l.castSucc k.castSucc) := by
      rw [he', face_inner (R := twoThreeBlock) k.isLt
        (by simp [twoThreeBlock, Fin.val_inj, Ne.symm hkl, l.isLt.ne])]
      have : cornerIndex k = k.castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
      simp [twoThreeBlock, this]
    exact ⟨(target_eq _ h).trans (he' l).symm,
      (across_eq _ h).trans (by rw [Equiv.swap_comm])⟩
  constructor
  · rintro ⟨-, -, h1, h2⟩
    have key (x : (τ ⊕ Fin 3) × Fin 4) :
        target (twoThreeBlock.rebuild A) (e' x.1) x.2 = e' (L.partner x).1 ∧
          across (twoThreeBlock.rebuild A) (e' x.1) x.2 = L.vertexMap x := by
      have key' (f : (τ ⊕ Fin 2) × Fin 4) (hf : f.1.isRight → f.2 ≠ 3)
          (hx : (move23Face f).1 = x) :
          target (twoThreeBlock.rebuild A) (e' x.1) x.2 = e' (L.partner x).1 ∧
            across (twoThreeBlock.rebuild A) (e' x.1) x.2 = L.vertexMap x := by
        rw [← hx, (h2 f hf).1, (h2 f hf).2]
        exact hout f hf
      obtain ⟨t | k, b⟩ := x
      · exact key' (.inl t, b) (by simp) rfl
      have hk : (⟨(k : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = k :=
        Fin.ext (Nat.mod_eq_of_lt k.isLt)
      have hk3 : k.castSucc ≠ 3 := Fin.castSucc_ne_last k
      by_cases hb : b = 3
      · subst hb
        exact key' (.inr 1, k.castSucc) (fun _ => hk3) (by simp [move23Face, hk])
      obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 (show b ≠ Fin.last 3 from hb)
      by_cases hkl : k = l
      · subst hkl
        exact key' (.inr 0, k.castSucc) (fun _ => hk3) (by simp [move23Face, hk])
      · rw [(h1 k l hkl).1, (h1 k l hkl).2]
        exact hin k l hkl
    exact ⟨fun t a => (key (t, a)).1, fun t a => (key (t, a)).2, fun _ _ => Iff.rfl⟩
  · intro h
    have key {x : (τ ⊕ Fin 3) × Fin 4} {y : (τ ⊕ Fin 3) × Fin 4} {π : Equiv.Perm (Fin 4)}
        (h1 : target (twoThreeBlock.rebuild A) (e' x.1) x.2 = e' y.1)
        (h2 : across (twoThreeBlock.rebuild A) (e' x.1) x.2 = π) (h3 : π x.2 = y.2) :
        L.partner x = y ∧ L.vertexMap x = π := by
      have h4 : L.vertexMap x = π :=
        Equiv.ext fun b => congrFun ((h.across_eq x.1 x.2).symm.trans h2) b
      refine ⟨Prod.ext (e'.injective (Fin.ext ((h.target_eq x.1 x.2).symm.trans h1))) ?_, h4⟩
      rw [← L.vertexMap_self, h4, h3]
    refine ⟨h01.1, h01.2, fun k l hkl => ?_, fun f hf => ?_⟩
    · exact key (hin k l hkl).1 (hin k l hkl).2 (Equiv.swap_apply_right _ _)
    · refine key (hout f hf).1 (hout f hf).2 ?_
      rw [(backFace_twoThree he he' hee hf).2,
        (backFace_twoThree he he' hee (partner_outer hA he hp hf)).2]
      simp [K.vertexMap_self]

end TwoThree

/-! ### Undoing a cut -/

/-- The mask of the marked corners after a replacement. -/
theorem ideal_rebuild {n : ℕ} (hn : n < (R.rebuild A).length) :
    ((R.rebuild A).getD n default).ideal = if n < R.newSize then R.ideal A n
      else (A.getD (n - R.newSize + R.oldSize) default).ideal := by
  have hl := hn
  rw [Block.length_rebuild] at hl
  simp only [Block.rebuild, List.getD_eq_getElem?_getD]
  by_cases h : n < R.newSize
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [List.getElem?_append_right (by simpa using h), List.length_map, List.length_range,
      List.getElem?_map, List.getElem?_drop, if_neg h, Nat.add_comm (n - R.newSize) R.oldSize,
      List.getElem?_eq_getElem (show R.oldSize + (n - R.newSize) < A.length by omega)]
    simp

/-- A rule with the correspondences of faces exchanged leads back to the table. -/
theorem rebuild_rebuild (hR : R.IsBlock) (hA : R.IsClean A) (ho : R'.oldSize = R.newSize)
    (hs : R'.newSize = R.oldSize) (hpull : R'.pull = R.back) (hback : R'.back = R.pull)
    (hinner : ∀ s < R.oldSize, ∀ c, R.back s c = none →
      (A.getD s default).face c = R'.inner s c)
    (hideal : ∀ s < R.oldSize, (A.getD s default).ideal = R'.ideal (R.rebuild A) s) :
    R'.rebuild (R.rebuild A) = A := by
  have hA1 := hA.1
  have hl : (R'.rebuild (R.rebuild A)).length = A.length := by
    rw [Block.length_rebuild, Block.length_rebuild]
    omega
  have hpull' : R'.pullFace = R.backFace := by
    funext s c
    rw [Block.pullFace, Block.backFace, ho, hs, hpull]
  have hback' : R'.backFace = R.pullFace := by
    funext n b
    rw [Block.pullFace, Block.backFace, ho, hs, hback]
  have get (T : Table) {j : ℕ} (hj : j < T.length) : T[j] = T.getD j default := by
    simp [List.getD_eq_getElem?_getD, hj]
  refine List.ext_getElem hl fun i hi hi' => ?_
  rw [get _ hi, get _ hi']
  refine cell_ext (fun c => ?_) ?_
  · rw [Block.face_rebuild hi, Block.newEntry, hpull']
    rcases h : R.backFace i c with _ | ⟨n, r⟩
    · have hi0 : i < R.oldSize := by
        by_contra hi0
        rw [Block.backFace, if_neg hi0] at h
        cases h
      rw [Block.backFace, if_pos hi0] at h
      exact (hinner i hi0 c h).symm
    · obtain ⟨⟨n', r'⟩, h'⟩ := Option.isSome_iff_exists.1 (hA.2 i hi' c (by simp [h]))
      have hn : n < (R.rebuild A).length := by
        rw [Block.length_rebuild]
        by_cases hi0 : i < R.oldSize
        · rw [Block.backFace, if_pos hi0] at h
          have := (hR.2 i hi0 c n r h).1
          omega
        · rw [Block.backFace, if_neg hi0, Option.some.injEq, Prod.mk.injEq] at h
          omega
      obtain ⟨h1, h2⟩ := face_outer hR hn h h'
      obtain ⟨p', hp', hpr', -⟩ := hR.backFace_spec h'
      simp only [Block.remap, h1, h2, hback', hp', Option.getD_some]
      rw [show p' ∘ across (R.rebuild A) n (r c) ∘ r = across A i c from
        funext fun d => (congrArg p' (h2 d)).trans (congrFun hpr' _)]
      exact entry_div_mod _
  · rw [ideal_rebuild hi]
    split_ifs with h
    · exact (hideal i (hs ▸ h)).symm
    · rw [ideal_rebuild (by rw [Block.length_rebuild]; omega), if_neg (by omega)]
      congr 2
      omega

/-! ### The moves -/

theorem Describes.of_isIso {σ : Type u} {σ' : Type v} {K : TetrahedralGluing σ}
    {K' : TetrahedralGluing σ'} (h : Describes A K') (hK : K.IsIso K') : Describes A K :=
  let ⟨g, I, hg, h⟩ := h
  ⟨g, I, hK.trans hg, h⟩

theorem length_rebuild_eq {s t m : ℕ} (hs : R.oldSize = s) (ht : R.newSize = t)
    (hl : A.length = s + m) : (R.rebuild A).length = t + m := by
  rw [Block.length_rebuild]
  omega

/-- A 2–3 move of gluings is one of tables, which is undone by the inverse rule. -/
theorem exists_of_isTwoThreeMove {σ σ' : Type v} [Finite σ] {K : TetrahedralGluing σ}
    {L : TetrahedralGluing σ'} (h : K.IsTwoThreeMove L) :
    ∃ A, IsPyramidPair A ∧ threeTwoBlock.rebuild (twoThreeBlock.rebuild A) = A ∧
      Describes A K ∧ Describes (twoThreeBlock.rebuild A) L := by
  obtain ⟨τ, K₀, L₀, h, hK, hL⟩ := h
  have : Finite (τ ⊕ Fin 2) := Finite.of_equiv _ hK.choose
  have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 2))
  obtain ⟨A, hl, hA, h0⟩ := exists_table K₀ (numbering τ 2 rfl)
  have he : ∀ i, (((numbering τ 2 rfl).trans (finCongr hl)) (.inr i) : ℕ) = i :=
    numbering_inr τ rfl
  have hl' : (twoThreeBlock.rebuild A).length = 3 + Nat.card τ :=
    length_rebuild_eq rfl rfl hl.symm
  have he' : ∀ i, (numbering τ 3 hl' (.inr i) : ℕ) = i := numbering_inr τ hl'
  have hee (t : τ) : (numbering τ 3 hl' (.inl t) : ℕ) + 2 =
      ((numbering τ 2 rfl).trans (finCongr hl)) (.inl t) + 3 := by
    change _ = (numbering τ 2 rfl (.inl t) : ℕ) + 3
    rw [numbering_inl, numbering_inl]
    omega
  have hp : IsPyramidPair A := (isPyramidPair_iff hA he).2 ⟨h.1, h.2.1⟩
  refine ⟨A, hp, ?_, (describes_of_isTableOf hA).of_isIso hK,
    (describes_of_isTableOf ((isMove23_iff hA he hp he' hee).1 h)).of_isIso hL⟩
  refine rebuild_rebuild isBlock_twoThreeBlock (isClean_twoThreeBlock hA he hp) rfl rfl rfl rfl
    (fun s hs c hc => ?_) fun s hs => ?_
  · have hc3 : (c : ℕ) = 3 := by
      by_contra h3
      simp only [twoThreeBlock, if_neg h3] at hc
      split_ifs at hc
    obtain rfl : c = 3 := Fin.ext hc3
    have hs : s = 0 ∨ s = 1 := by simp only [twoThreeBlock] at hs; omega
    rw [← entry_div_mod ((A.getD s default).face 3)]
    obtain rfl | rfl := hs
    · exact congrArg₂ entry hp.target_zero hp.across_zero
    · exact congrArg₂ entry hp.target_one hp.across_one
  · have h1 (n : ℕ) (a : Fin 4) : isIdeal A n a = false := by rw [isIdeal, h0]; simp
    have h2 {n : ℕ} (hn : n < 3) (a : Fin 4) : isIdeal (twoThreeBlock.rebuild A) n a = false := by
      rw [Block.isIdeal_rebuild (by omega), if_pos (show n < twoThreeBlock.newSize from hn)]
      simp [twoThreeBlock, h1]
    rw [h0]
    have hs : s = 0 ∨ s = 1 := by simp only [twoThreeBlock] at hs; omega
    obtain rfl | rfl := hs <;>
      simp [threeTwoBlock, h2 (show 0 < 3 by norm_num), h2 (show 1 < 3 by norm_num)]

/-- A 2–3 move of tables is one of the gluings that they describe. -/
theorem isTwoThreeMove_of_describes {σ σ' : Type v} {K : TetrahedralGluing σ}
    {L : TetrahedralGluing σ'} (hp : IsPyramidPair A) (hK : Describes A K)
    (hL : Describes (twoThreeBlock.rebuild A) L) : K.IsTwoThreeMove L := by
  let τ := ULift.{v} (Fin (A.length - 2))
  have hl : A.length = 2 + Nat.card τ := by
    have := hp.two_le
    simp [τ]
    omega
  have hl' : (twoThreeBlock.rebuild A).length = 3 + Nat.card τ := length_rebuild_eq rfl rfl hl
  obtain ⟨K₀, I, hK, hA⟩ := hK.exists_isTableOf (numbering τ 2 hl)
  obtain ⟨L₀, J, hL, hB⟩ := hL.exists_isTableOf (numbering τ 3 hl')
  refine ⟨τ, K₀, L₀, (isMove23_iff hA (numbering_inr τ hl) hp (numbering_inr τ hl') fun t => ?_).2
    ⟨hB.target_eq, hB.across_eq, fun _ _ => Iff.rfl⟩, hK, hL⟩
  rw [numbering_inl, numbering_inl]
  omega

/-- **The 2–3 move by codes.** Two gluings of finitely many tetrahedra are related by the official
2–3 move exactly when they have tables of which the second is the first with its first two
tetrahedra, glued along their last faces, replaced according to `twoThreeCode`. -/
theorem isTwoThreeMove_iff_twoThreeCode {σ σ' : Type v} [Finite σ] (K : TetrahedralGluing σ)
    (L : TetrahedralGluing σ') :
    K.IsTwoThreeMove L ↔ ∃ A B, IsPyramidPair A ∧ Replaces twoThreeCode 2 3 A B ∧
      Describes A K ∧ Describes B L := by
  constructor
  · intro h
    obtain ⟨A, hp, -, hK, hL⟩ := exists_of_isTwoThreeMove h
    exact ⟨A, _, hp, ⟨hp.two_le, _, isCodeOf_twoThreeCode, rfl, rfl, rfl⟩, hK, hL⟩
  · rintro ⟨A, B, hp, ⟨-, R, hR, ho, hs, rfl⟩, hK, hL⟩
    refine isTwoThreeMove_of_describes hp hK (hL.congr ?_ fun n hn =>
      face_rebuild_eq hR isCodeOf_twoThreeCode ho hs hn)
    rw [Block.length_rebuild, Block.length_rebuild, ho, hs]
    rfl

/-- **The 3–2 move by codes.** Two gluings of finitely many tetrahedra are related by the official
2–3 move exactly when they have tables of which the first is the second with its first three
tetrahedra replaced according to `threeTwoCode`, and this is undone by `twoThreeCode`. -/
theorem isTwoThreeMove_iff_threeTwoCode {σ σ' : Type v} [Finite σ] (K : TetrahedralGluing σ)
    (L : TetrahedralGluing σ') :
    K.IsTwoThreeMove L ↔ ∃ A B, IsPyramidPair A ∧ Replaces threeTwoCode 3 2 B A ∧
      Replaces twoThreeCode 2 3 A B ∧ Describes A K ∧ Describes B L := by
  constructor
  · intro h
    obtain ⟨A, hp, hB, hK, hL⟩ := exists_of_isTwoThreeMove h
    have := hp.two_le
    refine ⟨A, _, hp, ⟨?_, _, isCodeOf_threeTwoCode, rfl, rfl, hB⟩,
      ⟨hp.two_le, _, isCodeOf_twoThreeCode, rfl, rfl, rfl⟩, hK, hL⟩
    rw [Block.length_rebuild]
    exact Nat.le_add_left _ _
  · rintro ⟨A, B, hp, -, h, hK, hL⟩
    exact (isTwoThreeMove_iff_twoThreeCode K L).2 ⟨A, B, hp, h, hK, hL⟩

/-- **The 4–1 move by codes.** Two gluings of finitely many tetrahedra are related by the official
1–4 move exactly when they have tables of which the first is the second with its first four
tetrahedra replaced according to `unstarCode`, and this is undone by `starCode`. -/
theorem isOneFourMove_iff_unstarCode {σ σ' : Type u} [Finite σ]
    (K : TetrahedralGluing σ) (L : TetrahedralGluing σ') :
    IsOneFourMove K L ↔ ∃ A B, Replaces unstarCode 4 1 B A ∧ Replaces starCode 1 4 A B ∧
      Describes A K ∧ Describes B L := by
  let single (τ : Type u) : τ ⊕ Unit ≃ τ ⊕ Fin 1 :=
    (Equiv.refl τ).sumCongr (Equiv.equivPUnit (Fin 1)).symm
  constructor
  · rintro ⟨τ, K₀, L₀, h, hK, hL⟩
    have : Finite (τ ⊕ Unit) := Finite.of_equiv _ hK.choose
    have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Unit))
    obtain ⟨A, hl, hA, h0⟩ := exists_table K₀ ((single τ).trans (numbering τ 1 rfl))
    have hl1 : 1 ≤ A.length := by omega
    have hl' : (starBlock.rebuild A).length = 4 + Nat.card τ := length_rebuild_eq rfl rfl hl.symm
    have hB := (isStarring_iff hA (numbering_inr τ rfl 0) (numbering_inr τ hl') fun t => by
      change _ = (numbering τ 1 rfl (.inl t) : ℕ) + 4
      rw [numbering_inl, numbering_inl]
      omega).1 h
    have hback : unstarBlock.rebuild (starBlock.rebuild A) = A := by
      refine rebuild_rebuild isBlock_starBlock (isClean_starBlock hl1) rfl rfl rfl rfl
        (fun s _ c hc => by simp [starBlock] at hc) fun s hs => ?_
      have h1 (n : ℕ) (a : Fin 4) : isIdeal A n a = false := by rw [isIdeal, h0]; simp
      have h2 {n : ℕ} (hn : n < 4) (a : Fin 4) : isIdeal (starBlock.rebuild A) n a = false := by
        rw [Block.isIdeal_rebuild (by omega), if_pos (show n < starBlock.newSize from hn)]
        simp [starBlock, h1]
      rw [h0]
      simp [unstarBlock, h2 (show 0 < 4 by norm_num), h2 (show 1 < 4 by norm_num)]
    exact ⟨A, _, ⟨by omega, _, isCodeOf_unstarCode, rfl, rfl, hback⟩,
      ⟨hl1, _, isCodeOf_starCode, rfl, rfl, rfl⟩, (describes_of_isTableOf hA).of_isIso hK,
      (describes_of_isTableOf hB).of_isIso hL⟩
  · rintro ⟨A, B, -, ⟨hl1, R, hR, ho, hs, rfl⟩, hK, hL⟩
    let τ := ULift.{u} (Fin (A.length - 1))
    have hl : A.length = 1 + Nat.card τ := by
      simp [τ]
      omega
    have hl' : (starBlock.rebuild A).length = 4 + Nat.card τ := length_rebuild_eq rfl rfl hl
    replace hL : Describes (starBlock.rebuild A) L :=
      hL.congr (by rw [hl', length_rebuild_eq ho hs hl]) fun n hn =>
        face_rebuild_eq hR isCodeOf_starCode ho hs hn
    obtain ⟨K₀, I, hK, hA⟩ := hK.exists_isTableOf ((single τ).trans (numbering τ 1 hl))
    obtain ⟨L₀, J, hL, hB⟩ := hL.exists_isTableOf (numbering τ 4 hl')
    refine ⟨τ, K₀, L₀, (isStarring_iff hA (numbering_inr τ hl 0) (numbering_inr τ hl') fun t => ?_).2
      ⟨hB.target_eq, hB.across_eq, fun _ _ => Iff.rfl⟩, hK, hL⟩
    change _ = (numbering τ 1 hl (.inl t) : ℕ) + 4
    rw [numbering_inl, numbering_inl]
    omega

end Published3.Links.PachnerCodes

end
