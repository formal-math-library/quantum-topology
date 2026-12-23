/-
Families of equations over a line which have a long neck on one side only.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Sweeps

/-!
# Families over a line

A wall inside of a part is a neck, and with given data on both sides and elsewhere there is a family
of equations over a line: for large times the neck becomes longer and longer, and for large negative
times nothing changes.

## Main results

* `FurtherProofs.Orbifold.WallPart.Neck.Joins.coincidesAt`: joined data are determined by those on
  both sides.
* `FurtherProofs.Orbifold.WallPart.Neck.exists_coincidesAt_joined`: corners between a neck and a
  constant face.
* `FurtherProofs.Orbifold.WallPart.Neck.exists_isComplete_line`: **families over a line**.
* `FurtherProofs.Orbifold.WallPart.exists_isComplete_line`: families over a line between two
  families without parameters.
-/

open scoped Manifold ContDiff
open Manifold Filter
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.SingularCube (faceMap_faceTime faceTime)

namespace FurtherProofs.Orbifold.WallPart

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r c : ℝ} {S : Slab r} {κ κ₁ κ₂ κ' κ'' : Type}
  {N : κ → SliceDatum (𝓡 3)} {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)}
  {w : ∀ k, Wall F (N k) r} {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r} {ε : κ → ℝ}
  {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {X : WallPart w ε} {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂}
  {K : SliceDatum (𝓡 3)} {u : Wall F K r} {N' : κ' → SliceDatum (𝓡 3)}
  {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ} {ε'' : κ'' → ℝ} {i : κ' ⊕ κ'' ≃ κ}
  {i₁ : Unit ⊕ κ' ≃ κ₁} {i₂ : Unit ⊕ κ'' ≃ κ₂} {Λ Λ₁ Λ' Λ'' Λ₁' Λ₁'' : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
  [NormedAddCommGroup Λ₁'] [NormedSpace ℝ Λ₁'] [NormedAddCommGroup Λ₁''] [NormedSpace ℝ Λ₁'']

/-- **Joined data** are determined by those on both sides of the neck. -/
theorem Neck.Joins.coincidesAt {n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂} {t : ℝ}
    {P : Family X.bundle Λ} {l : Λ} {P' : Family Y.bundle Λ'} {l' : Λ'} {P'' : Family Z.bundle Λ''}
    {l'' : Λ''} (h : n.Joins S t P l P' l' P'' l'') {Q : Family X.bundle Λ₁} {m : Λ₁}
    {Q' : Family Y.bundle Λ₁'} {m' : Λ₁'} {Q'' : Family Z.bundle Λ₁''} {m'' : Λ₁''}
    (h₁ : n.Joins S t Q m Q' m' Q'' m'') (h' : P'.CoincidesAt l' Q' m')
    (h'' : P''.CoincidesAt l'' Q'' m'') : P.CoincidesAt l Q m := by
  obtain ⟨q, k1, k2, k3⟩ := h
  obtain ⟨q', k1', k2', k3'⟩ := h₁
  have h4 : q.CoincidesAt () q' () := ((k1.congr_left h').swap.congr_left h'').coincidesAt
    n.joinsEnds.isIdentification_right n.joinsEnds.isIdentification_left k1'.swap
  have h5 : (P.inFrames X.ends n.metric_eq_one).CoincidesAt l
      (Q.inFrames X.ends n.metric_eq_one) m :=
    ⟨k2.trans ((congrArg _ h4.1).trans k2'.symm),
      fun A hA => (k3 A hA).trans ((h4.2 A hA).trans (k3' A hA).symm)⟩
  exact h5.of_stretch

/-- **Corners** between a face where the data are joined and one where they do not change in one
direction. -/
theorem Neck.exists_coincidesAt_joined {n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂}
    {P P₁ : Family X.bundle Λ} {P' : Family Y.bundle Λ'} {P'' : Family Z.bundle Λ''}
    {e : ((Λ' × Λ'') × ℝ) ≃L[ℝ] Λ} {g : Λ' × Λ'' → ℝ} (h : n.IsJoinedAlong S P P' P'' e g)
    {Q : Family X.bundle Λ₁} {e₁ : (Λ₁ × ℝ) ≃L[ℝ] Λ} {g₁ : Λ₁ → ℝ}
    (h₁ : ∃ a, ∀ l, a ≤ faceTime e₁ g₁ l → P₁.CoincidesAt l Q (e₁.symm l).1)
    {Q' : Family Y.bundle Unit} {Q'' : Family Z.bundle Unit} {s : ℝ → Λ₁}
    (hQ : ∀ᶠ t in atTop, n.Joins S t Q (s t) Q' () Q'' ())
    (hl : ∃ a, ∀ l, a ≤ faceTime e₁ g₁ l → s (faceTime e g l) = (e₁.symm l).1 ∧
      P'.CoincidesAt (e.symm l).1.1 Q' () ∧ P''.CoincidesAt (e.symm l).1.2 Q'' ()) :
    ∃ a, ∀ l, a ≤ faceTime e g l → a ≤ faceTime e₁ g₁ l → P.CoincidesAt l P₁ l := by
  obtain ⟨a₁, h⟩ := h
  obtain ⟨a₂, h₁⟩ := h₁
  obtain ⟨a₃, h2⟩ := eventually_atTop.1 hQ
  obtain ⟨a₄, h3⟩ := hl
  refine ⟨max (max a₁ a₂) (max a₃ a₄), fun l hl hl' => ?_⟩
  simp only [max_le_iff] at hl hl'
  obtain ⟨h4, h5, h6⟩ := h3 l hl'.2.2
  have h7 := h _ hl.1.1 (e.symm l).1.1 (e.symm l).1.2
  rw [Prod.mk.eta, faceMap_faceTime] at h7
  exact (Joins.coincidesAt (n := n) h7 (h2 _ hl.2.1) h5 h6).trans (h4 ▸ (h₁ l hl'.1.2).symm)

/-- **Corners** between a neck with fixed data before it and a constant face. -/
theorem Neck.exists_coincidesAt_constant {n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂}
    {P P₁ : Family X.bundle Λ} {P' : Family Y.bundle Unit} {P'' : Family Z.bundle Λ''}
    {e : ((Unit × Λ'') × ℝ) ≃L[ℝ] Λ} {g : Unit × Λ'' → ℝ} (h : n.IsJoinedAlong S P P' P'' e g)
    {Q : Family X.bundle Λ₁} {e₁ : (Λ₁ × ℝ) ≃L[ℝ] Λ} {g₁ : Λ₁ → ℝ}
    (h₁ : ∃ a, ∀ l, a ≤ faceTime e₁ g₁ l → P₁.CoincidesAt l Q (e₁.symm l).1)
    {Q'' : Family Z.bundle Unit} {s : ℝ → Λ₁} (hQ : ∀ᶠ t in atTop, n.Joins S t Q (s t) P' () Q'' ())
    (hl : ∃ a, ∀ l, a ≤ faceTime e₁ g₁ l →
      s (faceTime e g l) = (e₁.symm l).1 ∧ P''.CoincidesAt (e.symm l).1.2 Q'' ()) :
    ∃ a, ∀ l, a ≤ faceTime e g l → a ≤ faceTime e₁ g₁ l → P.CoincidesAt l P₁ l :=
  n.exists_coincidesAt_joined h h₁ hQ (hl.imp fun _ hl l h =>
    ⟨(hl l h).1, ⟨rfl, fun _ _ => rfl⟩, (hl l h).2⟩)

variable [Finite κ]

/-- Complete families over a line which are given near both ends. -/
private theorem exists_isComplete_of_ends {N : κ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r}
    {X : WallPart w ε} (hN : ∀ k, (N k).IsMorse)
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣) (hc : 2 ≤ c)
    {f f' : ℝ → ℝ} {p p' : Family X.bundle ℝ → Prop} (hf : X.HasFace c f p)
    (hf' : X.HasFace c f' p') {b : ℝ} (h : ∀ t, f t = t - b) (h' : ∀ t, f' t = -t) :
    ∃ P, X.IsComplete P (c + 2) ∧ p P ∧ p' P := by
  let k (i : Bool) : ℝ → ℝ := i.rec f' f
  let q (i : Bool) : Family X.bundle ℝ → Prop := i.rec p' p
  have h1 (t : ℝ) (ht : |b| + 1 ≤ k true t) (ht' : |b| + 1 ≤ k false t) : False := by
    have h1 : |b| + 1 ≤ t - b := ht.trans_eq (h t)
    have h2 : |b| + 1 ≤ -t := ht'.trans_eq (h' t)
    linarith [neg_abs_le b, abs_nonneg b]
  have h2 : cocompact ℝ ≤ ⨆ i, comap (k i) atTop := by
    rw [cocompact_eq_atBot_atTop]
    exact sup_le ((tendsto_neg_atBot_atTop.congr fun t => (h' t).symm).le_comap.trans
      (le_iSup (fun i => comap (k i) atTop) false))
      (((tendsto_atTop_add_const_right atTop (-b) tendsto_id).congr fun t => (h t).symm
        ).le_comap.trans (le_iSup (fun i => comap (k i) atTop) true))
  obtain ⟨P, hP, hp⟩ := exists_isComplete_of_hasFace hN h𝓣 hc (f := k) (p := q) (Bool.rec hf' hf) h2
    <| by
      rintro (_ | _) (_ | _) P P' h - -
      exacts [(h rfl).elim, ⟨_, fun t ht ht' => (h1 t ht' ht).elim⟩,
        ⟨_, fun t ht ht' => (h1 t ht ht').elim⟩, (h rfl).elim]
  exact ⟨P, hP, hp true, hp false⟩

/-- **A family over a line** which is joined in a neck for large parameters and does not change for
small ones. -/
theorem Neck.exists_isComplete_line [Finite κ₁] [Finite κ₂] [FiniteDimensional ℝ Λ']
    [FiniteDimensional ℝ Λ''] [Unique (Λ' × Λ'')] (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hK : K.IsMorse) (hN : ∀ k, (N k).IsMorse)
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣) (hc : 2 ≤ c)
    (hr : c + 2 ≤ r) (hS : c ≤ S.lower) (hS' : S.upper + c ≤ 2 * r) {P' : Family Y.bundle Λ'}
    (hP' : Y.IsComplete P' c) {P'' : Family Z.bundle Λ''} (hP'' : Z.IsComplete P'' c)
    {Q : Family X.bundle Unit} (hQ : X.IsAlmostComplete Q c) (b : ℝ) :
    ∃ P : Family X.bundle ℝ, X.IsComplete P (c + 7) ∧
      n.IsJoinedAlong S P P' P'' (.uniqueProd ℝ ℝ (Λ' × Λ'')) (fun _ => b) ∧
        ∃ a, ∀ t ≤ a, P.CoincidesAt t Q () := by
  let e : (Unit × ℝ) ≃L[ℝ] ℝ := (ContinuousLinearEquiv.uniqueProd ℝ ℝ Unit).trans (.neg ℝ)
  obtain ⟨P, hP, h1, a, ha⟩ := exists_isComplete_of_ends hN h𝓣 (c := c + 5) (by linarith)
    (n.hasFace hM hK hN hc hr hS hS' hP' hP'' (.uniqueProd ℝ ℝ (Λ' × Λ''))
      (contDiff_const (c := b)))
    ((hQ.mono (by linarith)).hasFace hM hN e (contDiff_const (c := (0 : ℝ)))) (fun _ => rfl)
    fun t => sub_zero _
  refine ⟨P, hP.mono (by linarith), h1, -a, fun t ht => ha t ?_⟩
  linarith [show faceTime e (fun _ => 0) t = -t from sub_zero _]

/-- **A family over a line** between two families without parameters. -/
theorem exists_isComplete_line {Q Q' : Family X.bundle Unit}
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hN : ∀ k, (N k).IsMorse)
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣) (hc : 2 ≤ c)
    (hQ : X.IsAlmostComplete Q c) (hQ' : X.IsAlmostComplete Q' c) :
    ∃ P : Family X.bundle ℝ, X.IsComplete P (c + 2) ∧ (∃ a, ∀ t ≥ a, P.CoincidesAt t Q ()) ∧
      ∃ a, ∀ t ≤ a, P.CoincidesAt t Q' () := by
  let e : (Unit × ℝ) ≃L[ℝ] ℝ := .uniqueProd ℝ ℝ Unit
  have h1 (t : ℝ) : faceTime e (fun _ => 0) t = t - 0 := rfl
  have h2 (t : ℝ) : faceTime (e.trans (.neg ℝ)) (fun _ => 0) t = -t := sub_zero _
  obtain ⟨P, hP, ⟨a, ha⟩, a', ha'⟩ := exists_isComplete_of_ends hN h𝓣 hc
    (hQ.hasFace hM hN e (contDiff_const (c := (0 : ℝ))))
    (hQ'.hasFace hM hN (e.trans (.neg ℝ)) (contDiff_const (c := (0 : ℝ)))) h1 h2
  exact ⟨P, hP, ⟨a, fun t ht => ha t (by rwa [h1, sub_zero])⟩, -a', fun t ht => ha' t (by
    rw [h2]
    linarith)⟩

end FurtherProofs.Orbifold.WallPart
