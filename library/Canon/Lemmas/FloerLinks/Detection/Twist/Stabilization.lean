/-
Twisted tilde grid complexes under a stabilization next to an `X`.
-/
import Canon.Lemmas.FloerLinks.Detection.Twist.Symmetry
import Canon.Lemmas.Grid.StabilizationComponent
import Canon.Lemmas.Grid.StabilizationXMinusHat

/-!
# Twisted tilde complexes: stabilization

At the block of a stabilization next to an `X` the row with two decorations in the block has
non-zero weights outside it, and the pair split off by the destabilisation and the weight of the
merged cell vanish.  So the twisted tilde complex of the stabilized diagram is, up to homotopy,
two copies of that of the diagram for the merged weights, whose pairings are the same.

## Main results

* `FloerLinks.Detection.twistPairing_eq_of_agree`: the values at the decorations do not
  matter for the pairings.
* `FloerLinks.Detection.twistedTildeVanishes_stabilizationX`.
-/

open Finset Equiv Grid Grid.Diagram

namespace FloerLinks.Detection

variable {n l : ℕ} {k : Type*} [Field k] {G : Grid.Diagram n}

/-- **The values at the decorations do not matter**: a pairing may be computed with any non-zero
weights that agree with the twist elsewhere. -/
theorem twistPairing_eq_of_agree {lab : Fin n → Fin l} (hlab : ∀ c, lab (G.next c) = lab c)
    {w F : Fin n × Fin n → k} (hF : ∀ p, F p ≠ 0) (hw : IsTwist G w)
    (hag : ∀ p, w p ≠ 0 → F p = w p) (i : Fin l) :
    twistPairing G lab w i =
      ∏ c ∈ univ.filter (fun c => lab c = i), (∏ x, F (x, G.O c)) / ∏ y, F (c, y) := by
  set d : Fin n × Fin n → k := fun p => F p / fillWeight w p with hd
  have hd0 : ∀ p, d p ≠ 0 := fun p => div_ne_zero (hF p) (fillWeight_ne_zero w p)
  have hoff : ∀ p, p.2 ≠ G.O p.1 → p.2 ≠ G.X p.1 → d p = 1 := fun p h1 h2 => by
    have h : w p ≠ 0 := fun h => ((hw p).1 h).elim h1 h2
    simp only [hd, fillWeight_of_ne_zero h, hag p h, div_self h]
  have hnext : ∀ c, G.X (G.next c) = G.O c := fun c => by
    rw [G.next_apply, Equiv.apply_symm_apply]
  have hFd : ∀ p, F p = fillWeight w p * d p := fun p =>
    (mul_div_cancel₀ _ (fillWeight_ne_zero w p)).symm
  have hcol : ∀ c, ∏ y, d (c, y) = d (c, G.O c) * d (c, G.X c) := fun c =>
    Fintype.prod_eq_mul _ _ (G.O_ne_X c) fun y hy => hoff _ hy.1 hy.2
  have hrow : ∀ c, ∏ x, d (x, G.O c) = d (c, G.O c) * d (G.next c, G.X (G.next c)) := fun c => by
    rw [hnext]
    refine Fintype.prod_eq_mul _ _ (G.next_ne c).symm fun x hx =>
      hoff _ (fun h => hx.1 (G.O.injective h).symm) fun h => hx.2 (G.X.injective ?_)
    rw [hnext]
    exact h.symm
  have hcancel : ∏ c ∈ univ.filter (fun c => lab c = i), (∏ x, d (x, G.O c)) / ∏ y, d (c, y) =
      1 := by
    simp only [hrow, hcol, prod_div_distrib, prod_mul_distrib]
    rw [prod_equiv G.next (s := univ.filter fun c => lab c = i)
      (t := univ.filter fun c => lab c = i) (g := fun c => d (c, G.X c))
      (fun c => by simp [hlab]) fun c _ => rfl]
    exact div_self (mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => hd0 _)
      (prod_ne_zero_iff.2 fun _ _ => hd0 _))
  simp only [twistPairing, twistRatio, hFd, prod_mul_distrib, mul_div_mul_comm]
  rw [hcancel, mul_one]

/-- The rows or columns that are merged, as a product. -/
theorem prod_prod_merged {A : Type*} [CommMonoid A] (a b : Fin n)
    (f : Fin (n + 1) × Fin (n + 1) → A)
    (q : Fin n) :
    (∏ x : Fin n, ∏ p ∈ univ.filter (fun p : Fin (n + 1) × Fin (n + 1) =>
        (a.predAbove p.1, b.predAbove p.2) = (x, q)), f p) =
      ∏ r ∈ univ.filter (fun r => b.predAbove r = q), ∏ x, f (x, r) := by
  rw [prod_comm' (s := univ.filter fun r => b.predAbove r = q) (t := fun _ => univ)
    (t' := univ) (s' := fun _ => univ.filter fun r => b.predAbove r = q) (by simp),
    ← prod_product']
  rw [← prod_fiberwise (univ ×ˢ univ.filter fun r => b.predAbove r = q)
    (fun p : Fin (n + 1) × Fin (n + 1) => a.predAbove p.1) f]
  refine prod_congr rfl fun x _ => prod_congr ?_ fun _ _ => rfl
  ext p
  simp [and_comm]

/-- The rows or columns that are merged, with the coordinates exchanged. -/
theorem prod_prod_merged' {A : Type*} [CommMonoid A] (a b : Fin n)
    (f : Fin (n + 1) × Fin (n + 1) → A) (q : Fin n) :
    (∏ y : Fin n, ∏ p ∈ univ.filter (fun p : Fin (n + 1) × Fin (n + 1) =>
        (a.predAbove p.1, b.predAbove p.2) = (q, y)), f p) =
      ∏ r ∈ univ.filter (fun r => a.predAbove r = q), ∏ y, f (r, y) := by
  rw [← prod_prod_merged b a (fun p => f (p.2, p.1)) q]
  refine prod_congr rfl fun y _ => prod_equiv (Equiv.prodComm _ _) (fun p => ?_) fun p _ => rfl
  simp [and_comm]

variable {G' : Grid.Diagram (n + 1)} {j : Fin n} {p rO rX : Fin (n + 1)}

/-- Merging undoes the insertion of a column of the block. -/
theorem predAbove_succAbove' {q : Fin (n + 1)} {c : Fin n} (hq : q = c.castSucc ∨ q = c.succ)
    (i : Fin n) : c.predAbove (q.succAbove i) = i := by
  rcases hq with rfl | rfl
  · rw [Fin.predAbove_succAbove]
  rcases le_or_gt i c with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h),
      Fin.predAbove_castSucc_of_le _ _ h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h),
      Fin.predAbove_succ_of_le _ _ h.le]

/-- Merging undoes the splitting of the row. -/
theorem predAbove_splitRow {t : Fin (n + 1)} (ht : t = j.castSucc ∨ t = j.succ) (a : Fin n) :
    j.predAbove (splitRow j t a) = a := by
  rcases splitRow_eq j ht a with h | ⟨h, rfl⟩
  · rw [h, predAbove_succAbove' (Or.inr rfl)]
  · rw [h]
    exact (predAbove_eq_self_iff a _).2 (Or.inr rfl)

/-- **Stabilization next to an `X`.** -/
theorem twistedTildeVanishes_stabilizationX (h : G.StabX G' j p rO rX)
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp (p.succAbove c)) = e (G.comp c)) (τ : Fin l → k) :
    TwistedTildeVanishes G' e' τ ↔ TwistedTildeVanishes G e τ := by
  classical
  refine twistedTildeVanishes_congr (fun h0 h1 => ⟨h0, h1⟩) fun w hw hp => ?_
  set c := G.X.symm j with hc
  have hXc : G.X c = j := G.X.apply_symm_apply j
  have hpc : p = c.castSucc ∨ p = c.succ := h.col
  have hrO : rO = j.castSucc ∨ rO = j.succ := h.rows.imp And.left And.left
  have hrX : rX = j.castSucc ∨ rX = j.succ := by
    rcases h.rows with ⟨-, h'⟩ | ⟨-, h'⟩
    exacts [Or.inr h', Or.inl h']
  set q := p.succAbove c with hq
  have hqp : q ≠ p := Fin.succAbove_ne p c
  have hqc : ∀ b : Bool, blockCol c b = p ∨ blockCol c b = q := fun b => by
    rcases hpc with rfl | rfl <;> cases b <;>
      simp [blockCol, hq, Fin.succAbove_castSucc_self, Fin.succAbove_succ_self]
  have hbne : ∀ b : Bool, blockCol c b ≠ blockCol c (!b) := fun b => by
    cases b <;> simp [blockCol, Fin.ext_iff]
  let up : Bool := decide (rX = j.succ)
  have hne' : j.castSucc ≠ j.succ := ne_of_lt Fin.castSucc_lt_succ
  have hup : blockRow j up = rX ∧ blockRow j (!up) = rO := by
    rcases h.rows with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [blockRow, up, h1, h2, hne']
  have hzero : w (p, rX) = 0 ∧ w (p, rO) = 0 ∧ w (q, rX) = 0 := by
    refine ⟨(hw _).2 (Or.inl h.O_new.symm), (hw _).2 (Or.inr h.X_new.symm),
      (hw _).2 (Or.inr ?_)⟩
    rw [hq, h.X_succAbove, hXc, splitRow_self]
  have hblock : ∀ (x : Fin (n + 1)), x ≠ c.castSucc → x ≠ c.succ → ∀ y,
      offBlock w (c.succ, j.succ) (x, y) = w (x, y) := fun x h1 h2 y => by
    rw [offBlock_succ_apply, if_neg (by rintro ⟨h' | h', -⟩ <;> contradiction)]
  have hrow : rowProd (c.succ, j.succ) w (blockRow j up) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun x _ => ?_
    rw [hup.1, offBlock_succ_apply]
    split_ifs with hx
    · exact one_ne_zero
    intro hz
    refine hx ⟨?_, hrX⟩
    rcases (hw _).1 hz with h' | h'
    · have : x = p := G'.O.injective (h'.symm.trans h.O_new.symm)
      exact this ▸ hpc
    · have : x = q := G'.X.injective (h'.symm.trans (by
        rw [hq, h.X_succAbove, hXc, splitRow_self]))
      rcases hpc with h₁ | h₁ <;>
        simp [this, hq, h₁, Fin.succAbove_castSucc_self, Fin.succAbove_succ_self]
  -- the weights of the block that leave it vanish
  have hout : ∀ b, w (blockCol c b, rO) * colProd (c.succ, j.succ) w (blockCol c b) = 0 := by
    intro b
    rcases hqc b with h' | h'
    · rw [h', hzero.2.1, zero_mul]
    · refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (G'.O q)) ?_)
      rw [h', offBlock_succ_apply, if_neg, (hw _).2 (Or.inl rfl)]
      rintro ⟨-, hy⟩
      have hGc : G.O c ≠ j := fun e => G.O_ne_X c (e.trans hXc.symm)
      rw [hq, h.O_succAbove] at hy
      refine hGc ?_
      have hj := predAbove_splitRow hrO (G.O c)
      rw [(predAbove_eq_self_iff j _).2 hy] at hj
      exact hj.symm
  have hcutrow : ∀ b, w (blockCol c b, rX) = 0 := fun b => by
    rcases hqc b with h' | h' <;> rw [h']
    exacts [hzero.1, hzero.2.2]
  set zi := (rowProd (c.succ, j.succ) w (blockRow j up))⁻¹ with hzi
  have hf : cutFirst c j w up = 0 := by
    rw [cutFirst, hup.1, hup.2, hcutrow, hout, zero_mul, sub_zero]
  have hs : cutSecond c j w up zi = 0 := by
    rw [cutSecond, hup.1, hup.2, hcutrow, mul_right_comm, hout, zero_mul, sub_zero]
  have hm : cutCentre c j w up zi = 0 := by
    rw [cutCentre, hup.2]
    rcases hqc up with h' | h'
    · rw [h', hzero.2.1, zero_mul, zero_mul]
    · rcases hqc (!up) with h'' | h''
      · rw [h'', hzero.2.1, mul_zero]
      · exact absurd (h'.trans h''.symm) (hbne up)
  set W := deletedWeight c j w up zi with hW
  obtain ⟨S'⟩ := nonempty_signAssignment (n + 1)
  obtain ⟨S, E, -⟩ := exists_destabEquiv c j S' w
    (show zi * rowProd (c.succ, j.succ) w (blockRow j up) = 1 from inv_mul_cancel₀ hrow)
  rw [hf, hs] at E
  have hex := isExactMap_pairExtend_zero.symm.trans (isExactMap_of_homotopyEquivalence E)
  have htwist : IsTwist G W := by
    intro a
    rcases eq_or_ne a (c, j) with rfl | ha
    · simp [hW, deletedWeight_self, hm, hXc]
    rw [hW, deletedWeight_of_ne ha, prod_eq_zero_iff]
    constructor
    · rintro ⟨a', ha', hz⟩
      have hmem := (mem_filter.1 ha').2
      rcases Fin.eq_self_or_eq_succAbove p a'.1 with h' | ⟨i, h'⟩
      · refine absurd (hmem.symm.trans (Prod.ext ?_ ?_)) ha
        · exact (predAbove_eq_self_iff c _).2 (h' ▸ hpc)
        · refine (predAbove_eq_self_iff j _).2 ?_
          rcases (hw _).1 hz with h'' | h'' <;> rw [h'] at h''
          · exact (h''.trans h.O_new) ▸ hrX
          · exact (h''.trans h.X_new) ▸ hrO
      · rw [← hmem]
        rcases (hw _).1 hz with h'' | h'' <;> rw [h'] at h''
        · exact Or.inl (by rw [h'', h', h.O_succAbove, predAbove_splitRow hrO,
            predAbove_succAbove' hpc])
        · exact Or.inr (by rw [h'', h', h.X_succAbove, predAbove_splitRow hrX,
            predAbove_succAbove' hpc])
    · intro ha'
      rcases ha' with h' | h'
      · refine ⟨(p.succAbove a.1, G'.O (p.succAbove a.1)), mem_filter.2 ⟨mem_univ _, ?_⟩,
          (hw _).2 (Or.inl rfl)⟩
        rw [h.O_succAbove, predAbove_splitRow hrO, predAbove_succAbove' hpc, ← h']
      · refine ⟨(p.succAbove a.1, G'.X (p.succAbove a.1)), mem_filter.2 ⟨mem_univ _, ?_⟩,
          (hw _).2 (Or.inr rfl)⟩
        rw [h.X_succAbove, predAbove_splitRow hrX, predAbove_succAbove' hpc, ← h']
  refine ⟨S', S, W, htwist, fun i => ?_, hex.symm⟩
  set lab : Fin n → Fin l := fun c => e (G.comp c)
  have hlabc : lab c = lab (G.O.symm j) := by
    refine congrArg e ?_
    rw [← G.comp_next (G.O.symm j), G.next_apply, Equiv.apply_symm_apply]
  have hlabp : e' (G'.comp p) = lab c := by
    rw [h.comp_new, hee', hlabc]
  let F : Fin n × Fin n → k := fun a => ∏ a' ∈ univ.filter
    (fun a' : Fin (n + 1) × Fin (n + 1) => (c.predAbove a'.1, j.predAbove a'.2) = a),
      fillWeight w a'
  rw [twistPairing_eq_of_agree (F := F) (fun c => congrArg e (G.comp_next c))
    (fun a => prod_ne_zero_iff.2 fun _ _ => fillWeight_ne_zero w _) htwist
    (fun a ha => ?_) i, ← hp i]
  · simp only [F, prod_prod_merged, prod_prod_merged', prod_div_distrib, twistPairing, twistRatio]
    have hlab₁ : ∀ x, lab (c.predAbove x) = e' (G'.comp x) := fun x => by
      rcases Fin.eq_self_or_eq_succAbove p x with rfl | ⟨a, rfl⟩
      · rw [hlabp, (predAbove_eq_self_iff c _).2 hpc]
      · rw [predAbove_succAbove' hpc, hee']
    have hlab₂ : ∀ x, lab (G.O.symm (j.predAbove (G'.O x))) = e' (G'.comp x) := fun x => by
      rcases Fin.eq_self_or_eq_succAbove p x with rfl | ⟨a, rfl⟩
      · rw [h.O_new, (predAbove_eq_self_iff j _).2 hrX, hlabp, hlabc]
      · rw [h.O_succAbove, predAbove_splitRow hrO, Equiv.symm_apply_apply, hee']
    congr 1
    · rw [prod_equiv G.O (s := univ.filter fun a => lab a = i)
        (t := univ.filter fun a => lab (G.O.symm a) = i)
        (g := fun a => ∏ r ∈ univ.filter (fun r => j.predAbove r = a), ∏ x, fillWeight w (x, r))
        (fun a => by simp) fun a _ => rfl, prod_fiberwise_eq_prod_filter]
      exact (prod_equiv G'.O (fun x => by simp [hlab₂]) fun x _ => rfl).symm
    · rw [prod_fiberwise_eq_prod_filter]
      exact prod_congr (by ext x; simp [hlab₁]) fun x _ => rfl
  · have hne : a ≠ (c, j) := fun e => ha (by rw [e, hW, deletedWeight_self, hm])
    simp only [hW, deletedWeight_of_ne hne, prod_ne_zero_iff] at ha ⊢
    exact prod_congr rfl fun a' ha' => fillWeight_of_ne_zero (ha a' ha')

end FloerLinks.Detection
