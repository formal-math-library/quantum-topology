/-
A least spanning family of product discs without crossings.
-/
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.DiscCount

/-!
# Product discs that do not cross

Two edges of a plane map with common ends make a closed curve, which separates the plane.  So a
disc through two ideal vertices that are neighbours, among those where the same two shaded faces
meet, is crossed by no other product disc.  These discs span, and the simple ones are among them.

## Main definitions

* `FurtherTheory.neighbourDiscs`: the product discs through two neighbours.

## Main results

* `CombinatorialMapB.IsGenusZero.exists_separation`: two edges with common ends separate.
* `FurtherTheory.not_adj_of_crossing`: no product disc crosses a disc through neighbours.
* `FurtherTheory.exists_spanning_of_isGenusZero`: a least spanning family of product discs can be
  chosen so that no two of its discs cross.
-/

open Equiv Equiv.Perm

namespace CombinatorialMapB

variable {D : Type*} [Finite D] {σ α : Perm D}

/-- **Two edges with common ends separate** a map of genus zero.  Let the edges of `a` and `c` have
the same two ends.  Some relation between darts is kept by the walk round every face, and by the
rotation away from the two edges; but the two ends of `c` are not related. -/
theorem IsGenusZero.exists_separation (hα : ∀ d, α (α d) = d) (h : IsGenusZero σ α) {a c : D}
    (hac : a ≠ c) (h₁ : σ.SameCycle a c) (h₂ : σ.SameCycle (α a) (α c))
    (hne : ¬σ.SameCycle a (α a)) :
    ∃ R : Setoid D, ¬R c (α c) ∧ (∀ x, R x (σ (α x))) ∧
      ∀ x, x ≠ a → x ≠ α a → x ≠ c → x ≠ α c → R x (σ x) := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, b = α a := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = α c := ⟨_, rfl⟩
  rw [← hb] at h₂ hne ⊢
  rw [← hd] at h₂ ⊢
  have hab : a ≠ b := fun e => hne (e ▸ .rfl)
  have hcd : c ≠ d := fun e => hne (h₁.trans (e ▸ h₂.symm))
  have had : a ≠ d := fun e => hne (e ▸ h₂.symm)
  have hcb : c ≠ b := fun e => hne (e ▸ h₁)
  have hbd : b ≠ d := fun e => hac (α.injective (hb.symm.trans (e.trans hd)))
  set ρ := σ * swap a b * swap c d with hρ
  set τ := swap c d * (swap a b * α) with hτ
  have hmul : ρ * τ = σ * α := by
    rw [hρ, hτ]
    simp only [mul_assoc, swap_mul_self_mul]
  have hρa : ρ a = σ b := by
    rw [hρ, mul_apply, mul_apply, swap_apply_of_ne_of_ne hac had, swap_apply_left]
  have hρb : ρ b = σ a := by
    rw [hρ, mul_apply, mul_apply, swap_apply_of_ne_of_ne hcb.symm hbd, swap_apply_right]
  have hρc : ρ c = σ d := by
    rw [hρ, mul_apply, mul_apply, swap_apply_left, swap_apply_of_ne_of_ne had.symm hbd.symm]
  have hρd : ρ d = σ c := by
    rw [hρ, mul_apply, mul_apply, swap_apply_right, swap_apply_of_ne_of_ne hac.symm hcb]
  have hαb : α b = a := by rw [hb, hα]
  have hαd : α d = c := by rw [hd, hα]
  have haway : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → τ x = α x ∧ ρ x = σ x := by
    intro x ha hb' hc hd'
    have h1 : α x ≠ a := fun e => hb' (by rw [hb, ← e, hα])
    have h2 : α x ≠ b := fun e => ha (α.injective (e.trans hb))
    have h3 : α x ≠ c := fun e => hd' (by rw [hd, ← e, hα])
    have h4 : α x ≠ d := fun e => hc (α.injective (e.trans hd))
    rw [hτ, hρ, mul_apply, mul_apply, mul_apply, mul_apply, swap_apply_of_ne_of_ne h1 h2,
      swap_apply_of_ne_of_ne h3 h4, swap_apply_of_ne_of_ne hc hd', swap_apply_of_ne_of_ne ha hb']
    exact ⟨rfl, rfl⟩
  set R := SameCycle.setoid ρ ⊔ SameCycle.setoid τ with hR
  have hρR : ∀ x, R x (ρ x) := fun x => (le_sup_left : SameCycle.setoid ρ ≤ R) ⟨1, by simp⟩
  have hτR : ∀ x, R x (τ x) := fun x => (le_sup_right : SameCycle.setoid τ ≤ R) ⟨1, by simp⟩
  refine ⟨R, fun hcdR => ?_, fun x => R.trans (hτR x) (DFunLike.congr_fun hmul x ▸ hρR (τ x)),
    fun x ha hb' hc hd' => (haway x ha hb' hc hd').2 ▸ hρR x⟩
  · -- the counts of cycles do not allow that the two parts are one
    have hs : (σ * swap a b).SameCycle a b := sameCycle_mul_swap_self_of_not_sameCycle hne
    have hcd' : (σ * swap a b).SameCycle c d :=
      ((SameCycle.mul_swap_of_not_sameCycle hne h₁).symm.trans hs).trans
        (SameCycle.mul_swap_of_not_sameCycle hne h₂)
    have c₁ := card_cycles_mul_swap_of_not_sameCycle σ hne
    have c₂ := card_cycles_mul_swap_of_sameCycle (σ * swap a b) hcd' hcd
    have c₃ := card_cycles_swap_mul_of_sameCycle α (x := a) (y := b) ⟨1, by simp [hb]⟩ hab
    have c₄ := card_cycles_swap_mul_of_sameCycle (swap a b * α) (x := c) (y := d)
      ⟨1, by rw [zpow_one, mul_apply, ← hd, swap_apply_of_ne_of_ne had.symm hbd.symm]⟩ hcd
    have hle := card_cycles_add_le ρ τ
    rw [← hρ] at c₂
    rw [← hτ] at c₄
    rw [hmul, ← hR] at hle
    rw [isGenusZero_iff] at h
    have habR : R a b := by
      rcases sameCycle_mul_swap_merge (β := ρ) (x := c) (y := d) R le_sup_left (u := a) (v := b)
        (by rw [hρ, mul_assoc _ (swap c d), swap_mul_self, mul_one]; exact hs) with
        e | ⟨e, e'⟩ | ⟨e, e'⟩
      · exact e
      · exact R.trans e (R.trans hcdR (R.symm e'))
      · exact R.trans e (R.trans (R.symm hcdR) (R.symm e'))
    have hle' : SameCycle.setoid σ ⊔ SameCycle.setoid α ≤ R := by
      refine sup_le (sameCycle_setoid_le_of_step σ R fun x => ?_)
        (sameCycle_setoid_le_of_step α R fun x => ?_)
      all_goals
        by_cases ha : x = a
        · subst ha
          first
            | exact R.trans habR (hρb ▸ hρR b)
            | exact hb ▸ habR
        by_cases hb' : x = b
        · rw [hb']
          first
            | exact R.trans (R.symm habR) (hρa ▸ hρR a)
            | exact hαb ▸ R.symm habR
        by_cases hc : x = c
        · subst hc
          first
            | exact R.trans hcdR (hρd ▸ hρR d)
            | exact hd ▸ hcdR
        by_cases hd' : x = d
        · rw [hd']
          first
            | exact R.trans (R.symm hcdR) (hρc ▸ hρR c)
            | exact hαd ▸ R.symm hcdR
        first
          | exact (haway x ha hb' hc hd').2 ▸ hρR x
          | exact (haway x ha hb' hc hd').1 ▸ hτR x
    have hcard : Nat.card (Quotient R) ≤
        Nat.card (Quotient (SameCycle.setoid σ ⊔ SameCycle.setoid α)) :=
      Nat.card_le_card_of_surjective (Quotient.map id fun _ _ e => hle' e) fun y =>
        Quotient.inductionOn y fun d => ⟨Quotient.mk _ d, rfl⟩
    omega

end CombinatorialMapB

namespace FurtherTheory

open CombinatorialMapB SimpleGraph

/-- A point of a cycle that is not met on the way from `u` to `v` comes to `u` before it comes
to `v`. -/
theorem rel_of_not_between {D : Type*} [Finite D] {σ : Perm D} {R : Setoid D} {u v z : D} {m : ℕ}
    (hR : ∀ w, σ.SameCycle u w → w ≠ u → w ≠ v → R w (σ w)) (hm : (σ ^ (m + 1)) u = v)
    (hz : σ.SameCycle u z) (hzv : z ≠ v) (hnot : ∀ i, 0 < i → i ≤ m → (σ ^ i) u ≠ z) : R z u := by
  classical
  have hex : ∃ n : ℕ, (σ ^ n) z = u ∨ (σ ^ n) z = v := hz.symm.exists_nat_pow_eq.imp fun _ => Or.inl
  set n := Nat.find hex with hn
  have hmin : ∀ i < n, ¬((σ ^ i) z = u ∨ (σ ^ i) z = v) := fun i hi => Nat.find_min hex hi
  have hwalk : ∀ i ≤ n, R z ((σ ^ i) z) := by
    intro i
    induction i with
    | zero => exact fun _ => R.refl z
    | succ i ih =>
      intro hi
      have h := not_or.1 (hmin i (by omega))
      rw [pow_succ', mul_apply]
      exact R.trans (ih (by omega)) (hR _ (hz.trans ⟨i, by simp⟩) h.1 h.2)
  rcases Nat.find_spec hex with h | h
  · exact h ▸ hwalk n le_rfl
  rw [← hn] at h
  by_cases hnm : n ≤ m
  · have hn0 : n ≠ 0 := fun h0 => hzv (by simpa [h0] using h)
    refine absurd ((σ ^ n).injective ?_) (hnot (m + 1 - n) (by omega) (by omega))
    rw [h, ← mul_apply, ← pow_add, ← hm]
    congr 2
    omega
  · refine absurd (Or.inl ((σ ^ (m + 1)).injective ?_)) (hmin (n - (m + 1)) (by omega))
    rw [hm, ← h, ← mul_apply, ← pow_add]
    congr 2
    omega

variable {IdealEdge ShadedFace IdealVertex WhiteFace : Type*} [Finite IdealEdge]
  (Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace)

/-- The product discs through two neighbours: in one of their two shaded faces, no ideal vertex at
which the same two faces meet lies between the two ideal vertices. -/
def neighbourDiscs : SimpleGraph IdealVertex where
  Adj v v' := (discGraph Q).Adj v v' ∧ ∃ e m,
    s(Q.edge e, Q.edge ((Q.rot ^ (m + 1)) e)) = s(v, v') ∧
      ∀ i, 0 < i → i ≤ m → Q.vert (Q.flip ((Q.rot ^ i) e)) ≠ Q.vert (Q.flip e)
  symm := ⟨fun _ _ ⟨h, e, m, he, hm⟩ => ⟨h.symm, e, m, he.trans Sym2.eq_swap, hm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable {Q}

/-- The ideal edges of a shaded face. -/
theorem vert_rot_pow (n : ℕ) (e : IdealEdge) : Q.vert ((Q.rot ^ n) e) = Q.vert e :=
  (Q.vert_eq_iff _ _).2 (SameCycle.symm ⟨n, by simp⟩)

/-- A product disc through two ideal vertices of a shaded face runs in that face. -/
theorem vert_flip_eq_of_adj {e e' : IdealEdge} (h : (discGraph Q).Adj (Q.edge e) (Q.edge e'))
    (hv : Q.vert e = Q.vert e') :
    Q.vert (Q.flip e) = Q.vert (Q.flip e') ∧ Q.vert e ≠ Q.vert (Q.flip e) := by
  obtain ⟨-, a, a', ha, ha', h₁, h₂, h₃⟩ := h
  rcases (Q.edge_eq_iff _ _).1 ha.symm with rfl | rfl <;>
    rcases (Q.edge_eq_iff _ _).1 ha'.symm with rfl | rfl
  · exact ⟨h₂, h₃⟩
  · rw [Q.flip_flip] at h₂
    exact absurd (hv.trans h₂.symm) h₃
  · rw [Q.flip_flip] at h₃
    exact absurd (h₁.trans hv.symm) h₃
  · rw [Q.flip_flip] at h₂ h₃
    rw [Q.flip_flip] at h₂
    exact ⟨h₁, h₃.symm⟩

/-- Simple discs pass through neighbours. -/
theorem simpleDiscGraph_le_neighbourDiscs : simpleDiscGraph Q ≤ neighbourDiscs Q := by
  rintro v v' ⟨h, e, rfl, rfl, he⟩
  refine ⟨h, e, 0, ?_, fun i hi hi' => absurd hi (by omega)⟩
  have : Q.rot e = Q.flip ((Q.rot⁻¹ * Q.flip) e) := by
    conv_lhs => rw [← he]
    exact Q.rot.apply_symm_apply _
  rw [zero_add, pow_one, this, edge_flip]

/-- Every product disc can be replaced by discs through neighbours. -/
theorem reachable_neighbourDiscs {v v' : IdealVertex} (h : (discGraph Q).Adj v v') :
    (neighbourDiscs Q).Reachable v v' := by
  classical
  obtain ⟨-, e, e', rfl, rfl, h₁, h₂, h₃⟩ := h
  obtain ⟨n, rfl⟩ := ((Q.vert_eq_iff _ _).1 h₁).exists_nat_pow_eq
  clear h₁
  induction n using Nat.strong_induction_on generalizing e with | _ n ih
  obtain _ | n := n
  · exact .rfl
  -- the next ideal vertex at which the same two faces meet
  have hex : ∃ m, Q.vert (Q.flip ((Q.rot ^ (m + 1)) e)) = Q.vert (Q.flip e) := ⟨n, h₂.symm⟩
  set m := Nat.find hex with hm
  have hspec : Q.vert (Q.flip ((Q.rot ^ (m + 1)) e)) = Q.vert (Q.flip e) := Nat.find_spec hex
  have hle : m ≤ n := Nat.find_min' hex h₂.symm
  have hpow : (Q.rot ^ (n + 1)) e = (Q.rot ^ (n - m)) ((Q.rot ^ (m + 1)) e) := by
    rw [← mul_apply, ← pow_add]
    congr 2
    omega
  have hrest := ih (n - m) (by omega) ((Q.rot ^ (m + 1)) e)
    (by rw [vert_rot_pow, hspec]; exact h₃) (by rw [← hpow, hspec, h₂])
  rw [← hpow] at hrest
  refine Reachable.trans ?_ hrest
  by_cases hne : Q.edge e = Q.edge ((Q.rot ^ (m + 1)) e)
  · exact hne ▸ .rfl
  · refine Adj.reachable ⟨⟨hne, e, _, rfl, rfl, (vert_rot_pow _ _).symm, hspec.symm, h₃⟩, e, m, rfl,
      fun i hi him => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hi
    rw [zero_add]
    exact Nat.find_min hex (by omega)

/-- A shaded face has one ideal edge at an ideal vertex, unless it meets itself there. -/
theorem eq_of_edge_eq {e e' : IdealEdge} (h : Q.edge e = Q.edge e') (hv : Q.vert e = Q.vert e')
    (hne : Q.vert e ≠ Q.vert (Q.flip e)) : e = e' := by
  rcases (Q.edge_eq_iff _ _).1 h with rfl | rfl
  exacts [rfl, absurd hv hne]

/-- Let `a` and `c` be neighbours in a shaded face.  The other ideal vertices of the face at which
the same two faces meet lie on one side of `a` and `c`. -/
theorem rel_of_neighbours {R : Setoid IdealEdge} {a c x y e : IdealEdge} {m : ℕ}
    (hne : Q.vert a ≠ Q.vert (Q.flip a)) (hc : Q.vert c = Q.vert a)
    (hc' : Q.vert (Q.flip c) = Q.vert (Q.flip a))
    (hR : ∀ w, Q.vert w = Q.vert a → w ≠ a → w ≠ c → R w (Q.rot w)) (he : Q.vert e = Q.vert a)
    (hs : s(Q.edge e, Q.edge ((Q.rot ^ (m + 1)) e)) = s(Q.edge a, Q.edge c))
    (hm : ∀ i, 0 < i → i ≤ m → Q.vert (Q.flip ((Q.rot ^ i) e)) ≠ Q.vert (Q.flip e))
    (hx : Q.vert x = Q.vert a ∧ Q.vert (Q.flip x) = Q.vert (Q.flip a) ∧ x ≠ a ∧ x ≠ c)
    (hy : Q.vert y = Q.vert a ∧ Q.vert (Q.flip y) = Q.vert (Q.flip a) ∧ y ≠ a ∧ y ≠ c) : R x y := by
  have hv := (vert_rot_pow (m + 1) e).trans he
  have hac : e = a ∧ (Q.rot ^ (m + 1)) e = c ∨ e = c ∧ (Q.rot ^ (m + 1)) e = a := by
    have hne' : Q.vert c ≠ Q.vert (Q.flip c) := by rwa [hc, hc']
    rcases Sym2.eq_iff.1 hs with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨(eq_of_edge_eq h.symm he.symm hne).symm,
        (eq_of_edge_eq h'.symm (hc.trans hv.symm) hne').symm⟩
    · exact Or.inr ⟨(eq_of_edge_eq h.symm (hc.trans he.symm) hne').symm,
        (eq_of_edge_eq h'.symm hv.symm hne).symm⟩
  have hflip : Q.vert (Q.flip e) = Q.vert (Q.flip a) := by
    rcases hac with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [rfl, hc']
  have key : ∀ z, Q.vert z = Q.vert a ∧ Q.vert (Q.flip z) = Q.vert (Q.flip a) ∧ z ≠ a ∧ z ≠ c →
      R z e := by
    rintro z ⟨hz, hz', hza, hzc⟩
    refine rel_of_not_between (σ := Q.rot) (fun w hw hwe hwe' => ?_) rfl
      ((Q.vert_eq_iff _ _).1 (he.trans hz.symm)) ?_ fun i hi him hi' => hm i hi him ?_
    · have hw' := ((Q.vert_eq_iff _ _).2 hw).symm.trans he
      rcases hac with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact hR w hw' (h ▸ hwe) (h' ▸ hwe')
      · exact hR w hw' (h' ▸ hwe') (h ▸ hwe)
    · rcases hac with ⟨-, h'⟩ | ⟨-, h'⟩
      exacts [h' ▸ hzc, h' ▸ hza]
    · rw [hi', hz', hflip]
  exact R.trans (key x hx) (R.symm (key y hy))

/-- **No product disc crosses a disc through neighbours**, when the polyhedron is a ball. -/
theorem not_adj_of_crossing (hQ : IsGenusZero Q.rot Q.flip) {e : IdealEdge} {i j k : ℕ} (hi : 0 < i)
    (hij : i < j) (hjk : j < k) (hk : k < Function.minimalPeriod Q.rot e)
    (h : (neighbourDiscs Q).Adj (Q.edge e) (Q.edge ((Q.rot ^ j) e))) :
    ¬(discGraph Q).Adj (Q.edge ((Q.rot ^ i) e)) (Q.edge ((Q.rot ^ k) e)) := by
  intro hxy
  have hinj : ∀ {m n : ℕ}, m ≤ k → n ≤ k → (Q.rot ^ m) e = (Q.rot ^ n) e → m = n := fun hm hn he =>
    Function.iterate_injOn_Iio_minimalPeriod (f := Q.rot) (x := e) (by simp; omega) (by simp; omega)
      (by simpa only [iterate_eq_pow] using he)
  have hv := fun n => vert_rot_pow (Q := Q) n e
  set c := (Q.rot ^ j) e with hc
  set x := (Q.rot ^ i) e with hx
  set y := (Q.rot ^ k) e with hy
  obtain ⟨h₁, h₂⟩ := vert_flip_eq_of_adj h.1 (hv j).symm
  obtain ⟨h₃, h₄⟩ := vert_flip_eq_of_adj hxy ((hv i).trans (hv k).symm)
  obtain ⟨R, hR, hface, hrot⟩ := hQ.exists_separation Q.flip_flip (a := e) (c := c)
    (fun he => by have := hinj (m := 0) (n := j) (by omega) (by omega) he; omega)
    ((Q.vert_eq_iff _ _).1 (hv j).symm) ((Q.vert_eq_iff _ _).1 h₁)
    fun he => h₂ ((Q.vert_eq_iff _ _).2 he)
  have hflip' : ∀ {x y}, x ≠ Q.flip y → Q.flip x ≠ y := fun h h' => h (by rw [← h', Q.flip_flip])
  have hstep : ∀ x, x ≠ e → x ≠ Q.flip e → x ≠ c → x ≠ Q.flip c →
      R x (Q.flip x) ∧ R x (Q.rot x) := fun x ha hb hc' hd =>
    ⟨R.trans (hface x) (R.symm (hrot _ (hflip' hb) (Q.flip.injective.ne ha) (hflip' hd)
      (Q.flip.injective.ne hc'))), hrot x ha hb hc' hd⟩
  have hback : ∀ x, R (Q.flip x) (Q.rot x) := fun x => by
    simpa only [Q.flip_flip] using hface (Q.flip x)
  have haway : ∀ w, Q.vert w = Q.vert e → w ≠ e → w ≠ c → R w (Q.flip w) ∧ R w (Q.rot w) :=
    fun w hw he hc' => hstep w he (fun h => h₂ (by rw [← hw, h])) hc'
      fun h => h₂ (by rw [← hw, h, h₁])
  have haway' : ∀ w, Q.vert w = Q.vert (Q.flip e) → w ≠ Q.flip e → w ≠ Q.flip c → R w (Q.rot w) :=
    fun w hw he hc' => (hstep w (fun h => h₂ (by rw [← hw, h])) he
      (fun h => h₂ (by rw [← hw, h]; exact (hv j).symm)) hc').2
  -- the first disc separates the two ideal vertices of the second
  have hne : ∀ n, n ≤ k → n ≠ 0 → n ≠ j → (Q.rot ^ n) e ≠ e ∧ (Q.rot ^ n) e ≠ c := fun n hn h0 hj =>
    ⟨fun h => h0 (hinj hn (Nat.zero_le k) h), fun h => hj (hinj hn hjk.le h)⟩
  have hfirst : ∀ n, n < j → R (Q.flip e) ((Q.rot ^ (n + 1)) e) := by
    intro n
    induction n with
    | zero => exact fun _ => by simpa using hback e
    | succ n ih =>
      intro hn
      obtain ⟨h, h'⟩ := hne (n + 1) (by omega) (by omega) (by omega)
      rw [pow_succ' _ (n + 1), mul_apply]
      exact R.trans (ih (by omega)) (haway _ (hv _) h h').2
  have hsecond : ∀ n, j + n < k → R (Q.flip c) ((Q.rot ^ (j + n + 1)) e) := by
    intro n
    induction n with
    | zero => exact fun _ => by simpa only [add_zero, pow_succ', mul_apply] using hback c
    | succ n ih =>
      intro hn
      obtain ⟨h, h'⟩ := hne (j + n + 1) (by omega) (by omega) (by omega)
      rw [← add_assoc, pow_succ' _ (j + n + 1), mul_apply]
      exact R.trans (ih (by omega)) (haway _ (hv _) h h').2
  have hnot : ¬R x y := by
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = j + 1 + k' + 1 := ⟨k - (j + 1) - 1, by omega⟩
    exact fun h => hR (R.trans (R.symm (hfirst j (by omega)))
      (R.trans (hfirst i (by omega)) (R.trans h (R.symm (hsecond k (by omega))))))
  obtain ⟨hxe, hxc⟩ := hne i (by omega) (by omega) (by omega)
  obtain ⟨hye, hyc⟩ := hne k le_rfl (by omega) (by omega)
  have hflip : R (Q.flip x) (Q.flip y) → False := fun h => hnot (R.trans (haway x (hv i) hxe hxc).1
    (R.trans h (R.symm (haway y (hv k) hye hyc).1)))
  by_cases hsame : Q.vert (Q.flip x) = Q.vert (Q.flip e)
  · obtain ⟨-, e₀, m, hs, hm⟩ := h
    by_cases h₀ : Q.vert e₀ = Q.vert e
    · exact hnot (rel_of_neighbours h₂ (hv j) h₁.symm (fun w hw he hc' => (haway w hw he hc').2)
        h₀ hs hm ⟨hv i, hsame, hxe, hxc⟩ ⟨hv k, h₃.symm.trans hsame, hye, hyc⟩)
    · have h₀' : Q.vert e₀ = Q.vert (Q.flip e) := by
        rcases Sym2.eq_iff.1 hs with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases (Q.edge_eq_iff _ _).1 h with h | h
        · exact absurd (congrArg Q.vert h).symm h₀
        · rw [h, Q.flip_flip]
        · exact absurd ((congrArg Q.vert h).symm.trans (hv j)) h₀
        · rw [h₁, h, Q.flip_flip]
      refine hflip (rel_of_neighbours (a := Q.flip e) (c := Q.flip c) ?_ h₁.symm ?_ haway' h₀' ?_ hm
        ⟨hsame, ?_, Q.flip.injective.ne hxe, Q.flip.injective.ne hxc⟩
        ⟨h₃.symm.trans hsame, ?_, Q.flip.injective.ne hye, Q.flip.injective.ne hyc⟩)
      · rw [Q.flip_flip]
        exact h₂.symm
      · rw [Q.flip_flip, Q.flip_flip]
        exact hv j
      · rw [hs, edge_flip, edge_flip]
      · rw [Q.flip_flip, Q.flip_flip]
        exact hv i
      · rw [Q.flip_flip, Q.flip_flip]
        exact hv k
  · -- the third shaded face lies on one side of the first disc
    obtain ⟨n, hn⟩ := ((Q.vert_eq_iff _ _).1 h₃).exists_nat_pow_eq
    have hthird : ∀ n, R (Q.flip x) ((Q.rot ^ n) (Q.flip x)) := by
      intro n
      induction n with
      | zero => exact R.refl _
      | succ n ih =>
        have hw := vert_rot_pow (Q := Q) n (Q.flip x)
        rw [pow_succ', mul_apply]
        refine R.trans ih (hstep _ (fun h => h₄ ?_) (fun h => hsame ?_) (fun h => h₄ ?_)
          fun h => hsame ?_).2
        · rw [← hw, h, hv i]
        · rw [← hw, h]
        · rw [← hw, h, hv i, hv j]
        · rw [← hw, h, h₁]
    exact hflip (hn ▸ hthird n)

/-- **A least spanning family without crossings.**  When the ideal polyhedron is a ball, a family of
product discs that spans with the least number of complex discs can be chosen so that no two of its
discs cross: in no shaded face do the ideal vertices of two discs alternate. -/
theorem exists_spanning_of_isGenusZero (hQ : IsGenusZero Q.rot Q.flip) :
    ∃ S ≤ discGraph Q, (∀ v v', (discGraph Q).Adj v v' → S.Reachable v v') ∧
      (S ⊓ complexDiscGraph Q).edgeSet.ncard = numComplexEdges Q ∧
      ∀ e i j k, 0 < i → i < j → j < k → k < Function.minimalPeriod Q.rot e →
        S.Adj (Q.edge e) (Q.edge ((Q.rot ^ j) e)) →
        ¬S.Adj (Q.edge ((Q.rot ^ i) e)) (Q.edge ((Q.rot ^ k) e)) := by
  have : Finite IdealVertex := Finite.of_surjective _ Q.edge_surjective
  obtain ⟨S, hS, hspan, hcard⟩ := (isLeast_ncard_edges (G := neighbourDiscs Q)
    (H := simpleDiscGraph Q) (C := neighbourDiscs Q ⊓ complexDiscGraph Q)
    simpleDiscGraph_le_neighbourDiscs
    fun v v' => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩).1
  have hN : neighbourDiscs Q ≤ discGraph Q := fun _ _ h => h.1
  refine ⟨S, hS.trans hN, fun v v' h => reachable_of_forall_adj hspan (reachable_neighbourDiscs h),
    ?_, fun e i j k hi hij hjk hk h h' =>
      not_adj_of_crossing hQ hi hij hjk hk (hS h) (hN (hS h'))⟩
  rw [← inf_assoc, inf_eq_left.2 hS] at hcard
  rw [hcard, numComplexEdges_eq]
  congr 1
  exact card_connectedComponent_eq fun v v' => ⟨fun h => h.mono hN,
    fun h => reachable_of_forall_adj (fun _ _ => reachable_neighbourDiscs) h⟩

end FurtherTheory
