/-
Lemmas only: flipping a corner of a lattice curve keeps it a curve and keeps its class.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.CornerMove
import Canon.Lemmas.FloerLinks.Detection.Tongue.CurveClass

/-!
# A corner of the curve flipped

If the curve turns at `c` and `d` is the fourth vertex of the square there, off the curve, the
flipped curve has `d` in place of `c`: its successor is the old one conjugated by the exchange of
`c` and `d`.  It is again a curve (`FloerLinks.Detection.isCurve_cornerFlip`) in the same class
(`FloerLinks.Detection.HasCurveClass.cornerFlip`), and its chain gains the boundary of the
square (`FloerLinks.Detection.curveChain_cornerFlip`).
-/

open scoped Manifold
open Grid.Cubical PolyLink

namespace FloerLinks.Detection

variable {l : ℕ} {S : Finset Vertex} {next : Equiv.Perm Vertex} {u d : Vertex}

/-- The successor conjugated by the exchange of the corner `next u` with `d`. -/
def cornerNext (next : Equiv.Perm Vertex) (u d : Vertex) : Equiv.Perm Vertex :=
  Equiv.swap (next u) d * next * Equiv.swap (next u) d

/-- The vertices of the flipped curve are those exchanged with the old ones. -/
theorem mem_cornerFlip (hu : next u ∈ S) (hd : d ∉ S) (v : Vertex) :
    v ∈ insert d (S.erase (next u)) ↔ Equiv.swap (next u) d v ∈ S := by
  have hcd : next u ≠ d := fun e => hd (e ▸ hu)
  rcases eq_or_ne v d with rfl | hvd
  · simp [hu]
  rcases eq_or_ne v (next u) with rfl | hvc
  · simp [hd, hcd]
  simp [Equiv.swap_apply_of_ne_of_ne hvc hvd, hvc, hvd]

/-- The values of the successor of a flip. -/
theorem cornerNext_values (hcv : IsCurve S next) (hu : u ∈ S) (hd : d ∉ S) :
    cornerNext next u d u = d ∧ cornerNext next u d d = next (next u) ∧
      ∀ v ∈ S, v ≠ u → v ≠ next u → cornerNext next u d v = next v := by
  have hc := (hcv.mem u).1 hu
  have hb := (hcv.mem _).1 hc
  have huc : u ≠ next u := fun e => hcv.not_back u hu (by rw [← e, ← e])
  have hne : ∀ v ∈ S, v ≠ d := fun v hv e => hd (e ▸ hv)
  refine ⟨?_, ?_, fun v hv hvu hvc => ?_⟩
  · simp [cornerNext, Equiv.swap_apply_of_ne_of_ne huc (hne u hu)]
  · simp [cornerNext, Equiv.swap_apply_of_ne_of_ne
      (fun e => huc (next.injective e).symm) (hne _ hb)]
  · simp [cornerNext, Equiv.swap_apply_of_ne_of_ne hvc (hne v hv),
      Equiv.swap_apply_of_ne_of_ne (fun e => hvu (next.injective e)) (hne _ ((hcv.mem v).1 hv))]

/-- **A flipped curve is a curve.** -/
theorem isCurve_cornerFlip (hcv : IsCurve S next) (hu : u ∈ S) (hd : d ∉ S) (hud : Adjacent u d)
    (hdb : Adjacent d (next (next u))) :
    IsCurve (insert d (S.erase (next u))) (cornerNext next u d) := by
  obtain ⟨e₁, e₂, e₃⟩ := cornerNext_values hcv hu hd
  have hc := (hcv.mem u).1 hu
  have hmem := mem_cornerFlip hc hd
  refine ⟨fun v => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [hmem, hmem, hcv.mem]
    simp [cornerNext]
  · simp only [Finset.mem_insert, Finset.mem_erase] at hv
    rcases hv with rfl | ⟨hvc, hv⟩
    · rwa [e₂]
    rcases eq_or_ne v u with rfl | hvu
    · rwa [e₁]
    · rw [e₃ v hv hvu hvc]
      exact hcv.adjacent v hv
  · intro e
    refine hcv.not_back _ ((hmem v).1 hv) ?_
    simpa [cornerNext, Equiv.swap_apply_eq_iff] using e

/-- **The chain of a flipped curve**: the boundary of the square is added. -/
theorem curveChain_cornerFlip (hcv : IsCurve S next) (hu : u ∈ S) (hd : d ∉ S) (x y : Vertex) :
    curveChain (insert d (S.erase (next u))) (cornerNext next u d) x y =
      curveChain S next x y + (edgeChain (next u) u x y + edgeChain u d x y +
        edgeChain d (next (next u)) x y + edgeChain (next (next u)) (next u) x y) := by
  obtain ⟨e₁, e₂, e₃⟩ := cornerNext_values hcv hu hd
  have hc := (hcv.mem u).1 hu
  have huc : u ≠ next u := fun e => hcv.not_back u hu (by rw [← e, ← e])
  have hud : u ≠ d := fun e => hd (e ▸ hu)
  have hcd : next u ≠ d := fun e => hd (e ▸ hc)
  have key : ∀ x y : Vertex,
      ((if x ∈ insert d (S.erase (next u)) ∧ cornerNext next u d x = y then 1 else 0) : ℤ) =
        (if x ∈ S ∧ next x = y then 1 else 0) - (if x = u ∧ y = next u then 1 else 0) -
          (if x = next u ∧ y = next (next u) then 1 else 0) + (if x = u ∧ y = d then 1 else 0) +
            (if x = d ∧ y = next (next u) then 1 else 0) := by
    intro x y
    rcases eq_or_ne x u with rfl | hxu
    · simp [hu, e₁, huc, hud, eq_comm]
    rcases eq_or_ne x d with rfl | hxd
    · simp [hd, e₂, hcd.symm, hxu, eq_comm]
    rcases eq_or_ne x (next u) with rfl | hxc
    · simp [hc, hxu, hxd, eq_comm]
    by_cases hx : x ∈ S
    · simp [hx, e₃ x hx hxu hxc, hxu, hxd, hxc]
    · simp [hx, hxu, hxd, hxc]
  rw [curveChain, key, key]
  simp only [curveChain, edgeChain, and_comm]
  ring

/-- **A flipped curve is in the same class.** -/
theorem HasCurveClass.cornerFlip {L : Knot.Link 𝓘(ℝ, R3) R3 l} (hc : HasCurveClass S next L)
    (hcv : IsCurve S next) (hu : u ∈ S) (hd : d ∉ S) (hud : Adjacent u d)
    (hdb : Adjacent d (next (next u))) :
    HasCurveClass (insert d (S.erase (next u))) (cornerNext next u d) L := by
  obtain ⟨e₁, e₂, e₃⟩ := cornerNext_values hcv hu hd
  obtain ⟨P, hP, hS, hnext, hL⟩ := hc
  have hcS := (hcv.mem u).1 hu
  obtain ⟨i, hi⟩ := (hS u).1 hu
  obtain ⟨s, t, hst⟩ := List.append_of_mem hi
  have hrot : P i ~r u :: (t ++ s) := hst ▸ List.isRotated_append
  obtain ⟨c, b, r, hbr⟩ : ∃ c b r, t ++ s = c :: b :: r := by
    have h3 := hP.three_le i
    rw [hrot.perm.length_eq] at h3
    rcases hts : t ++ s with _ | ⟨c, _ | ⟨b, r⟩⟩
    · simp [hts] at h3
    · simp [hts] at h3
    · exact ⟨c, b, r, rfl⟩
  rw [hbr] at hrot
  have hold : ∀ e ∈ (u :: c :: b :: r).zip ((u :: c :: b :: r).rotate 1), next e.1 = e.2 :=
    fun e he => hnext i e ((mem_zip_rotate_of_isRotated hrot).2 he)
  simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.zip_cons_cons,
    List.mem_cons] at hold
  obtain rfl : next u = c := hold _ (.inl rfl)
  obtain rfl : next (next u) = b := hold _ (.inr (.inl rfl))
  have hin : ∀ j v, v ∈ P j → v ∈ S := fun j v hv => (hS v).2 ⟨j, hv⟩
  have hnd := hrot.nodup_iff.1 (hP.nodup i)
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨-, hub, hur⟩, ⟨hcb, hcr⟩, -, -⟩ := hnd
  have hflip : IsCornerFlip P (Function.update P i (u :: d :: next (next u) :: r)) :=
    ⟨i, u, next u, next (next u), d, r, hrot,
      ⟨(hcv.adjacent u hu).symm, hcv.adjacent _ hcS, hdb.symm, hud.symm,
        fun e => hd (e ▸ hcS), Ne.symm hub⟩,
      fun j e => hd (hin j d e), rfl⟩
  refine ⟨_, hflip.isLatticeLink hP, fun v => ?_, fun j e he => ?_, hflip.isRoundedBy hP hL⟩
  · simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hvc, hv⟩)
      · exact ⟨i, by simp⟩
      obtain ⟨j, hj⟩ := (hS v).1 hv
      rcases eq_or_ne j i with rfl | hji
      · refine ⟨j, ?_⟩
        have := hrot.mem_iff.1 hj
        simp only [List.mem_cons] at this
        simp only [Function.update_self, List.mem_cons]
        tauto
      · exact ⟨j, by simpa [hji] using hj⟩
    · rintro ⟨j, hj⟩
      rcases eq_or_ne j i with rfl | hji
      · simp only [Function.update_self, List.mem_cons] at hj
        rcases hj with rfl | rfl | rfl | hj
        · exact .inr ⟨fun e => (hcv.not_back v hu) (by rw [← e, ← e]), hu⟩
        · exact .inl rfl
        · exact .inr ⟨Ne.symm hcb, (hcv.mem _).1 hcS⟩
        · exact .inr ⟨fun e => hcr (e ▸ hj), hin j v (hrot.mem_iff.2 (by simp [hj]))⟩
      · simp only [Function.update_of_ne hji] at hj
        exact .inr ⟨fun e => hP.disjoint j i hji v hj (hrot.mem_iff.2 (by simp [e])), hin j v hj⟩
  · rcases eq_or_ne j i with rfl | hji
    · simp only [Function.update_self, List.rotate_cons_succ, List.rotate_zero, List.cons_append,
        List.zip_cons_cons, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact e₁
      · exact e₂
      · have hv : e.1 ∈ next (next u) :: r := (List.of_mem_zip he).1
        rw [e₃ e.1 (hin j _ (hrot.mem_iff.2 (by simp [List.mem_cons.1 hv])))
          (fun e' => (List.mem_cons.1 hv).elim (fun k => hub (e' ▸ k)) fun k => hur (e' ▸ k))
          fun e' => (List.mem_cons.1 hv).elim (fun e'' => hcb (e' ▸ e'')) fun e'' => hcr (e' ▸ e'')]
        exact hold e (.inr (.inr he))
    · simp only [Function.update_of_ne hji] at he
      have hv : e.1 ∈ P j := (List.of_mem_zip he).1
      rw [e₃ e.1 (hin j _ hv) (fun e' => hP.disjoint j i hji _ (e' ▸ hv) hi)
        fun e' => hP.disjoint j i hji _ (e' ▸ hv) (hrot.mem_iff.2 (by simp))]
      exact hnext j e he

end FloerLinks.Detection
