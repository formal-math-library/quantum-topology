/-
The cohomology of small circles, with its dots.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.Snakes

/-!
# Small circles

One more small circle makes the cohomology of a pair an extension of it by itself, in two ways: the
two resolutions of a half twist of a small arc are the pair and the pair with a circle, and their
degrees have different parity.

## Main results

* `SeidelSmith.ArcCalculus.Dots.isExtension_cup`: one more small circle.
* `SeidelSmith.ArcCalculus.Dots.dot_smallCircles`: the dots of a small circle are opposite.
* `SeidelSmith.ArcCalculus.Dots.exists_swap_smallCircles`: small circles can be exchanged.
-/

namespace SeidelSmith

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

namespace DottedSpace

variable {F : Type} [Field F] {P Q R V W : DottedSpace F} {s t : ℤ} {g : ℕ → ℕ} {ε : ℕ → F}

/-- Isomorphisms to a space with other dots. -/
theorem isSame_relabel_iff : V.IsSame (W.relabel g ε) s ↔ ∃ e : V.carrier ≃ₗ[F] W.carrier,
    (∀ k, ∀ x ∈ V.part k, e x ∈ W.part (k + s)) ∧
      ∀ p x, e (V.dot p x) = ε p • W.dot (g p) (e x) := Iff.rfl

/-- Maps between spaces of different parity vanish. -/
theorem HasParity.eq_zero (hV : V.HasParity s) (hW : W.HasParity t) (hst : Odd (s + t))
    {f : V.carrier →ₗ[F] W.carrier} (hf : ∀ k, ∀ x ∈ V.part k, f x ∈ W.part k) : f = 0 := by
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ ⨆ k, V.part k := V.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem k x hx =>
    by_contra h
    have h1 := hW k _ (hf k x hx) h
    have h2 := hV k x hx fun h0 => h (by rw [h0, map_zero, map_zero])
    grind
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]

/-- **An exact sequence of spaces with dots gives an extension.** -/
theorem isExtension_of_exact {δ : F} {f : P.carrier →ₗ[F] Q.carrier} {h : Q.carrier →ₗ[F] R.carrier}
    (hf : Function.Injective f) (hh : Function.Surjective h)
    (hfh : LinearMap.range f = LinearMap.ker h)
    (hfk : ∀ k, ∀ x ∈ P.part k, f x ∈ Q.part (k + (1 + s)))
    (hhk : ∀ k, ∀ x ∈ Q.part k, h x ∈ R.part (k + (1 - t)))
    (hfp : ∀ p x, f (P.dot p x) = Q.dot p (f x)) (hhp : ∀ p x, h (Q.dot p x) = R.dot p (h x))
    {gP gQ gR : ℕ → ℕ} {εP εQ εR : ℕ → F}
    (hP : P.IsSame (W.relabel gP εP) s) (hQ : Q.IsSame (V.relabel gQ εQ) 0)
    (hR : R.IsSame (W.relabel gR εR) t)
    (hg : ∀ p, gQ (p + 4) = p + 2 ∧ gP (p + 4) = p ∧ gR (p + 4) = p)
    (hg2 : gQ 2 = 0 ∧ gP 2 = 0 ∧ gR 2 = 0)
    (hε : ∀ p, εQ (p + 4) = 1 ∧ εP (p + 4) = 1 ∧ εR (p + 4) = 1)
    (hε2 : εQ 2 = 1 ∧ εP 2 = -δ ∧ εR 2 = δ) : V.IsExtension W δ := by
  obtain ⟨eP, hPk, hPp⟩ := isSame_relabel_iff.1 hP
  obtain ⟨eQ, hQk, hQp⟩ := isSame_relabel_iff.1 hQ
  obtain ⟨eR, hRk, hRp⟩ := isSame_relabel_iff.1 hR
  have hφ (p) (x : W.carrier) : εQ p • V.dot (gQ p) (eQ (f (eP.symm x))) =
      εP p • eQ (f (eP.symm (W.dot (gP p) x))) := by
    rw [← hQp, ← hfp, ← map_smul, ← map_smul, ← map_smul]
    exact congrArg (fun y => eQ (f y)) (eP.eq_symm_apply.2 (by rw [hPp, eP.apply_symm_apply]))
  have hψ (p) (x : V.carrier) : εQ p • eR (h (eQ.symm (V.dot (gQ p) x))) =
      εR p • W.dot (gR p) (eR (h (eQ.symm x))) := by
    rw [← hRp, ← hhp, ← map_smul, ← map_smul, ← map_smul]
    exact congrArg (fun y => eR (h y)) (eQ.symm_apply_eq.2 (by rw [hQp, eQ.apply_symm_apply]))
  refine ⟨eQ.toLinearMap ∘ₗ f ∘ₗ eP.symm.toLinearMap, eR.toLinearMap ∘ₗ h ∘ₗ eQ.symm.toLinearMap,
    ⟨eQ.injective.comp (hf.comp eP.symm.injective), eR.surjective.comp (hh.comp eQ.symm.surjective),
      ?_⟩, fun k => ⟨fun x hx => ?_, fun x hx => ?_⟩,
    ⟨fun x => by simpa [hg2, hε2] using hφ 2 x, fun x => by simpa [hg2, hε2] using hψ 2 x⟩,
    fun p => ⟨fun x => by simpa [hg, hε] using hφ (p + 4) x,
      fun x => by simpa [hg, hε] using hψ (p + 4) x⟩⟩
  · ext y
    have h1 := congrArg (eQ.symm y ∈ ·) hfh
    simp only [LinearMap.mem_range, LinearMap.mem_ker, eq_iff_iff] at h1
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      map_eq_zero_iff eR eR.injective, ← h1]
    exact ⟨fun ⟨x, hx⟩ => ⟨eP.symm x, eQ.eq_symm_apply.2 hx⟩, fun ⟨x, hx⟩ => ⟨eP x, by
      rw [eP.symm_apply_apply, hx, eQ.apply_symm_apply]⟩⟩
  · have h1 : eP.symm x ∈ P.part (k - s) :=
      mem_part_of_apply_mem (f := eP.toLinearMap) eP.injective hPk (by simpa using hx)
    have h2 := hQk _ _ (hfk _ _ h1)
    rwa [show k - s + (1 + s) + 0 = k + 1 by ring] at h2
  · have h1 : eQ.symm x ∈ Q.part k :=
      mem_part_of_apply_mem (f := eQ.toLinearMap) eQ.injective hQk (by simpa using hx)
    have h2 := hRk _ _ (hhk _ _ h1)
    rwa [show k + (1 - t) + t = k + 1 by ring] at h2

/-- The degrees of one more circle. -/
theorem IsExtension.hasParity {δ : F} (h : V.IsExtension W δ) (hW : W.HasParity s) :
    V.HasParity (s + 1) := by
  obtain ⟨φ, ψ, ⟨hφ, -, he⟩, hk, -⟩ := h
  intro k x hx h0
  by_cases h1 : ψ x = 0
  · obtain ⟨y, rfl⟩ := he.ge h1
    have h2 := hW (k - 1) y (mem_part_of_apply_mem (s := 1) hφ (fun k => (hk k).1)
      (by simpa using hx)) fun h => h0 (by rw [h, map_zero])
    grind
  · have h2 := hW _ _ ((hk k).2 x hx) h1
    grind

end DottedSpace

namespace ArcCalculus.Dots

variable {Obj V : Type*} {S : ArcCalculus Obj V} {F : Type} [Field F] (D : S.Dots F) {A B : Obj}
  {i j : ℕ}

/-- Every one of the small circles may be put in last. -/
theorem arcs_replicate_succ (c : ℕ) {k : ℕ} (hk : k ≤ c + 1) :
    S.arcs (List.replicate (c + 1) 0) D.arc =
      S.cup (2 * k) (S.arcs (List.replicate c 0) D.arc) := by
  induction c generalizing k with
  | zero =>
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rfl
    · exact D.cup_arc.symm
  | succ c ih =>
    obtain _ | k := k
    · rfl
    · change S.cup 0 (S.arcs (List.replicate (c + 1) 0) D.arc) =
        S.cup _ (S.cup 0 (S.arcs (List.replicate c 0) D.arc))
      rw [ih (Nat.le_of_succ_le_succ hk), S.cup_cup (Nat.zero_le _) (by
        simp [D.size_arc]; omega)]
      rfl

/-- **The dots of a small circle are opposite.** -/
theorem dot_smallCircles (c : ℕ) {i : ℕ} (hi : i ≤ c) :
    (D.smallCircles c).dot (2 * i + 1) = -(D.smallCircles c).dot (2 * i) := by
  obtain _ | c := c
  · obtain rfl : i = 0 := by omega
    obtain ⟨e, -, he⟩ := DottedSpace.isSame_relabel_iff.1
      (D.value_cup_left (i := 0) (A := D.arc) rfl (by simp [D.size_arc]))
    have h := D.dot_succ_left (A := D.arc) (B := S.cup 1 D.arc) (j := 2) D.size_arc.ge
      (by simp) (by simp [D.size_arc])
    rw [D.cup_arc] at h
    change (D.value D.arc D.arc).dot 1 = -(D.value D.arc D.arc).dot 0
    refine LinearMap.ext fun x => ?_
    have h1 := (he 3 (e.symm x)).symm.trans (congrArg e (LinearMap.congr_fun h (e.symm x)))
    rw [LinearMap.neg_apply, map_neg, he, e.apply_symm_apply] at h1
    simpa [collapse, collapseSign] using h1
  · have h : D.smallCircles (c + 1) = D.value (S.cup (2 * i) (S.arcs (List.replicate c 0) D.arc))
        (S.arcs (List.replicate (c + 1) 0) D.arc) :=
      congrArg (D.value · _) (D.arcs_replicate_succ c hi)
    rw [h]
    exact D.dot_succ_left (by simp [D.size_arc]) (by simp; omega) (by simp [D.size_arc]; omega)

/-- **Neighbouring small circles can be exchanged.** -/
theorem exists_swap_smallCircles (c : ℕ) {i : ℕ} (hi : i < c) :
    ∃ e : (D.smallCircles c).carrier ≃ₗ[F] (D.smallCircles c).carrier,
      (∀ k, ∀ x ∈ (D.smallCircles c).part k, e x ∈ (D.smallCircles c).part k) ∧
      ∀ j x, e ((D.smallCircles c).dot (2 * j) x) =
        (D.smallCircles c).dot (2 * Equiv.swap i (i + 1) j) (e x) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hi)
  have h1 := D.arcs_replicate_succ c (k := i + 1) hi
  rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, S.cup_succ true (by simp [D.size_arc]; omega),
    S.cup_succ true (by simp [D.size_arc]; omega), ← D.arcs_replicate_succ c (by omega)] at h1
  rw [smallCircles]
  set X := S.arcs (List.replicate (c + 1) 0) D.arc
  have hX : S.size X = c + 2 := by simp [X, D.size_arc]; omega
  have h2 (j A) (hA : S.size A = c + 2) (hj : j ≤ 2 * (c + 1)) :=
    D.value_twist_twist (j := j) (b := true) (A := A) rfl (by omega)
  have h3 := (h2 (2 * i + 1) _ (by simp [hX]) (by omega)).trans_relabel
    ((h2 (2 * i + 1 + 1) _ (by simp [hX]) (by omega)).trans_relabel
      ((h2 (2 * i) _ (by simp [hX]) (by omega)).trans_relabel (h2 (2 * i + 1) X hX (by omega))
        (fun _ => rfl) fun _ => one_mul _) (fun _ => rfl) fun _ => one_mul _) (fun _ => rfl)
    fun _ => one_mul _
  rw [← h1] at h3
  obtain ⟨e, he, h4⟩ := DottedSpace.isSame_relabel_iff.1 h3
  refine ⟨e, fun k x hx => by simpa using he k x hx, fun j x => (h4 _ x).trans ?_⟩
  rw [Pi.one_apply, one_smul]
  congr 2
  have h5 (m : ℕ) : m ≠ m + 1 + 1 ∧ m ≠ m + 1 + 1 + 1 := by omega
  obtain rfl | rfl | ⟨h6, h7⟩ : j = i ∨ j = i + 1 ∨ j ≠ i ∧ j ≠ i + 1 := by omega
  · simp [Equiv.swap_apply_of_ne_of_ne, h5, mul_add]
  · rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
    simp [Equiv.swap_apply_of_ne_of_ne, h5]
  · have h8 (k) (hk : k = 2 * i ∨ k = 2 * i + 1 ∨ k = 2 * i + 1 + 1) :
        Equiv.swap k (k + 1) (2 * j) = 2 * j := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    simp [h8, Equiv.swap_apply_of_ne_of_ne h6 h7]

/-- **One more small circle**, for any pair with cohomology of one parity. -/
theorem isExtension_cup {A B : Obj} (hA : 1 ≤ S.size A) (hs : S.size A = S.size B) {s : ℤ}
    (h : (D.value A B).HasParity s) :
    (D.value (S.cup 0 A) (S.cup 0 B)).HasParity (s + 1) ∧
      (D.value (S.cup 0 A) (S.cup 0 B)).IsExtension (D.value A B) 1 ∧
      (D.value (S.cup 0 A) (S.cup 0 B)).IsExtension (D.value A B) (-1) := by
  -- a strand with a snake, and a strand with a circle
  have h1 : (D.value (S.cup 2 (S.cup 1 A)) (S.cup 1 (S.cup 0 B))).IsSame
      (((D.value A B).relabel (collapse 0 0) (collapseSign F 0)).relabel (collapse 1 0)
        (collapseSign F 1)) (0 + 0) :=
    (D.value_cup_right (by simp [hs]) (by simp; omega)).trans
      ((D.value_cup_right hs (by omega)).relabel _ _)
  have h2 : (D.value (S.cup 2 (S.cup 1 A)) (S.cup 0 (S.cup 0 B))).IsSame
      (((D.value (S.cup 0 A) (S.cup 0 B)).relabel (collapse 2 0) (collapseSign F 2)).relabel
        (moveOut 2) 1) (0 + 0) := by
    rw [S.cup_cup (i := 0) (j := 0) le_rfl (Nat.zero_le _)]
    refine (D.value_cup_cup (by simp [hs]) (by simp)).trans (DottedSpace.IsSame.relabel ?_ _ _)
    rw [S.cup_cup (i := 0) (j := 1) (by omega) (by omega),
      S.cup_cup (i := 0) (j := 0) le_rfl (Nat.zero_le _)]
    exact D.value_cup_right (by simp [hs]) (by simp; omega)
  have h3 (b : Bool) := (D.value_twist_right (b := b) (A := S.cup 2 (S.cup 1 A))
    (B := S.cup 1 (S.cup 0 B)) (j := 2) (by simp [hs]) (by simp; omega)).trans
    (((D.value_turn (i := 2) (b := !b) (by simp) (by simp [hs]) (by simp)).trans h1).relabel
      (Equiv.swap 2 3) 1)
  rw [DottedSpace.relabel_relabel] at h1 h2
  simp only [DottedSpace.relabel_relabel] at h3
  have h4 (b : Bool) := D.triangle (i := 0) (b := b) (A := B) (B := S.cup 2 (S.cup 1 A)) (by omega)
    (by simp [hs]) (Nat.zero_le _)
  have h0 (p : ℕ) : ¬ p + 4 < 2 := by omega
  have h5 : (D.value (S.cup 0 A) (S.cup 0 B)).IsExtension (D.value A B) 1 := by
    obtain ⟨f, g, k, ⟨e1, e2, e3⟩, hd, hp⟩ := h4 false
    obtain rfl : g = 0 := DottedSpace.HasParity.eq_zero (.of_isSame h1 h)
      (.of_isSame (h3 false) h) (by simp; grind) fun k => (hd k).2.1
    refine DottedSpace.isExtension_of_exact (f := k) (h := f)
      (LinearMap.ker_eq_bot.1 (by simp [← e2])) (LinearMap.range_eq_top.1 (by simp [e1])) e3
      (fun k => by simpa using (hd k).2.2) (fun k => by simpa using (hd k).1) (fun p => (hp p).2.2)
      (fun p => (hp p).1) (h3 false) h2 h1 ?_ ?_ ?_ ?_ <;>
    simp [collapse, moveOut, collapseSign, Equiv.swap_apply_def, h0]
  have h6 : (D.value (S.cup 0 A) (S.cup 0 B)).IsExtension (D.value A B) (-1) := by
    obtain ⟨f, g, k, ⟨e1, e2, e3⟩, hd, hp⟩ := h4 true
    obtain rfl : k = 0 := DottedSpace.HasParity.eq_zero (.of_isSame (h3 true) h)
      (.of_isSame h1 h) (by simp; grind) fun k => (hd k).2.2
    refine DottedSpace.isExtension_of_exact (f := f) (h := g)
      (LinearMap.ker_eq_bot.1 (by simp [← e3])) (LinearMap.range_eq_top.1 (by simp [e2])) e1
      (fun k => by simpa using (hd k).1) (fun k => by simpa using (hd k).2.1) (fun p => (hp p).1)
      (fun p => (hp p).2.1) h1 h2 (h3 true) ?_ ?_ ?_ ?_ <;>
    simp [collapse, moveOut, collapseSign, Equiv.swap_apply_def, h0]
  exact ⟨h5.hasParity h, h5, h6⟩

end ArcCalculus.Dots

end SeidelSmith
