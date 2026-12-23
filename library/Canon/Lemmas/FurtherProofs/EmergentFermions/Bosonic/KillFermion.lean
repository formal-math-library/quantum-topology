import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.Sign

/-!
# Families without Majorana and fermion layers
-/

open StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

open Classical in
/-- The element of `ℤ/2` with a given sign. -/
noncomputable def unsign (u : Additive ℂˣ) : ZMod 2 := if u = 0 then 0 else 1

theorem signHom_unsign {u : Additive ℂˣ} (h : u + u = 0) : signHom (unsign u) = u := by
  obtain ⟨a, rfl⟩ := exists_signHom_eq h
  refine congrArg signHom ?_
  have h1 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  unfold unsign
  split_ifs with h2
  · exact (signHom_injective (h2.trans (map_zero signHom).symm)).symm
  · exact ((h1 a).resolve_left fun h3 => h2 (by rw [h3, map_zero])).symm

/-- A choice of square roots in the units of the complex numbers. -/
noncomputable def half : Additive ℂˣ → Additive ℂˣ := exists_half.choose

theorem half_zero : half 0 = 0 := exists_half.choose_spec.1

theorem half_add_half (u : Additive ℂˣ) : half u + half u = u := exists_half.choose_spec.2 u

namespace Family

variable {V : Type} (Φ : Family V)

/-- Half of the slant product of the phases with a tetrahedron. -/
noncomputable def halfSlant (x y : V) : Additive ℂˣ := half (Φ.slantThree 0 1 0 x y)

/-- The sign by which the slant product of the phases with a triangle differs from a coboundary. -/
noncomputable def slantSign (x y z : V) : ZMod 2 :=
  unsign (Φ.slantTwo 1 x y z - (Φ.halfSlant y z - Φ.halfSlant x z + Φ.halfSlant x y))

/-- The family with trivial fermion layer. -/
noncomputable def killFermion : Family V :=
  Φ.gauge (fun _ v => Φ.slantSign (v 0) (v 1) (v 2)) fun _ _ _ => rfl

variable {Φ}

theorem IsStraight.signHom_slantSign (h : Φ.IsStraight) (x y z : V) : signHom (Φ.slantSign x y z) =
    Φ.slantTwo 1 x y z - (Φ.halfSlant y z - Φ.halfSlant x z + Φ.halfSlant x y) := by
  refine signHom_unsign ?_
  have h1 := h.add_slantTwo x y z
  have h2 (x y : V) : Φ.halfSlant x y + Φ.halfSlant x y = Φ.slantThree 0 1 0 x y :=
    half_add_half _
  rw [← h2, ← h2, ← h2] at h1
  linear_combination (norm := abel) h1

/-- The fermion layer is a coboundary. -/
theorem IsStraight.coboundaryTwo_slantSign (h : Φ.IsStraight) (x y z u : V) :
    coboundaryTwo Φ.slantSign x y z u = Φ.fermion 0 0 0 x y z u := by
  refine signHom_injective ?_
  rw [← h.deltaTwo_slantTwo, coboundaryTwo_eq]
  simp only [deltaTwo, map_add, map_sub, h.signHom_slantSign]
  abel

theorem IsStraight.fermion_killFermion (h : Φ.IsStraight) (a b c : ZMod 2) (x y z u : V) :
    Φ.killFermion.fermion a b c x y z u = 0 := by
  refine Eq.trans ?_ (CharTwo.add_self_eq_zero (Φ.fermion 0 0 0 x y z u))
  exact congrArg₂ (· + ·) (h.fermion_zero a b c x y z u) (h.coboundaryTwo_slantSign x y z u)

theorem IsNormal.halfSlant_self (h : Φ.IsNormal) (x : V) : Φ.halfSlant x x = 0 := by
  have h1 : Φ.slantThree 0 1 0 x x = 0 := by
    simp only [slantThree, shuffleThreeOne, phaseOver_eq, edges, Pairing.twist_self,
      Pairing.twist_tetrahedron, h.phase_self, sub_self, add_zero]
  rw [halfSlant, h1, half_zero]

theorem IsNormal.slantSign_self (h : Φ.IsNormal) (x y : V) :
    Φ.slantSign x x y = 0 ∧ Φ.slantSign x y y = 0 := by
  have h1 : Φ.slantTwo 1 x x y = 0 ∧ Φ.slantTwo 1 x y y = 0 := by
    simp only [slantTwo, shuffleTwoTwo, phaseOver_eq, edges, Pairing.twist_self,
      Pairing.twist_triangle, h.phase_self, sub_self, add_zero, and_self]
  simp [slantSign, h1, h.halfSlant_self, unsign]

theorem IsNormal.killFermion (h : Φ.IsNormal) : Φ.killFermion.IsNormal where
  isNormalised γ v := (h.isNormalised γ v).gauge fun a b => h.slantSign_self (v a) (v b)
  val_const γ x := by
    change Supersimplex.gauge (fun _ _ _ => Φ.slantSign x x x) 0 (Φ.val γ fun _ => x) = _
    rw [(h.slantSign_self x x).1]
    exact (gauge_zero _).trans (h.val_const γ x)

/-- The phases of the new family. -/
theorem IsStraight.phaseOver_killFermion (h : Φ.IsStraight) {ι : Type} (γ : Pairing ι)
    (a b c d e : ι × V) :
    let n := Φ.fermion 0 0 0
    let k := Φ.slantSign
    Φ.killFermion.phaseOver γ a b c d e = Φ.phaseOver γ a b c d e +
      signHom (n a.2 b.2 c.2 d.2 * (n a.2 b.2 d.2 e.2 + n b.2 c.2 d.2 e.2) +
        n a.2 c.2 d.2 e.2 * n a.2 b.2 c.2 e.2 + n a.2 b.2 d.2 e.2 * n b.2 c.2 d.2 e.2 +
        (twist γ.val a.1 b.1 c.1 + k a.2 b.2 c.2) * k c.2 d.2 e.2 +
        k a.2 d.2 e.2 * n a.2 b.2 c.2 d.2 + k a.2 b.2 e.2 * n b.2 c.2 d.2 e.2) := by
  intro n k
  let X := Φ.over γ
  let k' (a b c : ι × V) := k a.2 b.2 c.2
  have h0 : Φ.killFermion.phaseOver γ a b c d e = .ofMul (X.phase a b c d e * root (2 * (2 *
      lift (gaugeSign k' (twist X.parity) X.majorana X.fermion a b c d e)) +
        (0 - 0 + 0 - 0 + 0))) := rfl
  have h1 (p q r s : ι × V) : coboundaryTwo k' p q r s = n p.2 q.2 r.2 s.2 :=
    h.coboundaryTwo_slantSign _ _ _ _
  have h2 (p q r s : ι × V) : X.fermion p q r s = n p.2 q.2 r.2 s.2 :=
    (fermion_over _ _ _ _ _).trans (h.fermion_zero _ _ _ _ _ _ _)
  have h3 (p q r s t : ι × V) : fermionCoboundary (twist X.parity) X.majorana p q r s t = 0 :=
    (congrArg _ ((majorana_over _ _ _ _).trans (h.majorana_zero _ _ _ _))).trans (mul_zero _)
  rw [h0, ofMul_mul, sub_self, add_zero, add_zero, sub_self, add_zero, ← neg_one_pow_val]
  refine congrArg (fun z => _ + signHom z) ?_
  simp only [gaugeSign, cross, h1, h2, h3, zero_mul, add_zero]
  rw [twist_over]

theorem IsStraight.slantTwo_killFermion (h : Φ.IsStraight) (x y z : V) :
    Φ.killFermion.slantTwo 1 x y z = Φ.halfSlant y z - Φ.halfSlant x z + Φ.halfSlant x y := by
  have h1 : Φ.killFermion.slantTwo 1 x y z = Φ.slantTwo 1 x y z + signHom (Φ.slantSign x y z) := by
    simp only [slantTwo, shuffleTwoTwo, h.phaseOver_killFermion, Pairing.twist_self,
      Pairing.twist_triangle, h.fermion_self, h.slantSign_self, mul_zero, add_zero, zero_add,
      map_zero, one_mul]
    abel
  have h2 := h.add_slantTwo x y z
  have h3 (x y : V) : Φ.halfSlant x y + Φ.halfSlant x y = Φ.slantThree 0 1 0 x y :=
    half_add_half _
  rw [← h3, ← h3, ← h3] at h2
  rw [h1, h.signHom_slantSign]
  linear_combination (norm := abel) h2

theorem IsStraight.slantThree_killFermion (h : Φ.IsStraight) (a b c : ZMod 2) (x y : V) :
    Φ.killFermion.slantThree a b c x y = Φ.slantThree a b c x y := by
  simp only [slantThree, shuffleThreeOne, h.phaseOver_killFermion, Pairing.twist_self,
    Pairing.twist_tetrahedron, h.fermion_self, h.slantSign_self, mul_zero, add_zero, map_zero]

theorem IsStraight.halfSlant_killFermion (h : Φ.IsStraight) (x y : V) :
    Φ.killFermion.halfSlant x y = Φ.halfSlant x y :=
  congrArg half (h.slantThree_killFermion 0 1 0 x y)

end Family

end FurtherProofs.EmergentFermions
