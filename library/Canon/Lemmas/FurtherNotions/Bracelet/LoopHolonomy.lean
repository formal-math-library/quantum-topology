/-
The holonomy of a loop of a curve diagram determines the loop up to free homotopy.
-/
import Canon.Lemmas.FurtherNotions.Bracelet.ClosedCurve
import Canon.Lemmas.Skein.CharacterRing.Inverse
import Canon.Lemmas.Skein.Homotopy.Dense
import Canon.Skein.Bracelet.Chain

/-!
# The holonomy of a loop and free homotopies

The holonomy of a loop of a curve diagram is its class in the fundamental group of the surface
without the marked points, once the loop is joined to a base point by a path.

* `FurtherNotions.Bracelet.isPowerPath_iff`: a loop is freely homotopic to a simple loop `L` run through
  `k` times if and only if its holonomy is the `k`-th power of that of `L`, for some paths from a
  base point.
-/

open Set Function Path.Homotopic.Quotient FundamentalGroup

namespace FurtherNotions.Bracelet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D L : CurveDiagram I S P}

/-- A loop of a diagram is a closed curve in the surface without the marked points. -/
theorem exists_loopCurve (D : CurveDiagram I S P) (j : Fin D.nL) :
    ∃ f : C(ℝ, ((P : Set S)ᶜ : Set S)), Periodic f 1 ∧ ∀ r, (f r : S) = D.path (.inr j) r := by
  refine ⟨⟨fun r => ⟨D.path (.inr j) r, fun h => ?_⟩, (continuousOn_univ.1
    (D.contMDiffOn (.inr j)).continuousOn).subtype_mk _⟩, fun r => Subtype.ext (D.periodic j r),
      fun _ => rfl⟩
  have h1 : D.path (.inr j) (Int.fract r) = D.path (.inr j) r := by
    rw [← Int.self_sub_floor, ← mul_one ((⌊r⌋ : ℤ) : ℝ)]
    exact (D.periodic j).sub_int_mul_eq _
  exact D.notMem (.inr j) (Int.fract r) ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩
    (Or.inr (h1 ▸ h))

/-- The holonomy of a loop is the class of one turn of it, moved to the base point. -/
theorem loopHolonomy_eq {j : Fin D.nL} {f : C(ℝ, ((P : Set S)ᶜ : Set S))}
    (hf : ∀ r, (f r : S) = D.path (.inr j) r) {x : ((P : Set S)ᶜ : Set S)}
    (ε : Path x (D.loopPath j).1) (h0 : f 0 = (D.loopPath j).1) (h1 : f 1 = (D.loopPath j).1) :
    D.loopHolonomy j ε =
      (fundamentalGroupMulEquivOfPath ε).symm (fromPath (track f 0 1 h0 h1)) := by
  have h2 : track f 0 1 h0 h1 = Path.Homotopic.Quotient.mk (D.loopPath j).2 :=
    track_eq_mk f h0 h1 ⟨⟨fun u : unitInterval => u, by fun_prop⟩, rfl, rfl⟩ _
      fun t => Subtype.ext (hf t).symm
  rw [h2]
  exact congrArg fromPath ((mk_trans _ _).trans (congrArg _ ((mk_trans _ _).trans
    (congrArg _ (mk_symm _)))))

/-- The `k`-th power of the holonomy of a loop is the class of `k` turns of it, moved to the base
point. -/
theorem loopHolonomy_pow_eq {j : Fin D.nL} {f : C(ℝ, ((P : Set S)ᶜ : Set S))} (hper : Periodic f 1)
    (hf : ∀ r, (f r : S) = D.path (.inr j) r) {x : ((P : Set S)ᶜ : Set S)}
    (ε : Path x (D.loopPath j).1) (k : ℕ) (h0 : f 0 = (D.loopPath j).1)
    (hk : f k = (D.loopPath j).1) :
    D.loopHolonomy j ε ^ k =
      (fundamentalGroupMulEquivOfPath ε).symm (fromPath (track f 0 k h0 hk)) := by
  have h1 : f 1 = (D.loopPath j).1 := by rw [← h0, ← hper 0, zero_add]
  rw [loopHolonomy_eq hf ε h0 h1, ← map_pow, fromPath_track_pow hper h0 h1 k hk]

/-- A loop run through backwards has the inverse holonomy. -/
theorem exists_loopHolonomy_eq_inv {i : Fin L.nL} {j : Fin D.nL}
    (h : ∀ s, D.path (.inr j) s = L.path (.inr i) (-s)) {x : ((P : Set S)ᶜ : Set S)}
    (δ : Path x (L.loopPath i).1) :
    ∃ ε : Path x (D.loopPath j).1, D.loopHolonomy j ε = (L.loopHolonomy i δ)⁻¹ := by
  obtain ⟨f, hf, hfD⟩ := exists_loopCurve D j
  obtain ⟨g, hg, hgL⟩ := exists_loopCurve L i
  have f0 : f 0 = (D.loopPath j).1 := Subtype.ext (hfD 0)
  have f1 : f 1 = (D.loopPath j).1 := by rw [← f0, ← hf 0, zero_add]
  have g0 : g 0 = (L.loopPath i).1 := Subtype.ext (hgL 0)
  have g1 : g 1 = (L.loopPath i).1 := by rw [← g0, ← hg 0, zero_add]
  have hfg : ∀ s, f s = g (-s) := fun s => Subtype.ext (by rw [hfD, h, hgL])
  have hx : (D.loopPath j).1 = (L.loopPath i).1 := by rw [← f0, ← g0, hfg, neg_zero]
  -- one turn of the first loop is a turn backwards of the second one
  have key : ∀ {y : ((P : Set S)ᶜ : Set S)} (h0 : f 0 = y) (h1 : f 1 = y)
      (hy : y = (L.loopPath i).1), (fundamentalGroupMulEquivOfPath (δ.cast rfl hy)).symm
        (fromPath (track f 0 1 h0 h1)) = (L.loopHolonomy i δ)⁻¹ := by
    rintro _ h0 h1 rfl
    have g2 : g (-1) = (L.loopPath i).1 := by rw [← h1, hfg]
    have e1 : track f 0 1 h0 h1 = track g 0 (-1) g0 g2 :=
      track_eq_of_forall (φ := fun u => u) (ψ := fun u => -u) (by fun_prop) (by fun_prop) rfl rfl
        neg_zero rfl _ _ _ _ fun u _ => hfg u
    have e2 : track g (-1) 0 g2 g0 = track g 0 1 g0 g1 :=
      track_eq_of_forall (φ := fun u => u - 1) (ψ := fun u => u) (by fun_prop) (by fun_prop)
        (zero_sub 1) (sub_self 1) rfl rfl _ _ _ _ fun u _ => by rw [← hg (u - 1), sub_add_cancel]
    rw [loopHolonomy_eq hgL δ g0 g1, ← map_inv, e1, ← track_symm g g2 g0, e2]
    rfl
  exact ⟨δ.cast rfl hx, (loopHolonomy_eq hfD _ f0 f1).trans (key f0 f1 hx)⟩

/-- **Holonomy and free homotopy.** A loop is freely homotopic, off the marked points, to the loop
`L` run through `k` times if and only if its holonomy is the `k`-th power of the holonomy of `L`,
for some paths from a base point to the two loops. -/
theorem isPowerPath_iff (hL : L.IsLoop) {k : ℕ} {j : Fin D.nL} :
    (L.IsPowerPath k fun s => D.path (.inr j) s) ↔
      ∃ (i : Fin L.nL) (x : ((P : Set S)ᶜ : Set S)) (δ : Path x (L.loopPath i).1)
        (ε : Path x (D.loopPath j).1), D.loopHolonomy j ε = L.loopHolonomy i δ ^ k := by
  obtain ⟨f, hf, hfD⟩ := exists_loopCurve D j
  have f0 : f 0 = (D.loopPath j).1 := Subtype.ext (hfD 0)
  have f1 : f 1 = (D.loopPath j).1 := by rw [← f0, ← hf 0, zero_add]
  constructor
  · rintro ⟨-, i, F, hF, hF0, hF1, hFp, hFP⟩
    obtain ⟨g, hg, hgL⟩ := exists_loopCurve L i
    have g0 : g 0 = (L.loopPath i).1 := Subtype.ext (hgL 0)
    have gk : g k = (L.loopPath i).1 := by rw [← g0, ← hg.nat_mul_eq k, mul_one]
    let pr : ℝ → unitInterval := projIcc 0 1 zero_le_one
    have hpr : ∀ u (hu : u ∈ Icc (0 : ℝ) 1), pr u = ⟨u, hu⟩ := fun u hu => projIcc_of_mem _ hu
    have hprc : Continuous pr := continuous_projIcc
    let G : C(ℝ × ℝ, ((P : Set S)ᶜ : Set S)) := ⟨fun p => ⟨F (pr p.1, pr p.2), hFP _⟩,
      (hF.comp (by fun_prop)).subtype_mk _⟩
    let h : C(ℝ, ((P : Set S)ᶜ : Set S)) := ⟨fun u => g (k * u), by fun_prop⟩
    have h0 : h 0 = (L.loopPath i).1 := by rw [← g0]; exact congrArg g (mul_zero _)
    have h1 : h 1 = (L.loopPath i).1 := by rw [← gk]; exact congrArg g (mul_one _)
    obtain ⟨q, hq⟩ := exists_trans_track_eq (F := G) (f := f) (g := h) (fun r _ => Subtype.ext (by
      change F (pr r, pr 0) = F (pr r, pr 1)
      rw [hpr 0 ⟨le_rfl, zero_le_one⟩, hpr 1 ⟨zero_le_one, le_rfl⟩]
      exact hFp _)) (fun u hu => Subtype.ext (by
      change F (pr 0, pr u) = f u
      rw [hpr 0 ⟨le_rfl, zero_le_one⟩, hpr u hu, hfD]
      exact hF0 _)) (fun u hu => Subtype.ext (by
      change F (pr 1, pr u) = g (k * u)
      rw [hpr 1 ⟨zero_le_one, le_rfl⟩, hpr u hu, hgL]
      exact hF1 _)) f0 f1 h0 h1
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    refine ⟨i, _, δ, Path.refl _, ?_⟩
    have e : track h 0 1 h0 h1 = track g 0 k g0 gk :=
      track_eq_of_forall (φ := fun u => u) (ψ := fun u => k * u) (by fun_prop) (by fun_prop) rfl rfl
        (mul_zero _) (mul_one _) _ _ _ _ fun u _ => rfl
    rw [loopHolonomy_eq hfD _ f0 f1, loopHolonomy_pow_eq hg hgL δ k g0 gk, ← e]
    change (Path.Homotopic.Quotient.mk (Path.refl _)).trans ((track f 0 1 f0 f1).trans
      (Path.Homotopic.Quotient.mk (Path.refl _)).symm) = (Path.Homotopic.Quotient.mk δ).trans
        ((track h 0 1 h0 h1).trans (Path.Homotopic.Quotient.mk δ).symm)
    rw [← mk_symm, Path.refl_symm, mk_refl, refl_trans, trans_refl, ← trans_assoc, ← hq,
      trans_assoc, trans_symm, trans_refl]
  · rintro ⟨i, x, δ, ε, h⟩
    obtain ⟨g, hg, hgL⟩ := exists_loopCurve L i
    have g0 : g 0 = (L.loopPath i).1 := Subtype.ext (hgL 0)
    have gk : g k = (L.loopPath i).1 := by rw [← g0, ← hg.nat_mul_eq k, mul_one]
    let h' : C(ℝ, ((P : Set S)ᶜ : Set S)) := ⟨fun u => g (k * u), by fun_prop⟩
    have h0 : h' 0 = (L.loopPath i).1 := by rw [← g0]; exact congrArg g (mul_zero _)
    have h1 : h' 1 = (L.loopPath i).1 := by rw [← gk]; exact congrArg g (mul_one _)
    have hh : ∀ u, h' (u + 1) = h' u := fun u => by
      change g (k * (u + 1)) = g (k * u)
      rw [mul_add, mul_one]
      simpa using hg.nat_mul k (k * u)
    have e : track h' 0 1 h0 h1 = track g 0 k g0 gk :=
      track_eq_of_forall (φ := fun u => u) (ψ := fun u => k * u) (by fun_prop) (by fun_prop) rfl rfl
        (mul_zero _) (mul_one _) _ _ _ _ fun u _ => rfl
    -- both closed curves are represented by the same element
    have key : ∀ {c : C(ℝ, ((P : Set S)ᶜ : Set S))} {y : ((P : Set S)ᶜ : Set S)} (h0 : c 0 = y)
        (h1 : c 1 = y) {a : C(Circle, ((P : Set S)ᶜ : Set S))} (_ : ∀ s, a (Circle.exp
          (2 * Real.pi * s)) = c s) (ε : Path x y),
        RepresentsLoop ((fundamentalGroupMulEquivOfPath ε).symm (fromPath (track c 0 1 h0 h1))) a :=
      fun {c y} h0 h1 {a} ha ε => by
        rw [← representsLoop_mulEquivOfPath_iff ε, MulEquiv.apply_symm_apply,
          ← mk_push c h0 h1 ⟨⟨fun u : unitInterval => u, by fun_prop⟩, rfl, rfl⟩]
        exact representsLoop_fromPath _ _ fun t => ha t
    obtain ⟨a, ha⟩ := Skein.Homotopy.exists_loop_of_periodic f.continuous hf
    obtain ⟨b, hb⟩ := Skein.Homotopy.exists_loop_of_periodic h'.continuous hh
    have ra := key f0 f1 ha ε
    rw [← loopHolonomy_eq hfD ε f0 f1, h, loopHolonomy_pow_eq hg hgL δ k g0 gk, ← e] at ra
    obtain ⟨K⟩ := ra.homotopic (key h0 h1 hb δ)
    refine ⟨hL, i, fun p => K (p.1, Circle.exp (2 * Real.pi * (p.2 : ℝ))), by fun_prop, fun s => ?_,
      fun s => ?_, fun t => ?_, fun p => (K _).2⟩
    · change ((K (0, _) : ((P : Set S)ᶜ : Set S)) : S) = _
      rw [K.apply_zero, ha, hfD]
    · change ((K (1, _) : ((P : Set S)ᶜ : Set S)) : S) = _
      rw [K.apply_one, hb]
      exact hgL _
    · simp

end FurtherNotions.Bracelet
