/-
The half turns over thin knots on one strand.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DiscWords
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.WordCoefficients
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Coordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ListedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Rings

/-!
# Half turns of thin knots on one strand

For structures near that of the quadric the discs without negative punctures over a thin knot on one
strand make half a turn round the axis, and their covectors make half a turn, too.  The directions
of both turns are read off the exponents of `λ` and `μ`.  So the numbers of the four kinds are known
from the coefficient of the empty word, and if this vanishes for `U = 1` and signs `λ` and `μ` that
are not both `1`, then they are equal.  The other discs do not turn, so those with the same chords
have the same exponent of `λ`.

## Main definition

* `KnotContact.Thin.signMap u v`: the coefficients at the signs `λ = u` and `μ = v` and at `U = 1`.

## Main results

* `KnotContact.Thin.IsTame.eventually_turns`: how the discs turn.
* `KnotContact.Thin.exists_turns_of_hasFramedWeight`: their turns from the exponents of `λ` and `μ`.
* `KnotContact.Thin.IsRing.eventually_halfTurn`: the four numbers.
-/

open ComplementaryLemmas (lineWord lineWord_eq_prod)
open Filter Set Braid
open scoped ContDiff Topology

noncomputable section

namespace KnotContact

open Compactness (Chord)

/-- A disc makes half a turn of one kind at most. -/
theorem ConeDisc.IsHalfTurn.eq {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
    {D : ConeDisc K J} {σ δ σ' δ' : ℤˣ} (h : D.IsHalfTurn σ δ) (h' : D.IsHalfTurn σ' δ') :
    σ = σ' ∧ δ = δ' := by
  obtain ⟨h1, τ, h2, h3⟩ := h
  obtain ⟨h1', τ', h2', h3'⟩ := h'
  obtain rfl := h2.eq h2'
  have hpi := Real.pi_gt_three
  refine ⟨Units.ext (by exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero (h1.eq h1')), ?_⟩
  rw [abs_lt] at h3 h3'
  rcases Int.units_eq_one_or δ with rfl | rfl <;> rcases Int.units_eq_one_or δ' with rfl | rfl <;>
    first | rfl | (norm_num at h3 h3'; linarith)

namespace Thin

/-- **Near the model the discs over a thin knot on one strand** make half a turn if they have no
negative punctures, and the others do not turn. -/
theorem IsTame.eventually_turns {m : ℕ} (hm : 0 < m) (C : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {ρ : Equiv.Perm (Fin 1)} {r z : Fin 1 → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ K : SpaceKnot, IsKnot r z ε K → ∀ J : ℕ → Phase → Phase →L[ℝ] Phase,
      StructureTendsto 3 J modelStructure → (∀ n, IsStandardRegular K (J n)) →
      ∀ᶠ n in atTop, ∀ D : ConeDisc K (J n),
        (D.arity = 0 → ∃ σ δ : ℤˣ, D.IsHalfTurn σ δ) ∧ (D.arity ≠ 0 → D.RotatesBy 0) := by
  have hk : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (5 - a) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hk₀ (a : ℝ) : Real.smoothTransition (5 - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hk₁ (a : ℝ) (ha : a ≤ 4) : Real.smoothTransition (5 - a) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 1000 * m * C * ε < 1 :=
    ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp) |>.mono_left
      nhdsWithin_le_nhds).eventually_lt_const one_pos
  filter_upwards [self_mem_nhdsWithin, IsTame.eventually_building_turns (n := 1) hm C hk hk₀ hk₁,
    IsSteep.eventually_length (n := 1) hm C (8 * C + 2) C, hsmall]
    with ε (hε : 0 < ε) hturn hlen hsmall ρ r z h K hK J hJ hreg
  replace hlen := hlen h.toIsSteep h.abs_le
    (fun i j _ hij => absurd (Subsingleton.elim i j) hij) K hK
  obtain ⟨i₀, hi₀⟩ := hK
  obtain ⟨p, S, Θ, -, hΘ, hΘ', -⟩ := exists_coordinates h.toIsConfLoop hε hi₀
  have hR (s) : ‖K 0 s‖ ≤ 3 :=
    ((h.toIsSteep.exists_torus_angles hm hε hsmall K p i₀ hi₀).1 s).trans (by norm_num)
  let path (c : ReebChord K) : FramedPath K S.normal c :=
    (S.isTorusFrame.nonempty_framedPath S.isSeifertNormal c).some
  have hstd (x : Phase) (hx : x.2 ≠ 0) (h : 3 < ‖x.1‖) := modelStructure_apply hx h.le
  have hlong (c : ReebChord K) : 1 ≤ (Chord.ofReebChord c).length := by
    by_contra! h1
    obtain ⟨h2, h3⟩ := hlen (.ofReebChord c)
    rw [if_pos h1] at h3
    nlinarith
  filter_upwards [hJ.eventually_isBuildingWord_disc (fun n => (hreg n).admissible.1)
    isCylindrical_modelStructure hstd hR (hreg 0).transverse.1.hasMorseChords path] with n hn D
  obtain ⟨A, hA⟩ := (D.isFramedDisc S path).exists_hasClasses D.puncture_strictMono
  obtain ⟨h1, h2⟩ := hturn h K p i₀ hi₀ S Θ hΘ hΘ' (fun c => (path c.toReebChord).framedChord S)
    (fun c => isOver_framedChord _) _ _ _ A (hn D A hA) _ _ rfl rfl
  have hrot := hA.rotatesBy (F := fun c => (path c).framedChord S) h.toIsConfLoop hε.le hi₀
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have hempty : IsEmpty (Fin D.arity) := by
      rw [h0]
      infer_instance
    obtain ⟨σ, δ, h3, h4, -⟩ := h2 (hlong _) hempty.elim
    refine ⟨σ, δ, ?_, _, hA.tiltsBy (F := fun c => (path c).framedChord S) h.toIsConfLoop hε.le hi₀
      hΘ hΘ', h3⟩
    convert hrot using 1
    rw [← h4]
    exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
  · obtain ⟨-, h3, -⟩ := h1 (.inr ⟨⟨0, Nat.pos_of_ne_zero h0⟩, hlong _⟩)
    convert hrot using 1
    rw [← h3]
    exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _

section Weights

variable {ρ : Equiv.Perm (Fin 1)} {r z : Fin 1 → ℝ → ℝ} {ε : ℝ} (h : IsConfLoop ρ r z) (hε : 0 < ε)
  {K : SpaceKnot} (hK : IsKnot r z ε K) {ν : ℝ → Space} (hν : IsSeifertNormal K ν)
  (path : ∀ c, FramedPath K ν c) (c : ReebChord K)
include h hε hK

/-- **The turns of discs from their weights**, for discs with the same chords. -/
theorem exists_turns_of_hasFramedWeight (w : List (ReebChord K)) :
    ∃ a b : ℝ, ∀ {J : Phase → Phase →L[ℝ] Phase} (D : ConeDisc K J) (m : Fin 3 → ℤ),
      D.positive = c → List.ofFn D.negative = w → D.HasFramedWeight hν path m →
        D.RotatesBy (2 * Real.pi * m 0 + a) ∧ D.TiltsBy (b - 2 * Real.pi * m 1) := by
  obtain ⟨i₀, hi₀⟩ := hK
  obtain ⟨R, hR⟩ := hν.exists_isTorusFrame
  have hp (s : ℝ) : K 0 s ≠ 0 := fun h0 => by
    have h1 := norm_cyl_sq (1 + ε * r i₀ (1 * s), ε * z i₀ (1 * s)) (1 * s)
    rw [hi₀, point] at h0
    simp only [Nat.cast_one] at h0
    rw [h0, norm_zero] at h1
    nlinarith [mul_pos hε (h.pos i₀ (1 * s)), sq_nonneg (ε * z i₀ (1 * s))]
  obtain ⟨e, w, r', z', h1, hw⟩ := h.exists_confHomotopic_readsOn (Equiv.refl (Fin 1))
  obtain ⟨Θ, hΘ, hΘ', hΘt⟩ :=
    exists_covectorAngle h1 hw (fun i j => Subsingleton.elim i j ▸ .rfl) hε hi₀ hν
  obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => x.1.elim0
  simp only [← FreeGroup.one_eq_mk, map_one, toAdd_one, Int.cast_zero, zero_mul, zero_sub] at hΘt
  let S : LinkCoordinates K 0 := ⟨ν, hν, R, hR, hp⟩
  let F (c : ReebChord K) : S.FramedChord := (path c).framedChord S
  let arc (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
    (w.map fun y => f (F y).left - f (F y).right).sum - (f (F c).left - f (F c).right)
  refine ⟨arc fun v => v 0, arc Θ, fun {J} D m hc hw hm => ?_⟩
  obtain ⟨A, hA⟩ := (D.isFramedDisc S path).exists_hasClasses D.puncture_strictMono
  obtain rfl := hasFramedWeight_eq _ hm (D.hasFramedWeight_of_hasClasses S path hA).2
  subst hc hw
  have hsum {f : (Fin 3 → ℝ) → ℝ} (φ : ℤ × ℤ →+ ℝ)
      (hf : ∀ v n, f (v + turns n) = f v + φ (n 0, n 1)) :
      ∑ j, arcChange f (fun x => (F x).left) (fun x => (F x).right) D.positive D.negative A j =
        φ (∑ j, A j 0, ∑ j, A j 1) + arc f := by
    have h2 : (∑ j, A j 0, ∑ j, A j 1) =
        (A 0 0, A 0 1) + ∑ j : Fin D.arity, (A j.succ 0, A j.succ 1) :=
      Prod.ext (by simp [Prod.fst_sum, Fin.sum_univ_succ])
        (by simp [Prod.snd_sum, Fin.sum_univ_succ])
    rw [sum_arcChange hf, h2, map_add, map_sum, Finset.sum_add_distrib]
    simp only [arc, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    ring
  have h2 := hA.rotatesBy (F := F) h hε.le hi₀
  have h3 := hA.tiltsBy (F := F) h hε.le hi₀ hΘ hΘ'
  rw [hsum (.mk' (fun a => 2 * Real.pi * a.1) fun a b => by push_cast [Prod.fst_add]; ring)
    fun v n => by simp [turns]] at h2
  rw [hsum (.mk' (fun a => -(2 * Real.pi * a.2)) fun a b => by push_cast [Prod.snd_add]; ring)
    fun v n => by rw [hΘt]; simp] at h3
  constructor
  · convert h2 using 1
    simp [arc]
  · convert h3 using 1
    simp
    ring

/-- The exponents of `λ` and `μ` of half turns. -/
theorem exists_exponents : ∃ a b : ℤ, ∀ {J : Phase → Phase →L[ℝ] Phase}
    (D : ConeDisc K J) (m : Fin 3 → ℤ) (σ δ : ℤˣ), D.positive = c → D.arity = 0 →
      D.HasFramedWeight hν path m → D.IsHalfTurn σ δ →
        m 0 = a - (if σ = 1 then 0 else 1) ∧ m 1 = b + if δ = 1 then 0 else 1 := by
  obtain ⟨a, b, hab⟩ := exists_turns_of_hasFramedWeight h hε hK hν path c []
  refine ⟨⌊(Real.pi - a) / (2 * Real.pi)⌋, ⌊(b - Real.pi) / (2 * Real.pi) + 1 / 2⌋,
    fun {J} D m σ δ hc h0 hm ⟨h1, τ, h2, h3⟩ => ?_⟩
  obtain ⟨h4, h5⟩ := hab D m hc (List.ofFn_eq_nil_iff.2 h0) hm
  have hpi := Real.pi_gt_three
  replace h4 := h1.eq h4
  obtain rfl := h2.eq h5
  rw [abs_lt] at h3
  have h6 : ⌊(Real.pi - a) / (2 * Real.pi)⌋ = m 0 + if σ = 1 then 0 else 1 := by
    refine (congrArg Int.floor ?_).trans (Int.floor_intCast (R := ℝ) _)
    rw [div_eq_iff (by positivity)]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num at h4 ⊢ <;> linarith
  have h7 : ⌊(b - Real.pi) / (2 * Real.pi) + 1 / 2⌋ = m 1 - if δ = 1 then 0 else 1 := by
    have h8 : (b - Real.pi) / (2 * Real.pi) + 1 / 2 = b / (2 * Real.pi) := by
      field_simp
      ring
    rw [h8, Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    rcases Int.units_eq_one_or δ with rfl | rfl <;> norm_num at h3 ⊢ <;> constructor <;> nlinarith
  constructor <;> omega

end Weights

section Counts

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {ν : ℝ → Space} {hν : IsSeifertNormal K ν}
  {path : ∀ c, FramedPath K ν c} {cap : ∀ c : ReebChord K, FramedCapping J c}

open ContactCurves.ConormalDGA in
open Classical in
/-- The number of discs without negative punctures with a property, from a list of all discs. -/
private theorem wordTotal_nil_eq {counted P : ConeDisc K J → Prop}
    (hP : ∀ {D E : ConeDisc K J}, D.IsSame E → (P D ↔ P E)) {n : ℕ}
    {D : Fin n → ConeDisc K J} {s : Fin n → ℤˣ} {m : Fin n → Fin 3 → ℤ}
    (hD : ∀ i, counted (D i) ∧ (D i).HasFramedSign cap (s i) ∧ (D i).HasFramedWeight hν path (m i))
    (hinj : ∀ i j, (D i).IsSame (D j) → i = j)
    (hall : ∀ E, counted E →
      ∃ i, (D i).IsSame E ∧ E.HasFramedSign cap (s i) ∧ E.HasFramedWeight hν path (m i))
    {x : FreeAlgebra Coefficient (ReebChord K)}
    (hx : IsSumOverClasses (fun D => counted D ∧ P D) ConeDisc.IsSame
      (fun D s m => D.HasFramedSign cap s ∧ D.HasFramedWeight hν path m) lineWord x) :
    wordTotal [] x = ∑ i, if P (D i) ∧ (D i).arity = 0 then (s i : ℤ) else 0 := by
  obtain ⟨n', D', s', m', hD', hinj', hall', rfl⟩ := hx
  simp only [map_sum, lineWord_eq_prod, wordTotal_single_smul, eq_comm (a := []),
    List.ofFn_eq_nil_iff, ite_and]
  let φ := Fintype.equivFin {i // P (D i)}
  have key := sum_classes_eq (V := ℤˣ) (counted := fun D => counted D ∧ P D)
    (same := ConeDisc.IsSame) (value := fun D v => D.HasFramedSign cap v) isSame_trans
    (fun h h' => h.eq h') (fun v D => if D.arity = 0 then (v : ℤ) else 0)
    (fun v h => by
      obtain ⟨_, _, _, _, _, hn, _⟩ := h
      rw [hn])
    (D := fun k => D (φ.symm k).1) (D' := D') (v := fun k => s (φ.symm k).1) (v' := s')
    (fun k => ⟨⟨(hD _).1, (φ.symm k).2⟩, (hD _).2.1⟩) (fun j => (hD' j).1)
    (fun i j hij => φ.symm.injective (Subtype.ext (hinj _ _ hij))) hinj' (fun E hE => ?_)
    fun E hE => (hall' E hE).imp fun _ h => ⟨h.1, h.2.1⟩
  · rw [← key, φ.symm.sum_comp fun i => if (D i.1).arity = 0 then (s i.1 : ℤ) else 0,
      ← Finset.sum_filter fun i => P (D i)]
    exact (Finset.sum_subtype _ (by simp) fun i => if (D i).arity = 0 then (s i : ℤ) else 0).symm
  · obtain ⟨i, hi, h1, -⟩ := hall E hE.1
    refine ⟨φ ⟨i, (hP hi).2 hE.2⟩, ?_⟩
    rw [φ.symm_apply_apply]
    exact ⟨hi, h1⟩

end Counts

/-- The values of the coefficients at the signs `λ = u` and `μ = v` and at `U = 1`. -/
def signMap (u v : ℤˣ) : Coefficient →ₐ[ℤ] ℤ :=
  AddMonoidAlgebra.lift ℤ ℤ (Fin 3 →₀ ℤ) ((Units.coeHom ℤ).comp
    { toFun := fun a => u ^ a.toAdd 0 * v ^ a.toAdd 1
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add, mul_mul_mul_comm] })

theorem signMap_single (u v : ℤˣ) (a : Fin 3 →₀ ℤ) (z : ℤ) :
    signMap u v (AddMonoidAlgebra.single a z) = z * (u ^ a 0 * v ^ a 1 : ℤˣ) := by
  simp [signMap]

open ContactCurves.ConormalDGA in
/-- **The four kinds of half turns** of a chord at a narrow slice have the same number. -/
theorem IsRing.eventually_halfTurn {C a : ℝ} (ha : 1 + 2 * C ≤ a) : ∀ᶠ m : ℕ in atTop,
    ∀ {f g : ℝ → ℝ}, IsRing C f g → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {K : SpaceKnot} {N : SlicedChord 1 m → ReebChord K}, IsRingKnot m a ε f g N →
      ∀ {J : ℕ → Phase → Phase →L[ℝ] Phase}, StructureTendsto 3 J modelStructure →
      (∀ n, IsStandardRegular K (J n)) →
      ∀ᶠ n in atTop, ∀ {ν : ℝ → Space} (hν : IsSeifertNormal K ν) (path : ∀ c, FramedPath K ν c)
        (cap : ∀ c : ReebChord K, FramedCapping (J n) c) (s : ZMod (2 * m))
        (p : FreeAlgebra Coefficient (ReebChord K))
        (part : ℤˣ → ℤˣ → FreeAlgebra Coefficient (ReebChord K)),
        IsSumOverClasses (fun D : ConeDisc K (J n) => D.positive = N (.c s 0 0) ∧ D.IsRigid)
          ConeDisc.IsSame (fun D σ m => D.HasFramedSign cap σ ∧ D.HasFramedWeight hν path m)
          lineWord p →
        (∀ σ δ, IsSumOverClasses (fun D : ConeDisc K (J n) =>
            (D.positive = N (.c s 0 0) ∧ D.IsRigid) ∧ D.IsHalfTurn σ δ)
          ConeDisc.IsSame (fun D σ m => D.HasFramedSign cap σ ∧ D.HasFramedWeight hν path m)
          lineWord (part σ δ)) →
        (∀ u v : ℤˣ, u = -1 ∨ v = -1 → signMap u v (wordCoeff [] p) = 0) →
        ∃ k : ℤ, wordTotal [] p = 4 * k ∧ ∀ σ δ, wordTotal [] (part σ δ) = k := by
  classical
  filter_upwards [eventually_isSliced_of_isRing ha, eventually_gt_atTop 0] with m hsl hm f g hfg
  obtain ⟨B, -, h⟩ := (hsl hfg).exists_isTame hm
  filter_upwards [self_mem_nhdsWithin, IsTame.eventually_turns hm B] with ε
    (hε : 0 < ε) hhalf K N hN J hJ hreg
  filter_upwards [hhalf h K hN.isKnot J hJ hreg] with n hn ν hν path cap t p part hp hpart hzero
  obtain ⟨a, b, hab⟩ := exists_exponents h.toIsConfLoop hε hN.isKnot hν path (N (.c t 0 0))
  obtain ⟨l, D, s, e, hD, hinj, hall, rfl⟩ := hp
  have hnum (σ δ) := wordTotal_nil_eq (P := fun D => D.IsHalfTurn σ δ)
    (fun h1 => ⟨.of_isSame h1, .of_isSame (isSame_symm h1)⟩) hD hinj hall (hpart σ δ)
  have key (u v : ℤˣ) : signMap u v (wordCoeff [] (∑ i, (AddMonoidAlgebra.single
      (Finsupp.equivFunOnFinite.symm (e i)) (s i : ℤ) : Coefficient) • lineWord (D i))) =
        (u ^ a * v ^ b : ℤˣ) * (wordTotal [] (part 1 1) + u * wordTotal [] (part (-1) 1) +
          v * wordTotal [] (part 1 (-1)) + u * v * wordTotal [] (part (-1) (-1))) := by
    simp only [hnum, Finset.mul_sum, ← Finset.sum_add_distrib, map_sum, lineWord_eq_prod, map_smul,
      wordCoeff_prod, List.ofFn_eq_nil_iff]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : (D i).arity = 0
    · obtain ⟨σ, δ, h1⟩ := (hn (D i)).1 h0
      have h2 (σ' δ') : (D i).IsHalfTurn σ' δ' ↔ σ' = σ ∧ δ' = δ :=
        ⟨fun h3 => h3.eq h1, fun h3 => by rwa [h3.1, h3.2]⟩
      obtain ⟨h3, h4⟩ := hab (D i) (e i) σ δ (hD i).1.1 h0 (hD i).2.2 h1
      simp only [h2, h0, smul_eq_mul, if_true, mul_one, and_true, signMap_single,
        Finsupp.equivFunOnFinite_symm_apply_apply, h3, h4]
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        rcases Int.units_eq_one_or δ with rfl | rfl <;>
        simp [zpow_add_one, zpow_sub_one] <;> ring
    · simp [h0]
  have hsum (u v : ℤˣ) (h1 : u = -1 ∨ v = -1) : wordTotal [] (part 1 1) +
      u * wordTotal [] (part (-1) 1) + v * wordTotal [] (part 1 (-1)) +
        u * v * wordTotal [] (part (-1) (-1)) = 0 := by
    have h2 := hzero u v h1
    rw [key] at h2
    exact (mul_eq_zero.1 h2).resolve_left (Units.ne_zero _)
  have h2 := hsum 1 (-1) (.inr rfl)
  have h3 := hsum (-1) 1 (.inl rfl)
  have h4 := hsum (-1) (-1) (.inl rfl)
  norm_num at h2 h3 h4
  have h1 : wordTotal [] (∑ i, (AddMonoidAlgebra.single
      (Finsupp.equivFunOnFinite.symm (e i)) (s i : ℤ) : Coefficient) • lineWord (D i)) =
        signMap 1 1 (wordCoeff [] (∑ i, (AddMonoidAlgebra.single
          (Finsupp.equivFunOnFinite.symm (e i)) (s i : ℤ) : Coefficient) • lineWord (D i))) := by
    simp only [map_sum, lineWord_eq_prod, wordTotal_single_smul, map_smul, wordCoeff_prod,
      eq_comm (a := [])]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [signMap_single]
  refine ⟨wordTotal [] (part 1 1), ?_, fun σ δ => ?_⟩
  · rw [h1, key]
    simp
    linarith
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
      linarith

end Thin

end KnotContact

end
