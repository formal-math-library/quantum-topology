import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.Separation.Configuration
import Canon.Surface.Wajnryb.Proofs.Push.CutFamily
import Canon.Surface.Wajnryb.Proofs.Push.Groups
import Canon.Surface.Wajnryb.Proofs.Push.PushWord
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Separation.StandardModel

/-!
# Separation on the stabiliser of the first curve

Under a marking, each word in the group of the first curve has a sided triple over it.  Over a
word that goes to `1` such a triple is a conjugation by an element of the cut surface, up to a
power of the rim, so it keeps the sides and is inner on the surface of genus less one.  Hence a
word that keeps the curve is separated from the turn, and the words have well defined classes on
the smaller surface, the twists of the cut family those of its configuration.

## Main results

* `FurtherProofs.DInvariant.Surface.Wajnryb.TwistMarking.map_mul_flipWord_ne_one`
* `FurtherProofs.DInvariant.Surface.Wajnryb.TwistMarking.exists_cutClass`
-/

open Canon.CharacterVariety.HandlebodyDensity

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace FurtherProofs.DInvariant.Surface.Wajnryb

open _root_.Surface.Wajnryb

open FurtherProofs.DInvariant

/-- Equal circles have equal twists. -/
theorem Circle.surfaceAut_congr {g : ℕ} {σ τ : Surface.Wajnryb.Circle} (e : σ = τ) (hσ : σ.Valid g)
    (hτ : τ.Valid g) : Circle.surfaceAut hσ 1 = Circle.surfaceAut hτ 1 := by
  subst e; rfl

/-- The class of the twist of a label. -/
theorem outerTwist_eq {g i : ℕ} {σ : Surface.Wajnryb.Circle} (e : configCircle i = σ) (hσ : σ.Valid
    g) :
    outerTwist g i = QuotientGroup.mk (Circle.surfaceAut hσ 1) := by
  subst e
  exact dif_pos hσ

variable {h : ℕ}

variable (h) in
/-- The compatible triples that keep the first side up to conjugacy. -/
noncomputable def keeping : Subgroup (CutTriple h) where
  carrier := {t | t ∈ compatible h ∧ ∃ e, t.2.1 (rimLoop h) = e * rimLoop h * e⁻¹}
  one_mem' := ⟨one_mem _, 1, by simp⟩
  mul_mem' := by
    rintro t t' ⟨ht, e, he⟩ ⟨ht', e', he'⟩
    exact ⟨mul_mem ht ht', t.2.1 e' * e, by simp [MulAut.mul_apply, he, he', mul_assoc]⟩
  inv_mem' := by
    rintro t ⟨ht, e, he⟩
    refine ⟨inv_mem ht, (t.2.1⁻¹ e)⁻¹, ?_⟩
    simp [Prod.snd_inv, Prod.fst_inv, MulEquiv.symm_apply_eq, MulAut.inv_def, he, mul_assoc]

namespace TwistMarking

variable {G M : Type*} [Group G] [Group M] {x : ℕ → G} {φ : G →* M}
  (Mk : TwistMarking (h + 1) x φ)

include Mk

/-- The lift of a twist along a circle off the first hole. -/
theorem shiftTriple_mem_lifts {i : ℕ} (hh : 2 ≤ h) (hi : i ≤ 2 * h) :
    (cutFamily x i, Circle.shiftTriple (configCircle_valid hh hi) 1) ∈ Mk.lifts ∧
      Circle.shiftTriple (configCircle_valid hh hi) 1 ∈ keeping h := by
  set σ := configCircle i
  have hv := configCircle_valid hh hi
  have hm := Circle.shiftTriple_mem hv (configCircle_ne_lower i) 1
  have hfix : (Circle.shiftTriple hv 1).2.1 (rimLoop h) = rimLoop h := Circle.cutAut_rimLoop hv 1
  refine ⟨Mk.mem_lifts (mem_sided_of_fixed hm ?_ ?_) ?_, hm, 1, by simp [hfix]⟩
  · rw [← cutHom_rimLoop, hm.1, hfix]
  · rw [← cutHom_partnerLoop, hm.1]
    exact congrArg (cutHom h) (Circle.cutAut_partnerLoop hv (configCircle_ne_lower i) 1)
  · have e := configCircle_shift i
    show ∃ m : Circle.surfaceAut (Circle.valid_shift hv) 1 ∈ Mk.Γ, _
    unfold cutFamily
    split_ifs at e ⊢
    · have hv' : (Circle.upper 1 3).Valid (h + 1) := e ▸ Circle.valid_shift hv
      obtain ⟨m, hmΨ⟩ := Mk.lantern hv'
      have := Circle.surfaceAut_congr e (Circle.valid_shift hv) hv'
      exact ⟨this ▸ m, (congrArg Mk.Ψ (Subtype.ext this)).trans hmΨ⟩
    · have hv' : (configCircle (i + 2)).Valid (h + 1) := e ▸ Circle.valid_shift hv
      obtain ⟨m, hmΨ⟩ := Mk.twist (i + 2) hv' (by omega)
      have := Circle.surfaceAut_congr e (Circle.valid_shift hv) hv'
      exact ⟨this ▸ m, (congrArg Mk.Ψ (Subtype.ext this)).trans hmΨ⟩

/-- The lift of the twist along the rim. -/
theorem rimTriple_mem_lifts : (x 1, rimTriple h) ∈ Mk.lifts ∧ rimTriple h ∈ keeping h := by
  obtain ⟨m, hm⟩ := Mk.twist 1 (show 0 < h + 1 by omega) (by omega)
  exact ⟨Mk.mem_lifts rimTriple_mem ⟨m, hm⟩, rimTriple_mem.1, 1, by simp [rimTriple]⟩

/-- The lift of the twist along the circle of the upper sheet. -/
theorem exists_zero_lift (hh : 2 ≤ h) : ∃ t, (x 0, t) ∈ Mk.lifts ∧ t ∈ keeping h ∧
    (QuotientGroup.mk t.2.2 : SurfaceOuter h) = outerTwist h 1 := by
  obtain ⟨t, ht, h1, ha, -, -, h3⟩ := exists_upperTriple (h := h) (by omega) 1
  obtain ⟨m, hm⟩ := Mk.twist 0 (configCircle_valid (by omega) (Nat.zero_le _)) (Nat.zero_le _)
  refine ⟨t, Mk.mem_lifts ht ?_,
    ⟨ht.1, ((rimLoop h * cutTail h ((puncturedTuple h).x 0)) ^ (1 : ℤ))⁻¹, by rw [ha, inv_inv]⟩,
    (congrArg QuotientGroup.mk h3).trans (outerTwist_eq (σ := .rim 0) rfl _).symm⟩
  exact ⟨h1 ▸ m, (congrArg Mk.Ψ (Subtype.ext h1)).trans hm⟩

/-- The lift of the twist along the circle of the lower sheet. -/
theorem exists_other_lift (hh : 2 ≤ h) : ∃ t, (otherWord x, t) ∈ Mk.lifts ∧ t ∈ keeping h ∧
    (QuotientGroup.mk t.2.2 : SurfaceOuter h) = outerTwist h 1 := by
  obtain ⟨t, ht, h1, h3⟩ := exists_lowerTriple (h := h) (by omega) 1
  have hv : (Circle.lower 2).Valid (h + 1) := show 2 ≤ h + 1 by omega
  obtain ⟨m, hm⟩ := Mk.other hv
  refine ⟨t, Mk.mem_lifts ht ?_, ⟨ht.1, 1, cutHom_injective ?_⟩,
    (congrArg QuotientGroup.mk h3).trans (outerTwist_eq (σ := .rim 0) rfl _).symm⟩
  · exact ⟨h1 ▸ m, (congrArg Mk.Ψ (Subtype.ext h1)).trans hm⟩
  · rw [← ht.1.1, cutHom_rimLoop, h1]
    refine ((surfaceAut_apply hv 1 0).1).trans ?_
    simp [Circle.act]

/-- The lift of the turn. -/
theorem exists_flip_lift (hh : 1 ≤ h) : ∃ t, (flipWord x, t) ∈ Mk.lifts ∧ t.2.2 = 1 ∧
    t.2.1 (rimLoop h) = (cutTail h ((puncturedTuple h).s 0))⁻¹ * (partnerLoop h)⁻¹ *
      cutTail h ((puncturedTuple h).s 0) := by
  obtain ⟨t, ht, h1, h3, ha, -⟩ := exists_turnTriple (h := h) hh
  obtain ⟨m, hm⟩ := Mk.twist 1 (show 0 < h + 1 by omega) (by omega)
  obtain ⟨m', hm'⟩ := Mk.twist 2 (show 0 < h + 1 by omega) (by omega)
  refine ⟨t, Mk.mem_lifts ht ?_, h3, ha⟩
  rw [h1]
  refine ⟨mul_mem (mul_mem (mul_mem m' m) m) m', ?_⟩
  rw [flipWord, map_mul, map_mul, map_mul, ← hm, ← hm', ← map_mul, ← map_mul, ← map_mul]
  rfl

/-- A word keeping the curve has a lift keeping the side. -/
theorem exists_keep_lift (hh : 2 ≤ h) {u : G} (hu : u ∈ keepGroup (h + 1) x) :
    ∃ t, (u, t) ∈ Mk.lifts ∧ t ∈ keeping h := by
  suffices keepGroup (h + 1) x ≤
      (Mk.lifts ⊓ (keeping h).comap (MonoidHom.snd G _)).map (MonoidHom.fst G _) by
    obtain ⟨⟨_, t⟩, ht, rfl⟩ := this hu
    exact ⟨t, ht.1, ht.2⟩
  have step : ∀ {v : G} {t : CutTriple h}, (v, t) ∈ Mk.lifts → t ∈ keeping h →
      v ∈ (Mk.lifts ⊓ (keeping h).comap (MonoidHom.snd G _)).map (MonoidHom.fst G _) :=
    fun {v t} h1 h2 => ⟨(v, t), ⟨h1, h2⟩, rfl⟩
  rw [keepGroup, Subgroup.closure_le]
  rintro v ((rfl | rfl | rfl | rfl) | ⟨i, ⟨hi, hi'⟩, rfl⟩)
  · exact step Mk.rimTriple_mem_lifts.1 Mk.rimTriple_mem_lifts.2
  · obtain ⟨t, h1, h2, -⟩ := Mk.exists_zero_lift hh
    exact step h1 h2
  · obtain ⟨t, h1, h2, -⟩ := Mk.exists_other_lift hh
    exact step h1 h2
  · exact step (Mk.shiftTriple_mem_lifts hh (Nat.zero_le _)).1
      (Mk.shiftTriple_mem_lifts hh (Nat.zero_le _)).2
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    have e : x (j + 2) = cutFamily x j := by rw [cutFamily, if_neg (by omega)]
    rw [e]
    exact step (Mk.shiftTriple_mem_lifts hh (by omega)).1
      (Mk.shiftTriple_mem_lifts hh (by omega)).2

/-- A word of the group of the curve has a lift. -/
theorem exists_curve_lift (hh : 2 ≤ h) {u : G} (hu : u ∈ curveGroup (h + 1) x) :
    ∃ t, (u, t) ∈ Mk.lifts := by
  suffices curveGroup (h + 1) x ≤ Mk.lifts.map (MonoidHom.fst G _) by
    obtain ⟨⟨_, t⟩, ht, rfl⟩ := this hu
    exact ⟨t, ht⟩
  rw [curveGroup, Subgroup.closure_le]
  rintro v (rfl | hv)
  · obtain ⟨t, h1, -⟩ := Mk.exists_flip_lift (by omega)
    exact ⟨(_, t), h1, rfl⟩
  · obtain ⟨t, h1, -⟩ := Mk.exists_keep_lift hh (Subgroup.subset_closure hv)
    exact ⟨(v, t), h1, rfl⟩

/-- The conjugation over a word that goes to `1` does not take the side to the other. -/
theorem side_ne {u : G} {t : CutTriple h} (ht : (u, t) ∈ Mk.lifts) (hu : φ u = 1)
    (e : CutGroup h) : t.1 (side h true) ≠ cutHom h e * side h false * (cutHom h e)⁻¹ := by
  obtain ⟨q, hq⟩ := Mk.exists_eq_conj ht hu
  intro he
  refine not_isConj_rim_inv ((cutHom h e * (universalTuple (h + 1)).s 0)⁻¹ * q) ?_
  rw [hq, MulAut.conj_apply] at he
  simp only [side] at he
  rw [show ((cutHom h e * (universalTuple (h + 1)).s 0)⁻¹ * q) * (universalTuple (h + 1)).x 0 *
      ((cutHom h e * (universalTuple (h + 1)).s 0)⁻¹ * q)⁻¹ =
    (cutHom h e * (universalTuple (h + 1)).s 0)⁻¹ * (q * (universalTuple (h + 1)).x 0 * q⁻¹) *
      (cutHom h e * (universalTuple (h + 1)).s 0) by group, he]
  simp only [Tuple.y]
  group

/-- A lift of a word that goes to `1` is a conjugation by an element of the cut surface times a
power of the rim. -/
theorem exists_eq_conjTriple (hh : 1 ≤ h) {u : G} {t : CutTriple h} (ht : (u, t) ∈ Mk.lifts)
    (hu : φ u = 1) : ∃ (e : CutGroup h) (k : ℤ), t.2.1 = MulAut.conj (e * rimLoop h ^ k) ∧
      t.2.2 = MulAut.conj (collapseHom h e) := by
  obtain ⟨hs, σ, hσ⟩ := ht.1
  obtain ⟨e, he⟩ := hσ true
  rcases hb : σ true with _ | _
  · exact absurd (hb ▸ he) (Mk.side_ne ht hu e)
  rw [hb] at he
  obtain ⟨q, hq⟩ := Mk.exists_eq_conj ht hu
  rw [hq, MulAut.conj_apply] at he
  obtain ⟨k, hk⟩ := mem_zpowers_of_commute_rim (g := h + 1) (k := 0) (by omega) (by omega)
    (c := (cutHom h e)⁻¹ * q) (by
      simp only [side] at he
      show (cutHom h e)⁻¹ * q * _ = _ * ((cutHom h e)⁻¹ * q)
      rw [mul_assoc, eq_mul_inv_iff_mul_eq.1 he.symm |>.symm]
      group)
  have ht' : (conjTriple e)⁻¹ * t ∈ compatible h := mul_mem (inv_mem (conjTriple_mem e)) hs
  obtain ⟨h1, h2⟩ := eq_one_of_conj_zpow ht' (k := k) (by
    rw [Prod.fst_mul, Prod.fst_inv, hq, show (universalTuple (h + 1)).x 0 ^ k =
      (cutHom h e)⁻¹ * q from hk, map_mul, map_inv]
    rfl)
  refine ⟨e, k, ?_, ?_⟩
  · rw [Prod.snd_mul, Prod.snd_inv, Prod.fst_mul, Prod.fst_inv, inv_mul_eq_iff_eq_mul] at h1
    rw [h1, map_mul]; rfl
  · rw [Prod.snd_mul, Prod.snd_inv, Prod.snd_mul, Prod.snd_inv, inv_mul_eq_one] at h2
    exact h2.symm

/-- **The direction of the first curve.** No word that keeps it agrees with the turn. -/
theorem map_mul_flipWord_ne_one (hh : 2 ≤ h) {u : G} (hu : u ∈ keepGroup (h + 1) x) :
    φ (u * flipWord x) ≠ 1 := fun hone => by
  obtain ⟨t, ht, -, e, he⟩ := Mk.exists_keep_lift hh hu
  obtain ⟨t', ht', -, ha⟩ := Mk.exists_flip_lift (by omega)
  refine Mk.side_ne (u := flipWord x * u) (t := t' * t) (mul_mem ht' ht) ?_
    (t'.2.1 e * (cutTail h ((puncturedTuple h).s 0))⁻¹) ?_
  · rw [map_mul] at hone ⊢
    rw [eq_inv_of_mul_eq_one_left hone, mul_inv_cancel]
  · show t'.1 (t.1 ((universalTuple (h + 1)).x 0)) =
      cutHom h _ * ((universalTuple (h + 1)).y 0)⁻¹ * (cutHom h _)⁻¹
    rw [← cutHom_rimLoop, ht.1.1.1, he, ht'.1.1.1, map_mul t'.2.1, map_mul t'.2.1, map_inv t'.2.1,
      ha, ← cutHom_partnerLoop]
    rw [← map_inv (cutHom h), ← map_inv (cutHom h), ← map_mul (cutHom h), ← map_mul (cutHom h)]
    congr 1
    group

/-- **The class on the cut surface.** The words that fix the first curve have classes on the
surface of genus less one, depending only on their value; the cut family gives the twists of its
configuration, and the first twist, the turn and the first push give `1`; the class is read off any
lift. -/
theorem exists_cutClass (hh : 2 ≤ h) :
    ∃ θ : curveGroup (h + 1) x →* SurfaceOuter h,
      (∀ u : curveGroup (h + 1) x, φ u = 1 → θ u = 1) ∧
      (∀ (i : ℕ) (hm : cutFamily x i ∈ curveGroup (h + 1) x), i ≤ 2 * h →
        θ ⟨cutFamily x i, hm⟩ = outerTwist h i) ∧
      (∀ hm : x 1 ∈ curveGroup (h + 1) x, θ ⟨x 1, hm⟩ = 1) ∧
      (∀ hm : flipWord x ∈ curveGroup (h + 1) x, θ ⟨flipWord x, hm⟩ = 1) ∧
      (∀ hm : pushWord x 0 ∈ curveGroup (h + 1) x, θ ⟨pushWord x 0, hm⟩ = 1) ∧
      ∀ (u : curveGroup (h + 1) x) (t : CutTriple h), ((u : G), t) ∈ Mk.lifts →
        θ u = QuotientGroup.mk t.2.2 := by
  have huniq : ∀ {u v : G} {t t' : CutTriple h}, (u, t) ∈ Mk.lifts → (v, t') ∈ Mk.lifts →
      φ u = φ v → (QuotientGroup.mk t.2.2 : SurfaceOuter h) = QuotientGroup.mk t'.2.2 := by
    intro u v t t' ht ht' huv
    obtain ⟨e, k, -, h2⟩ := Mk.exists_eq_conjTriple (u := u⁻¹ * v) (t := t⁻¹ * t') (by omega)
      (mul_mem (inv_mem ht) ht') (by rw [map_mul, map_inv, huv, inv_mul_cancel])
    exact (QuotientGroup.eq).2 ⟨_, h2.symm⟩
  choose t ht using fun u : curveGroup (h + 1) x => Mk.exists_curve_lift hh u.2
  let θ : curveGroup (h + 1) x →* SurfaceOuter h :=
    MonoidHom.mk' (fun u => QuotientGroup.mk (t u).2.2) fun u v => by
      rw [← QuotientGroup.mk_mul]
      exact huniq (ht (u * v)) (mul_mem (ht u) (ht v)) rfl
  refine ⟨θ, fun u hu => ?_, fun i hm hi => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_,
    fun u t' h' => huniq (ht u) h' rfl⟩
  · exact (huniq (ht u) (one_mem Mk.lifts) (by rw [hu, map_one])).trans (QuotientGroup.mk_one _)
  · refine (huniq (ht ⟨_, hm⟩) (Mk.shiftTriple_mem_lifts hh hi).1 rfl).trans ?_
    exact (outerTwist_eq rfl _).symm
  · exact (huniq (ht ⟨_, hm⟩) Mk.rimTriple_mem_lifts.1 rfl).trans (QuotientGroup.mk_one _)
  · obtain ⟨t', h1, h2, -⟩ := Mk.exists_flip_lift (by omega)
    exact (huniq (ht ⟨_, hm⟩) h1 rfl).trans (by rw [h2, QuotientGroup.mk_one])
  · obtain ⟨t', h1, -, h3⟩ := Mk.exists_zero_lift hh
    have h4 := (Mk.shiftTriple_mem_lifts (i := 1) hh (by omega)).1
    have h5 : (pushWord x 0,
        Circle.shiftTriple (configCircle_valid (i := 1) hh (by omega)) 1 * t'⁻¹) ∈ Mk.lifts := by
      simpa [show pushWord x 0 = x 3 * (x 0)⁻¹ from rfl, cutFamily] using mul_mem h4 (inv_mem h1)
    refine (huniq (ht ⟨_, hm⟩) h5 rfl).trans ?_
    rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_inv, Prod.snd_inv, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, h3, mul_inv_eq_one]
    exact (outerTwist_eq rfl _).symm

end TwistMarking

end FurtherProofs.DInvariant.Surface.Wajnryb
