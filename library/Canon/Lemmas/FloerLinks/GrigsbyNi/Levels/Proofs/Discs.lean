/-
The filled levels of the resolution of a straight pair.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Components
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerRimDisc
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.CappedSheet

/-!
# The filled levels

The main part of a slice, with the caps in the tubes and the ring beyond the wall, is a compact
connected part of the level in the closed unit cylinder, open there, regular, horizontal near the
side and crossed once by every core.  Each cap adds one to the Euler characteristic and the ring
nothing, so it has Euler characteristic one if the main part has `1 - n`.

## Main definitions

* `FloerLinks.GrigsbyNi.LiftedExterior.filledPart`

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.IsLevelMap.isCompact_filledPart`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsLevelMap.fderiv_ne_zero`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsLevelMap.hasEulerChar_filledPart`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff unitInterval

namespace FloerLinks

namespace GrigsbyNi

open Canon Canon.Sutured Manifold3.DoubleSum

namespace LiftedExterior

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  (X : LiftedExterior N n) {φ ψ : N → ℂ} {k : ℕ} {w : ℝ} {G : ℂ × ℝ → ℝ}

/-- The part of the level `m` in a closed tube. -/
def tubeCap (G : ℂ × ℝ → ℝ) (m : ℤ) (i : Fin n) : Set (ℂ × ℝ) :=
  {p | (∃ q : ℝ × ℂ, ‖q.2‖ ≤ 1 ∧ X.tube i q = p) ∧ G p = m}

/-- The part of the level `m` between the wall and the unit cylinder. -/
def wallPart (G : ℂ × ℝ → ℝ) (m : ℤ) : Set (ℂ × ℝ) :=
  {p | X.radius ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 1 ∧ G p = m}

/-- The main part with the caps in the tubes. -/
def cappedPart (φ ψ : N → ℂ) (w : ℝ) (G : ℂ × ℝ → ℝ) (m : ℤ) : Set (ℂ × ℝ) :=
  X.mainPart φ ψ w G m ∪ ⋃ i, X.tubeCap G m i

/-- The main part with the caps in the tubes and the ring beyond the wall. -/
def filledPart (φ ψ : N → ℂ) (w : ℝ) (G : ℂ × ℝ → ℝ) (m : ℤ) : Set (ℂ × ℝ) :=
  X.cappedPart φ ψ w G m ∪ X.wallPart G m

variable (φ ψ w G) in
/-- The capped part stays within the wall. -/
theorem norm_le_of_mem_cappedPart {m : ℤ} {p : ℂ × ℝ} (hp : p ∈ X.cappedPart φ ψ w G m) :
    ‖p.1‖ ≤ X.radius := by
  rcases hp with h | h
  · exact h.1.1.1
  · obtain ⟨i, ⟨q, hq, rfl⟩, -⟩ := mem_iUnion.1 h
    exact (X.norm_tube_lt i q (hq.trans_lt one_lt_two)).le

variable (φ ψ w G) in
/-- The filled part lies in the level in the closed unit cylinder. -/
theorem filledPart_subset (m : ℤ) :
    X.filledPart φ ψ w G m ⊆ {p | ‖p.1‖ ≤ 1 ∧ G p = m} := by
  rintro p (h | h)
  · refine ⟨(X.norm_le_of_mem_cappedPart φ ψ w G h).trans X.radius_lt_one.le, ?_⟩
    rcases h with h | h
    · exact h.1.2
    · obtain ⟨i, -, hi⟩ := mem_iUnion.1 h
      exact hi
  · exact ⟨h.2.1, h.2.2⟩

/-- The rim on a tube lies in its cap. -/
theorem tubeRim_subset_tubeCap (G : ℂ × ℝ → ℝ) (m : ℤ) (i : Fin n) :
    X.tubeRim G m i ⊆ X.tubeCap G m i := fun _ ⟨⟨q, hq, he⟩, h⟩ => ⟨⟨q, hq.le, he⟩, h⟩

/-- The cores meet the filled part where they meet the level. -/
theorem core_mem_filledPart_iff (φ ψ : N → ℂ) (w : ℝ) (G : ℂ × ℝ → ℝ) (m : ℤ) (i : Fin n) (s : ℝ) :
    X.tube i (s, 0) ∈ X.filledPart φ ψ w G m ↔ G (X.tube i (s, 0)) = m := by
  refine ⟨fun h => (X.filledPart_subset φ ψ w G m h).2, fun h => Or.inl (Or.inr ?_)⟩
  exact mem_iUnion.2 ⟨i, ⟨(s, 0), by simp, rfl⟩, h⟩

namespace IsLevelMap

variable {X} (hG : X.IsLevelMap φ ψ k w G) (hk : 0 < k)
include hG hk

/-- A cap is the image of the closed disc. -/
theorem exists_tubeCap_param (m : ℤ) (i : Fin n) : ∃ f : ℂ → ℂ × ℝ,
    ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
      X.tubeCap G m i = f '' closedBall 0 1 ∧
      ∀ v : ℂ, ∃ s, f v = X.tube i (s, v) := by
  obtain ⟨a, hac, ha⟩ := hG.exists_crossing_tube hk i m
  refine ⟨fun v => X.tube i (a v, v), (X.contDiff_tube i).continuous.comp_continuousOn
    (hac.prodMk continuousOn_id), fun u hu v hv he => ?_, ?_, fun v => ⟨a v, rfl⟩⟩
  · rw [mem_closedBall_zero_iff] at hu hv
    exact congrArg Prod.snd (X.tube_injective i i _ _ (hu.trans_lt one_lt_two)
      (hv.trans_lt one_lt_two) he).2
  · ext p
    constructor
    · rintro ⟨⟨⟨s, v⟩, hv, rfl⟩, h⟩
      exact ⟨v, mem_closedBall_zero_iff.2 hv,
        by rw [(ha v (mem_closedBall_zero_iff.2 hv) s).1 h]⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨_, mem_closedBall_zero_iff.1 hv, rfl⟩, (ha v hv _).2 rfl⟩

/-- The ring beyond the wall shrinks onto the rim on the wall, which stays fixed. -/
theorem exists_shrink (m : ℤ) : ∃ H : ℝ × (ℂ × ℝ) → ℂ × ℝ,
    ContinuousOn H (Icc 0 1 ×ˢ X.wallPart G m) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ X.wallPart G m, H (s, p) ∈ X.wallPart G m) ∧
    (∀ p ∈ X.wallPart G m, H (0, p) = p ∧ H (1, p) ∈ X.wallRim G m) ∧
    ∀ s, ∀ p ∈ X.wallPart G m, ‖p.1‖ = X.radius → H (s, p) = p := by
  obtain ⟨a, hac, ha⟩ := hG.exists_crossing_wall hk m
  set μ : ℝ × (ℂ × ℝ) → ℝ := fun q => (1 - q.1) + q.1 * (X.radius / ‖q.2.1‖)
  set z : ℝ × (ℂ × ℝ) → ℂ := fun q => μ q • q.2.1
  have hpos : ∀ p ∈ X.wallPart G m, 0 < ‖p.1‖ := fun p hp => X.radius_pos.trans_le hp.1
  have hμc : ContinuousOn μ (Icc 0 1 ×ˢ X.wallPart G m) :=
    (continuousOn_const.sub continuousOn_fst).add (continuousOn_fst.mul
      (continuousOn_const.div (continuous_fst.comp continuous_snd).norm.continuousOn
        fun q hq => (hpos _ hq.2).ne'))
  have hnorm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ X.wallPart G m,
      ‖z (s, p)‖ = (1 - s) * ‖p.1‖ + s * X.radius := fun s hs p hp => by
    have h1 := hpos p hp
    have h2 : 0 ≤ μ (s, p) :=
      add_nonneg (sub_nonneg.2 hs.2) (mul_nonneg hs.1 (div_nonneg X.radius_pos.le h1.le))
    show ‖μ (s, p) • p.1‖ = _
    rw [norm_smul, Real.norm_of_nonneg h2]
    simp only [μ]
    field_simp
  have hrange : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ X.wallPart G m,
      X.radius ≤ ‖z (s, p)‖ ∧ ‖z (s, p)‖ ≤ 1 := fun s hs p hp => by
    rw [hnorm s hs p hp]
    constructor <;> nlinarith [hs.1, hs.2, hp.1, hp.2.1, X.radius_lt_one]
  have hzc : ContinuousOn z (Icc 0 1 ×ˢ X.wallPart G m) :=
    hμc.smul (continuous_fst.comp continuous_snd).continuousOn
  refine ⟨fun q => (z q, a (z q)), hzc.prodMk (hac.comp hzc fun q hq =>
      (hrange q.1 hq.1 q.2 hq.2).1), fun s hs p hp =>
    ⟨(hrange s hs p hp).1, (hrange s hs p hp).2, (ha _ (hrange s hs p hp).1 _).2 rfl⟩,
    fun p hp => ⟨?_, ?_, ?_⟩, fun s p hp he => ?_⟩
  · have h0 : z (0, p) = p.1 := by simp [z, μ]
    exact Prod.ext h0 (by simp only [h0, ← (ha p.1 hp.1 p.2).1 hp.2.2])
  · show ‖z (1, p)‖ = X.radius
    rw [hnorm 1 (by simp) p hp]; ring
  · exact (ha _ (hrange 1 (by simp) p hp).1 _).2 rfl
  · have h0 : z (s, p) = p.1 := by
      show μ (s, p) • p.1 = p.1
      simp [μ, he, X.radius_pos.ne']
    exact Prod.ext h0 (by simp only [h0, ← (ha p.1 hp.1 p.2).1 hp.2.2])

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  (hZ : IsSideSheet X.side (resolved w φ ψ))
include hZ

/-- The capped part is compact. -/
theorem isCompact_cappedPart (m : ℤ) : IsCompact (X.cappedPart φ ψ w G m) := by
  refine (hG.isCompact_mainPart hZ hk m).1.union (isCompact_iUnion fun i => ?_)
  obtain ⟨f, hf, -, he, -⟩ := hG.exists_tubeCap_param hk m i
  rw [he]
  exact (isCompact_closedBall _ _).image_of_continuousOn hf

/-- The filled part is compact. -/
theorem isCompact_filledPart (m : ℤ) : IsCompact (X.filledPart φ ψ w G m) := by
  refine (hG.isCompact_cappedPart hk hZ m).union ?_
  refine (hG.isCompact_filled hk m).of_isClosed_subset
    ((isClosed_le continuous_const continuous_fst.norm).inter
      ((isClosed_le continuous_fst.norm continuous_const).inter
        (isClosed_eq hG.contDiff.continuous continuous_const))) fun p hp => ⟨hp.2.1, hp.2.2⟩

/-- The filled part is open in the level in the closed unit cylinder. -/
theorem exists_isOpen_filledPart (m : ℤ) : ∃ W, IsOpen W ∧
    X.filledPart φ ψ w G m = {p | ‖p.1‖ ≤ 1 ∧ G p = m} ∩ W := by
  refine ⟨(X.levelSlice G m \ X.mainPart φ ψ w G m)ᶜ,
    (hG.isCompact_mainPart hZ hk m).2.isOpen_compl, ?_⟩
  ext p
  refine ⟨fun hp => ⟨X.filledPart_subset φ ψ w G m hp, fun hd => ?_⟩, fun ⟨⟨h1, h2⟩, hd⟩ => ?_⟩
  · rcases hp with (h | h) | h
    · exact hd.2 h
    · obtain ⟨i, ⟨q, hq, he⟩, hm⟩ := mem_iUnion.1 h
      have h1 : ‖q.2‖ = 1 := le_antisymm hq (not_lt.1 fun hlt => hd.1.1.2 i q hlt he)
      exact hd.2 (hG.tubeRim_subset_mainPart hZ hk m i ⟨⟨q, h1, he⟩, hm⟩)
    · exact hd.2 (hG.wallRim_subset_mainPart m ⟨le_antisymm hd.1.1.1 h.1, h.2.2⟩)
  · rcases le_or_gt X.radius ‖p.1‖ with h | h
    · exact Or.inr ⟨h, h1, h2⟩
    rcases X.mem_liftedSide_or_tube h.le with hs | ⟨i, q, hq, he⟩
    · exact Or.inl (Or.inl (by_contra fun hn => hd ⟨⟨hs, h2⟩, hn⟩))
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, ⟨q, hq.le, he⟩, h2⟩))

/-- The filled part is connected. -/
theorem isConnected_filledPart (m : ℤ) : IsConnected (X.filledPart φ ψ w G m) := by
  obtain ⟨x, hx⟩ := (hG.isConnected_wallRim hk m).nonempty
  have hxM := hG.wallRim_subset_mainPart m hx
  have hM := hG.isPreconnected_mainPart hZ hk m
  refine ⟨⟨x, Or.inl (Or.inl hxM)⟩, isPreconnected_of_forall x fun y hy => ?_⟩
  rcases hy with (h | h) | h
  · exact ⟨_, fun p hp => Or.inl (Or.inl hp), hxM, h, hM⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨f, hf, -, he, -⟩ := hG.exists_tubeCap_param hk m i
    obtain ⟨u, hu⟩ := (hG.isConnected_tubeRim hk m i).nonempty
    refine ⟨X.mainPart φ ψ w G m ∪ X.tubeCap G m i, union_subset (fun p hp => Or.inl (Or.inl hp))
      (fun p hp => Or.inl (Or.inr (mem_iUnion.2 ⟨i, hp⟩))), Or.inl hxM, Or.inr hi,
      hM.union u (hG.tubeRim_subset_mainPart hZ hk m i hu) (X.tubeRim_subset_tubeCap G m i hu) ?_⟩
    rw [he]
    exact (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ hf
  · obtain ⟨H, hHc, hHm, hH01, -⟩ := hG.exists_shrink hk m
    refine ⟨X.mainPart φ ψ w G m ∪ (fun s => H (s, y)) '' Icc 0 1,
      union_subset (fun p hp => Or.inl (Or.inl hp)) ?_, Or.inl hxM,
      Or.inr ⟨0, by simp, (hH01 y h).1⟩,
      hM.union _ (hG.wallRim_subset_mainPart m (hH01 y h).2) ⟨1, by simp, rfl⟩ ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact Or.inr (hHm s hs y h)
    · exact isPreconnected_Icc.image _ (hHc.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs => ⟨hs, h⟩)

omit hk [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The level is regular on the filled part. -/
theorem fderiv_ne_zero {m : ℤ} {p : ℂ × ℝ} (hp : p ∈ X.filledPart φ ψ w G m) :
    fderiv ℝ G p ≠ 0 := by
  intro h0
  have hGp := (X.filledPart_subset φ ψ w G m hp).2
  have hd : DifferentiableAt ℝ G p := hG.contDiff.contDiffAt.differentiableAt (by simp)
  have hline : ∀ (γ : ℝ → ℂ × ℝ) (s : ℝ), DifferentiableAt ℝ γ s → γ s = p →
      deriv (fun x => G (γ x)) s = 0 := fun γ s hγ he => by
    rw [show (fun x => G (γ x)) = G ∘ γ from rfl, fderiv_comp_deriv s (he ▸ hd) hγ, he, h0,
      zero_apply]
  rcases le_or_gt X.radius ‖p.1‖ with h | h
  · have h1 := hG.wall_pos p.1 p.2 m h hGp
    rw [hline (fun x => (p.1, x)) p.2 ((differentiableAt_const _).prodMk differentiableAt_id)
      rfl] at h1
    exact lt_irrefl _ h1
  by_cases ht : p ∈ X.tubes 1
  · obtain ⟨i, ⟨s, v⟩, hv, rfl⟩ := mem_iUnion.1 ht
    have h1 := hG.tube_pos i s v m hv hGp
    rw [hline (fun x => X.tube i (x, v)) s (((X.contDiff_tube i).differentiable (by simp) _).comp s
      (differentiableAt_id.prodMk (differentiableAt_const _))) rfl] at h1
    exact lt_irrefl _ h1
  -- inside the lifted exterior the level is the sheet of the resolution
  have hO : ∀ᶠ q in 𝓝 p, q ∈ X.liftedSide := by
    filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds h,
      (X.isClosed_tubes 1).isOpen_compl.mem_nhds ht] with q hq hqt
    exact ⟨(show ‖q.1‖ < X.radius from hq).le, fun i u hu he =>
      hqt (mem_iUnion.2 ⟨i, u, hu.le, he⟩)⟩
  have hps := hO.self_of_nhds
  have hpd := X.liftedSide_subset_domain hps
  have heq := nearTurn_eventuallyEq_angle (f := fun q => resolved w φ ψ (X.proj q))
    (θ := fun q => G q - m) (x := p) (by
      filter_upwards [hO] with q hq
      rw [← hG.exp_eq q hq, mul_sub, Circle.exp_sub,
        show Circle.exp (2 * π * m) = 1 by rw [mul_comm]; exact Circle.exp_int_mul_two_pi m,
        div_one])
    (hG.contDiff.continuous.continuousAt.sub continuousAt_const) (by rw [hGp, sub_self])
  have hproj : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) X.proj p :=
    (X.contMDiffOn_proj.contMDiffAt (X.isOpen_domain.mem_nhds hpd)).mdifferentiableAt (by simp)
  have hdet := mfderiv_comp p ((hZ.contMDiff_nearTurn (X.proj p)).mdifferentiableAt (by simp))
    hproj
  rw [mfderiv_eq_fderiv] at hdet
  rw [show ((fun x => nearTurn (resolved w φ ψ x)) ∘ X.proj) =
    fun q => nearTurn (resolved w φ ψ (X.proj q)) from rfl, heq.fderiv_eq, fderiv_sub_const,
    h0] at hdet
  refine hZ.regular (X.proj p) (hG.proj_mem_sheet ⟨hps, hGp⟩) ?_
  ext v
  obtain ⟨u, rfl⟩ := (X.bijective_mfderiv p hps.1 hpd.2).2 v
  exact (DFunLike.congr_fun hdet u).symm

/-- **The capped part is a disc in Euler characteristic**, if the main part has Euler
characteristic `1 - n`. -/
theorem hasEulerChar_cappedPart {m : ℤ} (hχ : HasEulerChar (X.mainPart φ ψ w G m) (1 - n)) :
    HasEulerChar (X.cappedPart φ ψ w G m) 1 := by
  classical
  have hc := (hG.isCompact_mainPart hZ hk m).1
  have key : ∀ s : Finset (Fin n), IsCompact (X.mainPart φ ψ w G m ∪ ⋃ i ∈ s, X.tubeCap G m i) ∧
      HasEulerChar ↥(X.mainPart φ ψ w G m ∪ ⋃ i ∈ s, X.tubeCap G m i) (1 - n + s.card) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h : X.mainPart φ ψ w G m ∪ ⋃ i ∈ (∅ : Finset (Fin n)), X.tubeCap G m i =
          X.mainPart φ ψ w G m := by simp
      rw [h]
      exact ⟨hc, by simpa using hχ⟩
    | insert i s hi ih =>
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨f, hf, hfi, hfe, hfs⟩ := hG.exists_tubeCap_param hk m i
      have heq : X.mainPart φ ψ w G m ∪ ⋃ j ∈ insert i s, X.tubeCap G m j =
          (X.mainPart φ ψ w G m ∪ ⋃ j ∈ s, X.tubeCap G m j) ∪ f '' closedBall 0 1 := by
        rw [Finset.set_biUnion_insert, ← hfe, union_comm (X.tubeCap G m i), union_assoc]
      rw [heq, Finset.card_insert_of_notMem hi, Nat.cast_succ, ← add_assoc]
      refine ⟨h1.union ((isCompact_closedBall _ _).image_of_continuousOn hf),
        h2.union_disc h1.isClosed hf hfi fun z hz => ⟨fun hz' => ?_, fun hz' => ?_⟩⟩
      · obtain ⟨t, ht⟩ := hfs z
        rw [mem_closedBall_zero_iff] at hz
        rcases hz' with h | h
        · exact le_antisymm hz (not_lt.1 fun hlt => h.1.1.2 i (t, z) hlt ht.symm)
        · obtain ⟨j, hj, ⟨q, hq, he⟩, -⟩ := mem_iUnion₂.1 h
          rw [ht] at he
          exact absurd ((X.tube_injective j i q (t, z) (hq.trans_lt one_lt_two)
            (hz.trans_lt one_lt_two) he).1 ▸ hj) hi
      · obtain ⟨t, ht⟩ := hfs z
        exact Or.inl (hG.tubeRim_subset_mainPart hZ hk m i
          ⟨⟨(t, z), hz', ht.symm⟩, (hfe.superset (mem_image_of_mem f hz)).2⟩)
  obtain ⟨-, h⟩ := key Finset.univ
  rw [show (⋃ i ∈ Finset.univ, X.tubeCap G m i) = ⋃ i, X.tubeCap G m i by simp,
    Finset.card_univ, Fintype.card_fin, sub_add_cancel] at h
  exact h

/-- **The filled part is a disc in Euler characteristic**, if the main part has Euler
characteristic `1 - n`. -/
theorem hasEulerChar_filledPart {m : ℤ} (hχ : HasEulerChar (X.mainPart φ ψ w G m) (1 - n)) :
    HasEulerChar (X.filledPart φ ψ w G m) 1 := by
  obtain ⟨H, hHc, hHm, hH01, hHfix⟩ := hG.exists_shrink hk m
  set T := X.filledPart φ ψ w G m
  set A : Set T := Subtype.val ⁻¹' X.cappedPart φ ψ w G m
  set P : Set T := Subtype.val ⁻¹' X.wallPart G m
  have hA : IsClosed A :=
    (hG.isCompact_cappedPart hk hZ m).isClosed.preimage continuous_subtype_val
  have hP : IsClosed P := ((isClosed_le continuous_const continuous_fst.norm).inter
    ((isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_eq hG.contDiff.continuous continuous_const))).preimage continuous_subtype_val
  have hcont : Continuous fun q : I × P => H ((q.1 : ℝ), ((q.2 : T) : ℂ × ℝ)) :=
    hHc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
      fun q => ⟨q.1.2, q.2.2⟩
  obtain ⟨e⟩ := exists_homotopyEquiv_of_part hA hP
    (eq_univ_of_forall fun x => x.2.imp id id)
    ⟨fun q => ⟨⟨H ((q.1 : ℝ), ((q.2 : T) : ℂ × ℝ)), Or.inr (hHm _ q.1.2 _ q.2.2)⟩,
      hHm _ q.1.2 _ q.2.2⟩, (hcont.subtype_mk _).subtype_mk _⟩
    (fun x => Subtype.ext (Subtype.ext (hH01 _ x.2).1))
    (fun x => Or.inl (hG.wallRim_subset_mainPart m (hH01 _ x.2).2))
    (fun s x hx => Subtype.ext (Subtype.ext (hHfix _ _ x.2
      (le_antisymm (X.norm_le_of_mem_cappedPart φ ψ w G hx) x.2.1))))
  exact ((hG.hasEulerChar_cappedPart hk hZ hχ).of_homeomorph
    (subsetHomeomorph subset_union_left)).of_homotopyEquiv e

end IsLevelMap

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
