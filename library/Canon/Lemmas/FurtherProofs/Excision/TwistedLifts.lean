/-
Lifts of a bifold bundle twisted by classes with coefficients in `ZMod 2`.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Carried
import Canon.Lemmas.FurtherProofs.Excision.ClassSigns
import Canon.Lemmas.FurtherProofs.Excision.LoopSigns
import Canon.Lemmas.FurtherProofs.Excision.Obstruction

/-!
# Twisted lifts

The lifts of a bifold bundle to determinant one may be twisted by signs, and so by each class with
coefficients in `ZMod 2`: the identity of the bundle extends to the two lifts where the class
vanishes.

## Main results

* `FarTopology.Excision.exists_twistedLift`: lifts twisted by signs.
* `FarTopology.Excision.exists_hasObstruction_one`: lifts twisted by classes.
* `FarTopology.Excision.isMarking_of_hasObstruction`: markings stay markings under isomorphisms with
  an obstruction.
* `FarTopology.Excision.hasObstruction_trans`: **obstructions add** under composition.
-/

open scoped Quaternion
open Set Filter Topology InstantonWeb GaugeAnalysis.BifoldConnection FurtherProofs
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open FurtherProofs.Orbifold.Official (isCompatible_iff isOpen_of_spinLift)

namespace FarTopology.Excision

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}

section Signs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {K : Set M} {A : BifoldAtlas n I M K}
  {Q : BifoldBundle A} {R T : Set M}

/-- Quaternions which differ by a sign lift the same rotation. -/
theorem liftsRotation_units_smul {q : ℍ[ℝ]} {h : End3} (hq : LiftsRotation q h) (e : ℤˣ) :
    LiftsRotation (e • q) h := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rwa [one_smul]
  · exact ⟨by simpa using hq.1, fun v => by simpa using hq.2 v⟩

/-- Locally constant signs do not change continuity. -/
theorem continuousOn_units_smul {X : Type*} [TopologicalSpace X] {D : Set X} {e : X → ℤˣ}
    {g : X → ℍ[ℝ]} (hg : ContinuousOn g D) (he : ∀ r ∈ D, ∀ᶠ t in 𝓝 r, e t = e r) :
    ContinuousOn (fun r => e r • g r) D := fun r hr =>
  ((hg r hr).const_smul (e r)).congr_of_eventuallyEq_of_mem (by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (he r hr)] with t h1
    rw [h1, Pi.smul_apply]) hr

/-- **Lifts may be twisted by signs** and restricted to smaller sets. -/
theorem exists_twistedLift (L : SpinLift Q R) (hT : IsOpen T) (hTR : T ⊆ R) {σ : M → M → ℤˣ}
    (hσ : ∀ m ∈ T, ∀ᶠ m' in 𝓝 m, ∀ᶠ z in 𝓝 m', σ m z = σ m m' * σ m' z) :
    ∃ L₁ : SpinLift Q T, ∀ {P : BifoldBundle A} {R₀} {L₀ : SpinLift P R₀} {τ : FrameZeroForm A}
      {σ₀ : M → M → ℤˣ}, HasSigns L₀ L τ T σ₀ → HasSigns L₀ L₁ τ T fun m z => σ₀ m z * σ m z := by
  let good : Set (A.Index × Set (Coord n)) := {p | IsOpen p.2 ∧
    ∃ (p₀ : A.Index × Set (Coord n)) (f : M → ℤˣ), p₀ ∈ L.pieces ∧ p₀.1 = p.1 ∧ p.2 ⊆ p₀.2 ∧
      ∀ x ∈ p.2, A.chart p.1 x ∈ T ∧
        ∀ᶠ z in 𝓝 (A.chart p.1 x), f z = f (A.chart p.1 x) * σ (A.chart p.1 x) z}
  choose! par f hpar hi hsub hfT hf using fun p (hp : p ∈ good) => by
    simpa only [forall_and] using hp.2
  have hreg : ∀ p ∈ good, ∀ x ∈ p.2, A.IsRegularPoint p.1 x :=
    fun p hp x hx => hi p hp ▸ ((L.isOpen_piece _ (hpar p hp)).2 x (hsub p hp hx)).1
  have hcar : ∀ p ∈ good, ∀ x, A.chart (par p).1 x = A.chart p.1 x :=
    fun p hp x => by rw [hi p hp]
  have hmul (a b c : ℤˣ) : b * c * (a * b) = a * c := by
    rw [mul_comm a b, mul_mul_mul_comm, Int.units_mul_self, one_mul, mul_comm]
  have hW (m : M) (hm : m ∈ T) : ∃ W, IsOpen W ∧ m ∈ W ∧ ∀ m' ∈ W, ∀ᶠ z in 𝓝 m',
      σ m z = σ m m' * σ m' z := by
    obtain ⟨W, h, hW, hmW⟩ := eventually_nhds_iff.1 (hσ m hm)
    exact ⟨W, hW, hmW, h⟩
  choose! W hWo hmW hW using hW
  let L₁ : SpinLift Q T :=
  { pieces := good
    isOpen_piece := fun p hp => ⟨hp.1, fun x hx => ⟨hreg p hp x hx, hfT p hp x hx⟩⟩
    exists_piece := fun m hm => by
      obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m (hTR hm)
      exact ⟨(p.1, p.2 ∩ A.chart p.1 ⁻¹' (T ∩ W (A.chart p.1 x))),
        ⟨((A.continuousOn_chart p.1).mono fun y hy =>
          ((L.isOpen_piece p hp).2 y hy).1.1).isOpen_inter_preimage (L.isOpen_piece p hp).1
            (hT.inter (hWo _ hm)), p, σ (A.chart p.1 x), hp, rfl, inter_subset_left,
              fun y hy => ⟨hy.2.1, hW _ hm _ hy.2.2⟩⟩, x, ⟨hx, hm, hmW _ hm⟩, rfl⟩
    lift := fun p q x y => (f p (A.chart p.1 x) * f q (A.chart p.1 x)) •
      L.lift (par p) (par q) x y
    liftsRotation := fun p hp q hq x hx y hy h => by
      have a := L.liftsRotation _ (hpar p hp) _ (hpar q hq) x (hsub p hp hx) y (hsub q hq hy)
        (by rw [hcar p hp, hcar q hq]; exact h)
      rw [hi p hp, hi q hq] at a
      exact liftsRotation_units_smul a _
    lift_comp := fun p hp q hq o ho x hx y hy z hz h1 h2 => by
      rw [← h1, smul_mul_smul_comm, L.lift_comp _ (hpar p hp) _ (hpar q hq) _ (hpar o ho) x
        (hsub p hp hx) y (hsub q hq hy) z (hsub o ho hz) (by rw [hcar p hp, hcar q hq]; exact h1)
          (by rw [hcar q hq, hcar o ho]; exact h2), hmul]
    continuousOn_lift := fun p hp q hq V ψ hl => by
      have hl' : A.IsLift (par p).1 (par q).1 V ψ := by rwa [hi p hp, hi q hq]
      refine continuousOn_units_smul ((L.continuousOn_lift _ (hpar p hp) _ (hpar q hq) V ψ hl').mono
        fun r hr => ⟨⟨hr.1.1, hsub p hp hr.1.2⟩, hsub q hq hr.2⟩) fun r hr => ?_
      have h1 := hf q hq _ hr.2
      rw [hl.2.2.2.2 r hr.1.1] at h1
      filter_upwards [((A.continuousOn_chart p.1).continuousAt ((A.isOpen_domain p.1).mem_nhds
        (hl.2.1 hr.1.1))).eventually ((hf p hp r hr.1.2).and h1)] with t h2
      rw [h2.1, h2.2, mul_mul_mul_comm, Int.units_mul_self, mul_one] }
  refine ⟨L₁, fun {P R₀ L₀ τ σ₀} h => ?_⟩
  obtain ⟨O, v, h⟩ := h
  choose! hO hmO hOT hv hσ₀ using h
  have hσ' {m : M} (hm : m ∈ T) : σ m m = 1 :=
    mul_eq_left.1 (hσ m hm).self_of_nhds.self_of_nhds.symm
  refine ⟨fun m => O m ∩ W m, fun m p q x y => (σ m (A.chart p.1 x) * f q (A.chart p.1 x)) •
    v m p (par q) x y, fun m hm => ⟨(hO m hm).inter (hWo m hm), ⟨hmO m hm, hmW m hm⟩,
      inter_subset_left.trans (hOT m hm), ⟨fun {p q x y} hp hq hx hy e hm' => ?_,
        fun {p p' q q' x x' y y'} hp hp' hq hq' hx hx' hy hy' e e' e'' hm' => ?_,
          fun {p q U ψ} hp hq hψ => ?_⟩, fun z hz p hp q hq x hx y hy e e' => ?_⟩⟩
  · have a := (hv m hm).liftsRotation hp (hpar q hq) hx (hsub q hq hy) (by rwa [hcar q hq]) hm'.1
    rw [hi q hq] at a
    exact liftsRotation_units_smul a _
  · have a := (hv m hm).mul_eq hp hp' (hpar q hq) (hpar q' hq') hx hx' (hsub q hq hy)
      (hsub q' hq' hy') e (by rwa [hcar q hq]) (by rwa [hcar q' hq']) hm'.1
    show _ = (f q (A.chart q.1 y) * f q' (A.chart q.1 y)) • L.lift (par q) (par q') y y' * _
    rw [smul_mul_assoc, a, smul_mul_smul_comm, ← e', ← e, hmul]
  · have hψ' : A.IsLift p.1 (par q).1 U ψ := by rwa [hi q hq]
    refine continuousOn_units_smul (((hv m hm).continuousOn hp (hpar q hq) hψ').mono
      fun r hr => ⟨hr.1, hsub q hq hr.2.1, hr.2.2.1⟩) fun r hr => ?_
    have h1 := hf q hq _ hr.2.1
    rw [hψ.2.2.2.2 r hr.1.1] at h1
    filter_upwards [((A.continuousOn_chart p.1).continuousAt ((A.isOpen_domain p.1).mem_nhds
      (hψ.2.1 hr.1.1))).eventually ((hW m hm _ hr.2.2.2).and h1)] with t h2
    rw [h2.1, h2.2, mul_mul_mul_comm, Int.units_mul_self, mul_one]
  · have a := hσ₀ m hm z hz.1 p hp _ (hpar q hq) x hx y (hsub q hq hy) e (by rwa [hcar q hq])
    show _ • _ = _ • _ • _
    rw [a, e, hσ' (hOT m hm hz.1), one_mul, smul_smul, smul_smul, mul_comm, mul_assoc]

/-- The identity has constant signs. -/
theorem hasSigns_refl (L : SpinLift Q R) (hT : IsOpen T) :
    HasSigns L L (fun _ _ => 1) T fun _ _ => 1 := by
  obtain ⟨u, hu⟩ := isCompatible_iff.1 (isCompatible_refl (T := T) L)
  exact ⟨fun _ => T, fun _ => u, fun m hm => ⟨hT, hm, Subset.rfl, hu, fun _ _ _ _ _ _ _ _ _ _ _ _ =>
    (one_smul _ _).symm⟩⟩

/-- Lifts restrict to smaller open sets. -/
theorem exists_restrictedLift (L : SpinLift Q R) (hT : IsOpen T) (hTR : T ⊆ R) :
    ∃ L₁ : SpinLift Q T, L.IsCompatible L₁ T fun _ _ => 1 := by
  obtain ⟨L₁, h⟩ := exists_twistedLift L hT hTR (σ := fun _ _ => 1) (by simp)
  exact ⟨L₁, ((h (hasSigns_refl L hT)).isCompatible_iff (subset_inter hTR Subset.rfl) hT
    Subset.rfl).2 ⟨fun _ => 1, by simp⟩⟩

/-- Classes vanish near the regular points of a bifold. -/
theorem exists_vanishesOn_nhds (A : BifoldAtlas n I M K) {m : M} (hm : m ∉ K) :
    ∃ V ∈ 𝓝 m, ∀ s : signClasses M, VanishesOn s V := by
  obtain ⟨i, x, hx, rfl⟩ := GaugeAnalysis.exists_isRegularPoint A hm
  obtain ⟨k, rfl, hxk, -⟩ := BifoldPart.exists_piece (O := ⊤) hx trivial univ_mem
  obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.1 k.isOpen_domain x hxk
  have : ContractibleSpace (Metric.ball x δ) :=
    (convex_ball x δ).contractibleSpace ⟨x, Metric.mem_ball_self hδ⟩
  have hd {y} (hy : y ∈ Metric.ball x δ) := (k.isRegularPoint (hB hy)).1
  have he : IsOpenEmbedding fun y : Metric.ball x δ => A.chart k.index y :=
    .of_continuous_injective_isOpenMap
      ((A.continuousOn_chart k.index).mono fun y hy => hd hy).domRestrict
      (fun y z h => Subtype.ext (k.injOn_chart (hB y.2) (hB z.2) h)) fun O hO => by
        rw [← image_image (A.chart k.index)]
        exact A.isOpen_image _ _ (Metric.isOpen_ball.isOpenMap_subtype_val O hO) (by
          rintro _ ⟨y, -, rfl⟩
          exact hd y.2)
  exact ⟨_, he.isOpen_range.mem_nhds ⟨⟨x, Metric.mem_ball_self hδ⟩, rfl⟩,
    vanishesOn_range he.isEmbedding⟩

end Signs

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] {K w : Set M} {A : BifoldAtlas n I M K}
  {P Q : BifoldBundle A}

/-- **Lifts may be twisted** by any class. -/
theorem exists_hasObstruction_one (L : SpinLift P (univ \ (K ∪ w))) (s : signClasses M) :
    ∃ L' : SpinLift P (univ \ (K ∪ w)), HasObstruction L L' (fun _ _ => 1) s := by
  have := locallyPathConnectedSpace_of_bifoldAtlas A
  have hR := isOpen_of_spinLift L
  obtain ⟨σ, -, hσ, hσ'⟩ := exists_classSigns hR fun m hm =>
    exists_vanishesOn_nhds A fun h => hm.2 (.inl h)
  obtain ⟨L', hL'⟩ := exists_twistedLift L hR Subset.rfl (hσ s)
  refine ⟨L', fun N hN hNR => ?_⟩
  rw [(hL' (hasSigns_refl L hR)).isCompatible_iff (inter_self _).ge hN hNR, ← hσ' s N hN hNR]
  simp

/-- Markings stay markings under isomorphisms with an obstruction. -/
theorem isMarking_of_hasObstruction {L : SpinLift P (univ \ (K ∪ w))}
    {L' : SpinLift Q (univ \ (K ∪ w))} {τ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ)
    {s : signClasses M} (h : HasObstruction L L' τ s) (hL : L.IsMarking univ w) :
    L'.IsMarking univ w := by
  refine ⟨rfl, fun m hm => ⟨(hL.2 m hm).1, fun N hN hmN hNU L₁ h₁ => ?_⟩⟩
  obtain ⟨V, hV, hVs⟩ := exists_vanishesOn_nhds A hm.2
  have hN' : IsOpen (N ∩ interior V) := hN.inter isOpen_interior
  have hσ := isBundleIso_star hτ
  obtain ⟨L₂, h₂⟩ := exists_restrictedLift L₁ hN' inter_subset_left
  obtain ⟨L₃, h₃⟩ := exists_carriedLift (Q := P) (τ := fun i x => star (τ i x)) L₂
    (fun i => (hσ.1 i).continuousOn.mono fun x hx => hx.1.1)
    (fun i x hx _ => hσ.2.1 i x hx.1) fun i j x y hx hy _ he => hσ.2.2 i j x y hx hy he
  have hT : (N ∩ interior V) \ w = N ∩ interior V ∩ (univ \ (K ∪ w)) := by
    ext z
    exact ⟨fun h => ⟨h.1, trivial, fun h' => h'.elim (hNU h.1.1).2 h.2⟩, fun h =>
      ⟨h.1, fun h' => h.2.2 (.inr h')⟩⟩
  have hTR : (N ∩ interior V) \ w ⊆ univ \ (K ∪ w) := hT ▸ inter_subset_right
  have h₀ : L.IsCompatible L' ((N ∩ interior V) \ w) τ :=
    (h _ (hT ▸ hN'.inter (isOpen_of_spinLift L)) hTR).2 fun x γ hγ =>
      hVs s x γ (hγ.trans fun z hz => interior_subset hz.1.2)
  have h₁' : L'.IsCompatible L₁ ((N ∩ interior V) \ w) fun _ _ => 1 :=
    isCompatible_mono (sdiff_subset_sdiff_left inter_subset_left) h₁
  obtain ⟨u, hu, hu', hu''⟩ := isCompatible_trans hσ sdiff_subset
    (isCompatible_trans (isBundleIso_refl Q) (sdiff_subset.trans inter_subset_left)
      (isCompatible_trans (isBundleIso_refl Q) hTR h₀ h₁') (isCompatible_mono sdiff_subset h₂))
    (isCompatible_mono sdiff_subset h₃)
  refine (hL.2 m hm).2 _ hN' ⟨hmN, mem_interior_iff_mem_nhds.2 hV⟩
    (inter_subset_left.trans hNU) L₃ ⟨u, fun p hp q hq x hx y hy h' hm' => ?_, hu', hu''⟩
  simpa [(hτ.2.1 p.1 x ((L.isOpen_piece p hp).2 x hx).1.1).1]
    using hu p hp q hq x hx y hy h' hm'

/-- **Obstructions add** under composition. -/
theorem hasObstruction_trans [T2Space M] {R : BifoldBundle A} {L : SpinLift P (univ \ (K ∪ w))}
    {L' : SpinLift Q (univ \ (K ∪ w))} {L'' : SpinLift R (univ \ (K ∪ w))} {τ ρ : FrameZeroForm A}
    (hτ : P.IsBundleIso Q τ) (hρ : Q.IsBundleIso R ρ) {s t : signClasses M}
    (h : HasObstruction L L' τ s) (h' : HasObstruction L' L'' ρ t) :
    HasObstruction L L'' (fun i x => ρ i x * τ i x) (s + t) := by
  have := locallyPathConnectedSpace_of_bifoldAtlas A
  have hV := isOpen_of_spinLift L
  have hV' := (inter_self (univ \ (K ∪ w))).ge
  obtain ⟨σ, hσ⟩ := exists_hasSigns hρ L' L'' hV hV'
  obtain ⟨ς, hς⟩ := exists_hasSigns (isBundleIso_trans hτ hρ) L L'' hV hV'
  have hσ' : IsLocalSign σ (univ \ (K ∪ w)) := fun _ => hσ.eventually_eq hV'
  have hς' : IsLocalSign ς (univ \ (K ∪ w)) := fun _ => hς.eventually_eq hV'
  -- twisted by its signs, the second isomorphism extends everywhere
  obtain ⟨L₁, hL₁⟩ := exists_twistedLift L'' hV Subset.rfl hσ'
  have h₁ : L'.IsCompatible L₁ (univ \ (K ∪ w)) ρ :=
    ((hL₁ hσ).isCompatible_iff hV' hV Subset.rfl).2 ⟨fun _ => 1, by simp⟩
  have h₂ (N : Set M) (hN : IsOpen N) (hNV : N ⊆ univ \ (K ∪ w)) :
      (∃ ε : M → ℤˣ, ∀ m ∈ N, ∀ᶠ z in 𝓝 m, ε z = ε m * (ς m z * σ m z)) ↔ VanishesOn s N := by
    rw [← h N hN hNV, ← (hL₁ hς).isCompatible_iff hV' hN hNV]
    refine ⟨fun h₂ => ?_, fun h₂ => isCompatible_trans hρ hNV h₂ (isCompatible_mono hNV h₁)⟩
    obtain ⟨u, hu, hu', hu''⟩ := isCompatible_trans (isBundleIso_star hρ) hNV h₂
      (isCompatible_symm hρ (isCompatible_mono hNV h₁))
    refine ⟨u, fun p hp q hq x hx y hy h' hm' => ?_, hu', hu''⟩
    have h₃ := hu p hp q hq x hx y hy h' hm'
    beta_reduce at h₃
    rwa [← mul_assoc (star _), (hρ.2.1 p.1 x ((L.isOpen_piece p hp).2 x hx).1.1).1, one_mul] at h₃
  intro N hN hNV
  rw [hς.isCompatible_iff hV' hN hNV, hς'.exists_iff hN hNV]
  refine forall₃_congr fun x γ hγ => ?_
  have h₃ := (hς'.mul hσ').pathSign_eq_one_iff hV h₂ (hγ.trans hNV)
  have h₄ := hσ'.pathSign_eq_one_iff hV (s := t) (fun N hN hNV =>
    (hσ.isCompatible_iff hV' hN hNV).symm.trans (h' N hN hNV)) (hγ.trans hNV)
  rw [hς'.pathSign_mul hσ' (hγ.trans hNV)] at h₃
  exact (by decide : ∀ (a b : ℤˣ) (u v : ZMod 2), (a * b = 1 ↔ u = 0) → (b = 1 ↔ v = 0) →
    (a = 1 ↔ u + v = 0)) _ _ _ _ h₃ h₄

end FarTopology.Excision
