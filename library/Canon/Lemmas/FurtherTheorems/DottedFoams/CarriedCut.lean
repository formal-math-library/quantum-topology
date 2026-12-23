/-
Sections for dots carried along homeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.Carried
import Canon.FurtherTheorems.DottedFoams.DotSection

/-!
# Sections for dots carried along homeomorphisms

A homeomorphism which does not change the ends and is smooth off the singular set carries the data
of a cobordism with dots to data with the same numbers of cut-down instantons.

## Main result

* `FurtherTheorems.DottedFoams.exists_carried_cut`
-/

open scoped Manifold ContDiff
open Set InstantonWeb StatementNotions.ConicalBifold FurtherProofs.FoamMaps

noncomputable section

namespace FurtherTheorems.DottedFoams

section Section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S S' R X U U' w w' : Set M} {δ : M} {A : BifoldAtlas 4 I M S} {Θ : M ≃ₜ M}
  {hS : ∀ p, Θ p ∈ S' ↔ p ∈ S}
  {hs : ∀ i, ∀ x ∈ A.domain i, IsFree (A.axes i) x →
    ContMDiffAt 𝓘(ℝ, Coord 4) I ∞ (Θ ∘ A.chart i) x ∧
      Function.Bijective (mfderiv 𝓘(ℝ, Coord 4) I (Θ ∘ A.chart i) x)}

/-- A ball around a dot is carried along. -/
private theorem isDotBall_move (hS : ∀ p, Θ p ∈ S' ↔ p ∈ S) {B : Set M} (h : IsDotBall S δ B) :
    IsDotBall S' (Θ δ) (Θ '' B) := by
  obtain ⟨h1, e, h2, h3⟩ := h
  exact ⟨Θ.isOpenMap _ h1, e.trans (Θ.image B), congrArg Θ h2, fun z => (hS _).trans (h3 z)⟩

/-- Lifts that are determined over a region are so after the move. -/
private theorem determinesLifts_move {R' X' : Set M} (h : DeterminesLifts A X R)
    (hX : ∀ p, Θ p ∈ X' ↔ p ∈ X) (hR : ∀ p, Θ p ∈ R' ↔ p ∈ R) :
    DeterminesLifts (move A Θ hS hs) X' R' := fun P L L' hL => by
  obtain ⟨P, rfl⟩ := (moveBundle (hS := hS) (hs := hs)).surjective P
  obtain ⟨L, rfl⟩ := (moveSpin (hS := hS) (hs := hs) P hR).surjective L
  obtain ⟨L', rfl⟩ := (moveSpin (hS := hS) (hs := hs) P hR).surjective L'
  exact (isCompatible_move_iff hR).2 (h P L L' ((isCompatible_move_iff
    (T := X ∩ R) fun p => and_congr (hX p) (hR p)).1 hL))

variable (hS hs) in
/-- Isomorphisms over a region are carried along. -/
private theorem isIsoOver_move {c c' : MarkedConnection A U w} {τ : FrameZeroForm A}
    (hU : ∀ p, Θ p ∈ U' ↔ p ∈ U) (hw : ∀ p, Θ p ∈ w' ↔ p ∈ w)
    (h : IsIsoOver (Θ '' X) (moveMarked (hS := hS) (hs := hs) hU hw c) (moveMarked hU hw c') τ) :
    IsIsoOver X c c' τ := by
  have hT (p : M) : Θ p ∈ Θ '' X ∩ (U' \ (S' ∪ w')) ↔ p ∈ X ∩ (U \ (S ∪ w)) :=
    and_congr Θ.injective.mem_set_image (mem_move_iff hS hU (fun p _ => hw p) p)
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => (h1 i).mono fun x hx => ⟨hx.1, mem_image_of_mem _ hx.2⟩,
    fun i x hx hxX => h2 i x hx (mem_image_of_mem _ hxX), fun i j x y hx hy e hxX =>
      h3 i j x y hx hy (congrArg Θ e) (mem_image_of_mem _ hxX), ?_⟩
  exact (isCompatible_move_iff hT).1 h4

private theorem mem_ball_move_iff (hS : ∀ p, Θ p ∈ S' ↔ p ∈ S) (B : Set M) (p : M) :
    Θ p ∈ Θ '' B \ S' ↔ p ∈ B \ S :=
  and_congr Θ.injective.mem_set_image (not_congr (hS p))

variable (hS hs) in
/-- A section for a dot is carried along. -/
private def moveSection (hU : ∀ p, Θ p ∈ U' ↔ p ∈ U) (hw : ∀ p, Θ p ∈ w' ↔ p ∈ w)
    (s : DotSection A U w δ) : DotSection (move A Θ hS hs) U' w' (Θ δ) where
  ball := Θ '' s.ball
  isDotBall := isDotBall_move hS s.isDotBall
  region := Θ '' s.region
  isOpen_region := Θ.isOpenMap _ s.isOpen_region
  isConnected_region := s.isConnected_region.image _ Θ.continuous.continuousOn
  isCompact_closure := Θ.image_closure s.region ▸ s.isCompact_closure.image Θ.continuous
  disjoint_closure := by
    rw [← Θ.image_closure, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ h
    exact disjoint_left.1 s.disjoint_closure hp ((hS p).1 h)
  determines_marking := determinesLifts_move s.determines_marking
    (fun _ => Θ.injective.mem_set_image) (mem_move_iff hS hU fun p _ => hw p)
  determines_ball := determinesLifts_move s.determines_ball
    (fun _ => Θ.injective.mem_set_image) (mem_ball_move_iff hS s.ball)
  value c N := s.value ((moveMarked hU hw).symm c)
    ((moveSpin (moveBundle.symm c.bundle) (mem_ball_move_iff hS s.ball)).symm N)
  value_neg c N N' h := s.value_neg _ _ _ fun h' => h ((isCompatible_move_iff
    (hR := mem_ball_move_iff hS s.ball) (hZ := mem_ball_move_iff hS s.ball)
      (mem_ball_move_iff hS s.ball)).2 h')
  value_eq c c' τ N N' h h' := s.value_eq _ _ τ _ _ (isIsoOver_move hS hs hU hw h)
    ((isCompatible_move_iff (hR := mem_ball_move_iff hS s.ball)
      (hZ := mem_ball_move_iff hS s.ball) fun p => and_congr Θ.injective.mem_set_image
        (mem_ball_move_iff hS s.ball p)).1 h')
  contDiff_value c N k B hB := s.contDiff_value ((moveMarked hU hw).symm c)
    ((moveSpin (moveBundle.symm c.bundle) (mem_ball_move_iff hS s.ball)).symm N) k B
      fun t => isConnection_move_iff.1 (hB t)

end Section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {S₄ U₄ w₄ S₅ U₅ w₅ : Set (ℝ × M)} {Θ : (ℝ × M) ≃ₜ (ℝ × M)} {ι : Type}
  {δ : ι → ℝ × M}

section Cut

variable {A₃ : BifoldAtlas 3 I M S} {A₃' : BifoldAtlas 3 I M S'} {g₀ : BifoldMetric A₃}
  {π₀ : Perturbation A₃ U w} {g₁ : BifoldMetric A₃'} {π₁ : Perturbation A₃' U' w'}
  {X : CylinderCobordism g₀ π₀ g₁ π₁ S₅ U₅ w₅} (h : IsMove Θ I S₅ U₅ w₅ S₄ U₄ w₄)

include h in
/-- Points inside the compact part stay there. -/
private theorem time_mem_Ioo {p : ℝ × M} (hp : 0 < p.1 ∧ p.1 < 1) : 0 < (Θ p).1 ∧ (Θ p).1 < 1 := by
  by_contra hn
  have h1 : (Θ p) ∈ closure (Prod.fst ⁻¹' (Icc (0 : ℝ) 1)ᶜ) := by
    rw [← isOpenMap_fst.preimage_closure_eq_closure_preimage continuous_fst, closure_compl,
      interior_Icc]
    exact hn
  have h2 : (Θ.symm (Θ p)).1 = (Θ p).1 := closure_minimal (t := {q | (Θ.symm q).1 = q.1})
    (fun q hq => by
      have h3 : Θ q = q := h.eq_self q hq
      rw [mem_ofPred_eq, Θ.symm_apply_eq.2 h3.symm])
    (isClosed_eq (by fun_prop) (by fun_prop)) h1
  rw [Θ.symm_apply_apply] at h2
  exact hn (h2 ▸ hp)

/-- A section for a dot on a moved cobordism. -/
private def moveDot {p : ℝ × M} (s : DotSection X.atlas U₅ w₅ p) :
    DotSection (moveCobordism X h).atlas U₄ w₄ (Θ p) :=
  moveSection h.singular_iff (fun i _ hx hf => comp_chart h.isLocalDiffeomorphAt i hx hf)
    h.region_iff h.curve_iff s

/-- At a common zero, transverse sections are carried to transverse ones. -/
private theorem isTransverseAt_move {s : ∀ i, DotSection X.atlas U₅ w₅ (δ i)} {J : Set ι}
    {T : X.Triple} (hT : IsTransverseAt X s J T) :
    IsTransverseAt (moveCobordism X h) (fun i => moveDot h (s i)) J (moveTriple X h T) := by
  obtain ⟨h1, N, h2⟩ := hT
  refine ⟨(isRegular_move_iff h T).2 h1, fun i => moveSpin T.1.bundle
    (mem_ball_move_iff h.singular_iff (s i).ball) (N i), fun v => ?_⟩
  obtain ⟨u, hu, h3, h4⟩ := h2 v
  exact ⟨u, (variations_move h T).symm ▸ hu, (solvesLinearized_move h T).symm ▸ h3, h4⟩

/-- A zero of a section is carried to one of the moved section. -/
private theorem vanishes_move_iff {p : ℝ × M} {s : DotSection X.atlas U₅ w₅ p} {T : X.Triple} :
    (moveDot h s).Vanishes (moveTriple X h T).1 ↔ s.Vanishes T.1 :=
  (moveSpin T.1.bundle (mem_ball_move_iff h.singular_iff s.ball)).symm.exists_congr fun _ => Iff.rfl

/-- Sections that cut down the moduli spaces are carried along. -/
private def moveCut [Finite ι] (D : DotCut X δ) : DotCut (moveCobordism X h) (Θ ∘ δ) where
  dotSection i := moveDot h (D.dotSection i)
  region_inner i p hp := by
    obtain ⟨q, hq, rfl⟩ := (Θ.image_closure (D.dotSection i).region).ge hp
    exact time_mem_Ioo h (D.region_inner i q hq)
  disjoint_region i j hij := by
    have h1 := (disjoint_image_iff Θ.injective).2 (D.disjoint_region hij)
    rwa [Θ.image_closure, Θ.image_closure] at h1
  isTransverseAt T hT J hJ d hd hd' := by
    obtain ⟨T, rfl⟩ := (moveTriple X h).surjective T
    exact isTransverseAt_move h (D.isTransverseAt T ((isInstanton_move_iff h T).1 hT) J
      (fun i hi => (vanishes_move_iff h).1 (hJ i hi)) d hd ((hasIndex_move_iff h T d).1 hd'))

end Cut

variable [Finite ι] {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₅ U₅ w₅}

/-- The cut-down moduli spaces of a moved cobordism. -/
private def moveCutModuli (h : IsMove Θ I S₅ U₅ w₅ S₄ U₄ w₄) (D : DotCut X δ) (x : a.CriticalClass)
    (y : b.CriticalClass) : D.CutModuliSpace x y ≃ (moveCut h D).CutModuliSpace x y :=
  Quot.congr ((moveTriple X h).subtypeEquiv fun T =>
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨(isInstanton_move_iff h T).2 h1, (hasIndex_move_iff h T _).2 h2,
      fun i => (vanishes_move_iff h).2 (h3 i), h4⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨(isInstanton_move_iff h T).1 h1, (hasIndex_move_iff h T _).1 h2,
        fun i => (vanishes_move_iff h).1 (h3 i), h4⟩⟩)
    fun _ _ => exists_congr fun _ => isIso_move_iff.symm

/-- **Cobordisms with dots are carried along homeomorphisms** which are the identity on the ends and
smooth off the singular set. -/
theorem exists_carried_cut (h : ∀ p : ℝ × M, p.1 ∉ Icc 0 1 → Θ p = p)
    (hs : ∀ p ∉ S₅, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ Θ p)
    (hS : ∀ p, Θ p ∈ S₄ ↔ p ∈ S₅) (hU : ∀ p, Θ p ∈ U₄ ↔ p ∈ U₅) (hw : ∀ p, Θ p ∈ w₄ ↔ p ∈ w₅)
    (D : DotCut X δ) :
    ∃ (Y : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
      (D' : DotCut Y (Θ ∘ δ)),
      ((∀ i, Convex ℝ (X.atlas.domain i)) → ∀ i, Convex ℝ (Y.atlas.domain i)) ∧
        (∀ p, X.metric.IsIsometryAt Y.metric Θ p) ∧
          (∀ k, X.IsGoodUpTo k → Y.IsGoodUpTo k) ∧ D'.chainMap = D.chainMap := by
  have h1 : IsMove Θ I S₅ U₅ w₅ S₄ U₄ w₄ := ⟨h, hs, hS, hU, hw⟩
  refine ⟨moveCobordism X h1, moveCut h1 D, fun h2 => h2, isIsometryAt_move X h1,
    fun k => isGoodUpTo_move h1, ?_⟩
  unfold DotCut.chainMap
  simp only [Nat.card_congr (moveCutModuli h1 D _ _)]

end FurtherTheorems.DottedFoams
