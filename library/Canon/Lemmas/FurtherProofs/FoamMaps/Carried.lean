/-
Cobordisms of foams carried along homeomorphisms.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Isometry
import Canon.Lemmas.FurtherProofs.FoamMaps.MovedBundles

/-!
# Cobordisms carried along homeomorphisms

A homeomorphism which does not change the ends and is smooth off the singular set carries the data
of a cobordism of webs to data with the same numbers of instantons.

## Main definitions

* `FurtherProofs.FoamMaps.moveMarked`: marked connections on a moved bifold.
* `FurtherProofs.FoamMaps.moveCobordism`: moved cobordisms.

## Main result

* `FurtherProofs.FoamMaps.exists_carried`
-/

open scoped Manifold ContDiff
open Set InstantonWeb StatementNotions.ConicalBifold

noncomputable section

namespace FurtherProofs.FoamMaps

section Marked

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S S' U U' w w' : Set M} {A : BifoldAtlas n I M S} {Θ : M ≃ₜ M}
  {hS : ∀ p, Θ p ∈ S' ↔ p ∈ S}
  {hs : ∀ i, ∀ x ∈ A.domain i, IsFree (A.axes i) x →
    ContMDiffAt 𝓘(ℝ, Coord n) I ∞ (Θ ∘ A.chart i) x ∧
      Function.Bijective (mfderiv 𝓘(ℝ, Coord n) I (Θ ∘ A.chart i) x)}

/-- The marked connections over a moved bifold. -/
def moveMarked (hU : ∀ p, Θ p ∈ U' ↔ p ∈ U) (hw : ∀ p, Θ p ∈ w' ↔ p ∈ w) :
    MarkedConnection A U w ≃ MarkedConnection (move A Θ hS hs) U' w' where
  toFun c :=
    { bundle := moveBundle c.bundle
      form := c.form
      isConnection := isConnection_move_iff.2 c.isConnection
      spin := moveSpin c.bundle (mem_move_iff hS hU fun p _ => hw p) c.spin
      isMarking := (isMarking_move_iff hU fun p _ => hw p).2 c.isMarking }
  invFun c :=
    { bundle := moveBundle.symm c.bundle
      form := c.form
      isConnection := isConnection_move_iff.1 c.isConnection
      spin := (moveSpin (moveBundle.symm c.bundle)
        (mem_move_iff hS hU fun p _ => hw p)).symm c.spin
      isMarking := (isMarking_move_iff (hR := mem_move_iff hS hU fun p _ => hw p) hU
        fun p _ => hw p).1 c.isMarking }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The isomorphisms of marked connections over a moved bifold. -/
theorem isIso_move_iff {hU : ∀ p, Θ p ∈ U' ↔ p ∈ U} {hw : ∀ p, Θ p ∈ w' ↔ p ∈ w}
    {c c' : MarkedConnection A U w} {τ : FrameZeroForm A} :
    (moveMarked (hS := hS) (hs := hs) hU hw c).IsIso (moveMarked hU hw c') τ ↔ c.IsIso c' τ :=
  and_congr isBundleIso_move_iff (and_congr Iff.rfl
    (isCompatible_move_iff (mem_move_iff hS hU fun p _ => hw p)))

end Marked

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M}

section Cobordism

variable {A₃ : BifoldAtlas 3 I M S} {A₃' : BifoldAtlas 3 I M S'} {g₀ : BifoldMetric A₃}
  {π₀ : Perturbation A₃ U w} {g₁ : BifoldMetric A₃'} {π₁ : Perturbation A₃' U' w'}
  {S₄ U₄ w₄ S₅ U₅ w₅ : Set (ℝ × M)} (X : CylinderCobordism g₀ π₀ g₁ π₁ S₅ U₅ w₅)
  {Θ : (ℝ × M) ≃ₜ (ℝ × M)}

/-- A map which is smooth off the singular set is so in the charts. -/
theorem comp_chart {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {Θ : M → M}
    (hΘ : ∀ p ∉ S, IsLocalDiffeomorphAt I I ∞ Θ p) (i : A.Index) {x : Coord n}
    (hx : x ∈ A.domain i) (hf : IsFree (A.axes i) x) :
    ContMDiffAt 𝓘(ℝ, Coord n) I ∞ (Θ ∘ A.chart i) x ∧
      Function.Bijective (mfderiv 𝓘(ℝ, Coord n) I (Θ ∘ A.chart i) x) := by
  have h1 := A.contMDiffAt_chart i x hx hf
  have h2 := hΘ _ fun h => (A.chart_mem_iff i x hx).1 h hf
  refine ⟨h2.contMDiffAt.comp x h1, ?_⟩
  rw [mfderiv_comp x (h2.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))]
  exact (h2.mfderivToContinuousLinearEquiv (by simp)).bijective.comp (A.bijective_mfderiv i x hx hf)

/-- The homeomorphism is the identity on the ends, smooth off the singular set, and carries one
singular set with its marking data to the other. -/
structure IsMove (Θ : (ℝ × M) ≃ₜ (ℝ × M)) (I : ModelWithCorners ℝ E H)
    (S₅ U₅ w₅ S₄ U₄ w₄ : Set (ℝ × M)) : Prop where
  eq_self (p) : p.1 ∉ Icc 0 1 → Θ p = p
  isLocalDiffeomorphAt (p) :
    p ∉ S₅ → IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ Θ p
  singular_iff (p) : Θ p ∈ S₄ ↔ p ∈ S₅
  region_iff (p) : Θ p ∈ U₄ ↔ p ∈ U₅
  curve_iff (p) : Θ p ∈ w₄ ↔ p ∈ w₅

variable (h : IsMove Θ I S₅ U₅ w₅ S₄ U₄ w₄)

/-- A cobordism moved by a homeomorphism. -/
def moveCobordism : CylinderCobordism g₀ π₀ g₁ π₁ S₄ U₄ w₄ where
  atlas := move X.atlas Θ h.singular_iff fun i x hx hf => comp_chart h.isLocalDiffeomorphAt i hx hf
  isOriented i j V ψ hψ := X.isOriented i j V ψ (isLift_of_move hψ)
  convex_domain := X.convex_domain
  metric := moveMetric X.metric
  left :=
    { index := X.left.index
      axes_index := X.left.axes_index
      domain_index := X.left.domain_index
      chart_index := fun i t ht x hx =>
        (congrArg Θ (X.left.chart_index i t ht x hx)).trans (h.eq_self _ fun h1 => h1.1.not_gt ht)
      gram_index := X.left.gram_index }
  right :=
    { index := X.right.index
      axes_index := X.right.axes_index
      domain_index := X.right.domain_index
      chart_index := fun i t ht x hx =>
        (congrArg Θ (X.right.chart_index i t ht x hx)).trans (h.eq_self _ fun h1 => h1.2.not_gt ht)
      gram_index := X.right.gram_index }
  marking_left t ht := by
    have h1 (p : M) : Θ (t, p) = (t, p) := h.eq_self _ fun h2 => h2.1.not_gt ht
    refine (X.marking_left t ht).imp (fun h2 => ?_) fun h2 => ?_ <;> rw [← h2] <;> ext p
    · rw [mem_ofPred_eq, ← h1, h.region_iff, mem_ofPred_eq]
    · rw [mem_ofPred_eq, ← h1, h.curve_iff, mem_ofPred_eq]
  marking_right t ht := by
    have h1 (p : M) : Θ (t, p) = (t, p) := h.eq_self _ fun h2 => h2.2.not_gt ht
    refine (X.marking_right t ht).imp (fun h2 => ?_) fun h2 => ?_ <;> rw [← h2] <;> ext p
    · rw [mem_ofPred_eq, ← h1, h.region_iff, mem_ofPred_eq]
    · rw [mem_ofPred_eq, ← h1, h.curve_iff, mem_ofPred_eq]
  leftCollar := X.leftCollar
  rightCollar := X.rightCollar
  collar_pos := X.collar_pos
  leftPerturbation := X.leftPerturbation
  rightPerturbation := X.rightPerturbation

/-- The connections on a moved cobordism with their limits. -/
def moveTriple : X.Triple ≃ (moveCobordism X h).Triple :=
  (moveMarked (hS := h.singular_iff) (hs := fun i _ hx hf => comp_chart h.isLocalDiffeomorphAt i hx
    hf) h.region_iff h.curve_iff).prodCongr (.refl _)

variable {X}

include h in
/-- The homeomorphism keeps the part of the cylinder between the ends. -/
theorem time_move_iff (p : ℝ × M) : (Θ p).1 ∈ Icc 0 1 ↔ p.1 ∈ Icc 0 1 := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩ <;> by_contra h2
  · exact h2 (h.eq_self p h2 ▸ h1)
  · have h3 : Θ p = p := Θ.injective (h.eq_self _ h2)
    exact h2 (h3.symm ▸ h1)

private theorem isSelfDual_move_iff {β : FrameTwoForm X.atlas} {v : Fin 4 → Fin 4 → End3}
    (i : X.atlas.Index) (z : Coord 4) :
    (∀ μ ν, selfDualPart (moveCobordism X h).metric β i z μ ν = v μ ν) ↔
      ∀ μ ν, selfDualPart X.metric β i z μ ν = v μ ν :=
  Iff.rfl

/-- The instantons on a moved cobordism. -/
theorem isInstanton_move_iff (T : X.Triple) :
    (moveCobordism X h).IsInstanton (moveTriple X h T) ↔ X.IsInstanton T := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr ?_ (and_congr Iff.rfl Iff.rfl)))))
  exact forall_congr' fun i => forall₂_congr fun z _ => imp_congr (time_move_iff h _)
    (isSelfDual_move_iff h i z)

/-- The variations of a connection on a moved cobordism. -/
theorem variations_move (T : X.Triple) :
    (moveCobordism X h).variations (moveTriple X h T) = X.variations T := by
  ext u
  exact and_congr isOneForm_move_iff Iff.rfl

private theorem obstructions_move (T : X.Triple) :
    (moveCobordism X h).obstructions (moveTriple X h T) = X.obstructions T := by
  ext v
  exact and_congr isZeroForm_move_iff (and_congr isTwoForm_move_iff Iff.rfl)

/-- The linearised equation on a moved cobordism. -/
theorem solvesLinearized_move (T : X.Triple) :
    (moveCobordism X h).SolvesLinearized (moveTriple X h T) = X.SolvesLinearized T := by
  funext u v
  refine propext (and_congr Iff.rfl (and_congr ?_ (and_congr Iff.rfl Iff.rfl)))
  exact forall_congr' fun i => forall₂_congr fun z _ => imp_congr (time_move_iff h _)
    (isSelfDual_move_iff h i z)

/-- The index of a connection on a moved cobordism. -/
theorem hasIndex_move_iff (T : X.Triple) (d : ℤ) :
    (moveCobordism X h).HasIndex (moveTriple X h T) d ↔ X.HasIndex T d := by
  unfold CylinderCobordism.HasIndex
  rw [variations_move, obstructions_move, solvesLinearized_move]
  rfl

/-- The regular connections on a moved cobordism. -/
theorem isRegular_move_iff (T : X.Triple) :
    (moveCobordism X h).IsRegular (moveTriple X h T) ↔ X.IsRegular T := by
  unfold CylinderCobordism.IsRegular
  rw [variations_move, obstructions_move, solvesLinearized_move]
  rfl

end Cobordism

variable {a : FloerData I S U w} {b : FloerData I S' U' w'} {S₄ U₄ w₄ S₅ U₅ w₅ : Set (ℝ × M)}

/-- The moduli spaces of a moved cobordism. -/
private def moveModuli {Θ : (ℝ × M) ≃ₜ (ℝ × M)}
    (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₅ U₅ w₅)
    (h : IsMove Θ I S₅ U₅ w₅ S₄ U₄ w₄) (x : a.CriticalClass) (y : b.CriticalClass) :
    X.ModuliSpace x y ≃ (moveCobordism X h).ModuliSpace x y :=
  Quot.congr ((moveTriple X h).subtypeEquiv fun T =>
    ⟨fun ⟨h1, h2, h3⟩ => ⟨(isInstanton_move_iff h T).2 h1, (hasIndex_move_iff h T 0).2 h2, h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨(isInstanton_move_iff h T).1 h1, (hasIndex_move_iff h T 0).1 h2, h3⟩⟩)
    fun _ _ => exists_congr fun _ => isIso_move_iff.symm

/-- A moved cobordism is as good as the cobordism. -/
theorem isGoodUpTo_move {Θ : (ℝ × M) ≃ₜ (ℝ × M)}
    {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₅ U₅ w₅}
    (h : IsMove Θ I S₅ U₅ w₅ S₄ U₄ w₄) {k : ℤ} (hX : X.IsGoodUpTo k) :
    (moveCobordism X h).IsGoodUpTo k := fun T h1 d hd h2 => by
  obtain ⟨T, rfl⟩ := (moveTriple X h).surjective T
  exact (isRegular_move_iff h T).2 (hX T ((isInstanton_move_iff h T).1 h1) d hd
    ((hasIndex_move_iff h T d).1 h2))

private theorem chainMap_move {Θ : (ℝ × M) ≃ₜ (ℝ × M)}
    (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₅ U₅ w₅)
    (h : IsMove Θ I S₅ U₅ w₅ S₄ U₄ w₄) : (moveCobordism X h).chainMap = X.chainMap := by
  unfold CylinderCobordism.chainMap
  simp only [Nat.card_congr (moveModuli X h _ _)]

variable (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₅ U₅ w₅)

/-- A cobordism is isometric to the moved one. -/
theorem isIsometryAt_move {Θ : (ℝ × M) ≃ₜ (ℝ × M)} (h : IsMove Θ I S₅ U₅ w₅ S₄ U₄ w₄) (p : ℝ × M) :
    X.metric.IsIsometryAt (moveCobordism X h).metric Θ p := by
  obtain ⟨i, j, ψ, x, h2, h3, h4, h5, h6⟩ := BifoldMetric.IsIsometryAt.refl X.metric p
  exact ⟨i, j, ψ, x, h2, h3, h4, h5, h6.mono fun y hy => ⟨congrArg Θ hy.1, hy.2⟩⟩

/-- **Cobordisms are carried along homeomorphisms** which are the identity on the ends and smooth
off the singular set. -/
theorem exists_carried {Θ : (ℝ × M) ≃ₜ (ℝ × M)} (h : ∀ p : ℝ × M, p.1 ∉ Icc 0 1 → Θ p = p)
    (hs : ∀ p ∉ S₅, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ Θ p)
    (hS : ∀ p, Θ p ∈ S₄ ↔ p ∈ S₅) (hU : ∀ p, Θ p ∈ U₄ ↔ p ∈ U₅) (hw : ∀ p, Θ p ∈ w₄ ↔ p ∈ w₅) :
    ∃ Y : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄,
      ((∀ i, Convex ℝ (X.atlas.domain i)) → ∀ i, Convex ℝ (Y.atlas.domain i)) ∧
        (∀ p, X.metric.IsIsometryAt Y.metric Θ p) ∧
          (∀ k, X.IsGoodUpTo k → Y.IsGoodUpTo k) ∧ Y.chainMap = X.chainMap := by
  have h1 : IsMove Θ I S₅ U₅ w₅ S₄ U₄ w₄ := ⟨h, hs, hS, hU, hw⟩
  exact ⟨moveCobordism X h1, fun h2 => h2, isIsometryAt_move X h1, fun k => isGoodUpTo_move h1,
    chainMap_move X h1⟩

end FurtherProofs.FoamMaps
