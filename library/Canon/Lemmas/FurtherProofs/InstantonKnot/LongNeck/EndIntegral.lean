/-
Integrals of products with forms on the late slices of an end.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndLaw
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FormLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ShiftedRegularity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.CountedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.CylinderForms

/-!
# Forms on the late slices of an end

A far part of an end of a four-manifold is a long neck between the manifold and the cylinder over
the end.  So the integrals of the products with a form on later and later slices have a limit, a sum
over the limits of the solutions at this end.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsCoherent.tendsto_integral_wedge`: the limit
  at one end.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsCounted.hasLimits`: the limits at all ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot.SliceDatum (limits)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The sign of no coordinates. -/
theorem coordinateSign_zero : coordinateSign 0 = 1 := by
  simp [coordinateSign, frameSign]

section Families

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ κ' : Type*} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
  {R : ℝ}

/-- Families which are cylindrical after some time, one end first. -/
theorem Family.IsCylindricalAfter.split {W : F.Ends N ε} (h : P.IsCylindricalAfter W R) {k : κ}
    {σ : ℝ} (hσ : ε k = σ) : P.IsCylindricalAfter (W.split k hσ) R := by
  subst hσ
  exact ⟨h.posDef, h.time_le, Sum.rec (fun _ => h.isSliceTermAfter k) fun j =>
    h.isSliceTermAfter j, h.isLocalOver, h.isLocalOver_localTerm⟩

/-- Families which are cylindrical after some time, the two kinds of ends in the other order. -/
theorem Family.IsCylindricalAfter.swap {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
    (h : P.IsCylindricalAfter W R) : P.IsCylindricalAfter W.swap R :=
  ⟨h.posDef, h.time_le, Sum.rec (fun k => h.isSliceTermAfter (.inr k)) fun k =>
    h.isSliceTermAfter (.inl k), h.isLocalOver, h.isLocalOver_localTerm⟩

end Families

namespace QuaternionBundle

/-- Forms which can be integrated over some solutions can be integrated over fewer. -/
theorem IsIntegrand.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n k : ℕ}
    {T : MetricFrame I M n} {F : QuaternionBundle T} {S S' : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])}
    {Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k}
    {Ω' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) (k + 1)} (h : F.IsIntegrand S Ω Ω')
    (hS : S' ⊆ S) : F.IsIntegrand S' Ω Ω' :=
  ⟨h.exists_isExtDeriv.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, fun A hA => h.2.2.2 A (hS hA)⟩,
    h.exists_isCompact⟩

namespace Ends

/-- Numbers whose multiples by a sign converge. -/
private theorem tendsto_of_sub {ι : Type*} {l : Filter ι} {f : ι → ℂ} {c : ℤ} {S : ℂ}
    (hc : c * c = 1) (h : Tendsto (fun i => c * f i - S) l (𝓝 0)) : Tendsto f l (𝓝 (c * S)) := by
  have h1 := (h.const_mul (c : ℂ)).add_const (c * S)
  rw [mul_zero, zero_add] at h1
  refine h1.congr fun i => ?_
  linear_combination f i * (by exact_mod_cast hc : (c : ℂ) * c = 1)

/-- Limits along the times of the slices in the middle of a neck. -/
private theorem tendsto_of_comp {f : ℝ → ℂ} {c : ℂ}
    (h : Tendsto (fun r : Ioi (0 : ℝ) => f (2 * r + 3)) atTop (𝓝 c)) : Tendsto f atTop (𝓝 c) := by
  have h1 : Tendsto (fun r : ℝ => f (2 * r + 3)) atTop (𝓝 c) := tendsto_comp_val_Ioi_atTop.1 h
  refine (h1.comp ((tendsto_atTop_add_const_right atTop (-3) tendsto_id).atTop_div_const
    two_pos)).congr fun t => congrArg f ?_
  dsimp only [id]
  ring

/-- Sums over the limits on a single neck. -/
private theorem finsum_eq_mul {X : Type*} {f : (Fin 1 → X) → ℂ} {g : X → ℂ} {c : ℂ}
    (h : ∀ s, f (fun _ => s) = c * g s) : ∑ᶠ u, f u = c * ∑ᶠ s, g s :=
  (finsum_comp_equiv (Equiv.funUnique (Fin 1) X).symm).symm.trans
    ((finsum_congr h).trans (smul_finsum c g).symm)

/-- A term of the sum over the limits on a neck. -/
private theorem term_eq {p q : ℕ} {β β₀ : ZMod 2} {c u v : ℤ} {m m' n n' : ℂ} (hm : m' = m)
    (hn : n' = n) (h : m ≠ 0 → β = p) (h' : n ≠ 0 → β₀ = q) :
    (((-1) ^ (β₀ * β).val * c : ℤ) : ℂ) * (u * m' * (v * n')) =
      u * v * (-1) ^ (p * q) * (c * n * m) := by
  subst hm hn
  by_cases h1 : m' = 0
  · simp [h1]
  by_cases h2 : n' = 0
  · simp [h2]
  rw [h h1, h' h2, ← Nat.cast_mul, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two, mul_comm q p]
  push_cast
  ring

/-- A term of the sum, the factors in the other order. -/
private theorem term_eq_swap {p q : ℕ} {β β₀ : ZMod 2} {c u v : ℤ} {m m' n n' : ℂ} (hm : m' = m)
    (hn : n' = n) (h : m ≠ 0 → β = p) (h' : n ≠ 0 → β₀ = q) :
    (((-1) ^ (β * β₀).val * c : ℤ) : ℂ) * (v * n' * (u * m')) =
      u * v * (-1) ^ (p * q) * (c * n * m) := by
  rw [mul_comm β, mul_comm (v * n')]
  exact term_eq hm hn h h'

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {P : Perturbation F} {k : κ} {i j : ℕ}

section Other

variable {κ' : Type*} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ} {W' : F.Ends N' ε'}
  (h : ∀ x', ∃ x, W'.withLimits x' = W.withLimits x)
include h

/-- Solutions with limits at other ends. -/
private theorem solutions_subset : W'.solutions P ⊆ W.solutions P := by
  rintro A ⟨x', hA⟩
  obtain ⟨x, hx⟩ := h x'
  exact ⟨x, hx ▸ hA⟩

/-- **Regular equations** are regular also for other ends over the same slices. -/
theorem IsRegularUpTo.of_withLimits [J.Boundaryless] {d : ℤ} (hW : W.IsRegularUpTo P d)
    (hc : (P.family Unit).IsCylindrical W') (hN : ∀ k', ∃ k, N' k' = N k) :
    W'.IsRegularUpTo P d where
  isMorse k' := by
    obtain ⟨k, hk⟩ := hN k'
    exact hk ▸ hW.isMorse k
  isCylindrical := hc
  isRegularTo x' := by
    obtain ⟨x, hx⟩ := h x'
    exact hx ▸ hW.isRegularTo x
  isRegularTo_perturbation k' := by
    obtain ⟨k, hk⟩ := hN k'
    rw [hk]
    exact hW.isRegularTo_perturbation k

end Other

variable [I.Boundaryless] [T2Space M]

/-- Gauge transformations keep the signs for a part of the orientations. -/
private theorem isInvariant_mono {S S' : Set (M → FormSpace)} {o : (P.family Unit).Signs S}
    (ho : o.IsInvariant) {h : {z : Unit × (M → FormSpace) | z.2 ∈ S'} ⊆ {z | z.2 ∈ S}} :
    Family.Signs.IsInvariant (P := P.family Unit) (S := S') (Problem.Signs.mono o h) :=
  fun g z z' hz hz' => ho g ⟨z.1, h z.2⟩ ⟨z'.1, h z'.2⟩ hz hz'

/-- The integral, the end `k` first. -/
private theorem integral_splitSigns {σ : ℝ} (hσ : ε k = σ)
    {o : ∀ x, (P.family Unit).Signs (W.withLimits x)} {x : ∀ i, (Sum.elim
      (fun _ : Fin 1 => N k) (fun j : {j // j ≠ k} => N j) i).CriticalClass}
    {y : ∀ k, (N k).CriticalClass} (h : joinAt k (x (.inl 0)) (fun j => x (.inr j)) = y)
    (Ω : SectionForm M FormSpace i) :
    (W.split k hσ).integral (P := P) (W.splitSigns hσ o x) Ω = W.integral (o y) Ω := by
  subst h
  exact integral_mono (W.withLimits_split hσ x) _ _

variable [J.Boundaryless]

/-- The integral over trajectories, for ends which begin at other times. -/
private theorem integral_signs {N₀ : SliceDatum J} {W₁ : N₀.bundle.cylinder.Cobordism
    (fun _ : Fin 1 => N₀) fun _ : Fin 1 => N₀} (h : N₀.cylinder.IsShift W₁) {o₀ : N₀.Signs}
    {s t : N₀.CriticalClass} (Ψ : SectionForm N₀.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) j) :
    W₁.integral (P := N₀.perturbation) (h.signs o₀ (Sum.rec (fun _ => s) fun _ => t))
      (Ψ.comap (sliceForm id 0)) = SliceDatum.integral o₀ Ψ s t := by
  have h1 : (limits s t) = Sum.rec (fun _ => s) fun _ => t := by
    funext i
    rcases i with i | i <;> rfl
  rw [SliceDatum.integral, h1]
  exact integral_mono (h.withLimits_eq _) _ _

/-- The integral over trajectories, the two ends in the other order. -/
private theorem integral_swapSigns {N₀ : SliceDatum J} {W₁ : N₀.bundle.cylinder.Cobordism
    (fun _ : Fin 1 => N₀) fun _ : Fin 1 => N₀} (h : N₀.cylinder.IsShift W₁) {o₀ : N₀.Signs}
    {s t : N₀.CriticalClass} (Ψ : SectionForm N₀.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) j) :
    W₁.swap.integral (P := N₀.perturbation)
      (swapSigns (h.signs o₀) (Sum.rec (fun _ => s) fun _ => t)) (Ψ.comap (sliceForm id 0)) =
        SliceDatum.integral o₀ Ψ t s :=
  (integral_mono (withLimits_swap _ _) _ _).trans (integral_signs h Ψ)

variable [SigmaCompactSpace M] {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
  {o₀ : ∀ k, (N k).Signs} {o : ∀ x, (P.family Unit).Signs (W.withLimits x)}

section Limits

variable [Finite κ] {Ω : SectionForm M FormSpace i} {Ω' : SectionForm M FormSpace (i + 1)}
  {Ψ : SectionForm (N k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) j}
  {Ψ' : SectionForm (N k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (j + 1)}
  (hΩ : F.IsIntegrand (W.solutions P) Ω Ω')
  (hΨ : (N k).bundle.forms.IsExtDeriv (N k).bundle.irreducibles Ψ Ψ')
  (hΨb : (N k).bundle.IsBasic (N k).bundle.irreducibles Ψ)
  (hΨb' : (N k).bundle.IsBasic (N k).bundle.irreducibles Ψ')

omit [T2Space M] [SigmaCompactSpace M] in
include hΩ hΨ hΨb hΨb' in
/-- On long necks at the end `k` the product of `Ω` with a form on the slice in the middle is the
product of two forms on the halves.  The second one can be integrated over the solutions. -/
private theorem eventually_wedge_eq {m : ℤ} (hW : W.IsRegularUpTo P m) :
    ∀ᶠ r : Ioi (0 : ℝ) in atTop,
      (W.endNeck k r.2).wedge Ω (Ψ.comap (sliceForm (id : ℝ × (N k).Slice → _) 0)) =
        Ω.wedge (Ψ.comap (sliceForm (W.endAt k).map (ε k * (2 * r + 3)))) ∧
      (W.endNeck k r.2).swap.wedge (Ψ.comap (sliceForm (id : ℝ × (N k).Slice → _) 0)) Ω =
        (Ψ.comap (sliceForm (W.endAt k).map (ε k * (2 * r + 3)))).wedge Ω ∧
      F.IsIntegrand (W.solutions P) (Ψ.comap (sliceForm (W.endAt k).map (ε k * (2 * r + 3))))
        (Ψ'.comap (sliceForm (W.endAt k).map (ε k * (2 * r + 3)))) := by
  have h1 : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.2 tendsto_id
  obtain ⟨K, hK, hΩK, -⟩ := hΩ.exists_isCompact
  obtain ⟨R, hR⟩ := hW.exists_isNeighbourhood
  filter_upwards [h1.eventually (W.eventually_comap_leftSection_endNeck k hK hΩK),
    h1.eventually (eventually_gt_atTop R)] with r hr hrR
  have h0 : 0 < (r : ℝ) := r.2
  refine ⟨congrArg₂ SectionForm.wedge (hr r.2) (W.comap_sliceForm_endNeck k r.2 Ψ),
    congrArg₂ SectionForm.wedge (W.comap_sliceForm_endNeck k r.2 Ψ) (hr r.2),
    isIntegrand_comap_slice (by linarith) (fun A hA => ?_) hΨ hΨb hΨb'⟩
  refine hR _ isCompact_singleton (singleton_subset_iff.2 ?_) A hA
  show R < 2 * (r : ℝ) + 3
  linarith

variable (hs : P.IsSmoothTerm) (hs' : (N k).perturbation.IsSmoothTerm)
  (ho : W.IsCoherent r d o₀ (P.family Unit) o) (ho₀ : ∀ x, (o₀ k x).IsInvariant)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (hE : finrank ℝ E = 4)
  (hE' : finrank ℝ E' = 3) (x : ∀ k, (N k).CriticalClass)
include hΩ hΨ hΨb hΨb' hs hs' ho ho₀ hM hE hE'

open Classical in
/-- The limit at an outgoing end. -/
private theorem tendsto_outgoing (hP : (P.family Unit).IsCylindricalAfter W 0)
    (hW : W.IsRegularUpTo P (i + j : ℕ)) (hij : i + j ≤ 7) (hk : ε k = 1) :
    Tendsto (fun t : ℝ => W.integral (o x) (Ω.wedge
      (Ψ.comap (sliceForm (W.endAt k).map (ε k * t))))) atTop
        (𝓝 (coordinateSign (i + j) * (coordinateSign i * coordinateSign j * (-1) ^ (i * j) *
          W.act r d k (SliceDatum.integral (o₀ k) Ψ) (fun y => W.integral (o y) Ω) x))) := by
  choose W₁ hW₁ using fun r : Ioi (0 : ℝ) => (W.joinsEnds_endNeck k r.2 hk).exists_hasOuterEnds
  have hsh (r) := isShift_of_hasOuterEnds _ hk (hW₁ r)
  have hcyl := (N k).isShift_laterCylinder 4
  have hE₂ : finrank ℝ (ℝ × E') = 4 := by rw [finrank_prod, finrank_self, hE']
  have hN (k) := (hW.isMorse k).isRegular
  obtain ⟨a, ha⟩ := exists_hasParity hE hE' W hN hW.isCylindrical.isAdapted hW.isCylindrical.posDef
  obtain ⟨a₀, ha₀⟩ := exists_hasParity hE₂ hE' (N k).cylinder (Sum.rec (fun _ => hN k) fun _ =>
    hN k) ((N k).isAdapted_family Unit) fun _ _ => Matrix.PosDef.one
  have hW' := hW.of_withLimits (fun x => ⟨_, W.withLimits_split hk x⟩)
    (hW.isCylindrical.split hk) (Sum.rec (fun _ => ⟨k, rfl⟩) fun j => ⟨j, rfl⟩)
  have hW'' := (hW.cylinder k).of_withLimits (fun x => ⟨_, hcyl.withLimits_eq x⟩)
    ((N k).isCylindrical_laterCylinder 4)
      (Sum.rec (fun _ => ⟨.inl 0, rfl⟩) fun _ => ⟨.inl 0, rfl⟩)
  have hP' := (hP.split hk).swap
  let P₁ := P.endwise hP'.isLocalOver hP'.dependsOnSlices_fixedTerm
  have hW₁' (r) : (W₁ r).IsRegularUpTo P₁ (i + j : ℕ) :=
    (hW'.of_withLimits (fun x => ⟨_, withLimits_swap _ x⟩) hW'.isCylindrical.swap
      (Sum.rec (fun k => ⟨.inr k, rfl⟩) fun k => ⟨.inl k, rfl⟩)).of_isShift hP' (hsh r)
  have hstr := isStretching_perturbation hP (P₁ := P₁) rfl hk hW₁
  obtain ⟨r₁⟩ : Nonempty (Ioi (0 : ℝ)) := inferInstance
  have hjoin := (W.endNeck k r₁.2).canBeJoined (hstr.joinsEnds r₁) (hW₁ r₁)
    ((W₁ r₁).exists_mem_target ((hsh r₁).exists_time_pos hM))
  have hforms := eventually_wedge_eq hΩ hΨ hΨb hΨb' hW
  have hlim := hstr.tendsto_integral_wedge (P := fun _ => P₁) (x := fun j : {j // j ≠ k} => x j)
    (y := fun _ => x k) (o' := W.splitSigns hk o) (o'' := hcyl.signs (o₀ k))
    (o := fun r => (hsh r).signs (swapSigns (W.splitSigns hk o)))
    (χ := fun _ u => (-1) ^ (a₀ (limits (u 0) (x k)) * a (update x k (u 0))).val *
      W.changeSign r d x k (u 0)) hM (hcyl.exists_time_pos (N k).exists_time_cylinder_pos)
    (.inl fun r => (hsh r).exists_time_pos hM) hE hE hE₂ hE' hij hW' hW'' (.of_forall hW₁') hs hs'
    (fun _ _ _ _ _ => hjoin _ _) (hΩ.mono (solutions_subset fun x => ⟨_, W.withLimits_split hk x⟩))
    ((SliceDatum.isIntegrand_slice (hW.cylinder k) hΨ hΨb hΨb' 0).mono
      (solutions_subset fun x => ⟨_, hcyl.withLimits_eq x⟩))
    (fun _ => isInvariant_mono (ho.isInvariant _)) (fun _ => isInvariant_mono (ho₀ _))
    (fun _ _ => isInvariant_mono (isInvariant_mono (isInvariant_mono (ho.isInvariant _))))
    (hforms.mono fun r h => by
      rw [h.1]
      exact (hW₁' r).integrable_value ⟨hs.1⟩ hE ((hsh r).exists_time_pos hM)
        (isInvariant_mono (isInvariant_mono (isInvariant_mono (ho.isInvariant _))))
        ((hΩ.wedge h.2.2).mono (solutions_subset (W' := W₁ r) (P := P) fun x =>
          ⟨_, ((hsh r).withLimits_eq _).trans
            ((withLimits_swap _ _).trans (W.withLimits_split hk _))⟩)) hij hE')
    (fun _ _ => .mul (isUnit_neg_one.pow _) (isUnit_neg_one.pow _))
    fun B B' h hx hx' => ho.isGlued_endNeck_unit ha ha₀ hk hsh
      (fun r => (hstr.isGluedProblem r).left.isIdentification_imaginaryForms)
      (fun r => (hstr.isGluedProblem r).right.isIdentification_imaginaryForms) x B B' h hx hx'
  rw [card_neckSigns, Nat.cast_one, one_mul] at hlim
  refine tendsto_of_comp (f := fun t => W.integral (o x) (Ω.wedge
    (Ψ.comap (sliceForm (W.endAt k).map (ε k * t)))))
      (((tendsto_of_sub (coordinateSign_mul_self _) hlim).congr' ?_).trans_eq
        (congrArg (fun c : ℂ => 𝓝 (coordinateSign (i + j) * c)) (finsum_eq_mul fun s => ?_)))
  · filter_upwards [hforms] with r h
    rw [h.1]
    exact (integral_mono ((hsh r).withLimits_eq _) _ _).trans
      ((integral_mono (withLimits_swap _ _) _ _).trans
        (integral_splitSigns hk (joinAt_eq_self x) _))
  · rw [if_pos hk]
    exact term_eq (integral_splitSigns hk (joinAt_eq_update _ x) Ω) (integral_signs hcyl Ψ)
      (fun h => ha.eq_of_integral_ne_zero (hW.of_le (by push_cast; linarith)) h) fun h =>
        ha₀.eq_of_integral_ne_zero ((hW.cylinder k).of_le (by push_cast; linarith)) h

open Classical in
/-- The limit at an incoming end. -/
private theorem tendsto_incoming (hP : (P.family Unit).IsCylindricalAfter W 0)
    (hW : W.IsRegularUpTo P (j + i : ℕ)) (hij : j + i ≤ 7) (hk : ε k = -1) :
    Tendsto (fun t : ℝ => W.integral (o x) ((Ψ.comap
      (sliceForm (W.endAt k).map (ε k * t))).wedge Ω)) atTop
        (𝓝 (coordinateSign (j + i) * (coordinateSign i * coordinateSign j * (-1) ^ (i * j) *
          W.act r d k (SliceDatum.integral (o₀ k) Ψ) (fun y => W.integral (o y) Ω) x))) := by
  choose W₁ hW₁ using fun r : Ioi (0 : ℝ) =>
    (W.joinsEnds_swap_endNeck k r.2 hk).exists_hasOuterEnds
  have hsh (r) := isShift_of_hasOuterEnds_swap _ hk (hW₁ r)
  have hcyl := (N k).isShift_laterCylinder (-4)
  have hE₂ : finrank ℝ (ℝ × E') = 4 := by rw [finrank_prod, finrank_self, hE']
  have hN (k) := (hW.isMorse k).isRegular
  obtain ⟨a, ha⟩ := exists_hasParity hE hE' W hN hW.isCylindrical.isAdapted hW.isCylindrical.posDef
  obtain ⟨a₀, ha₀⟩ := exists_hasParity hE₂ hE' (N k).cylinder (Sum.rec (fun _ => hN k) fun _ =>
    hN k) ((N k).isAdapted_family Unit) fun _ _ => Matrix.PosDef.one
  have hW' := hW.of_withLimits (fun x => ⟨_, W.withLimits_split hk x⟩)
    (hW.isCylindrical.split hk) (Sum.rec (fun _ => ⟨k, rfl⟩) fun j => ⟨j, rfl⟩)
  have hcyl' (x) := (withLimits_swap _ x).trans (hcyl.withLimits_eq _)
  have hW'' := (hW.cylinder k).of_withLimits (fun x => ⟨_, hcyl' x⟩)
    ((N k).isCylindrical_laterCylinder (-4)).swap
      (Sum.rec (fun _ => ⟨.inl 0, rfl⟩) fun _ => ⟨.inl 0, rfl⟩)
  have hP' := hP.split hk
  let P₁ := P.endwise hP'.isLocalOver hP'.dependsOnSlices_fixedTerm
  have hW₁' (r) : (W₁ r).IsRegularUpTo P₁ (j + i : ℕ) := hW'.of_isShift hP' (hsh r)
  have hstr := isStretching_swap_perturbation hP (P₁ := P₁) rfl hk hW₁
  obtain ⟨r₁⟩ : Nonempty (Ioi (0 : ℝ)) := inferInstance
  have hjoin := (W.endNeck k r₁.2).swap.canBeJoined (hstr.joinsEnds r₁) (hW₁ r₁)
    ((W₁ r₁).exists_mem_target ((hsh r₁).exists_time_pos hM))
  have hforms := eventually_wedge_eq hΩ hΨ hΨb hΨb' hW
  have hlim := hstr.tendsto_integral_wedge (P := fun _ => P₁) (x := fun _ => x k)
    (y := fun j : {j // j ≠ k} => x j) (o' := swapSigns (hcyl.signs (o₀ k)))
    (o'' := W.splitSigns hk o) (o := fun r => (hsh r).signs (W.splitSigns hk o))
    (χ := fun _ u => (-1) ^ (a (update x k (u 0)) * a₀ (limits (x k) (u 0))).val *
      W.changeSign r d x k (u 0)) (hcyl.exists_time_pos (N k).exists_time_cylinder_pos) hM
    (.inl fun r => (hsh r).exists_time_pos hM) hE hE₂ hE hE' hij hW'' hW' (.of_forall hW₁') hs' hs
    (fun _ _ _ _ _ => hjoin _ _)
    ((SliceDatum.isIntegrand_slice (hW.cylinder k) hΨ hΨb hΨb' 0).mono
      (solutions_subset fun x => ⟨_, hcyl' x⟩))
    (hΩ.mono (solutions_subset fun x => ⟨_, W.withLimits_split hk x⟩))
    (fun _ => isInvariant_mono (isInvariant_mono (ho₀ _)))
    (fun _ => isInvariant_mono (ho.isInvariant _))
    (fun _ _ => isInvariant_mono (isInvariant_mono (ho.isInvariant _)))
    (hforms.mono fun r h => by
      rw [h.2.1]
      exact (hW₁' r).integrable_value ⟨hs.1⟩ hE ((hsh r).exists_time_pos hM)
        (isInvariant_mono (isInvariant_mono (ho.isInvariant _)))
        ((h.2.2.wedge hΩ).mono (solutions_subset (W' := W₁ r) (P := P) fun x =>
          ⟨_, ((hsh r).withLimits_eq _).trans (W.withLimits_split hk _)⟩)) hij hE')
    (fun _ _ => .mul (isUnit_neg_one.pow _) (isUnit_neg_one.pow _))
    fun B B' h hx hx' => ho.isGlued_swap_endNeck_unit ha ha₀ hk hsh
      (fun r => (hstr.isGluedProblem r).left.isIdentification_imaginaryForms)
      (fun r => (hstr.isGluedProblem r).right.isIdentification_imaginaryForms) x B B' h hx hx'
  rw [card_neckSigns, Nat.cast_one, one_mul] at hlim
  refine tendsto_of_comp (f := fun t => W.integral (o x) ((Ψ.comap
    (sliceForm (W.endAt k).map (ε k * t))).wedge Ω))
      (((tendsto_of_sub (coordinateSign_mul_self _) hlim).congr' ?_).trans_eq
        (congrArg (fun c : ℂ => 𝓝 (coordinateSign (j + i) * c)) (finsum_eq_mul fun s => ?_)))
  · filter_upwards [hforms] with r h
    rw [h.2.1]
    have h1 := integral_splitSigns hk (o := o) (x := Sum.rec (fun _ => x k) fun j => x j)
      (joinAt_eq_self x) ((Ψ.comap (sliceForm (W.endAt k).map (ε k * (2 * r + 3)))).wedge Ω)
    exact (integral_mono ((hsh r).withLimits_eq _) _ _).trans h1
  · rw [if_neg (by norm_num [hk])]
    exact term_eq_swap (integral_splitSigns hk (joinAt_eq_update _ x) Ω) (integral_swapSigns hcyl Ψ)
      (fun h => ha.eq_of_integral_ne_zero (hW.of_le (by push_cast; linarith)) h) fun h =>
        ha₀.eq_of_integral_ne_zero ((hW.cylinder k).of_le (by push_cast; linarith)) h

/-- **Products with forms on the late slices of an end.**  Their integrals tend to the integrals of
`Ω` over the solutions with all limits at this end, on which the matrix of the form acts. -/
theorem IsCoherent.tendsto_integral_wedge (hW : W.IsRegularUpTo P (i + j : ℕ)) (hij : i + j ≤ 7) :
    Tendsto (fun t : ℝ => W.integral (o x) (Ω.wedge
      (Ψ.comap (sliceForm (W.endAt k).map (ε k * t))))) atTop
        (𝓝 (coordinateSign (i + j) * coordinateSign i * coordinateSign j *
          ((if ε k = 1 then (-1) ^ (i * j) else 1) * W.act r d k (SliceDatum.integral (o₀ k) Ψ)
            (fun y => W.integral (o y) Ω) x))) := by
  obtain ⟨R, hP, hR⟩ := (hW.isCylindrical.eventually.and (eventually_ge_atTop 0)).exists
  have h1 := W.isShift_late hR
  have hP' := hP.late hR
  have hW' := hW.of_withLimits (fun x => ⟨x, h1.withLimits_eq x⟩) hP'.isCylindrical
    fun k => ⟨k, rfl⟩
  have hΩ' := hΩ.mono (solutions_subset fun x => ⟨x, h1.withLimits_eq x⟩)
  have h2 (y) {m : ℕ} (Φ : SectionForm M FormSpace m) :
      (W.late hR).integral (P := P) (h1.signs o y) Φ = W.integral (o y) Φ :=
    integral_mono (h1.withLimits_eq y) _ _
  have h3 : Tendsto (fun t : ℝ => W.integral (o x) (Ω.wedge
      (Ψ.comap (sliceForm (W.endAt k).map (ε k * t + ε k * R))))) atTop
        (𝓝 (coordinateSign (i + j) * coordinateSign i * coordinateSign j *
          ((if ε k = 1 then (-1) ^ (i * j) else 1) * W.act r d k (SliceDatum.integral (o₀ k) Ψ)
            (fun y => W.integral (o y) Ω) x))) := by
    have h3 : (W.late hR).act r d k = W.act r d k := rfl
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hk | hk
    · have h4 := tendsto_outgoing hΩ' hΨ hΨb hΨb' hs hs' (ho.late hR) ho₀ (h1.exists_time_pos hM) hE
        hE' x hP' hW' hij hk
      simp only [h2, h3] at h4
      refine h4.trans_eq (congrArg 𝓝 ?_)
      rw [if_pos hk]
      ring
    · have h4 := (tendsto_incoming hΩ' hΨ hΨb hΨb' hs hs' (ho.late hR) ho₀ (h1.exists_time_pos hM)
        hE hE' x hP' (add_comm i j ▸ hW') (add_comm i j ▸ hij) hk).const_mul ((-1) ^ (i * j))
      simp only [h2, h3] at h4
      refine (h4.congr fun t => (integral_wedge_comm _ _ _).symm).trans_eq (congrArg 𝓝 ?_)
      have h5 : (-1 : ℂ) ^ (i * j) * (-1) ^ (i * j) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      rw [if_neg (by norm_num [hk]), add_comm j i]
      linear_combination (coordinateSign (i + j) * coordinateSign i * coordinateSign j * W.act r d k
        (SliceDatum.integral (o₀ k) Ψ) (fun y => W.integral (o y) Ω) x) * h5
  refine (h3.comp (tendsto_atTop_add_const_right atTop (-R) tendsto_id)).congr fun t => ?_
  have h4 : ε k * (t + -R) + ε k * R = ε k * t := by ring
  exact congrArg (fun t => W.integral (o x) (Ω.wedge (Ψ.comap (sliceForm (W.endAt k).map t)))) h4

end Limits

/-- **Products with forms on the late slices of the ends** have limits. -/
theorem IsCounted.hasLimits [Fintype κ] {m : ℕ} {n : ∀ k, (N k).CriticalClass →
    (N k).CriticalClass → ℂ} (h : W.IsCounted P m r d o₀ o) (hN : ∀ k, (N k).IsCounted (o₀ k) (n k))
    (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3) (hm : m ≤ 7) : W.HasLimits P m r d o₀ o := by
  intro i j hij
  have h0 (i : ℕ) : (coordinateSign i : ℂ) ≠ 0 := Int.cast_ne_zero.2 fun h => by
    simpa [h] using coordinateSign_mul_self i
  refine ⟨_, mul_ne_zero (mul_ne_zero (h0 (i + j)) (h0 i)) (h0 j), fun hΩ k Ψ Ψ' hΨ hΨb hΨb' x =>
    h.isCoherent.tendsto_integral_wedge hΩ hΨ hΨb hΨb' h.isSmoothTerm (hN k).isSmoothTerm
      (fun x => ?_) h.exists_time_pos hE hE' x (h.isRegularUpTo.of_le (by exact_mod_cast hij))
        (hij.trans hm)⟩
  have h1 : limits (x (.inl 0)) (x (.inr 0)) = x := funext fun i => by
    rcases i with i | i <;> rw [Subsingleton.elim i 0] <;> rfl
  exact h1 ▸ (hN k).isInvariant _ _

end Ends

end QuaternionBundle

end FurtherProofs.InstantonKnot
