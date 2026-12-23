/-
The numbers of closed four-manifolds which consist of two bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.EndMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Losses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Order
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Parts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ClosedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SolutionNumbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.NeckNumbers

/-!
# Numbers of closed manifolds which consist of two bordisms

A closed four-manifold consists of a bordism without incoming ends and one without outgoing ends,
with long necks between them.  The limits of its numbers are sums over the generators on the necks.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.isRegularUpTo_late`: ends which begin later.
* `FurtherProofs.InstantonKnot.Bordism.exists_tendsto_numbers`: the limits.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Module MeasureTheory InstantonFloer.Admissible
open FurtherProofs.InstantonKnot.LongNeck (allLimits)
open FurtherProofs.PropertyP (FormSpace IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Actions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {η κ : Type*}
  {K : η → FloerSlice} {N : κ → FloerSlice} {ε : η ⊕ κ → ℝ}

private theorem update_allLimits [DecidableEq η] {_ : DecidableEq (η ⊕ κ)}
    (v : ∀ k, (K k).Generator) (x : ∀ k, (N k).datum.CriticalClass) (k : η) (s : (K k).Generator) :
    update (allLimits (fun k => (K k).classEquiv.symm (v k)) x) (.inl k)
        ((K k).classEquiv.symm s : (K k).datum.CriticalClass) =
      allLimits (fun j => (K j).classEquiv.symm (update v k s j)) x := by
  funext e
  rcases e with j | j
  · by_cases hj : j = k
    · subst hj
      exact (update_self ..).trans (congrArg (K j).classEquiv.symm (update_self j s v).symm)
    · exact (update_of_ne (by simpa using hj) _ _).trans
        (congrArg (K j).classEquiv.symm (update_of_ne hj s v).symm)
  · exact update_of_ne (by simp) _ _

/-- **Matrices of even degree** on the chains of the necks act on the numbers of solutions. -/
private theorem act_allLimits [DecidableEq η]
    (W : F.Ends (Sum.elim (fun k => (K k).datum) fun k => (N k).datum) ε) (r : η ⊕ κ → ℕ) (k : η)
    {A : Matrix (K k).Generator (K k).Generator ℂ}
    (hA : ∀ s t, A s t ≠ 0 → (K k).parity t = (K k).parity s)
    {B : (K k).datum.CriticalClass → (K k).datum.CriticalClass → ℂ}
    (hB : ∀ s t, A ((K k).classEquiv s) ((K k).classEquiv t) = B s t)
    (φ : (∀ e, (Sum.elim (fun k => (K k).datum) (fun k => (N k).datum) e).CriticalClass) → ℂ)
    (v : ∀ k, (K k).Generator) (x : ∀ k, (N k).datum.CriticalClass) :
    W.act r (Sum.rec (fun k => (K k).degree) fun k => (N k).degree) (.inl k) B φ
        (allLimits (fun k => (K k).classEquiv.symm (v k)) x) =
      ∑ s, (if ε (.inl k) = 1 then A s (v k) else A (v k) s) *
        φ (allLimits (fun j => (K j).classEquiv.symm (update v k s j)) x) := by
  obtain rfl : B = _ := (funext₂ hB).symm
  refine (W.act_eq_finsum r (fun s t => hA _ _) φ _).trans ?_
  refine (finsum_comp_equiv (K k).classEquiv.symm).symm.trans
    ((finsum_eq_sum_of_fintype _).trans (Finset.sum_congr rfl fun s _ => ?_))
  exact congrArg₂ (· * ·) (if_congr Iff.rfl (congrArg₂ A ((K k).classEquiv.apply_symm_apply _)
    ((K k).classEquiv.apply_symm_apply _)) (congrArg₂ A ((K k).classEquiv.apply_symm_apply _)
      ((K k).classEquiv.apply_symm_apply _))) (congrArg φ (update_allLimits v x k s))

end Actions

/-- Signs which depend on the degrees of the limits are the same for all terms. -/
private theorem tendsto_units_sum {ι V U : Type*} [Fintype V] (e : V ≃ U) {l : Filter ι}
    {p : ι → ℝ} {χ : ι → ℤˣ} {σ : ℤˣ} {c : ℂ} {τ : U → ℤˣ} {f : U → ℂ} {g : V → ℂ}
    (hfg : ∀ v, f (e v) = g v) (hτ : ∀ v, g v ≠ 0 → τ (e v) = σ)
    (h : Tendsto (fun i => ((χ i : ℤ) * p i : ℂ)) l (𝓝 (c * ∑ᶠ u, (τ u : ℤ) * f u))) :
    Tendsto (fun i => (((χ i * σ : ℤˣ) : ℤ) * p i : ℂ)) l (𝓝 (c * ∑ v, g v)) := by
  have h1 : ∑ᶠ u, (τ u : ℤ) * f u = (σ : ℤ) * ∑ v, g v := by
    rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hfg]
    by_cases hv : g v = 0
    · rw [hv, mul_zero, mul_zero]
    · rw [hτ v hv]
  have h2 : ((σ : ℤ) : ℂ) * (σ : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
  have h3 := h.const_mul ((σ : ℤ) : ℂ)
  rw [h1] at h3
  convert h3 using 2 with i
  · push_cast
    ring
  · linear_combination -(c * ∑ v, g v) * h2

namespace Bordism

section Half

variable {ι κ η : Type} [Finite η] {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'}
  {m : X.Model} {K : η → SliceDatum (𝓡 3)} {ε : η → ℝ} {W : m.bundle.Ends K ε} {e : η ≃ ι ⊕ κ}
  (hW : W.IsReindexed m.ends e) {a : ℝ} {ha : 0 ≤ a} {P : Perturbation m.bundle}

include hW in
/-- **Each part of a bordism** has points on the later ends. -/
theorem exists_late_time_pos (U : Set X.Space) (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ y ∈ U, 0 < (W.late ha).time y :=
  (W.isShift_late ha).exists_time_pos (fun _ hU hne => hW.time_eq ▸ m.exists_time_pos hU hne) U hU
    hne

include hW in
/-- **Regular equations**, if the ends are in another order and begin later. -/
theorem isRegularUpTo_late {d : ℤ} (hP : m.ends.IsRegularUpTo P d)
    (hc : (P.family Unit).IsCylindrical (W.late ha)) : (W.late ha).IsRegularUpTo P d where
  isMorse k := hW.slice_eq k ▸ hP.isMorse (e k)
  isCylindrical := hc
  isRegularTo x := by
    rw [(W.isShift_late ha).withLimits_eq x, hW.withLimits_eq (hW.heq_limits x)]
    exact hP.isRegularTo _
  isRegularTo_perturbation k := hW.slice_eq k ▸ hP.isRegularTo_perturbation (e k)

/-- The integral of the constant one is the number of solutions. -/
private theorem integral_one_late (hP : (W.late ha).IsRegularUpTo P 4) (hs : P.IsSmoothTerm)
    {o : ∀ x, (P.family Unit).Signs (m.ends.withLimits x)} (ho : ∀ x, (o x).IsInvariant)
    {x : ∀ i, (N i).Generator} {y : ∀ k, (N' k).Generator} {z : ∀ k, (K k).CriticalClass}
    (hz : ∀ k, HEq (z k) (limits x y (e k))) :
    (W.late ha).integral ((W.isShift_late ha).signs (hW.signs o) z) (fun _ =>
      AlternatingMap.constOfIsEmpty ℝ (X.Space → FormSpace) (Fin 0) (1 : ℝ)) =
        entries o P.problem univ x y := by
  refine ((hP.mono (by norm_num)).integral_one hs (by simp) (exists_late_time_pos hW)
    fun g z z' hz hz' => ho _ g ⟨z.1, _⟩ ⟨z'.1, _⟩ hz hz').trans (congrArg Int.cast ?_)
  have h1 := ((W.isShift_late ha).number_signs (C := fun _ _ => ()) (U := univ)).trans
    (hW.number_signs (o := o) (c := fun _ _ => ()) (U := univ) hz)
  simp only [mem_univ, and_true] at h1
  simpa only [entries, mem_univ, and_true] using h1

/-- The degree of the numbers of solutions if there are no outgoing ends. -/
private theorem exists_sum_degrees_eq [Fintype ι] [IsEmpty κ]
    (hP : (P.family Unit).IsCylindrical m.ends)
    (o : ∀ x, (P.family Unit).Signs (m.ends.withLimits x)) :
    ∃ c : ZMod 2, ∀ x y, entries o P.problem univ x y ≠ 0 →
      ∑ i, degrees x i = c := by
  let _ : Fintype κ := .ofIsEmpty
  obtain ⟨c, hc⟩ := m.ends.exists_hasParity_sum (fun e => (Sum.elim N N' e).isRegular)
    (d := fun e => (Sum.elim N N' e).degree) (fun e => (Sum.elim N N' e).intCast_hessianFlow)
    hP.isAdapted hP.posDef
  refine ⟨-c, fun x y h => ?_⟩
  have h1 := hc.eq_of_number_ne_zero (fun z hz => hz.1) (Int.cast_ne_zero.1 h)
  have h2 := Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) => congrFun (degree_limits x y) e
  simp only [h2, Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] at h1
  exact eq_neg_of_add_eq_zero_right
    (h1.trans ((Nat.cast_add _ _).trans (CharTwo.add_self_eq_zero _)))

end Half

variable {η ι₀ κ₀ : Type} [Fintype η] [DecidableEq η] [IsEmpty ι₀] [IsEmpty κ₀] {K : η → FloerSlice}
  {N : ι₀ → FloerSlice} {N' : κ₀ → FloerSlice} {L : Bordism N K} {R : Bordism K N'} {m : L.Model}
  {m' : R.Model} {W : m.bundle.Ends (Sum.elim (fun k => (K k).datum) fun i => (N i).datum)
    (Sum.elim (fun _ => 1) fun _ => -1)}
  {W' : m'.bundle.Ends (Sum.elim (fun k => (K k).datum) fun i => (N' i).datum)
    (Sum.elim (fun _ => -1) fun _ => 1)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {ι : Type*}
  {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [I.Boundaryless] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {ρ : ι → ℝ} {s : L.Space → ℝ}
  {s' : R.Space → ℝ} {X : ∀ i, LongNeck m.frame s m'.frame s' (T i) (ρ i)}
  {V : ∀ i, (F i).Ends (Sum.elim (fun i => (N i).datum) fun i => (N' i).datum)
    (Sum.elim (fun _ => -1) fun _ => 1)} {a : ℝ} {ha : 0 ≤ a} {P : Perturbation m.bundle}
  {P' : Perturbation m'.bundle} {Q : ∀ i, Perturbation (F i)}

set_option maxHeartbeats 4000000 in
/-- **The numbers of a point and of two surfaces** on closed manifolds which consist of two bordisms
with longer and longer necks between them. -/
theorem exists_tendsto_numbers [l.IsCountablyGenerated] [l.NeBot]
    (hW : W.IsReindexed m.ends (Equiv.sumComm η ι₀))
    (hW' : W'.IsReindexed m'.ends (Equiv.refl (η ⊕ κ₀)))
    (h : LongNeck.IsStretching l X (W.late ha) (W'.late ha) V (P.family Unit) (P'.family Unit)
      (fun i => (Q i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hP : m.ends.IsRegularUpTo P 4) (hP' : m'.ends.IsRegularUpTo P' 4) (hs : P.IsSmoothTerm)
    (hs' : P'.IsSmoothTerm) (hE : finrank ℝ E = 4)
    (hM : ∀ i, ∃ A, (F i).IsConnection A ∧ (Q i).problem.HasDimension ((), A) 4)
    {o₀ : ∀ N : FloerSlice, N.datum.Signs} (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
    (hS : ∀ N : FloerSlice, ∃ η d τ, N.HasOfficialSigns η d (o₀ N) ∧
      Official.IsCarried N.orientation d τ) {r₀ : ι₀ → ℕ} {r : η → ℕ} {r₀' : κ₀ → ℕ}
    {o : ∀ x, (P.family Unit).Signs (m.ends.withLimits x)}
    {o' : ∀ x, (P'.family Unit).Signs (m'.ends.withLimits x)}
    (ho : IsCoherent o₀ r₀ r (P.family Unit) o) (ho' : IsCoherent o₀ r r₀' (P'.family Unit) o')
    {p q : ι → ℝ} {β : ∀ i, M i → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ}
    (hQ : ∀ i, (Q i).IsSmoothTerm) (hQp : ∀ i, ((Q i).family Unit).IsProperAt ())
    (hQc : ∀ i, ((Q i).family Unit).IsCylindrical (V i))
    (hpq : ∀ i, (Q i).HasNumbers (β i) (p i) (q i)) (k : η) {θ : (K k).Space → ℂ}
    (hθ : IsCircleMap θ) (hβ : ∀ a₁, ∀ᶠ i in l, (X i).IsNeckSurface (W.late ha) a₁ (k := k)
      (fun y : (K k).datum.Slice =>
        dualForm ((K k).datum.frame.formComponents (angularForm (𝓡 3) θ) y)) (β i))
    (x : ∀ i, (N i).Generator) (y : ∀ i, (N' i).Generator) :
    ∃ χ : ι → ℤˣ,
      Tendsto (fun i => ((χ i : ℤ) * p i : ℂ)) l (𝓝 (
        Nat.card ((η → ℤˣ) ⧸ (W.late ha).neckSigns (W'.late ha)) * ∑ u : ∀ k, (K k).Generator,
          (∑ s, (K k).pointMatrix s (u k) * entries o P.problem univ x (update u k s)) *
            entries o' P'.problem univ u y)) ∧
      Tendsto (fun i => ((χ i : ℤ) * q i : ℂ)) l (𝓝 (
        Nat.card ((η → ℤˣ) ⧸ (W.late ha).neckSigns (W'.late ha)) * ∑ u : ∀ k, (K k).Generator,
          (∑ s, (K k).surfaceMatrix θ s (u k) * entries o P.problem univ x (update u k s)) *
            ∑ s, (K k).surfaceMatrix θ (u k) s * entries o' P'.problem univ (update u k s) y)) := by
  have hPL := isRegularUpTo_late hW (ha := ha) hP h.isCylindrical_left
  have hPR := isRegularUpTo_late hW' (ha := ha) hP' h.isCylindrical_right
  have hoL := (hW.isCoherent (r' := fun e => Sum.elim r₀ r (Equiv.sumComm η ι₀ e))
    (d' := Sum.rec (fun k => (K k).degree) fun i => (N i).degree)
    (o₀' := Sum.rec (fun k => o₀ (K k)) fun i => o₀ (N i)) (fun _ => rfl)
    (by rintro (k | k) <;> rfl) (by rintro (k | k) <;> rfl) ho).late ha
  have hoR := (hW'.isCoherent (r' := Sum.elim r r₀')
    (d' := Sum.rec (fun k => (K k).degree) fun i => (N' i).degree)
    (o₀' := Sum.rec (fun k => o₀ (K k)) fun i => o₀ (N' i)) (fun _ => rfl)
    (by rintro (k | k) <;> rfl) (by rintro (k | k) <;> rfl) ho').late ha
  have hU (o : ∀ i, ((Q i).family Unit).Signs univ) (ho : ∀ i, (o i).IsInvariant) :=
    h.exists_isGlued_of_isEmpty hQc hE (fun _ _ => Iff.rfl) hoL hoR o ho
  have h4 : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  have hinv (N : FloerSlice) (x) : (o₀ N x).IsInvariant := (ho₀ N).isCoherent.isInvariant x
  have h1 := h.exists_tendsto_numbers (K := fun k => (K k).datum)
    (x := fun i => (N i).classEquiv.symm (x i)) (y := fun i => (N' i).classEquiv.symm (y i))
    (𝒯 := range fun (τ : ZMod 2 → ℤˣ) u => τ (∑ k, (K k).degree (u k)))
    (exists_late_time_pos hW) (exists_late_time_pos hW') hE h4 h4 finrank_euclideanSpace_fin hPL hPR
    hs hs' hM hoL hoR (fun k => (K k).isSmoothTerm_term.perturbation _ _)
    (by rintro (k | k) <;> exact hinv _) (by rintro (k | k) <;> exact hinv _) (fun o ho => by
      obtain ⟨χ, τ, h2⟩ := hU o ho
      exact ⟨χ, _, ⟨τ, rfl⟩, fun B B' hB _ _ => h2 B B' hB⟩) hQ hQp hQc hpq k
    (isClosedBivector_angularForm (T := (K k).datum.frame) hθ.contMDiff hθ.norm_eq_one) hβ
  obtain ⟨χ, _, ⟨τ, rfl⟩, h2, h3⟩ := h1
  obtain ⟨c, hc⟩ := exists_sum_degrees_eq hP'.isCylindrical o'
  have hL (v : ∀ k, (K k).Generator) := integral_one_late hW hPL hs (fun x => ho.isInvariant x)
    (x := x) (y := v) (z := allLimits (fun k => (K k).classEquiv.symm (v k)) fun i =>
      (N i).classEquiv.symm (x i)) (by rintro (k | k) <;> rfl)
  have hR (v : ∀ k, (K k).Generator) := integral_one_late hW' hPR hs' (fun x => ho'.isInvariant x)
    (x := v) (y := y) (z := allLimits (fun k => (K k).classEquiv.symm (v k)) fun i =>
      (N' i).classEquiv.symm (y i)) (by rintro (k | k) <;> rfl)
  obtain ⟨_, _, _, hSk, hck⟩ := hS (K k)
  have hdeg (v : ∀ k, (K k).Generator) :
      ∑ k, (K k).degree ((K k).classEquiv.symm (v k)) = ∑ k, degrees v k :=
    Finset.sum_congr rfl fun k _ => congrArg (K k).parity ((K k).classEquiv.apply_symm_apply _)
  refine ⟨fun i => χ i * τ c, tendsto_units_sum (Equiv.piCongrRight fun k => (K k).classEquiv.symm)
    (fun v => ?_) (fun v hv => ?_) h2, tendsto_units_sum (Equiv.piCongrRight fun k =>
      (K k).classEquiv.symm) (fun v => ?_) (fun v hv => ?_) h3⟩
  · exact congrArg₂ (· * ·) ((act_allLimits _ _ k (fun _ _ =>
      FloerSlice.parity_of_pointMatrix_ne_zero) (hSk.pointMatrix_eq hck (hinv _)) _ v _).trans
        (Finset.sum_congr rfl fun s _ => congrArg₂ (· * ·) (if_pos rfl) (hL _))) (hR v)
  · exact congrArg τ ((hdeg v).trans (hc v y (right_ne_zero_of_mul hv)))
  · exact congrArg₂ (· * ·) ((act_allLimits _ _ k (fun _ _ =>
        FloerSlice.parity_of_surfaceMatrix_ne_zero) (hSk.surfaceMatrix_eq hck (hinv _) hθ) _ v
          _).trans (Finset.sum_congr rfl fun s _ => congrArg₂ (· * ·) (if_pos rfl) (hL _)))
      ((act_allLimits _ _ k (fun _ _ => FloerSlice.parity_of_surfaceMatrix_ne_zero)
        (hSk.surfaceMatrix_eq hck (hinv _) hθ) _ v _).trans (Finset.sum_congr rfl fun s _ =>
          congrArg₂ (· * ·) (if_neg (by norm_num)) (hR _)))
  · obtain ⟨s, -, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hv)
    have h6 := FloerSlice.parity_of_surfaceMatrix_ne_zero (left_ne_zero_of_mul h5)
    refine congrArg τ ((hdeg v).trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      (hc _ y (right_ne_zero_of_mul h5))))
    by_cases hj : j = k
    · subst hj
      exact h6.symm.trans (congrArg (K j).parity (update_self j s v).symm)
    · exact congrArg (K j).parity (update_of_ne hj s v).symm

end Bordism

end FurtherProofs.InstantonKnot
