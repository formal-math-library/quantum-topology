/-
Solutions of low energy over quotients by involutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.HasLowest
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.FamilyNumber
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Lowest
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Descent
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.MovedSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends

/-!
# Solutions of low energy over quotients by involutions

We consider families of equations over a four-orbifold with ends which is the quotient of a manifold
by an involution.  If the solutions of low energy over the manifold are known, then so are those
over the orbifold: there is one for each limit at a given end.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsInvolution.charge_comp_proj`: the charge over the
  manifold.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsBelow.exists_hasLowest`: the solutions of low
  energy.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsBelow.exists_perm_hasLowest`: for cobordisms
  with one solution from each class to itself over the manifold, those over the orbifold go from
  each class to its image under a permutation.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {s : Finset (Move I M)} {m : Move I M}
  {B : M → FormSpace}

/-- The charge over the manifold. -/
theorem OrbifoldSpace.IsInvolution.charge_comp_proj [Nonempty M]
    (hs : OrbifoldSpace.IsInvolution s m) (hB : F.IsConnection B) :
    F.onCover.charge (B ∘ proj) = F.charge B := by
  have h1 := T.setIntegral_comp_proj hs.isUniformized (g := F.chargeDensity B)
    (QuaternionBundle.continuous_chargeDensity hB).aestronglyMeasurable
  rw [setIntegral_univ, image_univ, (isOpenQuotientMap_proj I M).surjective.range_eq,
    setIntegral_univ, smul_eq_mul, hs.card_eq_two, Nat.cast_ofNat] at h1
  rw [InstantonKnot.QuaternionBundle.charge, QuaternionBundle.charge]
  simp only [QuaternionBundle.chargeDensity_proj (hB.1.isDiffAt _)]
  rw [h1, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ two_ne_zero, one_mul]

variable {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} [∀ k, CompactSpace (Cover J (N k).Slice)]
  {ε : κ → ℝ} {W : F.Ends N ε} {W' : F.onCover.Ends (fun k => (N k).onCover) ε}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [∀ k, CompactSpace (Cover J (N k).Slice)] in
/-- The energy for slices without perturbations. -/
private theorem limitEnergy_eq (hN : ∀ k, (N k).term = 0) (x : ∀ k, (N k).CriticalClass) (q : ℝ) :
    W.limitEnergy x q = Real.pi ^ 2 * q := by
  have h1 (k : κ) : (N k).value (x k) = 0 := congrFun (congrArg SliceTerm.function (hN k)) _
  simp [QuaternionBundle.Ends.limitEnergy, h1]

omit [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] in
/-- The energy over the manifold. -/
private theorem limitEnergy_onCover_eq (x : ∀ k, (N k).onCover.CriticalClass) (q : ℝ) :
    W'.limitEnergy x q = 2 * Real.pi ^ 2 * q := by
  have h1 (k : κ) : (N k).onCover.value (x k) = 0 := rfl
  simp [InstantonKnot.QuaternionBundle.Ends.limitEnergy, h1]

variable [T2Space M] [PreconnectedSpace (Cover I M)] [Nonempty κ]
  [∀ k, ConnectedSpace (Cover J (N k).Slice)] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Family F Λ} {Q : InstantonKnot.Family F.onCover Λ}

/-- **Solutions of low energy over a quotient by an involution.** -/
theorem QuaternionBundle.Ends.IsBelow.exists_hasLowest (h : W.IsBelow W')
    (hs : OrbifoldSpace.IsInvolution s m)
    (hF : F.IsMoving m) {s' : ∀ k, Finset (Move J (N k).Slice)} {m' : ∀ k, Move J (N k).Slice}
    (hs' : ∀ k, OrbifoldSpace.IsInvolution (s' k) (m' k))
    (hS : ∀ x, ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (∃ y ∈ C, 0 < W.time y) ∧
      ∀ y ∈ C, y ∈ singularSet I M ↔ x ∈ singularSet I M)
    (hN : ∀ k, (N k).term = 0) (hN' : ∀ k, (N k).onCover.term.IsRegular)
    (hPQ : (P.problem fun _ _ => ()).IsBelow (Q.problem fun _ _ => ()) s) (hP : P.IsAdapted W)
    (hQ : Q.IsAdapted W') {e : ℝ} {X' : Set (∀ k, (N k).onCover.CriticalClass)}
    (hX : W'.HasLowest (Q.problem fun _ _ => ()) e X') :
    ∃ X : Set (∀ k, (N k).CriticalClass), W.HasLowest (P.problem fun _ _ => ()) (e / 2) X ∧
      (∀ x ∈ X, (fun k => SliceDatum.coverClass (hN k) (x k)) ∈ X') ∧
      ∀ x : ∀ k, (N k).CriticalClass, (fun k => SliceDatum.coverClass (hN k) (x k)) ∈ X' →
        ∀ k, ∃! y, y ∈ X ∧ y k = x k ∧
          ∀ j, SliceDatum.coverClass (hN j) (x j) = SliceDatum.coverClass (hN j) (y j) := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have (k : κ) := (N k).connectedSpace_slice
  have : Nonempty M := ⟨(W.endAt k₀).map (0, Classical.arbitrary (N k₀).Slice)⟩
  have hr (k : κ) := SliceDatum.isRegular_of_onCover (hN k) (hN' k)
  -- solutions over the quotient are solutions over the manifold
  have key {x : ∀ k, (N k).CriticalClass} {z : Λ × (M → FormSpace)}
      (hz : z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x}) :
      (z.1, z.2 ∘ proj) ∈ (Q.problem fun _ _ => ()).solutions
        {z | z.2 ∈ W'.withLimits fun k => SliceDatum.coverClass (hN k) (x k)} ∧
      W'.limitEnergy (fun k => SliceDatum.coverClass (hN k) (x k)) (F.onCover.charge (z.2 ∘ proj)) =
        2 * W.limitEnergy x (F.charge z.2) := by
    refine ⟨⟨hPQ.isSolution_iff.2 hz.1, h.comp_proj_mem_withLimits hN hs.isUniformized hz.2⟩, ?_⟩
    rw [limitEnergy_eq hN, limitEnergy_onCover_eq, hs.charge_comp_proj hz.1.isField.1, mul_assoc]
  have hi (k : κ) (b) (hb : (N k).term.IsCritical b) :
      (N k).bundle.onCover.IsIrreducible (b ∘ proj) := by
    obtain ⟨C, hC⟩ := (hN' k).exists_hasGap ((SliceDatum.isCritical_comp_proj_iff (hN k)).2 hb)
    exact InstantonKnot.QuaternionBundle.HasGap.isIrreducible (F := (N k).onCover.bundle) hC
  -- two of them with one limit in common
  have key2 {x x' : ∀ k, (N k).CriticalClass} {z z' : Λ × (M → FormSpace)}
      (hz : z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x})
      (hz' : z' ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x'}) {k : κ}
      (hk : x k = x' k) (h' : F.onCover.IsGaugeEquivalent (z.2 ∘ proj) (z'.2 ∘ proj)) :
      F.IsGaugeEquivalent z.2 z'.2 :=
    h.isGaugeEquivalent hs.isUniformized hr hz.1.isField.1 hz.2
      (Family.IsAdapted.exists_isSolutionAfter hP hz.1.isField.1 hz.1.equation_eq_zero)
      hz'.1.isField.1 hz'.2
      (Family.IsAdapted.exists_isSolutionAfter hP hz'.1.isField.1 hz'.1.equation_eq_zero) hk (hi k)
      h'
  refine ⟨{x | ∃ z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x},
    W.limitEnergy x (F.charge z.2) ≤ e / 2}, ⟨fun {x z} hz he => ?_, fun hx => hx,
      fun {x z z'} hz hz' he he' => ?_⟩, ?_, ?_⟩
  · obtain ⟨hz', he'⟩ := key hz
    obtain ⟨-, h2, h3⟩ := hX.of_le hz' (by linarith)
    exact ⟨⟨z, hz, he⟩, by linarith, hPQ.isRegular hs.isUniformized hz.1.isField.1 h3⟩
  · obtain ⟨h1, h2⟩ := key hz
    obtain ⟨h1', h2'⟩ := key hz'
    obtain ⟨h3, h4⟩ := hX.eq h1 h1' (by linarith) (by linarith)
    exact ⟨h3, key2 hz hz' (k := k₀) rfl h4⟩
  · rintro x ⟨z, hz, he⟩
    obtain ⟨h1, h2⟩ := key hz
    exact (hX.of_le h1 (by linarith)).1
  intro x hx k
  obtain ⟨⟨l, A⟩, hA, he⟩ := hX.exists_le hx
  have hA' := hA.1.isField.1
  -- the involution
  have hm : (l, F.forms.along m A) ∈ (Q.problem fun _ _ => ()).solutions
      {z | z.2 ∈ W'.withLimits fun k => SliceDatum.coverClass (hN k) (x k)} :=
    ⟨hs.isSolution_along hPQ hA.1, hs.along_mem_withLimits h hN hA' hA.2⟩
  have hAm := (hX.eq hA hm he (by rwa [hs.charge_along hA'])).2
  obtain ⟨B, hB, hAB, y, hy, hyk⟩ := h.exists_isGaugeEquivalent_comp_proj hN hs hF hs' hS hN' hA'
    hA.2 (InstantonKnot.Family.IsAdapted.exists_isSolutionAfter hQ hA' hA.1.equation_eq_zero) hAm k
  have hBz : (l, B ∘ proj) ∈ (Q.problem fun _ _ => ()).solutions
      {z | z.2 ∈ W'.withLimits fun k => SliceDatum.coverClass (hN k) (x k)} := by
    obtain ⟨A₀, R, hA₀, hn, hc⟩ := hA.2
    exact ⟨InstantonKnot.Family.isSolution_of_isGaugeEquivalent
      (F.onCover.theory.isCondition_of_contDiff (contDiff_const (c := ()))) hA.1
        ⟨QuaternionBundle.isConnection_comp_proj_iff.2 hB.1, hB.2.imp fun C hC y => hC _⟩ hAB,
      A₀, R, hA₀, hn.of_isGaugeEquivalent hAB, hc⟩
  have hBs : (l, B) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits y} :=
    ⟨hPQ.isSolution_iff.1 hBz.1, hy⟩
  obtain ⟨h1, h2⟩ := key hBs
  have hxy := InstantonKnot.QuaternionBundle.Ends.eq_of_mem_withLimits hBz.2 h1.2
  have he' : W.limitEnergy y (F.charge B) ≤ e / 2 := by
    have h3 : F.onCover.charge (B ∘ proj) = F.onCover.charge A := by
      obtain ⟨u, hu, huA⟩ := hAB
      exact huA ▸ InstantonKnot.QuaternionBundle.charge_gaugeTransform hA' hu
    rw [← hxy, h3] at h2
    linarith
  refine ⟨y, ⟨⟨(l, B), hBs, he'⟩, hyk, congrFun hxy⟩, ?_⟩
  rintro y' ⟨⟨⟨l', B'⟩, hBs', he''⟩, hyk', hxy'⟩
  obtain ⟨h1', h2'⟩ := key hBs'
  have h4 := (hX.eq h1 (hxy ▸ (funext hxy' : _ = _) ▸ h1') (by linarith)
    (hxy ▸ (funext hxy' : _ = _) ▸ by linarith)).2
  have h5 := key2 hBs hBs' (hyk.trans hyk'.symm) h4
  refine (QuaternionBundle.Ends.eq_of_mem_withLimits (A := B') ?_ hBs'.2).symm
  obtain ⟨A₀, R, hA₀, hn, hc⟩ := hBs.2
  exact ⟨A₀, R, hA₀, hn.of_isGaugeEquivalent h5, hc⟩

/-- **Cobordisms over a quotient by an involution.**  If there is one solution of low energy from
each class to itself over the manifold, then those over the orbifold go from each class to its image
under a permutation. -/
theorem QuaternionBundle.Ends.IsBelow.exists_perm_hasLowest {N : SliceDatum J}
    [ConnectedSpace (Cover J N.Slice)] [CompactSpace (Cover J N.Slice)]
    {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}
    {W' : F.onCover.Ends (fun k => (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).onCover)
      (Sum.elim (fun _ => -1) fun _ => 1)} (h : W.IsBelow W')
    {W₁ : F.onCover.Cobordism (fun _ : Fin 1 => N.onCover) fun _ : Fin 1 => N.onCover}
    (hW : W₁.IsReindexed W' (Equiv.refl _)) (hs : OrbifoldSpace.IsInvolution s m)
    (hF : F.IsMoving m) {s' : Finset (Move J N.Slice)} {m' : Move J N.Slice}
    (hs' : OrbifoldSpace.IsInvolution s' m')
    (hS : ∀ x, ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (∃ y ∈ C, 0 < W.time y) ∧
      ∀ y ∈ C, y ∈ singularSet I M ↔ x ∈ singularSet I M)
    (hN : N.term = 0) (hN' : N.onCover.term.IsRegular)
    (hPQ : (P.problem fun _ _ => ()).IsBelow (Q.problem fun _ _ => ()) s) (hP : P.IsAdapted W)
    (hQ : Q.IsAdapted W₁) {e : ℝ} (hX : W₁.HasLowest (Q.problem fun _ _ => ()) e
      {x | ∃ t, x = InstantonKnot.SliceDatum.limits t t}) :
    ∃ σ : Equiv.Perm N.CriticalClass, W.HasLowest (P.problem fun _ _ => ()) (e / 2)
      {x | ∃ t, x = SliceDatum.limits t (σ t)} := by
  let N₂ : Fin 1 ⊕ Fin 1 → SliceDatum J := Sum.elim (fun _ => N) fun _ => N
  have hN₂ (k) : (N₂ k).term = 0 := by rcases k with k | k <;> exact hN
  have hN₂' (k) : (N₂ k).onCover.term.IsRegular := by rcases k with k | k <;> exact hN'
  have hc₂ (k : Fin 1 ⊕ Fin 1) : ConnectedSpace (Cover J (N₂ k).Slice) := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace (Cover J N.Slice))
  have hs₂ (k) : ∃ (s : Finset (Move J (N₂ k).Slice)) (m : Move J (N₂ k).Slice),
      OrbifoldSpace.IsInvolution s m := by
    rcases k with k | k <;> exact ⟨s', m', hs'⟩
  choose s₂ m₂ hs₂ using hs₂
  have hW' : W'.IsReindexed W₁ (Equiv.refl _) := ⟨fun k => (hW.slice_eq k).symm,
    fun k => (hW.sign_eq k).symm, hW.time_eq.symm, fun k => (hW.endAt_heq k).symm⟩
  have hX₂ := hX.of_isReindexed hW'
  obtain ⟨X, hX₃, h1, h2⟩ := h.exists_hasLowest hs hF hs₂ hS hN₂ hN₂' hPQ hP
    (hW'.elim (motive := fun W => Q.IsAdapted W) (hQ.imp fun _ h k => h k)) hX₂
  have h3 (x y : N.CriticalClass) :
      (fun k => SliceDatum.coverClass (hN₂ k) (SliceDatum.limits x y k)) ∈
        {x | hW'.limits x ∈ {x | ∃ t, x = InstantonKnot.SliceDatum.limits t t}} ↔
          SliceDatum.coverClass hN x = SliceDatum.coverClass hN y := by
    have h4 : hW'.limits (fun k => SliceDatum.coverClass (hN₂ k) (SliceDatum.limits x y k)) =
        InstantonKnot.SliceDatum.limits (SliceDatum.coverClass hN x)
          (SliceDatum.coverClass hN y) :=
      hW'.limits_eq fun k => by rcases k with k | k <;> exact .rfl
    rw [mem_ofPred_eq, h4]
    refine ⟨fun ⟨t, ht⟩ => (congrFun ht (.inl 0)).trans (congrFun ht (.inr 0)).symm, fun h => ?_⟩
    exact ⟨_, congrArg _ h.symm⟩
  have h4 (x : ∀ k, (N₂ k).CriticalClass) :
      x = SliceDatum.limits (N := N) (x (.inl 0)) (x (.inr 0)) := funext fun k => by
    rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0 <;> rfl
  have h5 {x y : N.CriticalClass} (hxy : SliceDatum.limits x y ∈ X) :
      SliceDatum.coverClass hN x = SliceDatum.coverClass hN y := (h3 x y).1 (h1 _ hxy)
  have h6 (x : N.CriticalClass) : ∃! y, SliceDatum.limits x y ∈ X := by
    obtain ⟨z, ⟨hz, hzx, -⟩, hu⟩ := h2 (SliceDatum.limits x x) ((h3 x x).2 rfl) (.inl 0)
    obtain rfl : z (.inl 0) = x := hzx
    refine ⟨z (.inr 0), h4 z ▸ hz, fun y hy => congrFun (hu _ ⟨hy, rfl, fun j => ?_⟩) (.inr 0)⟩
    rcases j with j | j
    exacts [rfl, h5 hy]
  have h7 (y : N.CriticalClass) : ∃! x, SliceDatum.limits x y ∈ X := by
    obtain ⟨z, ⟨hz, hzy, -⟩, hu⟩ := h2 (SliceDatum.limits y y) ((h3 y y).2 rfl) (.inr 0)
    obtain rfl : z (.inr 0) = y := hzy
    refine ⟨z (.inl 0), h4 z ▸ hz, fun x hx => congrFun (hu _ ⟨hx, rfl, fun j => ?_⟩) (.inl 0)⟩
    rcases j with j | j
    exacts [(h5 hx).symm, rfl]
  choose f hf hf' using h6
  have h8 : Function.Bijective f := ⟨fun x x' hx => (h7 (f x)).unique (hf x) (hx ▸ hf x'),
    fun y => (h7 y).exists.imp fun x hx => (hf' x y hx).symm⟩
  refine ⟨.ofBijective f h8, ?_⟩
  convert hX₃
  ext x
  refine ⟨fun ⟨t, ht⟩ => ht ▸ hf t, fun hx => ⟨x (.inl 0), ?_⟩⟩
  rw [h4 x] at hx
  exact (h4 x).trans (congrArg _ (hf' _ _ hx))

end FurtherProofs.Orbifold
