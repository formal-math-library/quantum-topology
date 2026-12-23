/-
The numbers of monopoles on composites of bordisms and between joined ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Agreement
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Homology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Stretching
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.TwistedModels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.CountedZero
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.NearRegular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.UnionNumber
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.EndLimits

/-!
# The map of a union

A bordism is composed of two parts along longer and longer necks.  Once the necks are long, the
monopoles of dimension zero on the union are counted by the pairs of monopoles on the parts with the
same limits on the neck.  So the sum of the signs over these pairs is a map of the union.

## Main definition

* `FurtherProofs.MonopoleKnot.Bordism.SignSystem.IsCoherent`: over each model, the signs belong to
  an orientation of all operators with limits at the ends

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.Structure.isMap_of_isStretching`: the map of a union
* `FurtherProofs.MonopoleKnot.Bordism.IsClosure.isMap_zero`: the map is zero if there is no
  critical point on the neck
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Module
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace Bordism

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {N : ∀ i, (Y i).FloerData}
  {N' : ∀ i, (Y' i).FloerData}

/-- The signs are **coherent**: over each model they come from one orientation of all operators with
limits at the ends. -/
def SignSystem.IsCoherent {X : Bordism Y Y'} (σ : X.SignSystem) : Prop :=
  ∀ {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData} {X₁ : Bordism Y Y'}
    {i : OpenPartialHomeomorph X₁.Space X.Space} (hi : X₁.IsDiffeomorphism X i)
    (M : X₁.Model N N'), ∃ (r : _) (d : _) (o₀ : _) (τ : M.ends.SignSystem r d o₀),
      ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
        {P : M.bundle.Family Λ} (hP : P.IsCylindrical M.ends) (x), τ.signs hP x = σ.sign hi M hP x

/-- Coherent signs do not depend on gauge transformations. -/
theorem SignSystem.IsCoherent.isInvariant {X : Bordism Y Y'} {σ : X.SignSystem} (h : σ.IsCoherent)
    {X₁ : Bordism Y Y'} {i : OpenPartialHomeomorph X₁.Space X.Space} (hi : X₁.IsDiffeomorphism X i)
    (M : X₁.Model N N') {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {P : M.bundle.Family Λ} (hP : P.IsCylindrical M.ends) (x) :
    (σ.sign hi M hP x).IsInvariant := by
  obtain ⟨r, d, o₀, τ, hτ⟩ := h hi M
  exact hτ hP x ▸ (τ.isCoherent hP).isInvariant x

/-- The identity of a bordism. -/
theorem isInnerDiffeomorphism_refl (X : Bordism Y Y') :
    X.IsInnerDiffeomorphism X (.refl X.Space) :=
  ⟨⟨(MetricFrame.isIdentification_refl_iff.2 rfl).isPositive, rfl, rfl,
    fun _ => ⟨0, le_rfl, fun _ _ => rfl⟩, fun _ => ⟨0, le_rfl, fun _ _ => rfl⟩⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **The map of a regular family** over a model of a structure. -/
theorem Structure.isMap_of_isEquiv {X : Bordism Y Y'} (σ : X.SignSystem) {S : X.Structure N N'}
    {M : X.Model N N'} (h : M.toStructure.IsEquiv S) {P : M.bundle.Family Unit}
    (hP : P.IsOver M.ends) (hr : P.IsRegularOver M.ends (fun _ _ => ()) univ 0) :
    S.IsMap σ (M.map (σ.sign X.isInnerDiffeomorphism_refl.toIsDiffeomorphism M hP.isCylindrical)) :=
  ⟨X, _, X.isInnerDiffeomorphism_refl, M, P, Structure.IsEquiv.agreesAlong (S := M.toStructure) h,
    hP, hr, rfl⟩

/-- **The signs of monopoles** on a twist of a model. -/
theorem Model.Twist.sgn_eq {X : Bordism Y Y'} {σ : X.SignSystem}
    (hσ : σ.AgreesAlong σ (.refl X.Space) 1) {M : X.Model N N'} {P : M.bundle.Family Unit}
    (hP : P.IsCylindrical M.ends) (t : M.Twist P) {x : ∀ k, (slices N N' k).CriticalClass}
    {z : Unit × (X.Space → PairSpace)} (hz : (t.family.problem fun _ _ => ()).IsSolution z)
    (hr : (t.family.problem fun _ _ => ()).IsRegular z)
    (hx : z.2 ∈ withLimits t.model.ends.toEnd x) :
    (σ.sign X.isInnerDiffeomorphism_refl.toIsDiffeomorphism M hP x).sgn
      (z.1, t.transport.carry z.2)
      ((P.problem fun _ _ => ()).linearization (z.1, t.transport.carry z.2)) =
    (σ.sign X.isInnerDiffeomorphism_refl.toIsDiffeomorphism t.model t.isOver.isCylindrical x).sgn z
      ((t.family.problem fun _ _ => ()).linearization z) := by
  have h1 := hσ X.isInnerDiffeomorphism_refl.toIsDiffeomorphism
    X.isInnerDiffeomorphism_refl.toIsDiffeomorphism M t.model t.isFlat
    (fun y => congrArg (· y) t.map_eq) hP t.isOver.isCylindrical t.carries x
  exact (h1.sgn_eq hz hr ⟨hz, hx⟩ ⟨(t.carries.transfer.isomorphism.isSolution_iff _ _).2 hz,
    (t.isFlat.carry_mem_withLimits_iff hz.isField.1).2 hx⟩).trans (one_mul _)

/-- **Nearly regular families** count the monopoles. -/
theorem Structure.exists_isMap_of_isRegular (N : ∀ i, (Y i).FloerData)
    (N' : ∀ i, (Y' i).FloerData) :
    ∃ D : ℤ, ∀ {X : Bordism Y Y'} {σ : X.SignSystem} (_ : σ.IsCoherent) {S : X.Structure N N'}
      {X₁ : Bordism Y Y'} {i : OpenPartialHomeomorph X₁.Space X.Space}
      (hi : X₁.IsInnerDiffeomorphism X i) {M : X₁.Model N N'} (_ : M.bundle.AgreesAlong S.bundle i)
      {P : M.bundle.Family Unit} (hP : P.IsOver M.ends)
      (_ : ∀ x, ∀ d ∈ Icc D 0, ∀ z ∈ (P.problem fun _ _ => ()).solutions
        (M.ends.ofDimension (P.problem fun _ _ => ()) x d), (P.problem fun _ _ => ()).IsRegular z),
        S.IsMap σ (M.map (σ.sign hi.toIsDiffeomorphism M hP.isCylindrical)) := by
  have hN (k) : (slices N N' k).IsRegular := by
    rcases k with k | k
    exacts [(N k).isRegular, (N' k).isRegular]
  choose B hB using fun k => (hN k).exists_isFlowBound
  refine ⟨-2 * ∑ k, (B k : ℤ), fun {X σ} hσ S X₁ i hi M hM P hP h => ?_⟩
  have h0 : -2 * ∑ k, (B k : ℤ) ≤ 0 := by
    have h : 0 ≤ ∑ k, (B k : ℤ) := Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
    linarith
  obtain ⟨P', hP', hr, h1⟩ := SpincBundle.Ends.exists_isRegularOver_number_eq (by simp) hN
    (Sum.rec (fun _ => rfl) fun _ => rfl) hB hP (fun t U => M.exists_lt_time t)
    (fun x d hd hd0 z hz => by
      obtain ⟨L, hL, -, h2⟩ := hz.2.2
      obtain ⟨L', hL', -, h3⟩ := (h x d ⟨hd, hd0.le⟩ z hz).hasDimension
      exact hd0.ne (h2.symm.trans ((hL.eq hL').symm ▸ h3))) fun x => h x 0 ⟨h0, le_rfl⟩
  obtain ⟨r, d, o₀, τ, hτ⟩ := hσ hi.toIsDiffeomorphism M
  have h2 {P : M.bundle.Family Unit} (hP : P.IsOver M.ends) (x y) :
      τ.number hP.isCylindrical univ (limits x y) =
        entries (σ.sign hi.toIsDiffeomorphism M hP.isCylindrical) (P.problem fun _ _ => ()) univ x
          y :=
    congrArg (fun o : P.Signs (withLimits M.ends.toEnd (limits x y)) =>
      (P.problem fun _ _ => ()).number {z | z.2 ∈ withLimits M.ends.toEnd (limits x y) ∧ z.1 ∈ univ}
        o.sgn) (hτ hP.isCylindrical _)
  exact ⟨X₁, i, hi, M, P', hM, hP', hr, congrArg mapOfMatrix (funext₂ fun x y =>
    (h2 hP x y).symm.trans ((h1 τ _).symm.trans (h2 hP' x y)))⟩

section Stretching

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*}
  [Fintype K] [Fintype κ] [Fintype κ'] {N₀ : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N₀ N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N₀ N₂) (Sum.elim ε' ε₂)}
  {P' : S'.Family Unit} {P'' : S''.Family Unit}
  {X : Bordism Y Y'} {σ : X.SignSystem} {S : X.Structure N N'} {X₁ : ℕ → Bordism Y Y'}
  {i : ∀ n, OpenPartialHomeomorph (X₁ n).Space X.Space} {M : ∀ n, (X₁ n).Model N N'} {r : ℕ → ℝ}
  {Z : ∀ n, LongNeck T' s T'' s' (M n).frame (r n)}
  {W : ∀ n, (M n).bundle.Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)}
  {P : ∀ n, (M n).bundle.Family (Unit × Unit)} {f : Fin m ⊕ Fin n → κ ⊕ κ'}
  {c : (∀ i, (N i).CriticalClass) → (∀ i, (N' i).CriticalClass) → ∀ k, (N₁ k).CriticalClass}
  {c' : (∀ i, (N i).CriticalClass) → (∀ i, (N' i).CriticalClass) → ∀ k, (N₂ k).CriticalClass}
  {γ : (∀ i, (N i).CriticalClass) → (∀ i, (N' i).CriticalClass) → Type*} [∀ x y, Fintype (γ x y)]
  {w : ∀ x y, γ x y → (Unit × (L → PairSpace)) × (Unit × (R → PairSpace))}
  {a : ∀ x y, γ x y → ℤ}

/-- **The map of a union.** -/
theorem Structure.isMap_of_isStretching (hσ : σ.IsCoherent)
    (hi : ∀ n, (X₁ n).IsInnerDiffeomorphism X (i n))
    (hM : ∀ n, (M n).bundle.AgreesAlong S.bundle (i n)) (hf : f.Bijective)
    (hW : ∀ n k, (M n).ends.toEnd k = (W n).toEnd (f k)) (hP : ∀ n, (P n).IsOver (W n))
    (hZ : IsStretching atTop Z W' W'' W P P' P'' (fun _ _ _ => ((), ())) (fun _ _ => ())
      fun _ _ => ()) (h' : P'.IsRegularOver W' (fun _ _ => ()) univ 0)
    (h'' : P''.IsRegularOver W'' (fun _ _ => ()) univ 0)
    (hc : ∀ x y k, HEq (limits x y k)
      ((fun | .inl k => c x y k | .inr k => c' x y k :
        ∀ k, (Sum.elim N₁ N₂ k).CriticalClass) (f k)))
    (hw : ∀ x y, IsPairSystem W' W'' (P'.problem fun _ _ => ()) (P''.problem fun _ _ => ()) univ
      univ (c x y) (c' x y) (w x y))
    (ha : ∀ x y j (v : ∀ n, (Unit × Unit) × ((X₁ n).Space → PairSpace)), (∀ᶠ n in atTop,
      v n ∈ ((P n).problem fun _ _ => ((), ())).solutions
        {w | w.2 ∈ withLimits (M n).ends.toEnd (limits x y)} ∧
          ((P n).problem fun _ _ => ((), ())).IsRegular (v n) ∧
            (M n).bundle.pairs.IsBounded (v n).2) →
      (∀ e > 0, ∀ᶠ n in atTop, (M n).bundle.IsWithin e (v n).2
        ((Z n).glue (w x y j).1.2 (w x y j).2.2)) →
      ∀ᶠ n in atTop, (σ.sign (hi n).toIsDiffeomorphism (M n)
        ((hP n).reorder hf (hW n)).isCylindrical (limits x y)).sgn (v n)
          (((P n).problem fun _ _ => ((), ())).linearization (v n)) = a x y j) :
    S.IsMap σ (mapOfMatrix fun x y => ∑ j, a x y j) := by
  have (i : Fin m) : Finite (N i).CriticalClass := (N i).isRegular.finite_criticalClass
  have (i : Fin n) : Finite (N' i).CriticalClass := (N' i).isRegular.finite_criticalClass
  obtain ⟨D, hD⟩ := Structure.exists_isMap_of_isRegular N N'
  let Q (n : ℕ) := (P n).comp (f := fun _ : Unit => ((), ())) contDiff_const
  have hQ (n : ℕ) : (Q n).AgreesAt () (P n) ((), ()) := (P n).agreesAt_comp _ ()
  have hQM (n : ℕ) : (Q n).IsOver (M n).ends := ((hP n).comp _).reorder hf (hW n)
  have h1 (n : ℕ) (x) :=
    hσ.isInvariant (hi n).toIsDiffeomorphism (M n) (hQM n).isCylindrical x
  have h7 (x : ∀ k, (slices N N' k).CriticalClass) (n v)
      (hv : ((), v) ∈ (Q n).solutions (withLimits (M n).ends.toEnd x))
      (hv' : (((), ()), v) ∈ (P n).solutions (withLimits (M n).ends.toEnd x)) {p q : ℕ} (L) :
      (σ.sign (hi n).toIsDiffeomorphism (M n) (hQM n).isCylindrical x).sign (p := p) (q := q)
        ⟨((), v), hv⟩ L = (σ.sign (hi n).toIsDiffeomorphism (M n)
          ((hP n).reorder hf (hW n)).isCylindrical x).sign ⟨(((), ()), v), hv'⟩ L := by
    obtain ⟨r, d, o₀, τ, hτ⟩ := hσ (hi n).toIsDiffeomorphism (M n)
    exact (congrArg (fun o : (Q n).Signs (withLimits (M n).ends.toEnd x) => o.sign ⟨((), v), hv⟩ L)
      (hτ (hQM n).isCylindrical x)).symm.trans ((τ.sign_eq _ _ (hQ n) x hv hv' L).trans
        (congrArg (fun o : (P n).Signs (withLimits (M n).ends.toEnd x) =>
          o.sign ⟨(((), ()), v), hv'⟩ L) (hτ ((hP n).reorder hf (hW n)).isCylindrical x)))
  have h2 (x y) := hZ.eventually_number_eq (by simp) h' h'' hQ (hw x y)
    (V := fun n => withLimits (M n).ends.toEnd (limits x y))
    (fun n => SpincBundle.withLimits_reorder hf (hW n) (hc x y)) (fun n => h1 n _)
    (fun n v hv hv' {_ _} => h7 _ n v hv hv') (ha x y)
  obtain ⟨n, h3, h4⟩ := ((hZ.eventually_isRegular_of_agreesAt (by simp) h' h'' hQ D).and
    (eventually_all.2 fun x => eventually_all.2 (h2 x))).exists
  have h5 := hD hσ (hi n) (hM n) (hQM n) fun x d hd z hz => by
    obtain ⟨y, hy⟩ := SpincBundle.exists_heq_limits hf (hW n) x
    rw [SpincBundle.Ends.ofDimension_reorder hf (hW n) _ d hy] at hz
    have h6 : (fun | .inl k => y (.inl k) | .inr k => y (.inr k)) = y :=
      funext (Sum.rec (fun _ => rfl) fun _ => rfl)
    exact h3 _ _ d hd z (h6.symm ▸ hz)
  exact (congrArg mapOfMatrix (funext₂ h4)) ▸ h5

end Stretching

/-- **A regular metric and perturbation** which are standard from the time three on. -/
theorem Model.exists_isRegularOver_lt {X : Bordism Y Y'} (M : X.Model N N') :
    ∃ P : M.bundle.Family Unit, P.metric () = 1 ∧ P.IsOver M.ends ∧
      P.IsRegularOver M.ends (fun _ _ => ()) univ 0 ∧
        (∀ m, ∃ k, P.neckTerm m = M.ends.endTerm k) ∧ ∀ x ∈ P.core, M.ends.time x < 3 := by
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := M.ends.exists_isRegularOver
    (Sum.rec (fun k => (N k).isRegular) fun k => (N' k).isRegular)
    (Sum.rec (fun _ => rfl) fun _ => rfl) (fun U => M.exists_lt_time 0) 0
  exact ⟨P, h1, h2, h3, h4, fun x hx => (h5 x hx).trans_lt (by norm_num)⟩

section Closure

variable {K : FramedSlice} {D D' : K.FloerData} {X : Bordism Y Y'}
  {L : Bordism (Fin.cons K Y) (Fin.cons K Y')} {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K}
  {j : OpenPartialHomeomorph L.Space X.Space} {j' : OpenPartialHomeomorph R.Space X.Space}
  (h : X.IsClosure L R j j') {S : X.Structure N N'}
  {S₁ : L.Structure (consData D N) (consData D' N')} {S₂ : R.Structure (fun _ => D') fun _ => D}
include h

/-- **There are no monopoles on a long neck without critical points.** -/
theorem IsClosure.isMap_zero {σ : X.SignSystem} (hσ : σ.IsCoherent)
    (hD : IsEmpty D.CriticalClass ∨ IsEmpty D'.CriticalClass) (hS : S.IsComposedOf S₁ S₂ j j') :
    S.IsMap σ 0 := by
  obtain ⟨M₁, g₁, hg₁⟩ := S₁.exists_model
  obtain ⟨M₂, g₂, hg₂⟩ := S₂.exists_model
  obtain ⟨⟨f₁, hf₁⟩, f₂, hf₂⟩ := hS
  have h1 := hg₁.trans hf₁
  have h2 := hg₂.trans hf₂
  rw [OpenPartialHomeomorph.refl_trans] at h1 h2
  obtain ⟨M₂, -, -, -, -, -, -, -, -, hS⟩ := h.exists_model (S := S) (M₁ := M₁) (M₂ := M₂)
    ⟨⟨_, h1⟩, _, h2⟩
  obtain ⟨P₁, -, h₁, hP₁, -, hc₁⟩ := M₁.exists_isRegularOver_lt
  obtain ⟨P₂, -, h₂, hP₂, -, hc₂⟩ := M₂.exists_isRegularOver_lt
  obtain ⟨W', hW', ht'⟩ := exists_ends_closure_left M₁
  obtain ⟨W'', hW'', ht''⟩ := exists_ends_closure_right M₂
  obtain ⟨s, s', X₁, i, Z₀, H⟩ := h.exists_isStretching
  obtain ⟨hi, M, Z, W, P, -, hM, hW, -, hP, hZ⟩ := H hW' ht' hW'' ht'' hS h₁ h₂ hc₁ hc₂
  have hf : Function.Bijective (Sum.inl : Fin m ⊕ Fin n → (Fin m ⊕ Fin n) ⊕ Empty) :=
    ⟨Sum.inl_injective, Sum.rec (fun k => ⟨k, rfl⟩) fun k => k.elim⟩
  have hb : Function.Bijective (Sum.elim (fun b => bif b then .inl 0 else .inr 0) Empty.elim :
    Bool ⊕ Empty → Fin 1 ⊕ Fin 1) := by decide
  have h3 := Structure.isMap_of_isStretching hσ hi hM hf (fun n k => (hW n k).symm) hP hZ
    (hP₁.reorder bijective_closureEnd hW' ht')
    (hP₂.reorder hb (Sum.rec hW'' fun k => k.elim) ht'') (c := limits) (c' := fun _ _ k => k.elim)
    (fun _ _ _ => .rfl) (γ := fun _ _ => Empty) (w := fun _ _ => Empty.elim)
    (a := fun _ _ => Empty.elim) (fun x y => ⟨fun j => j.elim, fun w hw => ?_⟩) fun _ _ j => j.elim
  · convert h3
    exact Finsupp.lhom_ext fun x c => by simp [mapOfMatrix]
  · obtain ⟨x, -, -, hx, -⟩ := hw.exists_limits
    rcases hD with hD | hD
    · exact hD.elim (hx false).exists_isRepresentedBy.choose
    · exact hD.elim (hx true).exists_isRepresentedBy.choose

end Closure

end Bordism

end FurtherProofs.MonopoleKnot
