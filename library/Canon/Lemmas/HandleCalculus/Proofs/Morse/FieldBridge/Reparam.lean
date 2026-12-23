/-
A family of fields with the parameter varying from point to point.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Guard
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Connection
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.SweepBoxes
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A parameter varying in space

If the members of a family of fields are pseudo-gradients of one function and agree near its
critical points, then so is the field which at each point is the member of a parameter depending
smoothly on the point.  Where this parameter is constant along a segment of an orbit, the segment
is that of the member.  This is how the connections of one time are moved one at a time.

## Main definitions

* `HandleCalculus.Cerf.mixedField W τ`: the field with the parameter `τ p` at the point `p`.

## Main results

* `HandleCalculus.Cerf.isSmoothFieldFamily_mixedField`, `contMDiff_mixedField`;
* `HandleCalculus.Cerf.isPseudoGradient_mixedField`;
* `HandleCalculus.Cerf.exists_separating_bumps`: the parameters to move one segment at a time;
* `HandleCalculus.Cerf.mixedField_flow_eq`: segments on which the parameter is constant;
* `HandleCalculus.Cerf.IsOrderedFamily.exists_mixed`: an ordered family with the parameter varying
  in space is one.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition

/-- The field which at the point `p` is the member of the parameter `τ p`. -/
def mixedField {M E : Type*} (W : ℝ → M → E) (τ : M → ℝ) (p : M) : E := W (τ p) p

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {W : ℝ → M → EuclideanSpace ℝ (Fin 4)}

/-- A smoothly varying parameter gives a smooth family of sections. -/
theorem contMDiff_mixedField
    (hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4).tangent ∞
      fun q : ℝ × M => (⟨q.2, W q.1 q.2⟩ : TangentBundle (𝓡 4) M))
    {τ : P → M → ℝ} (hτ : ContMDiff (𝓘(ℝ, P).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : P × M => τ q.1 q.2) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 4)) (𝓡 4).tangent ∞
      fun q : P × M => (⟨q.2, mixedField W (τ q.1) q.2⟩ : TangentBundle (𝓡 4) M) :=
  hW.comp (hτ.prodMk contMDiff_snd)

/-- A smoothly varying parameter gives a smooth family of fields. -/
theorem isSmoothFieldFamily_mixedField
    (hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4).tangent ∞
      fun q : ℝ × M => (⟨q.2, W q.1 q.2⟩ : TangentBundle (𝓡 4) M))
    {τ : P → M → ℝ} (hτ : ContMDiff (𝓘(ℝ, P).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : P × M => τ q.1 q.2) :
    IsSmoothFieldFamily fun y => mixedField W (τ y) :=
  (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, P)) (I' := 𝓡 4) (M := P) (M' := M)
    (n := ∞)).comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, P) : P → Type _)).comp
      contMDiff_fst).prodMk (contMDiff_mixedField hW hτ))

/-- Members which are pseudo-gradients of one function give pseudo-gradients of it. -/
theorem isPseudoGradient_mixedField {g : M → ℝ}
    (hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4).tangent ∞
      fun q : ℝ × M => (⟨q.2, W q.1 q.2⟩ : TangentBundle (𝓡 4) M))
    (hpg : ∀ v, IsPseudoGradient g (W v)) {τ : M → ℝ}
    (hτ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ τ) :
    IsPseudoGradient g (mixedField W τ) :=
  ⟨hW.comp (hτ.prodMk contMDiff_id), fun p hp => (hpg _).eq_zero p hp,
    fun p hp => (hpg _).pos p hp⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
/-- A constant parameter gives back the member. -/
theorem mixedField_const (v : ℝ) : mixedField W (fun _ => v) = W v := rfl

/-- A segment on which the parameter is constant is a segment of the member. -/
theorem mixedField_flow_eq [T2Space M] {τ : M → ℝ} {φ ψ : ℝ → M → M} {v : ℝ}
    (hφ : IsFlowOf φ (W v)) (hψ : IsFlowOf ψ (mixedField W τ))
    (hs : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      fun x => (⟨x, mixedField W τ x⟩ : TangentBundle (𝓡 4) M)) {x : M} {t : ℝ}
    (h : ∀ s ∈ uIcc 0 t, τ (φ s x) = v) : ψ t x = φ t x :=
  flow_eq_of_segment hφ hψ hs fun s hs => by rw [mixedField, h s hs]

/-- Fields with one box agree on it. -/
theorem eqOn_of_isFlowBox {X Y : M → EuclideanSpace ℝ (Fin 4)} {φ ψ : ℝ → M → M}
    {d : ℂ × ℂ → M} (hφ : IsFlowOf φ X) (hψ : IsFlowOf ψ Y) (hd : IsFlowBox φ d)
    (hd' : IsFlowBox ψ d) : EqOn X Y (d '' boxDomain) := by
  rintro _ ⟨q, hq, rfl⟩
  have hc : Continuous fun t : ℝ => boxFlow t q := by
    simp only [boxFlow_apply]
    fun_prop
  have hev : (fun t => ψ t (d q)) =ᶠ[𝓝 0] fun t => φ t (d q) := by
    filter_upwards [hc.continuousAt.eventually
      (isOpen_boxDomain.mem_nhds (show boxFlow 0 q ∈ boxDomain by simpa using hq))] with t ht
    rw [hd.flow_eq q hq t ht, hd'.flow_eq q hq t ht]
  have h1 := DFunLike.congr_fun (hasMFDerivAt_unique (hφ.isIntegralCurve (d q) 0)
    ((hψ.isIntegralCurve (d q) 0).congr_of_eventuallyEq hev.symm)) (1 : ℝ)
  simp only [hφ.map_zero, hψ.map_zero] at h1
  change (1 : ℝ) • X (d q) = (1 : ℝ) • Y (d q) at h1
  simpa only [one_smul] using h1

/-- An ordered family with the parameter varying in space is an ordered family. -/
theorem IsOrderedFamily.exists_mixed [T2Space M] [CompactSpace M] {m : ℕ} {g : M → ℝ} {a b : ℝ}
    {ψ : ℝ → ℝ → M → M} {c : Fin m → ℂ × ℂ → M} (F : IsOrderedFamily g a b W ψ c)
    {τ : P → M → ℝ} (hτ : ContMDiff (𝓘(ℝ, P).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : P × M => τ q.1 q.2) :
    ∃ φ, IsOrderedFamily g a b (fun y => mixedField W (τ y)) φ c := by
  have hW := contMDiff_family_field F.smooth
  have hτy : ∀ y, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (τ y) := fun y =>
    hτ.comp ((contMDiff_const (c := y)).prodMk contMDiff_id)
  have hpg : ∀ y, IsPseudoGradient g (mixedField W (τ y)) := fun y =>
    isPseudoGradient_mixedField hW F.pseudo (hτy y)
  choose φ hφ using fun y => exists_isFlowOf (hpg y).contMDiff_field
  have hev : ∀ p, IsCriticalPoint (𝓡 4) g p →
      ∀ᶠ x in 𝓝 p, ∀ y, mixedField W (τ y) x = W 0 x :=
    fun p hp => (F.eventuallyEq p hp).mono fun x hx y => hx _
  have hlin : ∀ y p i, IsLinearZero (mixedField W (τ y)) p i ↔ IsLinearZero (W 0) p i := by
    refine fun y p i => ⟨fun h => ?_, fun h => ?_⟩
    · exact h.congr ((hev p ((hpg y).eq_zero_iff.1 h.field_eq_zero)).mono fun x hx => (hx y).symm)
    · exact h.congr ((hev p ((F.pseudo 0).eq_zero_iff.1 h.field_eq_zero)).mono
        fun x hx => hx y)
  obtain ⟨j, hj, hv⟩ := F.exists_index
  exact ⟨φ, F.isMorse, isSmoothFieldFamily_mixedField hW hτ, hφ, hpg,
    ⟨j, fun y q => (hlin y q.1 _).2 (hj 0 q), hv⟩,
    fun p hp => (hev p hp).mono fun x hx y => (hx y).trans (hx 0).symm,
    fun y i => isFlowBox_of_eqOn (F.isFlowBox 0 i) (F.isFlow 0) (hφ y) (hpg y).contMDiff_field
      fun x hx => eqOn_of_isFlowBox (F.isFlow _) (F.isFlow 0) (F.isFlowBox _ i) (F.isFlowBox 0 i)
        hx,
    F.disjoint, fun p => (hlin 0 p 2).trans (F.centre p)⟩

/-- Finitely many disjoint compact sets have functions each one near its own set and zero near
the others. -/
theorem exists_separating_bumps [T2Space M] [CompactSpace M] {ι : Type*}
    [Finite ι] [DecidableEq ι] {K : ι → Set M} (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ ρ : ι → M → ℝ, (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
      ∀ i, ∀ᶠ x in 𝓝ˢ (K i), ∀ j, ρ j x = if j = i then 1 else 0 := by
  choose f hf0 hf1 _ using fun j => exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4) (n := ⊤)
    (s := ⋃ i : {i // i ≠ j}, K i) (isClosed_iUnion_of_finite fun i => (hK i).isClosed)
    (hK j).isClosed (disjoint_iUnion_left.2 fun i => hd i.2)
  refine ⟨fun j => f j, fun j => (f j).contMDiff, fun i => eventually_all.2 fun j => ?_⟩
  rcases eq_or_ne j i with rfl | hne
  · simpa using hf1 j
  · refine ((hf0 j).filter_mono (nhdsSet_mono ?_)).mono fun x hx => by
      simpa [hne] using hx
    exact subset_iUnion (fun i : {i // i ≠ j} => K i) ⟨i, hne.symm⟩

end HandleCalculus.Cerf

end
