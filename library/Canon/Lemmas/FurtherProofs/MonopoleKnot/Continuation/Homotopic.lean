/-
Regular equations and homotopies of their continuation maps.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Equations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Homotopies

/-!
# Homotopic continuation maps

Small self-dual forms make an equation on a four-manifold with one incoming and one outgoing end
regular, so it has continuation maps.  Those of the equations on a path are homotopic, if all
equations near the path keep the allowed pairs.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_isMapOf`: regular equations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsMapOf.areHomotopic`: homotopies.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace CountedDatum.AreHomotopic

variable {N N' : CountedDatum} {E : Set (N.CriticalClass × N'.CriticalClass)}
  {f g h : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)}

protected theorem refl (E : Set (N.CriticalClass × N'.CriticalClass))
    (f : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)) : AreHomotopic E f f :=
  ⟨0, by simp, fun _ _ h => absurd rfl h⟩

protected theorem symm (hf : AreHomotopic E f g) : AreHomotopic E g f := by
  obtain ⟨k, hk, hE⟩ := hf
  refine ⟨-k, ?_, fun a b h => hE a b fun h0 => h (neg_eq_zero.2 h0)⟩
  rw [← neg_sub, hk, LinearMap.neg_comp, LinearMap.comp_neg, neg_add]

protected theorem trans (hf : AreHomotopic E f g) (hg : AreHomotopic E g h) :
    AreHomotopic E f h := by
  obtain ⟨k, hk, hE⟩ := hf
  obtain ⟨k', hk', hE'⟩ := hg
  refine ⟨k + k', ?_, fun a b h => ?_⟩
  · rw [← sub_add_sub_cancel' g f h, hk, hk', LinearMap.add_comp, LinearMap.comp_add]
    abel
  · by_contra hab
    exact h ((congrArg₂ (· + ·) (not_not.1 (mt (hE a b) hab)) (not_not.1 (mt (hE' a b) hab))).trans
      (add_zero 0))

protected theorem smul (hf : AreHomotopic E f g) (χ : ℤˣ) : AreHomotopic E (χ • f) (χ • g) := by
  obtain rfl | rfl := Int.units_eq_one_or χ
  · simpa using hf
  · obtain ⟨k, hk, hE⟩ := hf
    refine ⟨-k, ?_, fun a b h => hE a b fun h0 => h (neg_eq_zero.2 h0)⟩
    rw [← smul_sub, hk, Units.neg_smul, one_smul, LinearMap.neg_comp, LinearMap.comp_neg, neg_add]

end CountedDatum.AreHomotopic

namespace SpincBundle.Continuation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum}
  {W : S.Continuation N N'} {C : Set (N.CriticalClass × N'.CriticalClass)} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- A family keeps the allowed pairs if each of its equations does. -/
theorem Keeps.keepsAllowed {P : S.Family Λ} (h : ∀ l, W.Keeps C (P.equation l)) :
    P.KeepsAllowed W := by
  rintro l v x hv hx hs h0 (k | k)
  · exact h0 (.inl ()) neg_one_lt_zero
  · exact (h l).mem_allowed ⟨hv.isField, hv.equation_eq_zero, rfl⟩ hx hs
      (h0 (.inl ()) neg_one_lt_zero)

variable [SigmaCompactSpace M] [T2Space M] (hE : finrank ℝ E = 4) {K : Set M} (hK : IsCompact K)
  (hKU : ∀ U : Set M, IsClopen U → U.Nonempty → (U ∩ interior K).Nonempty)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x)
  {B : Set (M → PairSpace)} (hB : S.IsFormRange K B)

include hM in
/-- **The map of a regular family** is a continuation map of its equation. -/
theorem isMapOf_map [BoundarylessManifold I M] {P : S.Family Unit} (hP : P.IsOver W)
    (hA : P.KeepsAllowed W)
    (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 2)
    {Q : Equation T} {η : M → PairSpace} (hη : η ∈ B) (hQ : P.equation () = Q.add fun _ => η) :
    W.IsMapOf Q B (W.map hP.isCylindrical) :=
  ⟨P, ⟨hP.hasRegularEnds isRegular_slices hA
    (fun t U hU hne => W.isEndSystem.exists_lt_of_exists hU (hM U hU hne) t)
      (S.theory.isCondition_of_contDiff contDiff_const), isOpen_univ, (toFinite _).isCompact,
        fun x => (hr x).mono fun _ hz => hz.1, fun _ _ _ => by simp⟩, hP, ⟨η, hη, hQ⟩, rfl⟩

include hK hKU hM hB

/-- **Regular equations**: small self-dual forms make an equation regular. -/
theorem exists_isMapOf [BoundarylessManifold I M] {P : S.Family Unit} (hP : P.IsOver W)
    (hKP : ∀ m, Disjoint K (P.neckTerm m).support)
    (h : ∀ η ∈ B, W.Keeps C ((P.equation ()).add fun _ => η)) :
    ∃ f, W.IsMapOf (P.equation ()) B f := by
  obtain ⟨η, hη, hηK, hr⟩ := hP.hasNecks.exists_isForm isRegular_slices hM (f := fun _ => ())
    contDiff_const (fun _ _ _ => ⟨0, rfl⟩) (k := 2) hK hKP hKU
  have h1 : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨n, hn⟩ := (h1.eventually (hB.eventually_smul_mem hη hηK)).exists
  have h2 : (P.addForm (b := fun _ => (n + 1 : ℝ)⁻¹) contDiff_const hη).equation () =
      (P.equation ()).add fun _ => (n + 1 : ℝ)⁻¹ • η :=
    (Equation.mk.injEq ..).mpr ⟨rfl, funext₂ fun v x => P.addForm_term _ hη () v x⟩
  have h3 : (P.addForm (b := fun _ => (n + 1 : ℝ)⁻¹) contDiff_const hη).IsOver W :=
    ⟨hP.posDef, hP.exists_endTerm, hP.isInner, hP.disjoint⟩
  exact ⟨_, isMapOf_map hM h3 (Keeps.keepsAllowed (C := C) fun _ => h2 ▸ h _ hn) (hr n) hn h2⟩

include hE in
/-- **Homotopies**: the continuation maps of the equations of a family for two parameters are
homotopic if all equations near the segment between them keep the allowed pairs. -/
theorem IsMapOf.areHomotopic [I.Boundaryless] {P : S.Family Λ} (hP : P.HasNecks W)
    (hKP : ∀ m, Disjoint K (P.neckTerm m).support) {l l' : Λ}
    (h : ∀ z ∈ segment ℝ l l', ∀ η ∈ B,
      W.Keeps C ((P.equation z).add fun _ => (2 : ℝ) • η)) {f f'}
    (hf : W.IsMapOf (P.equation l) B f) (hf' : W.IsMapOf (P.equation l') B f') :
    CountedDatum.AreHomotopic C f f' := by
  obtain ⟨Q, hQ, -, ⟨η, hη, h0⟩, rfl⟩ := hf
  obtain ⟨Q', hQ', -, ⟨η', hη', h1⟩, rfl⟩ := hf'
  let R : S.Family (Λ × ℝ) := ((P.comp (f := Prod.fst) contDiff_fst).addForm (b := fun z => 1 - z.2)
    (contDiff_const.sub contDiff_snd) (hB.isForm hη)).addForm (b := fun z => z.2) contDiff_snd
      (hB.isForm hη')
  have hR : R.HasNecks W := ((hP.comp contDiff_fst).addForm _ _).addForm _ _
  have hRt (z : Λ × ℝ) (v : M → PairSpace) (x : M) :
      R.term z v x = P.term z.1 v x + (1 - z.2) • η x + z.2 • η' x :=
    (Family.addForm_term _ _ _ z v x).trans (congrArg (· + _) (Family.addForm_term _ _ _ z v x))
  have hR0 : R.AgreesAt (l, 0) Q () := ⟨(congrArg Equation.metric h0).symm, funext₂ fun v x => by
    refine Eq.trans ?_ (congrFun (congrFun (congrArg Equation.term h0) v) x).symm
    rw [hRt, sub_zero, one_smul, zero_smul, add_zero]
    rfl⟩
  have hR1 : R.AgreesAt (l', 1) Q' () := ⟨(congrArg Equation.metric h1).symm, funext₂ fun v x => by
    refine Eq.trans ?_ (congrFun (congrFun (congrArg Equation.term h1) v) x).symm
    rw [hRt, sub_self, one_smul, zero_smul, add_zero]
    rfl⟩
  have hkeep (z : Λ × ℝ) (hz : z ∈ segment ℝ (l, 0) (l', 1)) (ζ : M → PairSpace) (hζ : ζ ∈ B)
      (hζ' : S.IsForm ζ) : W.Keeps C (((R.comp (f := fun _ : Unit => z) contDiff_const).addForm
        (b := fun _ => 1) contDiff_const hζ').equation ()) := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have h2 := h _ ⟨a, b, ha, hb, hab, rfl⟩ _
      (hB.convex (hB.convex hη hη' ha hb hab) hζ one_half_pos.le one_half_pos.le (add_halves 1))
    refine (congrArg (W.Keeps C) ((Equation.mk.injEq ..).mpr ⟨rfl, funext₂ fun v x => ?_⟩)).mpr h2
    refine (Family.addForm_term _ _ _ () v x).trans
      ((congrArg (· + _) (hRt (a • (l, 0) + b • (l', 1)) v x)).trans ?_)
    have h3 : 1 - (a • (l, (0 : ℝ)) + b • (l', 1)).2 = a := by
      simpa using sub_eq_of_eq_add hab.symm
    have h4 : (a • (l, (0 : ℝ)) + b • (l', 1)).2 = b := by simp
    show _ = P.term _ v x +
      (2 : ℝ) • ((1 / 2 : ℝ) • (a • η x + b • η' x) + (1 / 2 : ℝ) • ζ x)
    rw [h3, h4, one_smul, ← smul_add (1 / 2 : ℝ), smul_smul, mul_one_div_cancel two_ne_zero,
      one_smul, add_assoc, add_assoc, add_assoc]
    rfl
  obtain ⟨k, hk, hkC⟩ := exists_map_sub_eq hE hM hR hK hKP hKU hQ.hasRegularEnds.toIsCylindrical
    hQ'.hasRegularEnds.toIsCylindrical hR0 hR1
    (fun x z hz L hL hF hi => hQ.isRegularTo x z ⟨hz.1, hz.2, by simp⟩ L hL hF
      (hi.trans zero_le_two))
    (fun x z hz L hL hF hi => hQ'.isRegularTo x z ⟨hz.1, hz.2, by simp⟩ L hL hF
      (hi.trans zero_le_two))
    (A := B) (fun ζ hζ hζK => hB.eventually_smul_mem hζ hζK)
    (fun z hz ζ hζ hζ' _ => Keeps.keepsAllowed fun _ => hkeep z hz ζ hζ hζ')
  refine ⟨k, hk, fun a b hab => ?_⟩
  obtain ⟨z, hz, ζ, hζ, hζ', -, v, hv, hs, hd⟩ := hkC a b hab
  exact (hkeep z hz ζ hζ hζ').mem hv hs hd

end SpincBundle.Continuation

end FurtherProofs.MonopoleKnot
