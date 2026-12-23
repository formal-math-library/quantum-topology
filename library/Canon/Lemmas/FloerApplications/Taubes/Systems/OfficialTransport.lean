/-
Transport of framings whose ends are carried far out, by coherent signs of linear equations.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.CurveSigns
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NearIntegrals
import Canon.Lemmas.FloerApplications.Taubes.Gluing.SwitchedTransport
import Canon.Lemmas.FloerApplications.Taubes.Systems.EndSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.SwitchedSystems
import Canon.Lemmas.FloerApplications.Taubes.Systems.WeightedTransport

/-!
# Transport of framings of the ends by coherent signs

A framing of an operator on a punctured surface, followed by framings of the negative ends, is
transported to a framing of the complex linear part, followed by those of the positive ends, if the
framings of the ends are carried far out. We compare these framings by values at points with
framings by integrals. So the sign of the transport is the coherent sign of the linear equation with
an exponential weight, times the signs of the framings of the ends.

## Main result

* `FarFloer.Taubes.eventually_transportSign`: **the sign of the transport**.
-/

universe u

open Complex EmbeddedContact Filter Function Manifold MeasureTheory Set Topology
open FurtherProofs.InstantonKnot
open SingularInstanton (Border TransportSign isFraming_of_relSign_ne_zero relSign)
open scoped ComplexConjugate ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {G : v.Domain → ℝ}

section Append

variable [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)

/-- Borders of functions written one after the other. -/
theorem ValueBorder.weighted_append (b c : ValueBorder v.Domain) :
    (b.append c).weighted hX G = (b.weighted hX G).append (c.weighted hX G) := by
  have h1 : ((b.append c).weighted hX G).ψ =
      Fin.append (b.weighted hX G).ψ (c.weighted hX G).ψ := by
    let φ (w : v.Domain → ℂ) (z : v.Domain) : ℂ := Real.exp (G z) * w z
    exact funext (Fin.addCases (fun j => (congrArg φ (Fin.append_left b.unknown c.unknown j)).trans
      (Fin.append_left (b.weighted hX G).ψ (c.weighted hX G).ψ j).symm) fun j =>
        (congrArg φ (Fin.append_right b.unknown c.unknown j)).trans
          (Fin.append_right (b.weighted hX G).ψ (c.weighted hX G).ψ j).symm)
  have h2 : ((b.append c).weighted hX G).Q =
      fun f => Fin.append ((b.weighted hX G).Q f) ((c.weighted hX G).Q f) := by
    refine funext fun f => ?_
    let q (w : v.Domain → ℂ) := ∫ z : surface v, ⟪w z, Real.exp (-G z) * f z⟫
      ∂(surfaceMetric hX).volume
    exact funext (Fin.addCases (fun j => (congrArg q
      (Fin.append_left b.equation c.equation j)).trans
        (Fin.append_left ((b.weighted hX G).Q f) ((c.weighted hX G).Q f) j).symm) fun j =>
          (congrArg q (Fin.append_right b.equation c.equation j)).trans
            (Fin.append_right ((b.weighted hX G).Q f) ((c.weighted hX G).Q f) j).symm)
  have h3 : (0 : Matrix (Fin (b.n + c.n)) (Fin (b.m + c.m)) ℝ) = Matrix.of fun i j =>
      Fin.addCases (fun i => Fin.addCases ((0 : Matrix (Fin b.n) (Fin b.m) ℝ) i) 0 j)
        (fun i => Fin.addCases 0 ((0 : Matrix (Fin c.n) (Fin c.m) ℝ) i) j) i := by
    ext i j
    refine i.addCases (fun i => ?_) fun i => ?_ <;> refine j.addCases (fun j => ?_) fun j => ?_ <;>
      simp
  have key {m n : ℕ} {ψ ψ' : Fin m → v.Domain → ℂ} {Q Q' : (v.Domain → ℂ) → Fin n → ℝ}
      {M M' : Matrix (Fin n) (Fin m) ℝ} (h : ψ = ψ') (h' : Q = Q') (h'' : M = M') :
      (⟨m, n, ψ, Q, M⟩ : Border (v.Domain → ℂ) (v.Domain → ℂ)) = ⟨m, n, ψ', Q', M'⟩ := by
    rw [h, h', h'']
  exact key h1 h2 h3

/-- Borders of functions in a chain. -/
theorem ValueBorder.weighted_foldl {n : ℕ} (b : ValueBorder v.Domain)
    (f : Fin n → ValueBorder v.Domain) :
    ((List.finRange n).foldl (fun c k => c.append (f k)) b).weighted hX G =
      chain (b.weighted hX G) fun k => (f k).weighted hX G :=
  (List.foldl_hom _ fun c k => (ValueBorder.weighted_append hX c (f k)).symm).symm

omit [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- The functions of borders written one after the other. -/
theorem ValueBorder.forall_mem_foldl {n : ℕ} {S : Set (v.Domain → ℂ)} {b : ValueBorder v.Domain}
    {f : Fin n → ValueBorder v.Domain} (hb : ∀ g ∈ range b.unknown ∪ range b.equation, g ∈ S)
    (hf : ∀ k, ∀ g ∈ range (f k).unknown ∪ range (f k).equation, g ∈ S) :
    ∀ g ∈ range ((List.finRange n).foldl (fun c k => c.append (f k)) b).unknown ∪
      range ((List.finRange n).foldl (fun c k => c.append (f k)) b).equation, g ∈ S := by
  have h {m m' : ℕ} {x : Fin m → v.Domain → ℂ} {y : Fin m' → v.Domain → ℂ} (hx : ∀ i, x i ∈ S)
      (hy : ∀ i, y i ∈ S) : ∀ i, Fin.append x y i ∈ S :=
    Fin.addCases (fun i => by rw [Fin.append_left]; exact hx i)
      fun i => by rw [Fin.append_right]; exact hy i
  generalize List.finRange n = L
  induction L generalizing b with
  | nil => exact hb
  | cons k L ih =>
    refine ih (b := b.append (f k)) ?_
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact h (fun i => hb _ (.inl ⟨i, rfl⟩)) (fun i => hf k _ (.inl ⟨i, rfl⟩)) i
    · exact h (fun i => hb _ (.inr ⟨i, rfl⟩)) (fun i => hf k _ (.inr ⟨i, rfl⟩)) i

end Append

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]

/-- Functions that are carried far out into an end have compact support on the surface. -/
theorem ValueBorder.IsTest.eventually_carry {b : ValueBorder (ℝ × ℝ)} (hb : b.IsTest)
    {p : v.Domain} (hp : p ∈ v.punctures) : ∀ᶠ t : ℝ in atTop,
      ∀ f ∈ range (b.carry σ l p t).unknown ∪ range (b.carry σ l p t).equation,
        f ∈ surfaceTests v := by
  have hx : Tendsto (fun t : ℝ => (σ p : ℤ) * ((σ p : ℤ) * t)) atTop atTop := by
    refine tendsto_id.congr fun t => ?_
    rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul, id]
  have h1 (m : ℤ) {f : ℝ × ℝ → ℂ} (hf : f ∈ range b.unknown ∪ range b.equation) :
      ∀ᶠ t : ℝ in atTop, ((chartAt ℂ p).source.indicator fun z => conj (endTurn v p (σ p) m z) *
        f ((endCoordinate v p (σ p) z).re - (σ p : ℤ) * t, (endCoordinate v p (σ p) z).im)) ∈
          surfaceTests v := by
    obtain ⟨h1, h2, D, h3⟩ := hb f hf
    exact (isNearVector_carry hp m hx (F := fun s t => f (s, t)) ⟨h1, h2⟩ fun s t h =>
      h3 s t h.le).eventually_mem hx
  filter_upwards [eventually_all.2 fun i => h1 (l p) (.inl ⟨i, rfl⟩),
    eventually_all.2 fun i => h1 0 (.inr ⟨i, rfl⟩)] with t h2 h3
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact h2 i
  · have h4 := h3 i
    simp only [endTurn, Int.cast_zero, mul_zero, zero_mul, exp_zero, map_one, one_mul] at h4
    exact h4

variable {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {r δ : ℝ}
  (hX : IsSurfaceField v σ l X) (hG : IsHeight v σ (fun _ => -r) G) (hr : 0 < r) (hrδ : r < δ)
  (hT : IsSurfacePotential v σ l T A)
  (hA : ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ, IsNondegeneratePotential (fun t => A p t - c • .id ℝ ℂ) ∧
    IsNondegeneratePotential fun t => complexPart (A p t) - c • .id ℝ ℂ)
  {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} (hσ : AreLoopSigns σ₀ dg) {O : Type*} [LinearOrder O]
  {rk : v.Domain → O} {ν : SurfaceSystem v → ℤ} (hν : AreSurfaceSigns σ₀ dg hX rk ν)

section Side

variable {n : ℕ} {e : Fin n → v.Domain} {K : Fin n → Set v.Domain} {H : Fin n → v.Domain → ℝ}
  {R : ℝ} {μ : BorderFunction (testSpace hX).fields (testSpace hX).values}

include hT hA in
/-- The signs of a border at points and of a border of integrals. -/
private theorem AreNecks.eventually_hasSign_weighted (hN : AreNecks σ l X e K H R)
    {c : v.Domain → ℝ} {b₀ : ℝ} (hb₀ : b₀ = 0 ∨ b₀ = 1) (hc : ∀ p ∈ v.punctures, c p = 0 ∨ c p = 1)
    (hμ : Orients (deformedOperators T c hX hG) μ) {β : Border (v.Domain → ℂ) (v.Domain → ℂ)}
    {g : Fin n → Border CylinderField CylinderField} (h : AreFramings v σ X T A δ b₀ e β g)
    {b : ValueBorder v.Domain} (hb : ∀ f ∈ range b.unknown ∪ range b.equation, f ∈ surfaceTests v)
    (hbm : Even b.m) (hbf : (b.weighted hX G).IsFraming
      (surfaceOperator v X fun z => partlyComplex b₀ (T z)) (decayingSpace v σ δ)
        (decayingSpace v σ δ) univ) {b' : Fin n → ValueBorder (ℝ × ℝ)} (hb' : ∀ k, (b' k).IsTest)
    (hbm' : ∀ k, Even (b' k).m) (hbf' : ∀ k, ((b' k).weightedCylinder r).IsFraming
      (cylinderOperator (switchedPotential (A (e k)) fun t => complexPart (A (e k) t)))
        cylinderFields cylinderFields univ)
    {f : Fin n → ℝ → Border (v.Domain → ℂ) (v.Domain → ℂ)}
    (hf : ∀ k, IsNearEnd v (e k) (σ (e k)) (l (e k)) atTop (fun t => (σ (e k) : ℤ) * t) (f k) (g k))
    {B : ℝ → v.Domain → ℝ} (hB : AreSwitches v σ c e H b₀ atTop (fun t _ => t) B) :
    ∀ᶠ t in atTop, ∃ a, a * a = 1 ∧ (weightedSpaces hX hG hr hrδ).HasSign ((testSpace hX).operator
        (weightedPotential hX hG fun z => partlyComplex (B t z) (T z))) μ
          (chain β fun k => f k t) a ∧
      (weightedSpaces hX hG hr hrδ).HasSign ((testSpace hX).operator
        (weightedPotential hX hG fun z => partlyComplex (B t z) (T z))) μ
          (((List.finRange n).foldl (fun c k => c.append ((b' k).carry σ l (e k) t)) b).weighted
            hX G) (a * (relSign (surfaceOperator v X fun z => partlyComplex b₀ (T z))
              (decayingSpace v σ δ) (decayingSpace v σ δ) univ β (b.weighted hX G) *
                ∏ k, relSign (cylinderOperator (switchedPotential (A (e k)) fun t =>
                  complexPart (A (e k) t))) cylinderFields cylinderFields univ (g k)
                    ((b' k).weightedCylinder r))) := by
  have h0 := hr.trans hrδ
  let κ := {t : ℝ // 3 * R < t}
  have hu : Tendsto (Subtype.val : κ → ℝ) (comap Subtype.val atTop) atTop := tendsto_comap
  have hτ (i : κ) (_ : Fin n) : 3 * R < i.1 := i.2
  obtain ⟨h1, h2⟩ := h.decaying hX hT hA hN.mem hb₀ h0
  have hgain (k : Fin n) : ((b' k).weightedCylinder r).IsFraming
      (cylinderOperator (switchedPotential (A (e k)) fun t => complexPart (A (e k) t)))
        (decayingFields δ) (decayingFields δ) univ := by
    have h3 := hT.isSymmetricLoop _ (hN.mem k)
    refine ((isEndPotential_switchedPotential h3 (isSymmetricLoop_complexPart h3)).gains
      (hA _ (hN.mem k)) h0).isFraming (decayingFields_le h0) (hbf' k) fun j => ?_
    obtain ⟨h4, D, h5⟩ := (hb' k).isPeriodicField_weightedCylinder r j
    exact mem_decayingFields_of_forall_eq_zero h4 h5
  have h3 := hN.eventually_hasSign_of_areNear hX hG hr hrδ hT hA hb₀ hc hμ hτ (fun _ => hu)
    (hB.comp hu) (hB.comp hu) ⟨h1.1, fun _ => trivial, h1.2.2⟩ hbf
    (fun k => ⟨(h2 k).1, fun _ => trivial, (h2 k).2.2⟩) hgain (h.even.add hbm)
    (fun k => (h.even_end k).add (hbm' k))
    (AreNear.chain (hN.areNear_onBase hX hτ (fun _ => hu) hG hr hrδ h.mem h.isFraming.2.1) fun k =>
      hN.areNear_onPiece hX hτ (fun _ => hu) hG hr hrδ ((hf k).comp hu) fun j =>
        ⟨isPeriodicField_of_mem ((h.isFraming_end k).1 j), h.eq_zero k j⟩)
    (AreNear.chain (hN.areNear_weighted_onBase hX hτ (fun _ => hu) hG hr hrδ hb) fun k =>
      hN.areNear_weighted_onPiece hX hτ (fun _ => hu) hG hr hrδ k (hb' k))
  filter_upwards [eventually_comap.1 h3, eventually_gt_atTop (3 * R)] with t ht ht'
  obtain ⟨a, ha, h4, h5⟩ := ht ⟨t, ht'⟩ rfl
  refine ⟨a, ha, h4, ?_⟩
  have h6 (k : Fin n) := relSign_eq_of_le (Q₀ := univ) (decayingFields_le h0)
    ⟨(h.isFraming_end k).1, fun _ => trivial, (h.isFraming_end k).2.2⟩ (hbf' k)
      ⟨(h2 k).1, fun _ => trivial, (h2 k).2.2⟩ (hgain k)
  rw [ValueBorder.weighted_foldl]
  exact (Finset.prod_congr rfl fun k _ => h6 k) ▸ h5

include hT hA hσ hν in
/-- On one side the signs of the borders at points are the coherent signs of systems. -/
private theorem AreNecks.eventually_signs (hN : AreNecks σ l X e K H R) {s : ℤˣ}
    (hs : ∀ k, σ (e k) = s) (hes : ∀ p ∈ v.punctures, σ p = s → p ∈ range e)
    (hrk : StrictMono fun k => rk (e k))
    (hμ : Orients (deformedOperators T (fun p => switchValue (σ p)) hX hG) μ)
    {β : Border (v.Domain → ℂ) (v.Domain → ℂ)} {g : Fin n → Border CylinderField CylinderField}
    (h : AreFramings v σ X T A δ (switchValue (-s)) e β g)
    {f : Fin n → ℝ → Border (v.Domain → ℂ) (v.Domain → ℂ)}
    (hf : ∀ k, IsNearEnd v (e k) (σ (e k)) (l (e k)) atTop (fun t => (σ (e k) : ℤ) * t) (f k) (g k))
    {B : ℝ → v.Domain → ℝ} (hB : AreSwitches v σ (fun p => switchValue (σ p)) e H (switchValue (-s))
      atTop (fun t _ => t) B) {b : ValueBorder v.Domain}
    (hb : ∀ f ∈ range b.unknown ∪ range b.equation, f ∈ surfaceTests v) (hbn : s = 1 → Even b.n)
    {κ : ℝ} (hbr : (weightedSystem hX hG (fun z => partlyComplex (switchValue (-s)) (T z))
      (fun p t => partlyComplex (switchValue (-s)) (A p t)) b).IsRegular hX κ)
    (hβb : relSign (surfaceOperator v X fun z => partlyComplex (switchValue (-s)) (T z))
      (decayingSpace v σ δ) (decayingSpace v σ δ) univ β (b.weighted hX G) = 1) {w : Fin n → ℤ}
    (hw : ∀ k, w k ≠ 0 ∧ HasEndSign σ₀ r (A (e k)) (g k) (w k)) :
    ∀ᶠ t in atTop, ∃ (c : ValueBorder v.Domain) (κ' : ℝ) (a ρ : ℤ), ρ * ρ = 1 ∧
      (weightedSpaces hX hG hr hrδ).HasSign ((testSpace hX).operator
        (weightedPotential hX hG fun z => partlyComplex (B t z) (T z))) μ
          (chain β fun k => f k t) a ∧
      (weightedSpaces hX hG hr hrδ).HasSign ((testSpace hX).operator
        (weightedPotential hX hG fun z => partlyComplex (B t z) (T z))) μ (c.weighted hX G)
          (a * ρ) ∧ (∀ f ∈ range c.unknown ∪ range c.equation, f ∈ surfaceTests v) ∧
      (weightedSystem hX hG (fun z => partlyComplex (B t z) (T z))
        (fun p t => partlyComplex (switchValue (σ p)) (A p t)) c).IsRegular hX κ' ∧
      ν (weightedSystem hX hG (fun z => partlyComplex (B t z) (T z))
        (fun p t => partlyComplex (switchValue (σ p)) (A p t)) c) * ρ =
          ν (weightedSystem hX hG (fun z => partlyComplex (switchValue (-s)) (T z))
            (fun p t => partlyComplex (switchValue (-s)) (A p t)) b) * ∏ k, w k := by
  have hsv (s : ℤˣ) : switchValue s = 0 ∨ switchValue s = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num [switchValue]
  have hT0 := hT.partlyComplex (b := fun _ => switchValue (-s)) (c := fun _ => switchValue (-s))
    contMDiffOn_const fun _ _ => .of_forall fun _ => rfl
  have hbf := (exists_isRegular_weightedSystem hX hG hr hrδ hT0 (fun p hp c hc =>
    isNondegenerate_partlyComplex hA hp hc (hsv (-s))) hb hbr.even).1 ⟨κ, hbr⟩
  choose hw0 b' hb' hbr' hw' using hw
  have hrel (k : Fin n) := isFraming_of_relSign_ne_zero
    (left_ne_zero_of_mul ((hw' k).trans_ne (hw0 k)))
  obtain ⟨κ', h1⟩ := hN.exists_forall_isRegular hX hG hT hs hσ hν hB hes hrk hb hbn hbr
    (b' := b') hbr'
  filter_upwards [h1, hN.eventually_hasSign_weighted hX hG hr hrδ hT hA (hsv (-s))
    (fun p _ => hsv (σ p)) hμ h hb hbr.even ⟨hbf.1, fun _ => trivial, hbf.2.2⟩ hb'
    (fun k => (hbr' k).even) (fun k => (hrel k).2.1) hf hB,
    eventually_all.2 fun k => (hb' k).eventually_carry (σ := σ) (l := l) (hN.mem k), hB.isSwitch]
    with t ⟨h2, h3⟩ ⟨a, ha, h4, h5⟩ h6 h7
  refine ⟨_, κ', a, _, ?_, h4, h5, ValueBorder.forall_mem_foldl hb h6, h2, ?_⟩
  · obtain ⟨S, hS, h8⟩ := h5
    have h9 := hμ.mul_self (hS.toHasVectors.corner_eq ▸ ⟨_, h7, rfl⟩) hS.isInvertible
    rw [h8] at h9
    rw [mul_mul_mul_comm, ha, one_mul] at h9
    exact h9
  · rw [h3, hβb, one_mul, mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
    rw [← hw' k, mul_comm]
    rfl

end Side

include hr hrδ hT hA hσ hν

/-- **The sign of the transport** of framings whose ends are carried far out. -/
theorem eventually_transportSign {m : ℤˣ → ℕ} {q : (s : ℤˣ) → Fin (m s) → v.Domain}
    (hq : ∀ s, StrictMono (fun j => rk (q s j)) ∧
      ∀ p, p ∈ range (q s) ↔ p ∈ v.punctures ∧ σ p = s)
    {β γ : Border (v.Domain → ℂ) (v.Domain → ℂ)} (hβ : IsBaseFraming v σ X T δ 0 β)
    (hγ : IsBaseFraming v σ X T δ 1 γ) {g : v.Domain → Border CylinderField CylinderField}
    (hg : ∀ p ∈ v.punctures, (g p).IsFraming (cylinderOperator (switchedPotential (A p) fun t =>
      complexPart (A p t))) cylinderFields cylinderFields cylinderForms ∧ Even (g p).m ∧
        ∀ j, ∃ D : ℝ, ∀ s t, D < |s| → (g p).ψ j s t = 0)
    {f : (s : ℤˣ) → Fin (m s) → ℝ → Border (v.Domain → ℂ) (v.Domain → ℂ)}
    (hf : ∀ s j, IsNearEnd v (q s j) s (l (q s j)) atTop (fun t => (s : ℤ) * t) (f s j)
      (g (q s j))) {B : ℤˣ → ℝ → v.Domain → ℝ}
    (hB : ∀ (s : ℤˣ) {K H R}, AreNecks σ l X (q s) K H R →
      AreSwitches v σ (fun p => switchValue (σ p)) (q s) H (switchValue (-s)) atTop (fun t _ => t)
        (B s)) {b c : ValueBorder v.Domain}
    (hb : ∀ f ∈ range b.unknown ∪ range b.equation ∪ range c.unknown ∪ range c.equation,
      f ∈ surfaceTests v) {κ κ' : ℝ} (h₀ : (weightedSystem hX hG T A b).IsRegular hX κ)
    (h₁ : (weightedSystem hX hG (fun z => complexPart (T z)) (fun p t => complexPart (A p t))
      c.double).IsRegular hX κ')
    (hβb : relSign (surfaceOperator v X T) (decayingSpace v σ δ) (decayingSpace v σ δ) univ β
      (b.weighted hX G) = 1)
    (hγc : relSign (surfaceOperator v X fun z => complexPart (T z)) (decayingSpace v σ δ)
      (decayingSpace v σ δ) univ γ (c.double.weighted hX G) = 1) {w : v.Domain → ℤ}
    (hw : ∀ p ∈ v.punctures, w p ≠ 0 ∧ HasEndSign σ₀ r (A p) (g p) (w p)) :
    ∀ᶠ t in atTop, TransportSign (fun x => surfaceOperator v X fun z =>
        partlyComplex ((1 - x) * B (-1) t z + x * B 1 t z) (T z)) (surfaceSpace v σ)
      (surfaceSpace v σ) (surfaceForms v) (chain β fun j => f (-1) j t) (chain γ fun j => f 1 j t)
        (ν (weightedSystem hX hG T A b) * ∏ p ∈ v.punctures, w p) := by
  have hsv (s : ℤˣ) : switchValue s = 0 ∨ switchValue s = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num [switchValue]
  have h0 : switchValue (- -1) = 0 := by norm_num [switchValue]
  have h1 : switchValue (-1) = 1 := by norm_num [switchValue]
  have h𝒟 := isOperatorClass_deformedOperators hX hG hT (exists_isSwitch v σ) fun p hp =>
    isNondegenerate_partlyComplex hA hp ⟨hr, hrδ.le⟩ (hsv _)
  obtain ⟨ν', hν'⟩ : ∃ ν', Orients (deformedOperators T (fun p => switchValue (σ p)) hX hG) ν' := by
    obtain ⟨_, _, R, hR, hi⟩ := h𝒟.exists_isInvertible
    exact (h𝒟.exists_orients hR hi (s := 1) rfl).imp fun _ => And.left
  have hqp (s : ℤˣ) (k : Fin (m s)) : q s k ∈ v.punctures ∧ σ (q s k) = s := ((hq s).2 _).1 ⟨k, rfl⟩
  choose K H R hN using fun s => exists_areNecks (q s) hX (hq s).1.injective.of_comp
    fun k => (hqp s k).1
  have key (s : ℤˣ) {β : Border (v.Domain → ℂ) (v.Domain → ℂ)}
      (hβ : IsBaseFraming v σ X T δ (switchValue (-s)) β) {b : ValueBorder v.Domain} {κ : ℝ} :=
    (hN s).eventually_signs hX hG hr hrδ hT hA hσ hν (s := s) (fun k => (hqp s k).2)
      (fun p hp hps => ((hq s).2 p).2 ⟨hp, hps⟩) (hq s).1 hν' (g := fun k => g (q s k))
        ⟨hβ, fun k => (hg _ (hqp s k).1).1, fun k => (hg _ (hqp s k).1).2.2,
          fun k => (hg _ (hqp s k).1).2.1⟩ (f := f s) (fun k => by
            rw [(hqp s k).2]
            exact hf s k) (hB s (hN s)) (b := b) (κ := κ) (w := fun k => w (q s k))
  have k0 := key (-1) (h0.symm ▸ hβ) (b := b) (fun f hf => hb f (.inl (.inl hf)))
    (fun h => absurd h (by decide)) (κ := κ) (by simpa only [h0, partlyComplex_zero] using h₀)
    (by simpa only [h0, partlyComplex_zero] using hβb) fun k => hw _ (hqp _ k).1
  have k1 := key 1 (h1.symm ▸ hγ) (b := c.double) ?_ (fun _ => even_two.mul_left _) (κ := κ')
    (by simpa only [h1, partlyComplex_one] using h₁)
    (by simpa only [h1, partlyComplex_one] using hγc) fun k => hw _ (hqp _ k).1
  · simp only [h0, h1, partlyComplex_zero, partlyComplex_one] at k0 k1
    filter_upwards [k0, k1, (hB (-1) (hN (-1))).isSwitch, (hB 1 (hN 1)).isSwitch,
      eventually_all.2 fun j => (hf (-1) j).eventually_mem,
      eventually_all.2 fun j => (hf 1 j).eventually_mem]
      with t ⟨c₀, κ₀, a₀, ρ₀, hρ₀, o₀, i₀, t₀, r₀, n₀⟩ ⟨c₁, κ₁, a₁, ρ₁, hρ₁, o₁, i₁, t₁, r₁, n₁⟩
        s₀ s₁ q₀ q₁
    have h2 := transportSign_deformed hX hG hr hrδ hT hA (fun p _ => hsv _) s₀ s₁ hν'
      (forall_mem_chain hβ.isFraming.2.1 q₀) (forall_mem_chain hγ.isFraming.2.1 q₁) o₀ o₁
    have hTt (x : ℝ) := hT.partlyComplex (s₀.segment s₁ x).contMDiffOn
      (s₀.segment s₁ x).eventually_eq
    have hct (x : ℝ) (_ : x ∈ Icc (0 : ℝ) 1) (ε : ℝ) :=
      eventually_norm_segment_sub_le hT s₀ s₁ (I := Icc 0 1) x (ε := ε)
    have hAt (p : v.Domain) (hp : p ∈ v.punctures) (c : ℝ) (hc : c ∈ Ioc 0 δ) :=
      isNondegenerate_partlyComplex hA hp hc (hsv (σ p))
    have h3 := hν.transportSign_weighted hX hG hr hrδ (fun x _ => hTt x) hct hAt t₀ t₁
      (κ := κ₀) (κ' := κ₁) (by simpa using r₀) (by simpa using r₁)
    have h4 := ((realisesFamily_integralForms hX hG hr hrδ (fun x _ => hTt x) hct
      hAt).transportSign_iff_of_hasSign h𝒟 hν' (fun x _ => ⟨_, s₀.segment s₁ x, rfl⟩)
        (fun u hu => eq_zero_of_integralForms hX hu) (mem_integralForms_weighted hX hG t₀)
          (mem_integralForms_weighted hX hG t₁) (s₁ := a₀ * ρ₀) (s₂ := a₁ * ρ₁)
            (by simpa using i₀) (by simpa using i₁)).1 h3
    have h5 (s : ℤˣ) : ∏ k, w (q s k) = ∏ p ∈ v.punctures with σ p = s, w p := by
      classical
      rw [← Finset.prod_image (s := Finset.univ) (g := q s) fun i _ j _ h =>
        (hq s).1.injective.of_comp h]
      refine Finset.prod_congr (Finset.ext fun p => ?_) fun _ _ => rfl
      rw [Finset.mem_image, Finset.mem_filter, ← (hq s).2]
      exact ⟨fun ⟨k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨k, Finset.mem_univ k, hk⟩⟩
    have h6 : ν (weightedSystem hX hG (fun z => complexPart (T z)) (fun p t => complexPart (A p t))
        c.double) = 1 := by
      refine hν.eq_one h₁ (fun z _ q => ?_) rfl
      have h6 := weightedPotential_partlyComplex_apply hX hG hT (b := fun _ => 1) (c := fun _ => 1)
        ⟨contMDiffOn_const, fun _ _ => .of_forall fun _ => rfl⟩ z
      simp only [partlyComplex_one] at h6
      simp only [weightedSystem, h6, neg_apply, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.mul_apply', Prod.smul_fst, smul_eq_mul,
        complexPart_commutes]
      ring
    simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at h4
    rw [h6, one_mul] at n₁
    convert h2 using 1
    have h7 := Finset.prod_filter_mul_prod_filter_not v.punctures (fun p => σ p = 1) w
    simp only [Int.units_ne_iff_eq_neg, ← h5] at h7
    rw [← h7]
    generalize ν (weightedSystem hX hG (fun z => partlyComplex (B (-1) t z) (T z)) _ c₀) = x at *
    linear_combination (-∏ k, w (q 1 k)) * n₀ - x * ρ₀ * n₁ + ρ₀ * ρ₁ * h4 +
      a₀ * a₁ * ρ₁ * ρ₁ * hρ₀ + a₀ * a₁ * hρ₁
  · have h2 {f : v.Domain → ℂ} (hf : f ∈ surfaceTests v) (a : ℂ) :
        (fun z => a * f z) ∈ surfaceTests v :=
      ⟨(ContinuousLinearMap.mul ℝ ℂ a).contMDiff.comp_contMDiffOn hf.1, fun p hp =>
        (hf.2 p hp).mono fun z hz => by simp [hz]⟩
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact h2 (hb _ (.inl (.inr ⟨_, rfl⟩))) _
    · exact h2 (hb _ (.inr ⟨_, rfl⟩)) _

end FarFloer.Taubes
