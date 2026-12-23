/-
Automorphisms of slices which keep limits, and automorphisms which keep connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.HiddenGroup
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.MovedLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ShiftedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.StaticLimits

/-!
# Automorphisms which keep connections with limits

An automorphism which keeps the class of a connection with limits has slices which keep the classes
of these limits.  Conversely an automorphism of a slice which keeps the class of the limit need not
extend to the orbifold.  If all of them do, then automorphisms between two connections with limits
may be chosen with a given slice at that end.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.LiftsStabilizer W G k Z A`: the automorphisms in
  `Z` of the slice at the end `k` extend to automorphisms which keep the class of `A`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAsymptotic.exists_static_eq`: automorphisms
  **with a given slice**.
-/

open scoped Quaternion NNReal
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- **Automorphisms of a slice which differ by a gauge transformation** are given by the image of
one connection. -/
theorem SliceDatum.eq_of_carry_eq {N : SliceDatum J} [ConnectedSpace N.Slice]
    {u v : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c d B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hu : N.bundle.IsTurn N.bundle u c) (hv : N.bundle.IsTurn N.bundle v d)
    (huv : u / v ∈ N.bundle.innerAutomorphisms) (hB : N.bundle.IsConnection B) {C : ℝ≥0}
    (hC : N.bundle.HasGap B C) (h : hu.carry B = hv.carry B) : u = v := by
  obtain ⟨e, hw, h1⟩ := hu.exists_mul hv.symm
  have h2 : hw.carry B = B := hv.carry.injective (by rw [h1, h, hv.carry_symm_carry])
  obtain ⟨g, hg, h3⟩ := (QuaternionBundle.IsTurn.isInner_iff (h := hw)).2 (div_eq_mul_inv u v ▸ huv)
  have h4 : N.bundle.gaugeTransform g B = N.bundle.gaugeTransform 1 B := by
    rw [hw.gaugeTransform_eq_carry hg h3 hB, h2, QuaternionBundle.gaugeTransform_one]
  have h5 := hC.eq_or_eq_neg hB hg (one_mem _) h4
  refine mul_inv_eq_one.1 (funext fun x => LinearIsometryEquiv.ext fun q => ?_)
  refine (((u * v⁻¹) x).symm_apply_eq.1 ((h3 x q).trans ?_)).symm
  rcases h5 with rfl | rfl <;> simp

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The automorphisms in `Z` of the slice at the end `k` extend to automorphisms with slices in `G`
which keep the class of the connection `A`, up to gauge transformations. -/
def LiftsStabilizer (W : F.Ends N ε) (G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) (k : κ)
    (Z : Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) (A : M → FormSpace) : Prop :=
  ∀ u ∈ Z, ∃ U ∈ W.staticSymmetries G, W.sliceHom k U / u ∈ (N k).bundle.innerAutomorphisms ∧
    ∃ b, ∃ h : F.IsTurn F U b, F.IsGaugeEquivalent (h.carry A) A

variable {W : F.Ends N ε} {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {k : κ}
  {Z : Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {A A₁ : M → FormSpace}
  {B B₁ : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Gauge transformations of slices extend. -/
theorem liftsStabilizer_innerAutomorphisms [T2Space M] (hA : F.IsConnection A) :
    W.LiftsStabilizer G k (N k).bundle.innerAutomorphisms A := fun u hu => by
  obtain ⟨b, hb⟩ := exists_isTurn (one_mem (W.staticSymmetries G))
  refine ⟨1, one_mem _, ?_, b, hb, ?_⟩
  · rw [map_one, one_div]
    exact inv_mem hu
  · exact ((IsTurn.isInner_iff (h := hb)).2 (one_mem _)).isGaugeEquivalent hA |>.symm

/-- The ends may begin later. -/
theorem LiftsStabilizer.late [Finite κ] (h : W.LiftsStabilizer G k Z A) {R : ℝ} (hR : 0 ≤ R) :
    (W.late hR).LiftsStabilizer G k Z A := fun u hu => by
  obtain ⟨U, hU, h1, h2⟩ := h u hu
  have h3 {l s} (hs : 1 ≤ ε l * s) : 1 ≤ ε l * (s + ε l * R) := by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
    exact le_add_of_le_of_nonneg hs hR
  refine ⟨U, ⟨(W.isShift_late hR).symmetries_eq G ▸ hU.1, fun l s t y hs ht =>
    hU.2 l _ _ y (h3 hs) (h3 ht)⟩, ?_, h2⟩
  have h4 : (W.late hR).sliceHom k U = W.sliceHom k U :=
    funext fun y => hU.2 k _ _ y (h3 (W.sign_mul_self k).ge) (W.sign_mul_self k).ge
  rwa [h4]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

variable (W G k Z) in
/-- The automorphisms in `Z` of the slice at the end `k` extend for all regular solutions of `P`
with limits. -/
def _root_.FurtherProofs.Orbifold.Family.LiftsStabilizers (P : Family F Unit) : Prop :=
  ∀ {x A}, ((), A) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x} →
    (P.problem fun _ _ => ()).IsRegular ((), A) → W.LiftsStabilizer G k Z A

variable {P : Family F Unit}

variable (P W G k) in
/-- Gauge transformations of slices extend for all solutions. -/
theorem _root_.FurtherProofs.Orbifold.Family.liftsStabilizers_innerAutomorphisms [T2Space M] :
    P.LiftsStabilizers W G k (N k).bundle.innerAutomorphisms :=
  fun hA _ => liftsStabilizer_innerAutomorphisms hA.1.isField.1

variable [Finite κ]

/-- The ends may begin later. -/
theorem _root_.FurtherProofs.Orbifold.Family.LiftsStabilizers.late
    (h : P.LiftsStabilizers W G k Z) {R : ℝ} (hR : 0 ≤ R) :
    P.LiftsStabilizers (W.late hR) G k Z :=
  fun hA hr => (h ⟨hA.1, ((W.isShift_late hR).withLimits_eq _).subset hA.2⟩ hr).late hR

variable [T2Space M] [∀ k, ConnectedSpace (N k).Slice]

/-- **Automorphisms between connections with limits** with a given slice at one end. -/
theorem IsAsymptotic.exists_static_eq (hG : ∀ k, (N k).IsUniformGroup (G k))
    (hZ : (N k).IsStabilizer (G k) Z) (hAZ : W.LiftsStabilizer G k Z A) (hA : F.IsConnection A)
    (hB : W.IsAsymptotic A B) (hB₁ : W.IsAsymptotic A₁ B₁) (hk : (N k).term.IsCritical (B k))
    (hC : ∀ k, ∃ C, (N k).bundle.HasGap (B k) C) (hAA : F.AreSymmetric (W.symmetries G) A A₁)
    {v : (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {d : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hv : (N k).bundle.IsTurn (N k).bundle v d) (hvG : v ∈ G k) (hvB : hv.carry (B k) = B₁ k) :
    ∃ (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : M → FormSpace) (h : F.IsTurn F V b)
      (u : ∀ k, (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (c : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
      (hu : ∀ k, (N k).bundle.IsTurn (N k).bundle (u k) (c k)) (R : ℝ),
        (∀ k, ∀ p : ℝ × (N k).Slice, R < ε k * p.1 → V ((W.endAt k).map p) = u k p.2) ∧
          (∀ k, u k ∈ G k) ∧ F.IsGaugeEquivalent (h.carry A) A₁ ∧
            (∀ k, (hu k).carry (B k) = B₁ k) ∧ u k = v := by
  obtain ⟨U₀, hU₀, b₀, h₀, hA₀⟩ := hAA.exists_static (fun k => (hG k).innerAutomorphisms_le) hA
  obtain ⟨-, -, -, u₁, c₁, hu₁, -, -, hu₁G, -, hu₁B⟩ := hB.exists_static hG hU₀ h₀ hA hB₁ hA₀ hC
  -- a quotient which keeps the limit
  obtain ⟨e, hw, h1⟩ := hv.exists_mul (hu₁ k).symm
  have h2 : hw.carry (B k) = B k :=
    (hu₁ k).carry.injective (by rw [h1, hvB, (hu₁ k).carry_symm_carry, hu₁B])
  have hwG : v * (u₁ k)⁻¹ ∈ G k := mul_mem hvG (inv_mem (hu₁G k).1)
  obtain ⟨U₂, hU₂, hUw, b₂, h₂, hA₂⟩ := hAZ _ (hZ.mem hw hwG hk (by rw [h2]; exact .refl _))
  obtain ⟨b₃, h₃, h3⟩ := h₂.exists_mul h₀
  obtain ⟨V, b, h, u, c, hu, R, hV, huG, hVA, huB⟩ := hB.exists_static hG (mul_mem hU₂ hU₀) h₃ hA
    hB₁ (by rw [h3]; exact (h₀.isGaugeEquivalent_carry.2 hA₂).trans hA₀) hC
  refine ⟨V, b, h, u, c, hu, R, hV, fun k => (huG k).1, hVA, huB, SliceDatum.eq_of_carry_eq (hu k)
    hv ?_ (hB.isConnection hA k) (hC k).choose_spec ((huB k).trans hvB.symm)⟩
  have h4 := mul_mem (mul_mem (huG k).2 hUw) (conj_mem_innerAutomorphisms
    ((hG k).le_automorphisms hwG) (inv_mem (hu₁G k).2))
  have h5 {Γ : Type _} [Group Γ] (u a b v w : Γ) :
      u / (a * b) * (a / (v * w⁻¹)) * (v * w⁻¹ * (w / b)⁻¹ * (v * w⁻¹)⁻¹) = u / v := by
    simp [div_eq_mul_inv, mul_assoc]
  rw [map_mul] at h4
  exact (congrArg (· ∈ _) (h5 _ _ _ _ _)).mp h4

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
