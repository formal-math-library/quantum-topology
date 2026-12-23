/-
The signs of regular discs direct their arcs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.OnePuncture
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SymmetryParameters
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.ArcSolution
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DiscSlices
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.RegularStar
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FramedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearDiscSigns

/-!
# Arcs of regular discs

Regular discs with given ends whose index is one more than the number of their symmetries lie on
arcs that cross the symmetries.  The direction of such an arc is the sign of their linearised
equation, oriented by the symmetries followed by the velocity of the arc.

## Main definition

* `KnotContact.FramedTarget.HasDiscArcs`: such discs.

## Main results

* `KnotContact.FramedTarget.HasDiscArcs.hasSlices`: the discs lie on arcs.
* `KnotContact.FramedTarget.HasDiscArcs.isDirection`,
  `KnotContact.FramedTarget.HasDiscArcs.directs`: the directions of these arcs.

Role: lemma.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {F : FramedTarget} {L : Set Phase} {k n N : ℕ} {C : ℂ → Phase} {U : Fin k → ℂ → Phase}
  {r : Vec} {κ : Option (Fin k) → ℝ} {top : EndOperator} {E : Fin k → EndOperator} {ν : Type*}
  {𝒯 : Set Target} {T : Target} {R δ : ℝ} {V : Cylinders ν} {P : Phase → Phase} {c : ν}
  {e : Fin k → ν} {S : Subgroup ℝˣ} {A : Set HalfMap} {IsD : (Fin k → ℝ) → (ℂ → Phase) → Prop}
  {x : Fin k → ℝ} {u : ℂ → Phase}

/-- At a finite puncture and at infinity cylinders with positive actions differ. -/
theorem Gluing.IsGluingSetting.exists_map_ne (h : IsGluingSetting 𝒯 L R V P δ) {i : ν}
    (hc : 0 < V.action c) (hi : 0 < V.action i) (s : ℝ) (hs : 0 < s) :
    ∃ z ∈ upperHalf, z ≠ 0 ∧ V.map c z ≠ scaleFibre s (V.map i (-z⁻¹)) := by
  by_contra! h0
  obtain ⟨a, ha, h1⟩ := h.exists_exponent c
  obtain ⟨b, hb, h2⟩ := h.exists_exponent i
  have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
  have hI2 : ((2 : ℝ) * Complex.I : ℂ) ∈ upperHalf := by simp [upperHalf]
  have h3 := h1 2 two_pos _ hI Complex.I_ne_zero
  rw [h0 _ hI2 (by simp), h0 _ hI Complex.I_ne_zero] at h3
  have h4 : -((2 : ℝ) * Complex.I : ℂ)⁻¹ = (2⁻¹ : ℝ) * Complex.I := by
    push_cast
    rw [mul_inv, Complex.inv_I]
    ring
  have h5 : -(Complex.I)⁻¹ = Complex.I := by rw [Complex.inv_I, neg_neg]
  rw [h4, h5, h2 _ (by norm_num) _ hI Complex.I_ne_zero] at h3
  have h6 := norm_pos_iff.2 (h.map_snd_ne_zero i hI Complex.I_ne_zero)
  have h7 := congrArg (fun y : Phase => ‖y.2‖) h3
  simp only [scaleFibre, norm_smul, Real.norm_of_nonneg hs.le] at h7
  have h8 : ‖(2 : ℝ) ^ a‖ = ‖(2⁻¹ : ℝ) ^ b‖ :=
    mul_right_cancel₀ (mul_pos hs h6).ne' (by rw [← h7]; ring)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h8
  exact ((Real.rpow_lt_one (by norm_num) (by norm_num) (pos_of_mul_pos_left hb hi.le)).trans
    (Real.one_lt_rpow one_lt_two (pos_of_mul_pos_left ha hc.le))).ne' h8

namespace FramedTarget

namespace HasRegularDiscs

variable (h : F.HasRegularDiscs 𝒯 T L R V P δ c e C U r top E κ N)

include h

/-- The discs as maps of the open half plane. -/
theorem endMaps_eq : endMaps L F.acs C U = cylinderMaps T L R V c e :=
  ext fun _ => ⟨fun ⟨x, u, hu, hv⟩ => ⟨x, u, hu.strictMono, h.isEndDisc hu, hv⟩,
    fun ⟨x, u, hx, hu, hv⟩ => ⟨x, u, (h.isDisc_iff hx).2 hu, hv⟩⟩

/-- The discs are marked. -/
theorem exists_markedDisc (hu : IsDisc L F.acs x u C U) :
    ∃ (ρ : ℝ) (f : Fin N → ℂ →₀ (Vec →L[ℝ] ℝ)),
      (⟨T, x, u, ρ, f⟩ : MarkedDisc k N).IsRegular 𝒯 L P := by
  obtain ⟨n, ρ, f, hn, -, -, hE⟩ := hu.exists_markedDisc h.isTame (h.hasInvariantEnds hu)
    (h.hasIndex hu) (h.isRegular hu) h.isRetraction h.ker_eq h.isFamily h.mem h.acs_eq h.mem
    (h.acs_eq ▸ eqOn_refl _ _)
  obtain rfl : n = N := by exact_mod_cast hn
  exact ⟨ρ, f, hE⟩

/-- Velocities of arcs of discs are solutions. -/
theorem exists_isSolution (hu : IsDisc L F.acs x u C U) {γ : ℝ → HalfMap} {t : ℝ}
    (hγ : IsSmoothArcAt γ t) (ht : γ t = hu.halfMap)
    (hA : ∀ᶠ t' in 𝓝 t, γ t' ∈ endMaps L F.acs C U) :
    ∃ V : ℂ → Phase, (∀ z : ℍ, V z = arcVelocity γ t z) ∧ F.IsSolution x u r (F.field x u V) := by
  obtain ⟨ρ, f, hE⟩ := h.exists_markedDisc hu
  rw [h.endMaps_eq] at hA
  exact MarkedDisc.exists_isSolution h.toIsSetting h.isRetraction h.pos h.hasRate ⟨T, x, u, ρ, f⟩ hE
    (h.isEndDisc hu) h.isTame (h.acs_eq ▸ eqOn_refl _ _) h.ker_eq hu (h.hasInvariantEnds hu)
    (h.hasIndex hu) hγ (fun z => by rw [ht]; rfl) hA

end HasRegularDiscs

/-- Regular discs with given ends have one parameter modulo their `n` symmetries, whose velocities
are solutions.  The scalings among these are in `S`. -/
structure HasDiscArcs (F : FramedTarget) (S : Subgroup ℝˣ) (𝒯 : Set Target) (T : Target)
    (L : Set Phase) (R : ℝ) (V : Cylinders ν) (P : Phase → Phase) (δ : ℝ) (c : ν) (e : Fin k → ν)
    (C : ℂ → Phase) (U : Fin k → ℂ → Phase) (r : Vec) (top : EndOperator) (E : Fin k → EndOperator)
    (κ : Option (Fin k) → ℝ) (n : ℕ) : Prop
    extends F.HasRegularDiscs 𝒯 T L R V P δ c e C U r top E κ (n + 1) where
  scalings : S = ⊥ ∧ n = 2 ∨
    S = Units.posSubgroup ℝ ∧ n = 3 ∧ ∀ s : ℝ, 0 < s → (T.scale s).IsSame T
  isSolution : ∀ {x u}, IsDisc L F.acs x u C U → ∀ i, F.IsSolution x u r (F.symmetries x u n i)
  /-- The discs are no cylinders. -/
  ne : S ≠ ⊥ → k = 1 → ∀ i, e i ≠ c
  /-- The end at infinity is none of the others. -/
  exists_map_ne : ∀ i, ∀ s : ℝ, 0 < s → ∃ z ∈ upperHalf, z ≠ 0 ∧
    V.map c z ≠ scaleFibre s (V.map (e i) (-z⁻¹))

namespace HasDiscArcs

variable (h : F.HasDiscArcs S 𝒯 T L R V P δ c e C U r top E κ n)

include h

/-- **The discs lie on arcs** that cross the symmetries. -/
theorem hasSlices : HasSlices S (endMaps L F.acs C U) := by
  rw [h.endMaps_eq]
  rcases (cylinderMaps T L R V c e).eq_empty_or_nonempty with h0 | ⟨-, b, w, -, hw, -⟩
  · constructor <;> simp [h0]
  have hn : S = ⊥ ∧ n + 1 = 3 ∨ S ≠ ⊥ ∧ n + 1 = 4 := h.scalings.imp
    (And.imp_right (congrArg (· + 1)))
    fun h1 => ⟨fun h2 => posSubgroup_ne_bot (h1.1.symm.trans h2), congrArg (· + 1) h1.2.1⟩
  refine hasSlices_cylinderMaps h.toIsSetting h.isConfined h.isRetraction h.hasRate h.mem
    (h.scalings.imp And.left fun h1 => ⟨h1.1, h1.2.2⟩)
    (fun hS hk => hw.sum_action_lt h.toIsSetting h.mem hk (h.ne hS hk)) h.exists_map_ne
    fun b w hb hw => ?_
  obtain ⟨ρ, f, hE, δ₁, hδ₁, hreg⟩ := h.exists_markedDisc ((h.isDisc_iff hb).2 hw)
  obtain ⟨δ₂, hδ₂, hlt⟩ := exists_between (lt_min h.pos hδ₁)
  rw [lt_min_iff] at hlt
  exact ⟨n + 1, ρ, f, hn, hE, δ₂, ⟨hδ₂, hlt.1⟩, (hreg δ₂ ⟨hδ₂, hlt.2⟩).1⟩

/-- The symmetries have a basis. -/
theorem isSymmetryBasis : IsSymmetryBasis S (symmetryParameter n) := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ := h.scalings
  exacts [isSymmetryBasis_two, isSymmetryBasis_three]

/-- Velocities are solutions. -/
theorem hasArcSolutions :
    F.HasArcSolutions L C U r (fun x u => F.symmetries x u n) (symmetryParameter n) :=
  ⟨fun hu i => ⟨h.isSolution hu i, hu.exists_symmetries_eq n i⟩, fun hu => h.exists_isSolution hu⟩

/-- **The arcs have directions.** -/
theorem isDirection :
    IsDirection S (endMaps L F.acs C U) (F.direction L C U r top E (symmetryParameter n)) :=
  h.hasArcSolutions.isDirection h.hasDiscSigns h.isTame.toIsComplex h.isSymmetryBasis
    (h.scalings.imp And.left And.left) h.hasSlices

/-- **The signs of the discs direct their arcs.** -/
theorem directs (hA : A ⊆ endMaps L F.acs C U) (hD : ∀ x u, IsDisc L F.acs x u C U → IsD x u) :
    F.Directs S A IsD r n top E (F.direction L C U r top E (symmetryParameter n)) := by
  intro γ t hγ hγA hcr
  have hA' : ∀ᶠ s in 𝓝 t, γ s ∈ endMaps L F.acs C U := hγA.mono fun s hs => hA hs
  obtain ⟨x, u, hu, hut⟩ := hA'.self_of_nhds
  have h1 : hu.halfMap = γ t := ContinuousMap.ext fun z => (hut z).symm
  have hF := h.hasArcSolutions
  obtain ⟨W, hW, hs⟩ := hF.arc hu hγ h1.symm hA'
  obtain ⟨W', hW', h2⟩ := hF.isSolved hu h1 hW hs
  obtain ⟨σ, hσ⟩ := h.hasDiscSigns.exists_hasVelocitySign h.isTame.toIsComplex hW'
    (hcr.linearIndependent h.isSymmetryBasis)
  exact ⟨x, u, W, σ, hu.strictMono, hD x u hu, fun z => ⟨hut z, (hW z).symm⟩, h.hasIndex hu,
    h.hasEnds hu, h.isSolution hu, hs, h2 ▸ h.hasDiscSigns.hasSign hσ hW',
    h.hasDiscSigns.direction_eq hσ⟩

end HasDiscArcs

end FramedTarget

end KnotContact

end
