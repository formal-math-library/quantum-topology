/-
Numbers of solutions modulo automorphisms as sums over the limits of the solutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.UniqueLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.FreeCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.HiddenGroup

/-!
# Numbers of solutions modulo automorphisms

Automorphisms of a bundle over an orbifold with ends which keep an equation carry solutions with
given limits to solutions with other limits.  The automorphisms which move no limits act freely on
the solutions, apart from the gauge transformations.  So the number of solutions modulo
automorphisms is a sum over the classes of limits which correspond.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.count_eq_of_limitSetoid`: limits which correspond.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isCounted_withOrbits`: the solutions with limits
  in given orbits.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.hiddenOrder_dvd_count`: the number of solutions
  with given limits is divisible.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.orbitNumber_eq_orbitSum_relIndex`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.orbitNumber_eq_orbitSum`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.relIndex_dvd_and_orbitNumber_eq_div`: **the number
  of solutions modulo automorphisms** as a sum, for uniform groups over the slices and for groups
  which act freely there, and as a quotient.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap_one_apply)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends

section Uniform

variable {W : F.Ends N ε} {G Z : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  (hG : ∀ k, (N k).IsUniformGroup (G k)) (hZ : ∀ k, (N k).IsStabilizer (G k) (Z k))
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b A B : M → FormSpace} {x y : ∀ k, (N k).CriticalClass}

section Limits

include hG

/-- An automorphism which carries one connection with the limits `x` to one with the limits `y`
does so with all. -/
private theorem carry_mem_iff (hU : U ∈ W.symmetries G) (h : F.IsTurn F U b)
    (hA : A ∈ W.withLimits x) (hA' : h.carry A ∈ W.withLimits y) :
    h.carry B ∈ W.withLimits y ↔ B ∈ W.withLimits x := by
  have h0 (B : M → FormSpace) : h.symm.carry (h.carry B) = B := h.carry.injective h.carry_symm_carry
  refine ⟨fun hB => ?_, fun hB => ?_⟩
  · obtain ⟨p, -, hp⟩ := exists_permutations hG (inv_mem hU)
    have h1 := hp _ h.symm y _ hA'
    have h2 := hp _ h.symm y _ hB
    rw [h0] at h1 h2
    exact eq_of_mem_withLimits h1 hA ▸ h2
  · obtain ⟨p, -, hp⟩ := exists_permutations hG hU
    exact eq_of_mem_withLimits (hp _ h x A hA) hA' ▸ hp _ h x B hB

/-- Limits which correspond do so by one automorphism. -/
private theorem exists_isTurn_of_limitSetoid (hxy : W.limitSetoid G x y) :
    ∃ U ∈ W.symmetries G, ∃ b, ∃ h : F.IsTurn F U b,
      ∀ A, h.carry A ∈ W.withLimits y ↔ A ∈ W.withLimits x := by
  induction hxy with
  | rel x y h =>
    obtain ⟨A, hA, B, hB, U, hU, b, h, rfl⟩ := h
    exact ⟨U, hU, b, h, fun B => carry_mem_iff hG hU h hA hB⟩
  | refl x =>
    have h1 (A : M → FormSpace) : (isTurn_one (F := F)).carry A = A := funext fun x => by
      rw [IsTurn.carry_apply]
      exact (add_zero _).trans (PiLp.ext fun i => formMap_one_apply _ _ i)
    exact ⟨1, one_mem _, _, isTurn_one, fun A => by rw [h1]⟩
  | symm x y _ h =>
    obtain ⟨U, hU, b, h, h1⟩ := h
    exact ⟨U⁻¹, inv_mem hU, _, h.symm, fun A => by rw [← h1, h.carry_symm_carry]⟩
  | trans x y z _ _ h h' =>
    obtain ⟨U, hU, b, h, h1⟩ := h
    obtain ⟨V, hV, c, h', h2⟩ := h'
    obtain ⟨d, h3, h4⟩ := h.exists_mul h'
    exact ⟨_, mul_mem hU hV, d, h3, fun A => by rw [h4, h2, h1]⟩

/-- Limits which correspond are in the same orbits. -/
theorem orbit_eq_of_limitSetoid (hxy : W.limitSetoid G x y) (k : κ) :
    SliceDatum.orbit (G k) (x k) = SliceDatum.orbit (G k) (y k) := by
  obtain ⟨U, hU, b, h, h1⟩ := exists_isTurn_of_limitSetoid hG hxy
  obtain ⟨p, hp, h2⟩ := exists_permutations hG hU
  obtain ⟨A, hA⟩ := W.nonempty_withLimits x
  exact (hG k).orbit_eq_iff.2 ⟨p k, hp k,
    congrFun (eq_of_mem_withLimits (h2 b h x A hA) ((h1 A).2 hA)) k⟩

include hZ

/-- An automorphism which keeps the limits of a connection keeps all classes far out. -/
private theorem mem_symmetries_of_carry_mem (hU : U ∈ W.symmetries G) (h : F.IsTurn F U b)
    (hA : A ∈ W.withLimits x) (hA' : h.carry A ∈ W.withLimits x) : U ∈ W.symmetries Z := by
  obtain ⟨v, hv, V, hV, hUV⟩ :=
    exists_mem_staticSymmetries (fun k => (hG k).innerAutomorphisms_le) hU
  obtain ⟨b', h'⟩ := exists_isTurn hV
  obtain ⟨p, hp, h1⟩ := exists_carries hG hV
  obtain ⟨A₀, r, hA₀, -, hx⟩ := id hA
  have h2 : A₀ ∈ W.withLimits x := ⟨A₀, r, hA₀, .of_isNear (.refl T A₀), hx⟩
  obtain ⟨B₀, r', hB₀, hB, hx'⟩ := (carry_mem_iff hG hU h hA hA').2 h2
  have h3 : (fun k => p k (x k)) = x := eq_of_mem_withLimits (h1 b' h' x A₀ h2)
    ⟨B₀, r', hB₀, hB.of_isGaugeEquivalent (h.isGaugeEquivalent_of_conj h' hv hUV hA₀), hx'⟩
  have h4 (k : κ) : W.sliceHom k V ∈ Z k := by
    obtain ⟨c, hc, h5⟩ := hp k
    obtain ⟨B, B', hB, hB', h6⟩ := h5 (x k)
    exact (hZ k).mem hc (sliceHom_mem hV k) B.2
      (h6 ▸ Quotient.exact (hB'.trans ((congrFun h3 k).trans hB.symm)))
  obtain ⟨K, hK, hKv⟩ := F.exists_mem_innerAutomorphisms hv
  have h5 : U = K * V := funext fun x => LinearIsometryEquiv.ext fun q =>
    (hUV x q).trans (hKv x _).symm
  rw [h5]
  refine mul_mem (innerAutomorphisms_le_symmetries (fun k => (hZ k).innerAutomorphisms_le) hK)
    ⟨hV.1.1, 1, fun k t ht => ?_⟩
  convert h4 k using 1
  exact funext fun y => apply_eq_sliceHom hV (p := (t, y)) ht

omit hG [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
theorem symmetries_le : W.symmetries Z ≤ W.symmetries G := fun _ hU =>
  ⟨hU.1, hU.2.imp fun _ hR k t ht => (hZ k).le (hR k t ht)⟩

end Limits

variable (hN : ∀ k, (N k).IsMorse) (hW : W.HasInnerEnds Z)

include hZ hN hW in
/-- The automorphisms which move no limits act freely. -/
private theorem mem_innerAutomorphisms (hU : U ∈ W.symmetries Z) (h : F.IsTurn F U b)
    (hA : F.IsConnection A) (hAx : A ∈ W.withLimits x) (he : F.IsGaugeEquivalent (h.carry A) A) :
    U ∈ F.innerAutomorphisms := by
  obtain ⟨V, hV, hVU⟩ := exists_div_mem (fun k => (hZ k).innerAutomorphisms_le) hU
  obtain ⟨b, h'⟩ := exists_isTurn hV
  have h1 := IsTurn.isInner_iff.1 (IsTurn.isInner_of_mem_staticSymmetries hV hW
    (fun k B _ _ hφ h0 => (hN k).isRegular.eq_zero_of_covForm B.2 ⟨hφ, .of_compactSpace _, h0⟩) hA
      hAx ((h'.isGaugeEquivalent_of_mul_inv_mem h (div_eq_mul_inv V U ▸ hVU) hA).trans he))
  have h2 := mul_mem (inv_mem hVU) h1
  rwa [inv_div, div_mul_cancel] at h2

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
  {C : Λ → (M → FormSpace) → Φ}
  (hP : ∀ l, (P.metric l, P.term l) ∈ F.commutingData (W.symmetries G))
  (hCG : ∀ l A B, F.AreSymmetric (W.symmetries G) A B → C l A = C l B)

omit [J.Boundaryless] [T2Space M] in
include hP hCG in
/-- The automorphisms keep the equation. -/
private theorem isImage (hU : U ∈ W.symmetries G) (h : F.IsTurn F U b) :
    h.IsImage (P.problem C) (P.problem C) :=
  ⟨fun _ _ => rfl, fun l _ x hA => hP l U hU b h _ hA x,
    fun l A => (hCG l A _ ⟨U, hU, b, h, rfl⟩).symm⟩

variable [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {V : Set Λ}

include hG hZ hP hCG in
/-- The automorphisms which move no limits carry solutions with given limits to such solutions, up
to gauge transformations. -/
private theorem exists_carry_mem (hU : U ∈ W.symmetries Z) {z : Λ × (M → FormSpace)}
    (hz : z ∈ (P.problem C).solutions {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V}) :
    ∃ U' ∈ W.symmetries Z, U' * U⁻¹ ∈ F.innerAutomorphisms ∧ ∃ b, ∃ h : F.IsTurn F U' b,
      (z.1, h.carry z.2) ∈ (P.problem C).solutions {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} := by
  obtain ⟨U', hU', hUU⟩ := exists_div_mem (fun k => (hZ k).innerAutomorphisms_le) hU
  obtain ⟨b, h⟩ := exists_isTurn hU'
  choose c hc using fun k => (N k).bundle.exists_isTurn
    ((hG k).le_automorphisms ((hZ k).le (sliceHom_mem hU' k)))
  exact ⟨U', hU'.1, div_eq_mul_inv U' U ▸ hUU, b, h, ((isImage hP hCG (symmetries_le hZ hU'.1)
    h).transfer.isomorphism.isSolution_iff z.1 z.2).2 hz.1, (carry_mem_withLimits_iff h hc
      zero_le_one (fun k p => apply_eq_sliceHom hU') fun k =>
        SliceDatum.carries_self_of_isGaugeEquivalent (fun A =>
          (hZ k).isGaugeEquivalent_carry (hc k) (sliceHom_mem hU' k)) (x k)).2 hz.2.1, hz.2.2⟩

variable {σ : Λ × (M → FormSpace) → ℤ}
  (hσ : ∀ l A B, (P.problem C).IsSolution (l, A) → (P.problem C).IsRegular (l, A) →
    (∃ x, A ∈ W.withLimits x) → F.AreSymmetric (W.symmetries G) A B → σ (l, A) = σ (l, B))

include hP hCG hσ in
/-- Solutions which correspond are regular together, and have the same sign. -/
private theorem isRegular_and_eq {𝒰 : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (h𝒰 : 𝒰 ≤ W.symmetries G)
    {K : Set (Λ × (M → FormSpace))} (hK : ∀ z ∈ K, ∃ x, z.2 ∈ W.withLimits x) :
    ∀ z ∈ (P.problem C).solutions K, ∀ w ∈ (P.problem C).solutions K, z.1 = w.1 →
      F.AreSymmetric 𝒰 z.2 w.2 →
        (P.problem C).IsRegular z → (P.problem C).IsRegular w ∧ σ z = σ w := by
  rintro ⟨l, A⟩ hz ⟨l', B⟩ - h1 ⟨U, hU, b, h, h2⟩ hr
  obtain rfl : l = l' := h1
  refine ⟨?_, hσ l A B hz.1 hr (hK (l, A) hz.2) ⟨U, h𝒰 hU, b, h, h2⟩⟩
  obtain rfl : h.carry A = B := h2
  exact ((isImage hP hCG (h𝒰 hU) h).transfer.isomorphism.isRegular_iff hz.1).2 hr

variable (hf : ∀ x, (P.problem C).IsCounted {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} σ)

include hG hP hCG hσ hf in
/-- **Limits which correspond** belong to the same number of solutions. -/
theorem count_eq_of_limitSetoid (hxy : W.limitSetoid G x y) :
    (P.problem C).count {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} σ =
      (P.problem C).count {z | z.2 ∈ W.withLimits y ∧ z.1 ∈ V} σ := by
  classical
  obtain ⟨U, hU, b, h, h1⟩ := exists_isTurn_of_limitSetoid hG hxy
  have h2 : (isImage hP hCG hU h).transfer.isomorphism.pairs ⁻¹'
      {z | z.2 ∈ W.withLimits y ∧ z.1 ∈ V} = {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} :=
    ext fun z => and_congr_left' (h1 z.2)
  rw [← (isImage hP hCG hU h).transfer.isomorphism.count_eq (hf y).1, h2]
  exact finsum_congr fun c => if_ctx_congr .rfl
    (fun hr => hσ _ _ _ c.out.2.1 hr ⟨x, c.out.2.2.1⟩ ⟨U, hU, b, h, rfl⟩) fun _ => rfl

variable (s : ∀ k, (N k).Orbit (G k))

include hG hZ hN hP hCG hσ hf in
/-- The solutions with limits in the orbits `s` consist of parts, one for each class of limits. -/
private theorem isCounted_and_eq [Finite κ] :
    ((P.problem C).coarsen (F.AreSymmetric (W.symmetries G))).IsCounted
        {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V} σ ∧
      F.orbitNumber (W.symmetries G) (P.problem C) {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V} σ =
        W.orbitSum G (fun x => F.orbitNumber (W.symmetries Z) (P.problem C)
          {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} σ) s := by
  classical
  have (k : κ) : Finite (N k).CriticalClass := (hN k).finite
  have := Fintype.ofFinite (Quotient (W.limitSetoid G))
  have h1 := innerAutomorphisms_le_symmetries (W := W) fun k => (hG k).innerAutomorphisms_le
  have h2 := innerAutomorphisms_le_symmetries (W := W) fun k => (hZ k).innerAutomorphisms_le
  refine (Problem.isCounted_and_count_eq_sum
    (ι := {o : Quotient (W.limitSetoid G) // ∀ k, SliceDatum.orbit (G k) (o.out k) = s k})
    (K := fun o => {z | z.2 ∈ W.withLimits o.1.out ∧ z.1 ∈ V})
    (K' := {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V})
    (fun o => isCounted_coarsen h2 (isRegular_and_eq hP hCG hσ (symmetries_le hZ)
      fun _ hz => ⟨_, hz.1⟩) (hf o.1.out)) (fun z hz w hw h h' => ?_)
    (fun o z hz => ⟨⟨_, o.2, hz.1⟩, hz.2⟩) ?_ fun o z hz o' w hw _ => ?_).imp_right (·.trans ?_)
  · exact isRegular_and_eq hP hCG hσ le_rfl (fun _ hz => hz.1.imp fun _ h => h.2) z hz w hw h
      ((isGaugeEquivalent_coarsen_iff h1 hz.1.isField hw.1.isField).1 h')
  · rintro ⟨l, A⟩ ⟨hz, ⟨y, hy, hA⟩, hl⟩ -
    have h3 : W.limitSetoid G y (⟦y⟧ : Quotient (W.limitSetoid G)).out :=
      (W.limitSetoid G).symm (Quotient.mk_out y)
    obtain ⟨U, hU, b, h, h4⟩ := exists_isTurn_of_limitSetoid hG h3
    exact ⟨⟨⟦y⟧, fun k => (orbit_eq_of_limitSetoid hG h3 k).symm.trans (hy k)⟩, (l, h.carry A),
      ⟨((isImage hP hCG hU h).transfer.isomorphism.isSolution_iff l A).2 hz, (h4 A).2 hA, hl⟩,
        rfl, .rel _ _ (.inr ⟨U, hU, b, h, rfl⟩)⟩
  · rw [isGaugeEquivalent_coarsen_iff h1 hz.1.isField hw.1.isField,
      isGaugeEquivalent_coarsen_iff h2 hz.1.isField hw.1.isField]
    refine ⟨fun ⟨U, hU, b, h, h'⟩ => ?_, fun ⟨_, U, hU, h⟩ => ⟨U, symmetries_le hZ hU, h⟩⟩
    obtain rfl : o = o' := Subtype.ext (Quotient.out_equiv_out.1
      (.rel _ _ ⟨_, hz.2.1, _, hw.2.1, U, hU, b, h, h'⟩))
    exact ⟨rfl, U, mem_symmetries_of_carry_mem hG hZ hU h hz.2.1 (h' ▸ hw.2.1), b, h, h'⟩
  · rw [orbitSum, finsum_eq_sum_of_fintype, ← Finset.sum_filter,
      ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    rfl

include hG hN hP hCG hσ hf

/-- **The solutions with limits in given orbits** can be counted modulo automorphisms. -/
theorem isCounted_withOrbits [Finite κ] :
    ((P.problem C).coarsen (F.AreSymmetric (W.symmetries G))).IsCounted
      {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V} σ := by
  choose Z hZ using fun k => (hG k).exists_isStabilizer
  exact (isCounted_and_eq hG hZ hN hP hCG hσ hf s).1

include hZ hW

/-- **The number of solutions with given limits is divisible** by the number of automorphisms which
move no limits. -/
theorem relIndex_dvd_count (x : ∀ k, (N k).CriticalClass) :
    (F.innerAutomorphisms.relIndex (W.symmetries Z) : ℤ) ∣
      (P.problem C).count {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} σ :=
  Dvd.intro _ (relIndex_mul_orbitNumber
    (innerAutomorphisms_le_symmetries fun k => (hZ k).innerAutomorphisms_le)
    (isRegular_and_eq hP hCG hσ (symmetries_le hZ) fun _ hz => ⟨x, hz.1⟩)
    (fun _ hU _ hz _ => exists_carry_mem hG hZ hP hCG hU hz)
    (fun _ hz _ hU _ h => mem_innerAutomorphisms hZ hN hW hU h hz.1.isField.1 hz.2.1) (hf x))

/-- **The number of solutions modulo automorphisms** as a sum over their limits. -/
theorem orbitNumber_eq_orbitSum_relIndex [Finite κ] :
    F.orbitNumber (W.symmetries G) (P.problem C) {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V} σ =
      W.orbitSum G (fun x => (P.problem C).count {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} σ /
        F.innerAutomorphisms.relIndex (W.symmetries Z)) s := by
  refine (isCounted_and_eq hG hZ hN hP hCG hσ hf s).2.trans (congrArg (W.orbitSum G · s) ?_)
  exact funext fun x => orbitNumber_eq_div
    (innerAutomorphisms_le_symmetries fun k => (hZ k).innerAutomorphisms_le)
    (isRegular_and_eq hP hCG hσ (symmetries_le hZ) fun _ hz => ⟨x, hz.1⟩)
    (fun _ hU _ hz _ => exists_carry_mem hG hZ hP hCG hU hz)
    (fun _ hz _ hU _ h => mem_innerAutomorphisms hZ hN hW hU h hz.1.isField.1 hz.2.1) (hf x)

end Uniform

variable {W : F.Ends N ε} {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  (hG : ∀ k, (N k).IsSymmetryGroup (G k)) (hN : ∀ k, (N k).IsMorse)
  (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Family F Λ}
  {C : Λ → (M → FormSpace) → Φ} {V : Set Λ} {σ : Λ × (M → FormSpace) → ℤ}
  (hP : ∀ l, (P.metric l, P.term l) ∈ F.commutingData (W.symmetries G))
  (hCG : ∀ l A B, F.AreSymmetric (W.symmetries G) A B → C l A = C l B)
  (hσ : ∀ l A B, (P.problem C).IsSolution (l, A) → (P.problem C).IsRegular (l, A) →
    (∃ x, A ∈ W.withLimits x) → F.AreSymmetric (W.symmetries G) A B → σ (l, A) = σ (l, B))
  (hf : ∀ x, (P.problem C).IsCounted {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} σ)
include hG hN hW hP hCG hσ hf

/-- **The number of solutions with given limits is divisible** by the number of automorphisms which
are gauge transformations far out. -/
theorem hiddenOrder_dvd_count (x : ∀ k, (N k).CriticalClass) :
    (W.hiddenOrder : ℤ) ∣ (P.problem C).count {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} σ :=
  relIndex_dvd_count (fun k => (hG k).isUniformGroup) (fun k => (hG k).isStabilizer) hN
    (hasInnerEnds hW) hP hCG hσ hf x

/-- **The number of solutions modulo automorphisms** which act freely over the slices. -/
theorem orbitNumber_eq_orbitSum [Finite κ] (s : ∀ k, (N k).Orbit (G k)) :
    F.orbitNumber (W.symmetries G) (P.problem C) {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V} σ =
      W.orbitSum G (fun x => (P.problem C).count {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} σ /
        W.hiddenOrder) s :=
  orbitNumber_eq_orbitSum_relIndex (fun k => (hG k).isUniformGroup) (fun k => (hG k).isStabilizer)
    hN (hasInnerEnds hW) hP hCG hσ hf s

variable {s : ∀ k, (N k).Orbit (G k)} {L : Finset (∀ k, (N k).CriticalClass)}
  (hL : ∀ x, x ∈ L ↔ ∀ k, SliceDatum.orbit (G k) (x k) = s k)
include hL

omit [T2Space M] hN hW hG hP hCG hσ in
/-- The solutions with limits in given orbits, without the automorphisms. -/
private theorem isCounted_and_count_eq_sum :
    (P.problem C).IsCounted {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V} σ ∧
      (P.problem C).count {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V} σ =
        ∑ x ∈ L, (P.problem C).count {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} σ := by
  classical
  choose R hR hR' using fun x => (hf x).exists_finset
  have h1 {A B : M → FormSpace} (h : F.IsGaugeEquivalent A B) {x} (hA : A ∈ W.withLimits x) :
      B ∈ W.withLimits x := by
    obtain ⟨A₀, r, hA₀, h0, hr⟩ := hA
    exact ⟨A₀, r, hA₀, h0.of_isGaugeEquivalent h, hr⟩
  set S := L.biUnion R
  have h2 : ∀ z ∈ S, z ∈ (P.problem C).solutions {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V} ∧
      (P.problem C).IsRegular z := fun z hz => by
    obtain ⟨x, hx, hz⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨⟨h3, h4, h5⟩, h6⟩ := hR x z hz
    exact ⟨⟨h3, ⟨x, (hL x).1 hx, h4⟩, h5⟩, h6⟩
  have h3 : ∀ z ∈ (P.problem C).solutions {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V},
      (P.problem C).IsRegular z → ∃! r, r ∈ S ∧ r.1 = z.1 ∧ F.IsGaugeEquivalent r.2 z.2 := by
    rintro z ⟨hz, ⟨x, hx, hzx⟩, hzV⟩ hr
    obtain ⟨r, ⟨h3, h4, h5⟩, h6⟩ := hR' x z ⟨hz, hzx, hzV⟩ hr
    refine ⟨r, ⟨Finset.mem_biUnion.2 ⟨x, (hL x).2 hx, h3⟩, h4, h5⟩, ?_⟩
    rintro q ⟨hq, h7, h8⟩
    obtain ⟨y, -, hq⟩ := Finset.mem_biUnion.1 hq
    obtain rfl := eq_of_mem_withLimits (h1 h8 (hR y q hq).1.2.1) hzx
    exact h6 q ⟨hq, h7, h8⟩
  have h4 : ∀ z ∈ (P.problem C).solutions {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V},
      ∀ w ∈ (P.problem C).solutions {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V}, z.1 = w.1 →
        F.IsGaugeEquivalent z.2 w.2 → (P.problem C).IsRegular z →
          (P.problem C).IsRegular w ∧ σ z = σ w := by
    rintro z ⟨hz, ⟨x, hx, hzx⟩, hzV⟩ w ⟨hw, -, hwV⟩ h he
    exact (hf x).1 z ⟨hz, hzx, hzV⟩ w ⟨hw, h1 he hzx, hwV⟩ h he
  refine ⟨⟨h4, S, h2, h3⟩, ((P.problem C).count_eq_sum h4 h2 h3).trans ?_⟩
  rw [Finset.sum_biUnion fun x _ y _ hxy => Finset.disjoint_left.2 fun z hz hz' =>
    hxy (eq_of_mem_withLimits (hR x z hz).1.2.1 (hR y z hz').1.2.1)]
  exact Finset.sum_congr rfl fun x _ => ((P.problem C).count_eq_sum (hf x).1 (hR x) (hR' x)).symm

/-- **The number of solutions modulo automorphisms** as a quotient: all automorphisms act freely on
the solutions, apart from the gauge transformations. -/
theorem relIndex_dvd_and_orbitNumber_eq_div :
    (F.innerAutomorphisms.relIndex (W.symmetries G) : ℤ) ∣
        ∑ x ∈ L, (P.problem C).count {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} σ ∧
      F.orbitNumber (W.symmetries G) (P.problem C) {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V} σ =
        (∑ x ∈ L, (P.problem C).count {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} σ) /
          F.innerAutomorphisms.relIndex (W.symmetries G) := by
  have hG' (k : κ) := (hG k).isUniformGroup
  have hZ (k : κ) := (hG k).isStabilizer
  obtain ⟨h1, h2⟩ := isCounted_and_count_eq_sum hf hL
  have h3 := innerAutomorphisms_le_symmetries (W := W) fun k => (hG k).innerAutomorphisms_le
  have h4 := isRegular_and_eq (K := {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V}) hP hCG hσ le_rfl
    fun _ hz => hz.1.imp fun _ h => h.2
  have h5 : ∀ U ∈ W.symmetries G, ∀ z ∈ (P.problem C).solutions
      {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V}, (P.problem C).IsRegular z →
        ∃ U' ∈ W.symmetries G, U' * U⁻¹ ∈ F.innerAutomorphisms ∧ ∃ b, ∃ h : F.IsTurn F U' b,
          (z.1, h.carry z.2) ∈ (P.problem C).solutions
            {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V} := by
    rintro U hU z ⟨hz, ⟨x, hx, hzx⟩, hzV⟩ -
    obtain ⟨v, hv, U', hU', hUU⟩ :=
      exists_mem_staticSymmetries (fun k => (hG k).innerAutomorphisms_le) hU
    obtain ⟨b, h⟩ := exists_isTurn hU'
    obtain ⟨p, hp, h5⟩ := exists_permutations hG' hU'.1
    obtain ⟨K, hK, hKv⟩ := F.exists_mem_innerAutomorphisms hv
    have h6 : U = K * U' := funext fun x => LinearIsometryEquiv.ext fun q =>
      (hUU x q).trans (hKv x _).symm
    refine ⟨U', hU'.1, ?_, b, h,
      ((isImage hP hCG hU'.1 h).transfer.isomorphism.isSolution_iff z.1 z.2).2 hz,
      ⟨_, fun k => ?_, h5 b h x _ hzx⟩, hzV⟩
    · rw [h6, mul_inv_rev, mul_inv_cancel_left]
      exact inv_mem hK
    · exact ((hG k).orbit_eq_iff.2 ⟨p k, hp k, rfl⟩).symm.trans (hx k)
  have h6 : ∀ z ∈ (P.problem C).solutions {z | z.2 ∈ W.withOrbits G s ∧ z.1 ∈ V},
      ∀ U ∈ W.symmetries G, ∀ b, ∀ h : F.IsTurn F U b,
        F.IsGaugeEquivalent (h.carry z.2) z.2 → U ∈ F.innerAutomorphisms := by
    rintro z ⟨hz, ⟨x, -, A₀, r, hA₀, h5, hr⟩, -⟩ U hU b h he
    have h6 : z.2 ∈ W.withLimits x := ⟨A₀, r, hA₀, h5, hr⟩
    exact mem_innerAutomorphisms hZ hN (hasInnerEnds hW) (mem_symmetries_of_carry_mem hG' hZ hU h h6
      ⟨A₀, r, hA₀, h5.of_isGaugeEquivalent he.symm, hr⟩) h hz.isField.1 h6 he
  rw [← h2]
  exact ⟨Dvd.intro _ (relIndex_mul_orbitNumber h3 h4 h5 h6 h1), orbitNumber_eq_div h3 h4 h5 h6 h1⟩

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
