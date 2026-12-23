/-
The numbers of solutions on a cylinder modulo automorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.OrbitBoundary
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.RegularDatum
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.StaticEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detected

/-!
# Cylinders modulo automorphisms

The solutions on a cylinder with a regular perturbation which commutes with automorphisms of the
slice are counted modulo these automorphisms.  An automorphism of the bundle over the cylinder is
static up to gauge transformations, hence it acts on the limits at both ends in the same way.  The
static perturbation has the constant solutions only, and the numbers of solutions for two
perturbations differ by a boundary.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.exists_orbitBoundary_eq_one`: **the numbers of solutions**
  are the unit matrix, up to a boundary.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

variable {N : ModTwoSlice} {G : Subgroup (N.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- The elements of a group of automorphisms, with the differences of the reference connections. -/
private def Turns (G : Subgroup (N.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) : Type :=
  {z : (N.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) × (N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) //
    z.1 ∈ G ∧ N.datum.bundle.IsTurn N.datum.bundle z.1 z.2}

/-- They are symmetries of the slice. -/
private def symmetries (hG : N.datum.IsSymmetryGroup G) : N.datum.Symmetries (Turns G) where
  turn z := z.1.1
  shift z := z.1.2
  isTurn z := z.2.2
  isFreeSymmetry z := hG.isFreeSymmetry z.2.2 z.2.1

variable {W : N.datum.bundle.cylinder.Ends (fun _ : Fin 1 ⊕ Fin 1 => N.datum)
    (Sum.elim (fun _ => -1) fun _ => 1)} (hW : W.IsReindexed N.datum.cylinder (.refl _))

section

include hW

private theorem map_snd (k : Fin 1 ⊕ Fin 1) (p : ℝ × N.datum.Slice) :
    ((W.endAt k).map p).2 = p.2 := by
  rcases k with k | k
  · rw [show W.endAt (.inl k) = N.datum.cylinder.endAt (.inl k) from
      eq_of_heq (hW.endAt_heq (.inl k))]
    rfl
  · rw [show W.endAt (.inr k) = N.datum.cylinder.endAt (.inr k) from
      eq_of_heq (hW.endAt_heq (.inr k))]
    rfl

/-- The automorphisms of the bundle over a cylinder are static up to gauge transformations. -/
private theorem exists_static (hG : N.datum.bundle.innerAutomorphisms ≤ G)
    {U : ℝ × N.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ W.symmetries fun _ => G) :
    ∃ v ∈ N.datum.bundle.cylinder.gaugeGroup, ∃ u ∈ G, ∀ p q,
      U p q = v p * u p.2 q * (v p)⁻¹ := by
  obtain ⟨v, hv, h⟩ := QuaternionBundle.exists_eq_conj_zero hU.1
  have h (p : ℝ × N.datum.Slice) (q : ℍ[ℝ]) : U p q = v p * U (0, p.2) q * (v p)⁻¹ := h p.1 p.2 q
  refine ⟨v, hv, fun y => U (0, y), ?_, h⟩
  obtain ⟨K, -, hK⟩ := N.datum.bundle.cylinder.exists_mem_innerAutomorphisms hv
  obtain ⟨R, hR⟩ := hU.2
  set t := max R 0 + 1
  have ht : R < 1 * t ∧ 0 < 1 * t := by
    constructor <;> linarith [le_max_left R 0, le_max_right R 0]
  have h1 : (fun y => K ((W.endAt (.inr 0)).map (t, y))) ∈ N.datum.bundle.innerAutomorphisms :=
    ⟨_, (W.toEnd (.inr 0)).slice_mem_gaugeGroup hv ht.2, fun y => hK _⟩
  convert mul_mem (inv_mem (hG h1)) (hR (.inr 0) t ht.1) using 1
  refine funext fun y => LinearIsometryEquiv.ext fun q => ?_
  show _ = (K _).symm (U _ q)
  have h2 := h ((W.endAt (.inr 0)).map (t, y)) q
  rw [map_snd hW] at h2
  rw [LinearIsometryEquiv.eq_symm_apply, hK, h2]

/-- Static automorphisms. -/
private theorem isSymmetry (hG : N.datum.IsSymmetryGroup G) :
    W.IsSymmetry (fun (z : Turns G) p => z.1.1 p.2) (fun z _ => (symmetries hG).isTurn z) 0 where
  nonneg := le_rfl
  apply_map z k p _ := congrArg z.1.1 (map_snd hW k p)
  isFreeSymmetry z _ := (symmetries hG).isFreeSymmetry z

private theorem mem_symmetries (z : Turns G) :
    (fun p : ℝ × N.datum.Slice => z.1.1 p.2) ∈ W.symmetries fun _ => G :=
  ⟨⟨_, z.2.2.cylinder.isBundleMap⟩, 0, fun k t _ => by simpa only [map_snd hW] using z.2.1⟩

/-- Limits which correspond under automorphisms of the cylinder. -/
private theorem exists_perm (hG : N.datum.IsSymmetryGroup G) {x y : Fin 1 ⊕ Fin 1 → N.Generator}
    {A B} (hA : A ∈ W.withLimits x) (hB : B ∈ W.withLimits y)
    (h : N.datum.bundle.cylinder.AreSymmetric (W.symmetries fun _ => G) A B) :
    ∃ z : Turns G, ∀ k, (symmetries hG).perm z (x k) = y k := by
  obtain ⟨U, hU, b, h, rfl⟩ := h
  obtain ⟨v, hv, u, hu, hUV⟩ := exists_static hW hG.innerAutomorphisms_le hU
  obtain ⟨c, hc⟩ := N.datum.bundle.exists_isTurn (hG.le_automorphisms hu)
  let z : Turns G := ⟨(u, c), hu, hc⟩
  refine ⟨z, congrFun (QuaternionBundle.Ends.eq_of_mem_withLimits ?_ hB)⟩
  obtain ⟨A₀, r, hA₀, hA, hx⟩ := hA
  obtain ⟨B₀, r', hB₀, hB, hx'⟩ := ((isSymmetry hW hG).carry_mem_withLimits
    (u := fun _ => symmetries hG) (fun z : Turns G => z.2.2.cylinder) z).2
      ⟨A₀, r, hA₀, .of_isNear (.refl _ A₀), hx⟩
  have h3 := h.isGaugeEquivalent_of_conj hc.cylinder hv hUV hA₀
  exact ⟨B₀, r', hB₀, (h.inClass_carry.2 hA).trans (hB.of_isGaugeEquivalent h3.symm), hx'⟩

/-- Functions of the limits which the automorphisms of the slice keep. -/
private theorem eq_of_limitSetoid (hG : N.datum.IsSymmetryGroup G) {α : Type*}
    {f : (Fin 1 ⊕ Fin 1 → N.Generator) → α}
    (hf : ∀ (z : Turns G) x, f (fun k => (symmetries hG).perm z (x k)) = f x) {x y}
    (h : W.limitSetoid (fun _ => G) x y) : f x = f y := by
  refine Setoid.eqvGen_le (s := Setoid.ker f) ?_ h
  rintro x y ⟨A, hA, B, hB, h⟩
  obtain ⟨z, hz⟩ := exists_perm hW hG hA hB h
  exact (hf z x).symm.trans (congrArg f (funext hz))

/-- Only gauge transformations are gauge transformations at the ends. -/
private theorem hiddenOrder_eq_one : W.hiddenOrder = 1 := by
  refine Subgroup.relIndex_eq_one.2 fun U hU => ?_
  obtain ⟨v, hv, u, ⟨w, hw, hu⟩, h⟩ := exists_static hW le_rfl hU
  have hw' : (fun p : ℝ × N.datum.Slice => w p.2) ∈ N.datum.bundle.cylinder.gaugeGroup :=
    ⟨hw.1.comp_snd, fun p => hw.2 p.2⟩
  refine ⟨_, mul_mem hv hw', fun p q => ?_⟩
  rw [h, hu]
  simp [mul_assoc]

/-- Classes in the same orbit give corresponding limits. -/
private theorem limitSetoid_of_orbit_eq (hG : N.datum.IsSymmetryGroup G) {x y : N.Generator}
    (h : SliceDatum.orbit G x = SliceDatum.orbit G y) :
    W.limitSetoid (fun _ => G) (fun _ => x) fun _ => y := by
  obtain ⟨p, ⟨u, hu, c, hc, hp⟩, rfl⟩ := hG.orbit_eq_iff.1 h
  let z : Turns G := ⟨(u, c), hu, hc⟩
  obtain ⟨A, hA⟩ := W.nonempty_withLimits fun _ => x
  refine .rel _ _ ⟨A, hA, _, ?_, _, mem_symmetries hW z, _, hc.cylinder, rfl⟩
  have h1 := ((isSymmetry hW hG).carry_mem_withLimits
    (u := fun _ => symmetries hG) (fun z : Turns G => z.2.2.cylinder) z).2 hA
  convert h1 using 2
  obtain ⟨A, hA⟩ := x.exists_rep
  obtain ⟨B, hB, h2⟩ := (hp x).exists_eq hA
  obtain ⟨B', hB', h3⟩ := ((symmetries hG).carries_perm z x).exists_eq hA
  rw [← hB, ← hB']
  exact funext fun _ => congrArg _ (Subtype.ext (h2.symm.trans h3))

open Classical in
/-- The sum of the unit matrix over the limits in two orbits. -/
private theorem orbitSum_one (hG : N.datum.IsSymmetryGroup G)
    (s : Fin 1 ⊕ Fin 1 → N.datum.Orbit G) :
    W.orbitSum (fun _ => G) (fun x => if x (.inl 0) = x (.inr 0) then (1 : ZMod 2) else 0) s =
      if s (.inl 0) = s (.inr 0) then 1 else 0 := by
  unfold QuaternionBundle.Ends.orbitSum
  split_ifs with h
  · obtain ⟨b, hb⟩ := Quot.exists_rep (s (.inl 0))
    have hs (k) : s k = SliceDatum.orbit G b := by
      rcases k with k | k <;> rw [Subsingleton.elim k 0]
      · exact hb.symm
      · exact h.symm.trans hb.symm
    have h1 {o : Quotient (W.limitSetoid fun _ => G)} (ho : o.out (.inl 0) = o.out (.inr 0))
        (hos : ∀ k, SliceDatum.orbit G (o.out k) = s k) : o = ⟦fun _ => b⟧ := by
      have h2 : o.out = fun _ => o.out (.inl 0) := funext fun k => by
        rcases k with k | k <;> rw [Subsingleton.elim k 0]
        exact ho.symm
      rw [← o.out_eq, h2]
      exact Quotient.sound (limitSetoid_of_orbit_eq hW hG ((hos _).trans (hs _)))
    rw [finsum_eq_single _ ⟦fun _ => b⟧ fun o ho => ?_]
    · have h2 := Quotient.mk_out (s := W.limitSetoid fun _ => G) fun _ => b
      have h3 := eq_of_limitSetoid hW hG (f := fun x k => SliceDatum.orbit G (x k))
        (fun z x => funext fun k => (Quot.sound ⟨_, z.2.1, _, z.2.2,
          (symmetries hG).carries_perm z (x k)⟩).symm) h2
      have h4 := eq_of_limitSetoid hW hG (f := fun x => x (.inl 0) = x (.inr 0))
        (fun z x => propext ((symmetries hG).perm z).apply_eq_iff_eq) h2
      exact (if_pos fun k => (congrFun h3 k).trans (hs k).symm).trans (if_pos (h4.mpr rfl))
    · by_cases h2 : ∀ k, SliceDatum.orbit G (o.out k) = s k
      · exact (if_pos h2).trans (if_neg fun h3 => ho (h1 h3 h2))
      · exact if_neg h2
  · refine (finsum_congr fun o => ?_).trans finsum_zero
    by_cases h2 : ∀ k, SliceDatum.orbit G (o.out k) = s k
    · exact (if_pos h2).trans (if_neg fun h3 =>
        h ((h2 _).symm.trans ((congrArg _ h3).trans (h2 _))))
    · exact if_neg h2

end

variable {N' : Fin 1 ⊕ Fin 1 → ModTwoSlice}
  {G : ∀ e, Subgroup ((N' e).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {W : N.datum.bundle.cylinder.Ends (fun e => (N' e).datum) (Sum.elim (fun _ => -1) fun _ => 1)}

open Classical in
/-- **The numbers of solutions on a cylinder** modulo automorphisms are the unit matrix, up to a
boundary. -/
theorem exists_orbitBoundary_eq_one (hN : ∀ e, N' e = N)
    (hW : W.IsReindexed N.datum.cylinder (.refl _)) (hG : ∀ e, (N' e).datum.IsSymmetryGroup (G e))
    (hG' : G (.inl 0) ≍ G (.inr 0)) (hGd : (N' (.inl 0)).datum.IsDetected (G (.inl 0)))
    {P : Family N.datum.bundle.cylinder Unit} (hP : IsRegularDatum P W G univ) :
    ∃ f, ∀ s, (N.datum.bundle.cylinder.orbitNumber (W.symmetries G) (P.problem fun _ _ => ())
          {z | z.2 ∈ W.withOrbits G s} 1 : ZMod 2) + (if s (.inl 0) ≍ s (.inr 0) then 1 else 0) =
      orbitBoundary G (Sum.elim (fun _ => -1) fun _ => 1) f s := by
  obtain rfl : N' = fun _ => N := funext hN
  obtain ⟨G, rfl⟩ : ∃ G₀ : Subgroup (N.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), G = fun _ => G₀ :=
    ⟨G (.inl 0), funext fun e => by
      rcases e with e | e <;> rw [Subsingleton.elim e 0]
      exact (eq_of_heq hG').symm⟩
  have hG : N.datum.IsSymmetryGroup G := hG (.inl 0)
  have hM : HasIndexStep 2 (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N.datum.Slice) := N.datum.hasIndexStep.prod
  have hW1 (U : Set (ℝ × N.datum.Slice)) (hU : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) U)
      (hne : U.Nonempty) : ∃ p ∈ U, 0 < W.time p :=
    hW.time_eq ▸ N.datum.exists_time_pos U hU hne
  have hW2 (U : Set (ℝ × N.datum.Slice)) (hU : IsClopen U) := hW1 U (isClopenOnStrata hU)
  have hd : (symmetries hG).Detects := by
    obtain ⟨𝓣, h𝓣, h1, h2⟩ := hGd
    exact ⟨𝓣, h𝓣, fun S hS z => h1 S hS _ z.2.1 _ z.2.2, fun a ha h0 h3 => h2 a ha h0
      fun u hu c h => h3 ⟨(u, c), hu, h⟩⟩
  have hP₁ : IsKeptDatum (N := fun _ : Fin 1 ⊕ Fin 1 => N) P W
      (fun z : Turns G => z.2.2.cylinder) :=
    ⟨hP.isCylindrical, hP.exists_mem.imp fun _ h => QuaternionBundle.Ends.slicedData_subset hW2 h,
      fun z => hP.mem_commutingData _ (mem_symmetries hW z) _ _, fun x =>
        (hP.isRegularBelow.isRegularTo_self x).mono fun _ hz => ⟨hz, mem_univ _⟩⟩
  obtain ⟨f, hf, h1⟩ := exists_boundary_eq_of_isKeptDatum (N := fun _ : Fin 1 ⊕ Fin 1 => N)
    (u := fun _ => symmetries hG) (h := fun z : Turns G => z.2.2.cylinder) hM one_lt_two hW1
      (isSymmetry hW hG) (fun _ => hd) hP₁ (isKeptDatum_family (symmetries hG) hW)
  refine ⟨W.orbitSum (fun _ => G) f, fun s => ?_⟩
  have h2 := orbitSum_boundary (N := fun _ : Fin 1 ⊕ Fin 1 => N) (G := fun _ => G) (W := W)
    (fun _ => hG.isUniformGroup) (f := f) (fun x y h => eq_of_limitSetoid hW hG hf h) s
  refine Eq.trans ?_ h2
  rw [← h1]
  have hr (x : Fin 1 ⊕ Fin 1 → N.Generator) (k : ℤ) (hk : k ≤ 0) :
      (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ closure univ} k :=
    fun z hz L hL hF hi => hP.isRegularBelow.isRegularTo_self x z ⟨hz.1, hz.2.1, mem_univ _⟩ L hL
      hF (hi.trans hk)
  have hP₂ : P.IsRegularOver W (fun _ _ => ()) univ 0 :=
    ⟨hP.isCylindrical, N.datum.bundle.cylinder.theory.isCondition_of_subsingleton _, isOpen_univ,
      (toFinite _).isCompact, fun x => hr x _ le_rfl, fun x => hr x _ (by norm_num),
      fun x z _ => by simp⟩
  have h3 := QuaternionBundle.Ends.orbitNumber_eq_orbitSum (fun _ => hG)
    (fun _ => N.isMorse) hW2 (fun _ => hP.mem_commutingData)
    (fun _ _ _ _ => rfl) (V := univ) (σ := 1) (fun _ _ _ _ _ _ _ => rfl)
      (fun x => hP₂.isCounted_one le_rfl (fun _ => N.isMorse) hM hW1 (by
        rw [Module.finrank_zero_of_subsingleton]
        exact two_pos)) s
  simp only [hiddenOrder_eq_one hW, Nat.cast_one, Int.ediv_one, mem_univ, and_true] at h3
  have h4 (x : Fin 1 ⊕ Fin 1 → N.Generator) : ((N.datum.family Unit).problem fun _ _ => ()).parity
      {z | z.2 ∈ W.withLimits x} = if x (.inl 0) = x (.inr 0) then 1 else 0 := by
    rw [hW.withLimits_eq (x := SliceDatum.limits (x (.inl 0)) (x (.inr 0))) fun k => ?_]
    · exact (parity_family _ _).trans Matrix.one_apply
    · rcases k with k | k <;> rw [Subsingleton.elim k 0] <;> rfl
  simp only [h4]
  have h5 : (if s (.inl 0) ≍ s (.inr 0) then (1 : ZMod 2) else 0) = _ :=
    (if_congr heq_iff_eq rfl rfl).trans (orbitSum_one hW hG s).symm
  have : Finite (Quotient (W.limitSetoid fun _ => G)) := Quotient.finite _
  rw [h3, h5]
  simp only [QuaternionBundle.Ends.orbitSum]
  refine (congrArg (· + _) ((Int.castAddHom (ZMod 2)).map_finsum (toFinite _))).trans
    ((finsum_add_distrib (toFinite _) (toFinite _)).symm.trans (finsum_congr fun o => ?_))
  by_cases h6 : ∀ k, SliceDatum.orbit G (o.out k) = s k
  · simp only [if_pos h6]
    rfl
  · simp only [if_neg h6, map_zero, add_zero]

end FurtherProofs.Orbifold.ModTwoSlice
