import Canon.Lemmas.Checks.StringLinkMeridians
import Canon.Lemmas.Kontsevich.Bracketed.NilpotentExtension

/-!
# Series for the group of a string link

The group of a string link has homomorphisms to series with given values, of constant term `1`, at
the meridians of the top face.  Their values at the meridians of the bottom face are determined by
words for the longitudes: they are those of the top face, conjugated by the words.

## Main results

* `FurtherNotions.BracketedIntegral.exists_hom_meridian`: the homomorphisms.
* `FurtherNotions.BracketedIntegral.bottom_sub_mem_degreeGE_iff`: the values at the bottom agree up to a
  degree exactly when the Magnus expansions of the words do.
* `FurtherNotions.BracketedIntegral.component_bottom`: the first term of the values at the bottom.
-/

namespace FurtherNotions.BracketedIntegral

open GradedCompletion MulOpposite
open scoped commutatorElement

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

/-- The meridian of a string in the bottom face, carried up along the front edge. -/
noncomputable abbrev bottomMeridian (hL : L.IsStringLink p) (j : Fin n) :
    (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ :=
  op (.fromPath (.mk (L.frontEdge.trans ((hL.meridianLoopBottom j).trans L.frontEdge.symm))))

section Graded

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜]

/-- **Series with given values at the meridians.** For every string link and all series with the
constant term `1`, one for each string, there is a homomorphism of the group of the string link to
series with the constant term `1` that has these values at the meridians of the top face. -/
theorem exists_hom_meridian (hL : L.IsStringLink p) {u : Fin n → (GradedCompletion 𝒜)ˣ}
    (hu : ∀ i, component 𝒜 0 (u i : GradedCompletion 𝒜) = 1) :
    ∃ ρ : (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ →* (GradedCompletion 𝒜)ˣ,
      (∀ g, component 𝒜 0 (ρ g : GradedCompletion 𝒜) = 1) ∧
        ρ.comp hL.meridianHom = FreeGroup.lift u := by
  refine exists_extension (fun k g => ?_)
    (fun k _ => Checks.StringLinkMeridians.mem_lowerCentralSeries_of_meridianHom hL) fun w => ?_
  · obtain ⟨x, hx⟩ := (Checks.StringLinkMeridians.bijective_map_meridianHom hL k).2 g
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨w, QuotientGroup.eq.1 hx⟩
  · induction w using FreeGroup.induction_on with
    | C1 => rw [map_one, Units.val_one, component_zero_one]
    | of x => rw [FreeGroup.lift_apply_of]; exact hu _
    | inv_of x hx =>
      rw [map_inv]
      exact component_zero_of_mul_eq_one (Units.mul_inv _) hx
    | mul a b ha hb => rw [map_mul, Units.val_mul, component_zero_mul, ha, hb, one_mul]

/-- The value of a meridian times that of a word for the longitude of the string is the value of the
word times that of the meridian of the bottom face, up to the level of the word. -/
theorem mul_sub_mul_bottom_mem_degreeGE {hL : L.IsStringLink p} {k : ℕ} {j : Fin n}
    {w : FreeGroup (Fin n)} (hw : hL.IsZeroFramedLongitudeWord k j w)
    {ρ : (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ →* (GradedCompletion 𝒜)ˣ}
    (h0 : ∀ g, component 𝒜 0 (ρ g : GradedCompletion 𝒜) = 1) :
    (ρ (hL.meridianHom (.of j)) : GradedCompletion 𝒜) * ρ (hL.meridianHom w) -
      ρ (hL.meridianHom w) * ρ (bottomMeridian hL j) ∈ degreeGE 𝒜 (k + 2) := by
  obtain ⟨-, d, c, hc, hζ⟩ := hw
  have hrel := hL.meridianHom_of_mul_longitude hc
  set lam := op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc)))
  set ζ := (hL.meridianHom w)⁻¹ * lam with hζ'
  have hx : ⁅ζ, bottomMeridian hL j⁆ ∈ (⊤ : Subgroup (FundamentalGroup ↥L.complement
      L.basePoint)ᵐᵒᵖ).lowerCentralSeries (k + 1) :=
    Subgroup.commutator_mem_commutator hζ (Subgroup.mem_top _)
  have e : hL.meridianHom (.of j) * hL.meridianHom w =
      hL.meridianHom w * (⁅ζ, bottomMeridian hL j⁆ * bottomMeridian hL j) := by
    rw [← mul_inv_cancel_left (hL.meridianHom w) lam, ← hζ'] at hrel
    rw [commutatorElement_def, eq_mul_inv_of_mul_eq ((mul_assoc _ _ _).trans hrel)]
    group
  have h := mul_mem_degreeGE (show (ρ (hL.meridianHom w) : GradedCompletion 𝒜) ∈ degreeGE 𝒜 0 by
    simp) (mul_mem_degreeGE (sub_one_mem_degreeGE_of_mem_lowerCentralSeries h0 _ hx)
      (show (ρ (bottomMeridian hL j) : GradedCompletion 𝒜) ∈ degreeGE 𝒜 0 by simp))
  rw [← Units.val_mul, ← map_mul, e, map_mul, map_mul, Units.val_mul, Units.val_mul, ← mul_sub,
    ← sub_one_mul]
  simpa using h

/-- When the value of the word starts in the degree `r`, which is at most its level, the values of
the meridians of the two faces differ from the degree `r + 1` on, there by a commutator. -/
theorem bottom_sub_top {hL : L.IsStringLink p} {k r : ℕ} {j : Fin n} {w : FreeGroup (Fin n)}
    (hw : hL.IsZeroFramedLongitudeWord k j w) (hr : r ≤ k)
    {ρ : (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ →* (GradedCompletion 𝒜)ˣ}
    (h0 : ∀ g, component 𝒜 0 (ρ g : GradedCompletion 𝒜) = 1)
    (hP : (ρ (hL.meridianHom w) : GradedCompletion 𝒜) - 1 ∈ degreeGE 𝒜 r) :
    (ρ (bottomMeridian hL j) : GradedCompletion 𝒜) - ρ (hL.meridianHom (.of j)) ∈
        degreeGE 𝒜 (r + 1) ∧
      component 𝒜 (r + 1)
          ((ρ (bottomMeridian hL j) : GradedCompletion 𝒜) - ρ (hL.meridianHom (.of j))) =
        component 𝒜 1 (ρ (hL.meridianHom (.of j)) : GradedCompletion 𝒜) *
            component 𝒜 r ((ρ (hL.meridianHom w) : GradedCompletion 𝒜) - 1) -
          component 𝒜 r ((ρ (hL.meridianHom w) : GradedCompletion 𝒜) - 1) *
            component 𝒜 1 (ρ (bottomMeridian hL j) : GradedCompletion 𝒜) := by
  have h := mul_sub_mul_bottom_mem_degreeGE hw h0
  have hE := sub_one_mem_degreeGE_one (h0 (hL.meridianHom (.of j)))
  have hB := sub_one_mem_degreeGE_one (h0 (bottomMeridian hL j))
  have h1 : ∀ x : GradedCompletion 𝒜, component 𝒜 1 (x - 1) = component 𝒜 1 x := fun x => by
    rw [map_sub, component_one, if_neg one_ne_zero, sub_zero]
  have e : (ρ (bottomMeridian hL j) : GradedCompletion 𝒜) - ρ (hL.meridianHom (.of j)) =
      ((ρ (hL.meridianHom (.of j)) : GradedCompletion 𝒜) - 1) *
          ((ρ (hL.meridianHom w) : GradedCompletion 𝒜) - 1) -
        ((ρ (hL.meridianHom w) : GradedCompletion 𝒜) - 1) *
          ((ρ (bottomMeridian hL j) : GradedCompletion 𝒜) - 1) -
        ((ρ (hL.meridianHom (.of j)) : GradedCompletion 𝒜) * ρ (hL.meridianHom w) -
          ρ (hL.meridianHom w) * ρ (bottomMeridian hL j)) := by
    simp only [mul_sub, sub_mul, mul_one, one_mul]
    abel
  rw [e]
  have h' := degreeGE_antitone 𝒜 (by omega : r + 1 ≤ k + 2) h
  refine ⟨sub_mem (sub_mem ?_ (mul_mem_degreeGE hP hB)) h', ?_⟩
  · rw [add_comm]
    exact mul_mem_degreeGE hE hP
  · rw [map_sub, mem_degreeGE.1 h (r + 1) (by omega), sub_zero, map_sub,
      component_add_mul_of_mem_degreeGE hP hB, add_comm r 1,
      component_add_mul_of_mem_degreeGE hE hP, h1, h1]

/-- The linear term of the value of a meridian of the bottom face is that of the top face. -/
theorem component_one_bottom {hL : L.IsStringLink p} {k : ℕ} {j : Fin n} {w : FreeGroup (Fin n)}
    (hw : hL.IsZeroFramedLongitudeWord k j w)
    {ρ : (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ →* (GradedCompletion 𝒜)ˣ}
    (h0 : ∀ g, component 𝒜 0 (ρ g : GradedCompletion 𝒜) = 1) :
    component 𝒜 1 (ρ (bottomMeridian hL j) : GradedCompletion 𝒜) =
      component 𝒜 1 (ρ (hL.meridianHom (.of j)) : GradedCompletion 𝒜) := by
  have h := (bottom_sub_top hw k.zero_le h0 (by simp)).2
  rwa [map_sub, map_sub, h0, component_zero_one, sub_self, mul_zero, zero_mul, sub_self, zero_add,
    sub_eq_zero] at h

end Graded

section Free

open FreeAlgebra

variable {hL : L.IsStringLink p} {k : ℕ} {j : Fin n} {w : FreeGroup (Fin n)}

/-- **Two string links.** Let two homomorphisms to series have the same values, with the linear
terms `A_i`, at the meridians of the top faces.  Then their values at the meridians of the bottom
faces agree below the degree `k + 2` exactly when the Magnus expansions of words of level `k` for
the longitudes agree below the degree `k + 1`. -/
theorem bottom_sub_mem_degreeGE_iff {R : Type*} [CommRing R] {p' : Fin n → ℝ} {L' : TangleB n 0}
    {hL' : L'.IsStringLink p'} {w' : FreeGroup (Fin n)} (hw : hL.IsZeroFramedLongitudeWord k j w)
    (hw' : hL'.IsZeroFramedLongitudeWord k j w')
    {u : Fin n → (GradedCompletion (gradedPart R (Fin n)))ˣ}
    (hu : ∀ i, component _ 1 (u i : GradedCompletion (gradedPart R (Fin n))) = ι R i)
    {ρ : (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ →*
      (GradedCompletion (gradedPart R (Fin n)))ˣ}
    {ρ' : (FundamentalGroup ↥L'.complement L'.basePoint)ᵐᵒᵖ →*
      (GradedCompletion (gradedPart R (Fin n)))ˣ}
    (h0 : ∀ g, component _ 0 (ρ g : GradedCompletion (gradedPart R (Fin n))) = 1)
    (h0' : ∀ g, component _ 0 (ρ' g : GradedCompletion (gradedPart R (Fin n))) = 1)
    (hρ : ρ.comp hL.meridianHom = FreeGroup.lift u)
    (hρ' : ρ'.comp hL'.meridianHom = FreeGroup.lift u) :
    (ρ (bottomMeridian hL j) : GradedCompletion (gradedPart R (Fin n))) -
        ρ' (bottomMeridian hL' j) ∈ degreeGE _ (k + 2) ↔
      (FreeGroup.magnus R (Fin n) w : GradedCompletion (gradedPart R (Fin n))) -
        FreeGroup.magnus R (Fin n) w' ∈ degreeGE _ (k + 1) := by
  have e : ∀ x, ρ (hL.meridianHom x) = FreeGroup.lift u x := fun x => DFunLike.congr_fun hρ x
  have e' : ∀ x, ρ' (hL'.meridianHom x) = FreeGroup.lift u x := fun x => DFunLike.congr_fun hρ' x
  have hB := component_one_bottom hw h0
  have h := mul_sub_mul_bottom_mem_degreeGE hw h0
  have h' := mul_sub_mul_bottom_mem_degreeGE hw' h0'
  simp only [e, e'] at h h' hB
  have hu0 : ∀ i, component _ 0 (FreeGroup.lift u (.of i) :
      GradedCompletion (gradedPart R (Fin n))) = 1 := fun i => by rw [← e, h0]
  have hu1 : ∀ i, component _ 1 (FreeGroup.lift u (.of i) :
      GradedCompletion (gradedPart R (Fin n))) = ι R i := fun i => by
    rw [FreeGroup.lift_apply_of, hu]
  refine ⟨fun hBB => FreeGroup.magnus_sub_mem_degreeGE_of_congruence hu0 hu1 hw.1 hw'.1 (h0 _)
    (hB.trans (hu1 j)) hBB h h', fun hm => ?_⟩
  have hP := (FreeGroup.agree_iff_magnus_agree hu0 hu1).2 hm
  have hE := sub_one_mem_degreeGE_one (hu0 j)
  have hB := sub_one_mem_degreeGE_one (h0 (bottomMeridian hL j))
  have e1 : (↑(FreeGroup.lift u w') : GradedCompletion (gradedPart R (Fin n))) *
      ((ρ (bottomMeridian hL j) : GradedCompletion (gradedPart R (Fin n))) -
        ρ' (bottomMeridian hL' j)) =
      ((↑(FreeGroup.lift u (.of j)) : GradedCompletion (gradedPart R (Fin n))) - 1) *
          (↑(FreeGroup.lift u w) - ↑(FreeGroup.lift u w')) -
        (↑(FreeGroup.lift u w) - ↑(FreeGroup.lift u w')) * (↑(ρ (bottomMeridian hL j)) - 1) -
        ((↑(FreeGroup.lift u (.of j)) * ↑(FreeGroup.lift u w) -
            ↑(FreeGroup.lift u w) * ↑(ρ (bottomMeridian hL j))) -
          (↑(FreeGroup.lift u (.of j)) * ↑(FreeGroup.lift u w') -
            ↑(FreeGroup.lift u w') * ↑(ρ' (bottomMeridian hL' j)))) := by
    simp only [mul_sub, sub_mul, mul_one, one_mul]
    abel
  have h1 := degreeGE_antitone _ (by omega : k + 2 ≤ 1 + (k + 1)) (mul_mem_degreeGE hE hP)
  have h2 := mul_mem_degreeGE hP hB
  have h3 := sub_mem (sub_mem h1 h2) (sub_mem h h')
  rw [← e1] at h3
  have h4 := mul_mem_degreeGE (show (↑(FreeGroup.lift u w')⁻¹ :
    GradedCompletion (gradedPart R (Fin n))) ∈ degreeGE _ 0 by simp) h3
  rwa [Units.inv_mul_cancel_left, zero_add] at h4

/-- **The first term.** Let the word `w` of level `k` represent the longitude of the string `j`, and
let its Magnus expansion agree up to the degree `k` with that of a word `w'` in the `k`-th term of
the lower central series. Then the values of the meridians of the two faces agree up to the degree
`k`, and in the degree `k + 1` they differ by the commutator of `A_j` with the class of `w'`. -/
theorem component_bottom {K : Type*} [Field K] [CharZero K] (hk : 1 ≤ k)
    (hw : hL.IsZeroFramedLongitudeWord k j w) {w' : FreeGroup (Fin n)}
    (hwk : w' ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries (k - 1))
    (hww : (FreeGroup.magnus K (Fin n) w : GradedCompletion (gradedPart K (Fin n))) -
      FreeGroup.magnus K (Fin n) w' ∈ degreeGE (gradedPart K (Fin n)) (k + 1))
    {u : Fin n → (GradedCompletion (gradedPart K (Fin n)))ˣ}
    (hu : ∀ i, component _ 1 (u i : GradedCompletion (gradedPart K (Fin n))) = ι K i)
    {ρ : (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ →*
      (GradedCompletion (gradedPart K (Fin n)))ˣ}
    (h0 : ∀ g, component _ 0 (ρ g : GradedCompletion (gradedPart K (Fin n))) = 1)
    (hρ : ρ.comp hL.meridianHom = FreeGroup.lift u) :
    (↑(ρ (bottomMeridian hL j)) - ↑(u j) : GradedCompletion (gradedPart K (Fin n))) ∈
        degreeGE _ (k + 1) ∧
      component _ (k + 1)
          (↑(ρ (bottomMeridian hL j)) - ↑(u j) : GradedCompletion (gradedPart K (Fin n))) =
        ι K j * FreeLieAlgebra.toFreeAlgebra K (Fin n) (FreeGroup.lieClass K k w') -
          FreeLieAlgebra.toFreeAlgebra K (Fin n) (FreeGroup.lieClass K k w') * ι K j := by
  have e : ∀ x, ρ (hL.meridianHom x) = FreeGroup.lift u x := fun x => DFunLike.congr_fun hρ x
  have hu0 : ∀ i, component _ 0 (FreeGroup.lift u (.of i) :
      GradedCompletion (gradedPart K (Fin n))) = 1 := fun i => by rw [← e, h0]
  have hu1 : ∀ i, component _ 1 (FreeGroup.lift u (.of i) :
      GradedCompletion (gradedPart K (Fin n))) = ι K i := fun i => by
    rw [FreeGroup.lift_apply_of, hu]
  obtain ⟨hw0, hwlow, hwk⟩ := FreeGroup.component_eq_of_mem_lowerCentralSeries
    (φ := FreeGroup.lift u) (q := (1 : K)) hu0 (fun x => by rw [hu1, one_smul]) hk hwk
  have hd : ∀ d ≤ k,
      component _ d (FreeGroup.lift u w : GradedCompletion (gradedPart K (Fin n))) =
        component _ d (FreeGroup.lift u w' : GradedCompletion (gradedPart K (Fin n))) := fun d hd => by
    have h := mem_degreeGE.1 ((FreeGroup.agree_iff_magnus_agree hu0 hu1).2 hww) d (by omega)
    rwa [map_sub, sub_eq_zero] at h
  have hP : (ρ (hL.meridianHom w) : GradedCompletion (gradedPart K (Fin n))) - 1 ∈
      degreeGE _ k := by
    refine mem_degreeGE.2 fun d hdk => ?_
    rw [e, map_sub, component_one, hd d hdk.le]
    split_ifs with hd0
    · rw [hd0, hw0, sub_self]
    · rw [hwlow d (Nat.pos_of_ne_zero hd0) hdk, sub_zero]
  have h := bottom_sub_top hw le_rfl h0 hP
  rwa [component_one_bottom hw h0, map_sub _ _ 1, component_one, if_neg (by omega), sub_zero, e, e,
    FreeGroup.lift_apply_of, hu, hd k le_rfl, hwk, one_pow, one_smul] at h

end Free

end FurtherNotions.BracketedIntegral
