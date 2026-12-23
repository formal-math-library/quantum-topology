/-
All structures on a torus from one.
-/
import Canon.Lemmas.FurtherTheorems.TorusFrames.Circle
import Canon.Lemmas.Topology.LocalDegree

/-!
# All structures on a torus from one

All values at a torus with two circles or more are invertible if those at constant frames turned
once along a circle are, for one frame in each component of the base.  For frames that depend only
on the coordinates in a finite set and turn once along a circle `i` outside it this follows by
induction on the set: turning once more along a coordinate `j` and moving the plane of the rotation
to that of `i` gives the frames before, composed with a shear of the torus.

## Main results

* `FurtherTheorems.TorusFrames.Framing.isInvertible_of_turnedOn`: this reduction.
-/

noncomputable section

open Bundle Set Function CategoryTheory HigherCat HigherCat.TwoFold HigherBord HigherBord.Torus
open scoped unitInterval Real

namespace FurtherTheorems.TorusFrames

variable {κ : Type} [Fintype κ] [DecidableEq κ] {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj} {hn : n = Fintype.card κ + 1}

namespace Framing

/-- One more coordinate on which the frames depend. -/
theorem isInvertible_turnedOn_insert (hC : IsSymmetricMonoidalComplete C) {s : Finset κ} {i j : κ}
    (hij : i ≠ j) (his : i ∉ s) (hjs : j ∉ s) {ℓ : Framing F E (κ → Circle) (Speeds κ)}
    (h : (ℓ.turnedOn s i).IsInvertible Z hn) : (ℓ.turnedOn (insert j s) i).IsInvertible Z hn := by
  refine isInvertible_of_turned hC hij ?_
  -- the plane of the second rotation is moved to that of the first
  let v : I → κ → ℝ := fun p => Real.cos (p * (π / 2)) • Pi.single j 1 +
    Real.sin (p * (π / 2)) • Pi.single i 1
  have hv : ∀ p, v p ⬝ᵥ v p = 1 := fun p => by
    simp [v, hij, hij.symm]
    nlinarith [Real.sin_sq_add_cos_sq (p * (π / 2))]
  have hvc : Continuous v := by
    have h1 : Continuous fun p : I => (p : ℝ) * (π / 2) :=
      continuous_subtype_val.mul continuous_const
    exact ((Real.continuous_cos.comp h1).smul continuous_const).add
      ((Real.continuous_sin.comp h1).smul continuous_const)
  have hp : Continuous fun z : κ → Circle => s.piecewise z 1 := continuous_pi fun k => by
    by_cases hk : k ∈ s
    · simpa [hk] using continuous_apply k
    · simpa [hk] using continuous_const
  let ℓ₁ : Framing F E (κ → Circle) (Speeds κ) :=
    ℓ.pull hp (A := fun z => turn (Pi.single i 1) (z i * z j))
      (continuous_turn continuous_const ((continuous_apply i).mul (continuous_apply j)))
      fun _ => injective_turn (single_dotProduct_single i) _
  have h₁ : ((ℓ.turnedOn (insert j s) i).turned j).Homotopic ℓ₁ := by
    refine ℓ.homotopic_pull hp (A := fun q : (κ → Circle) × I =>
      (turn (Pi.single i 1) (q.1 i)).comp (turn (v q.2) (q.1 j))) ?_ ?_ ?_ ?_
    · exact (continuous_turn continuous_const ((continuous_apply i).comp continuous_fst)).clm_comp
        (continuous_turn (hvc.comp continuous_snd) ((continuous_apply j).comp continuous_fst))
    · exact fun q => (injective_turn (single_dotProduct_single i) _).comp (injective_turn (hv _) _)
    · intro z w
      rw [total_turned, total_turnedOn, update_of_ne hij]
      congr 1
      · funext k
        by_cases hk : k = j
        · subst hk
          simp [hjs]
        · simp [Finset.piecewise, hk]
      · simp [v]
    · intro z w
      show ℓ.total _ (turn (Pi.single i 1) (z i * z j) w) = _
      rw [← turn_mul (single_dotProduct_single i)]
      simp [v]
  refine (h₁.isInvertible_iff hC).2 ?_
  -- the product of the two coordinates is a shear
  let ℓ₂ : Framing F E (κ → Circle) (Speeds κ) :=
    (ℓ.turnedOn s i).pull (f := fun z => update z i (z i * z j))
      (continuous_id.update i ((continuous_apply i).mul (continuous_apply j)))
      (A := fun _ => shearSpeeds i j 1) continuous_const fun _ => injective_shearSpeeds hij 1
  have h₂ : ℓ₁.Homotopic ℓ₂ := by
    refine ℓ.homotopic_pull hp (A := fun q : (κ → Circle) × I =>
      (turn (Pi.single i 1) (q.1 i * q.1 j)).comp (shearSpeeds i j q.2)) ?_ ?_ ?_ ?_
    · exact (continuous_turn continuous_const (((continuous_apply i).comp continuous_fst).mul
        ((continuous_apply j).comp continuous_fst))).clm_comp
          ((continuous_shearSpeeds i j).comp (continuous_subtype_val.comp continuous_snd))
    · exact fun q => (injective_turn (single_dotProduct_single i) _).comp
        (injective_shearSpeeds hij _)
    · intro z w
      show ℓ.total _ (turn (Pi.single i 1) (z i * z j) w) = _
      simp [shearSpeeds]
    · intro z w
      show ℓ.total (s.piecewise (update z i (z i * z j)) 1)
        (turn (Pi.single i 1) (update z i (z i * z j) i) (shearSpeeds i j 1 w)) = _
      rw [update_self]
      congr 1
      funext k
      by_cases hk : k = i
      · subst hk
        simp [his]
      · simp [Finset.piecewise, hk]
  refine (h₂.isInvertible_iff hC).2 ((isInvertible_iff_of_shear hC hij fun z w => ?_).2 h)
  show _ = (ℓ.turnedOn s i).total (update z i (z i * z j)) (shearSpeeds i j 1 w)
  rw [shearSpeeds_apply, one_mul]

/-- **Constant frames** over the points of one path component that turn once along a circle have
values that are invertible together. -/
theorem isInvertible_turnedOn_empty (hC : IsSymmetricMonoidalComplete C) {i j : κ} (hij : i ≠ j)
    {ℓ ℓ' : Framing F E (κ → Circle) (Speeds κ)} (hj : Joined (ℓ.base 1) (ℓ'.base 1))
    (h : (ℓ'.turnedOn ∅ i).IsInvertible Z hn) : (ℓ.turnedOn ∅ i).IsInvertible Z hn := by
  obtain ⟨γ⟩ := hj
  obtain ⟨l, hl⟩ : ∃ l : Speeds κ ≃ₗ[ℝ] E (γ 0), ∀ w,
      TotalSpace.mk' F (γ 0) (l w) = ℓ.total 1 w := by
    rw [γ.source]
    exact ⟨ℓ.frame 1, fun _ => rfl⟩
  obtain ⟨m, rfl, hm⟩ := exists_frames_of_path (F := F) γ.continuous l
  let μ : Framing F E I (Speeds κ) := ⟨γ, γ.continuous, m, hm⟩
  let H : Framing F E ((κ → Circle) × I) (Speeds κ) :=
    μ.pull continuous_snd (A := fun q => turn (Pi.single i 1) (q.1 i))
      (continuous_turn continuous_const ((continuous_apply i).comp continuous_fst))
      fun _ => injective_turn (single_dotProduct_single i) _
  have h₀ : (ℓ.turnedOn ∅ i).Homotopic (H.slice 1) := ⟨H, ext fun z w => by
    rw [total_turnedOn, Finset.piecewise_empty, ← hl]
    rfl, rfl⟩
  refine (h₀.isInvertible_iff hC).2 ?_
  obtain ⟨A, hA, hμ⟩ := exists_total_eq μ ℓ' (p := 1) (q := 1) γ.target
  have hturn : Continuous fun q : (κ → Circle) × I => turn (Pi.single i 1) (q.1 i) :=
    continuous_turn continuous_const ((continuous_apply i).comp continuous_fst)
  have hinj : ∀ {B : Speeds κ →L[ℝ] Speeds κ}, B.det ≠ 0 → Injective B := fun hB =>
    (injective_iff_map_eq_zero _).2 fun _ => ContinuousLinearMap.eq_zero_of_det_ne_zero hB
  -- paths of linear maps give homotopies
  have key : ∀ B : Speeds κ →L[ℝ] Speeds κ, Injective B → 0 < (A.comp B).det →
      (∀ w, B (B w) = w) → ∀ ℓ'' : Framing F E (κ → Circle) (Speeds κ),
        (∀ z w, ℓ''.total z w = ℓ'.total 1 (B (turn (Pi.single i 1) (z i) w))) →
          (H.slice 1).Homotopic ℓ'' := fun B hB hAB hBB ℓ'' hℓ'' => by
    obtain ⟨Γ, hΓ, h0, h1, hd⟩ := (A.comp B).exists_path_of_det_pos hAB
    refine ℓ'.homotopic_pull (f := fun _ => 1) continuous_const
      (A := fun q : (κ → Circle) × I => (Γ q.2).comp (B.comp (turn (Pi.single i 1) (q.1 i))))
      ((hΓ.comp (continuous_subtype_val.comp continuous_snd)).clm_comp
        (continuous_const.clm_comp hturn))
      (fun q => (hinj (hd _)).comp (hB.comp (injective_turn (single_dotProduct_single i) _)))
      (fun z w => ?_) fun z w => ?_
    · show μ.total 1 _ = ℓ'.total 1 (Γ 0 _)
      rw [h0, hμ]
      exact congrArg (fun w => ℓ'.total 1 (A w)) (hBB _).symm
    · show _ = ℓ'.total 1 (Γ 1 _)
      rw [h1, hℓ'']
      rfl
  rcases hA.lt_or_gt with hneg | hpos
  · let R : Speeds κ →L[ℝ] Speeds κ := shearSpeeds j j (-2)
    have hR : R.det = -1 := by
      have e : (R : Speeds κ →ₗ[ℝ] Speeds κ) = LinearMap.transvection
          ((-2 : ℝ) • (LinearMap.proj j).comp (LinearMap.fst ℝ (κ → ℝ) ℝ)) (Pi.single j 1, 0) := by
        ext <;> simp [R, shearSpeeds, LinearMap.transvection, mul_assoc]
      show LinearMap.det (R : Speeds κ →ₗ[ℝ] Speeds κ) = -1
      rw [e, LinearMap.transvection.det]
      simp
      norm_num
    have hR' : ∀ w : Speeds κ, R w = (update w.1 j (-w.1 j), w.2) := fun w =>
      (shearSpeeds_apply j j _ w).trans (by rw [show w.1 j + -2 * w.1 j = -w.1 j by ring])
    have hRR : ∀ w : Speeds κ, R (R w) = w := fun w => by simp [hR']
    have hRi : Injective R := fun v w hvw => by rw [← hRR v, hvw, hRR]
    let ν : Framing F E (κ → Circle) (Speeds κ) := ℓ'.pull (f := fun _ => 1) continuous_const
      (A := fun z => R.comp (turn (Pi.single i 1) (z i)))
      (continuous_const.clm_comp (continuous_turn continuous_const (continuous_apply i)))
      fun _ => hRi.comp (injective_turn (single_dotProduct_single i) _)
    refine ((key R hRi ?_ hRR ν fun _ _ => rfl).isInvertible_iff hC).2
      ((isInvertible_iff_of_inv hC (j := j) fun z w => ?_).2 h)
    · have e : (A.comp R).det = A.det * R.det := LinearMap.det_comp _ _
      rw [e, hR]
      linarith
    · rw [total_turnedOn, Finset.piecewise_empty, update_of_ne hij]
      refine congrArg (ℓ'.total 1) ?_
      show turn _ _ _ = R (turn (Pi.single i 1) (z i) w)
      rw [hR', turn_apply, turn_apply]
      refine Prod.ext (funext fun k => ?_) (by simp [hij])
      by_cases hk : k = j
      · subst hk
        simp [hij.symm]
      · simp [hk, hij]
  · exact ((key (ContinuousLinearMap.id ℝ _) injective_id hpos (fun _ => rfl) _ fun z w => by
      rw [total_turnedOn, Finset.piecewise_empty]; rfl).isInvertible_iff hC).2 h

/-- **All structures on a torus from one in each component.** -/
theorem isInvertible_of_turnedOn (hC : IsSymmetricMonoidalComplete C) {i j : κ} (hij : i ≠ j)
    (h : ∀ x : X, ∃ ℓ : Framing F E (κ → Circle) (Speeds κ), Joined x (ℓ.base 1) ∧
      (ℓ.turnedOn ∅ i).IsInvertible Z hn) (ℓ : Framing F E (κ → Circle) (Speeds κ)) :
    ℓ.IsInvertible Z hn := by
  have key : ∀ s : Finset κ, i ∉ s → (ℓ.turnedOn s i).IsInvertible Z hn := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨ℓ', hℓ', h'⟩ := h (ℓ.base 1)
      exact fun _ => isInvertible_turnedOn_empty hC hij hℓ' h'
    | insert k s hk ih =>
      intro hi
      rw [Finset.mem_insert, not_or] at hi
      exact isInvertible_turnedOn_insert hC hi.1 hi.2 hk (ih hi.2)
  refine isInvertible_of_turned hC hij.symm ?_
  have e : ℓ.turned i = ℓ.turnedOn (Finset.univ.erase i) i := ext fun z w => by
    rw [total_turned, total_turnedOn]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]
  exact e ▸ key _ (Finset.notMem_erase i _)

end Framing

end FurtherTheorems.TorusFrames
