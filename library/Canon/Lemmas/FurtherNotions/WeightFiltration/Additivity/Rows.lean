/-
The second pages of a push-out of semi-simplicial varieties.
-/
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.FurtherNotions.WeightFiltration.Additivity.Extension
import Canon.Lemmas.FurtherNotions.WeightFiltration.Degeneration

/-!
# Second pages of push-outs

Let `S` be the push-out of `P` and `Q` over `R`, where `R` is a summand of each level of `P`.  On
the cohomology of the levels there is the short exact sequence `0 → S → P × Q → R → 0`.  So the
alternating sums of the dimensions of the second pages are additive.

## Main definitions

* `FurtherNotions.WeightFiltration.TruncationHom.pull`: the pull-back on the cohomology of a level.

## Main results

* `FurtherNotions.WeightFiltration.Extension.sum_finrank_secondPage`
-/

open AlgebraicTopology FurtherTheory Module Module.Grassmannian Topology Finset

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {m : ℕ}

/-- The cohomology of a smooth projective variety is finite-dimensional. -/
instance (S : SmoothProjectiveVariety) (q : ℕ) :
    Module.Finite ℚ (singularCohomologyB ℚ S.points ℚ q) := by
  obtain ⟨N, hN⟩ := S.isZariskiClosed.exists_isHomologyFinite
  exact hN.finite_singularCohomologyB_rat q

section SecondPage

variable (X : SmoothTruncation pointPair m) (q : ℕ)

/-- The maps between the cohomology of the levels form a complex. -/
theorem firstPageD_firstPageD (p : ℕ) (h : p + 1 + 1 < m)
    (c : singularCohomologyB ℚ (X.obj ⟨p, by omega⟩).points ℚ q) :
    firstPageD X q (p + 1) h (firstPageD X q p (Nat.lt_of_succ_lt h) c) = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact (congrArg _ (firstPageD_mk φ)).trans ((firstPageD_mk _).trans
    ((congrArg Submodule.Quotient.mk (Subtype.ext
      (((singularCochains ℚ).levels X).faceSum_faceSum p h q φ.1))).trans
        (Submodule.Quotient.mk_zero _)))

/-- In the first column the second page is the kernel of the first differential. -/
theorem finrank_secondPage_zero (h : 0 + 1 < m) :
    finrank ℚ (secondPage X q 0 h) = finrank ℚ (LinearMap.ker (firstPageD X q 0 h)) :=
  (Submodule.quotEquivOfEqBot _ (Submodule.comap_bot _ |>.trans
    (Submodule.ker_subtype _))).finrank_eq

/-- The dimension of a later member of the second page from the kernels of two differentials. -/
theorem finrank_secondPage_succ (p : ℕ) (h : p + 1 + 1 < m) :
    (finrank ℚ (secondPage X q (p + 1) h) : ℤ) =
      finrank ℚ (LinearMap.ker (firstPageD X q (p + 1) h)) +
        finrank ℚ (LinearMap.ker (firstPageD X q p (Nat.lt_of_succ_lt h))) -
          finrank ℚ (singularCohomologyB ℚ (X.obj ⟨p, by omega⟩).points ℚ q) := by
  have h1 : finrank ℚ (secondPage X q (p + 1) h) + finrank ℚ ((faceRange X q (p + 1)
      (Nat.lt_of_succ_lt h)).submoduleOf (LinearMap.ker (firstPageD X q (p + 1) h))) =
        finrank ℚ (LinearMap.ker (firstPageD X q (p + 1) h)) :=
    Submodule.finrank_quotient_add_finrank _
  have h2 := (firstPageD X q p (Nat.lt_of_succ_lt h)).finrank_range_add_finrank_ker
  have h3 : finrank ℚ ((faceRange X q (p + 1) (Nat.lt_of_succ_lt h)).submoduleOf
      (LinearMap.ker (firstPageD X q (p + 1) h))) =
        finrank ℚ (LinearMap.range (firstPageD X q p (Nat.lt_of_succ_lt h))) :=
    (Submodule.submoduleOfEquivOfLe (by
      rintro _ ⟨c, rfl⟩
      exact firstPageD_firstPageD X q p h c)).finrank_eq
  omega

end SecondPage

section LinearAlgebra

variable {K : Type*} [Field K] {A B C D : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
  [Module K B] [FiniteDimensional K B] [AddCommGroup C] [Module K C] [FiniteDimensional K C]
  [AddCommGroup D] [Module K D] {u : A →ₗ[K] B} {v : A →ₗ[K] C} {s : B →ₗ[K] D} {t : C →ₗ[K] D}

/-- The dimensions of subspaces in a cartesian square. -/
theorem finrank_add_finrank_of_square (huv : ∀ a, u a = 0 → v a = 0 → a = 0)
    (hst : ∀ a, s (u a) = t (v a)) (hex : ∀ b c, s b = t c → ∃ a, u a = b ∧ v a = c)
    {A' : Submodule K A} {B' : Submodule K B} {C' : Submodule K C} {D' : Submodule K D}
    (hA : ∀ a, a ∈ A' ↔ u a ∈ B' ∧ v a ∈ C') (ht : ∀ c ∈ C', t c ∈ D')
    (hs : ∀ b ∈ B', s b ∈ D') (hD : ∀ d ∈ D', ∃ b ∈ B', s b = d) :
    finrank K A' + finrank K D' = finrank K B' + finrank K C' := by
  let i : A' →ₗ[K] B' × C' := (u.restrict fun a ha => ((hA a).1 ha).1).prod
    (v.restrict fun a ha => ((hA a).1 ha).2)
  let j : B' × C' →ₗ[K] D' := (s.restrict hs).coprod (-t.restrict ht)
  have hj' (x : B' × C') : (j x : D) = s x.1 - t x.2 := (sub_eq_add_neg (s x.1.1) (t x.2.1)).symm
  have hi : Function.Injective i := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact Subtype.ext (huv a (congrArg (fun x => x.1.1) ha) (congrArg (fun x => x.2.1) ha))
  have hj : Function.Surjective j := by
    rintro ⟨d, hd⟩
    obtain ⟨b, hb, rfl⟩ := hD d hd
    exact ⟨(⟨b, hb⟩, 0), Subtype.ext ((hj' _).trans (by simp))⟩
  have hij : LinearMap.range i = LinearMap.ker j := by
    ext x
    rw [LinearMap.mem_ker, ← Submodule.coe_eq_zero, hj', sub_eq_zero]
    constructor
    · rintro ⟨a, rfl⟩
      exact hst a
    · intro h
      obtain ⟨a, hb, hc⟩ := hex _ _ h
      exact ⟨⟨a, (hA a).2 ⟨hb ▸ x.1.2, hc ▸ x.2.2⟩⟩, Prod.ext (Subtype.ext hb) (Subtype.ext hc)⟩
  have h1 := j.finrank_range_add_finrank_ker
  rw [← hij, LinearMap.finrank_range_of_inj hi, finrank_prod,
    LinearMap.range_eq_top.2 hj, finrank_top] at h1
  omega

end LinearAlgebra

section Sum

variable {N S : SmoothProjectiveVariety} {q : ℕ}

/-- The inclusion of the first part of a disjoint union, as a continuous map. -/
def sumInlMap (N S : SmoothProjectiveVariety) : C(N.points, (sum N S).points) :=
  ⟨sumInl N S, (sumHomeo N S).continuous.comp continuous_inl⟩

/-- The inclusion of the second part of a disjoint union, as a continuous map. -/
def sumInrMap (N S : SmoothProjectiveVariety) : C(S.points, (sum N S).points) :=
  ⟨sumInr N S, (sumHomeo N S).continuous.comp continuous_inr⟩

/-- The cohomology of a disjoint union of varieties is that of the disjoint union of
their points. -/
theorem map_sumHomeo_bijective : Function.Bijective (singularCohomologyB.map ℚ ℚ q
    (sumHomeo N S : C(N.points ⊕ S.points, (sum N S).points))) := by
  refine Function.bijective_iff_has_inverse.2 ⟨singularCohomologyB.map ℚ ℚ q
    ((sumHomeo N S).symm : C((sum N S).points, N.points ⊕ S.points)), fun c => ?_, fun c => ?_⟩
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      Homeomorph.toContinuousMap_comp_symm, singularCohomologyB.map_id, LinearMap.id_apply]
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      Homeomorph.symm_comp_toContinuousMap, singularCohomologyB.map_id, LinearMap.id_apply]

/-- A class on a disjoint union vanishes when its restrictions to the two parts do. -/
theorem eq_zero_of_map_sumInlMap {c : singularCohomologyB ℚ (sum N S).points ℚ q}
    (h1 : singularCohomologyB.map ℚ ℚ q (sumInlMap N S) c = 0)
    (h2 : singularCohomologyB.map ℚ ℚ q (sumInrMap N S) c = 0) : c = 0 := by
  refine map_sumHomeo_bijective.1 (Eq.trans
    (singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℚ ℚ q _ ?_ ?_)
    (map_zero _).symm)
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    exact h1
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    exact h2

/-- Two classes on the parts of a disjoint union come from one class. -/
theorem exists_map_sumInlMap_eq (c : singularCohomologyB ℚ N.points ℚ q)
    (d : singularCohomologyB ℚ S.points ℚ q) :
    ∃ e, singularCohomologyB.map ℚ ℚ q (sumInlMap N S) e = c ∧
      singularCohomologyB.map ℚ ℚ q (sumInrMap N S) e = d := by
  obtain ⟨e, rfl, rfl⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℚ ℚ q c d
  obtain ⟨e, rfl⟩ := map_sumHomeo_bijective.2 e
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    ← singularCohomologyB.map_comp]
  exact ⟨e, rfl, rfl⟩

end Sum

namespace TruncationHom

variable {D X : SmoothTruncation pointPair m} (f : TruncationHom le_rfl D X)

/-- The pull-back on the rational cohomology of a level. -/
def pull (q p : ℕ) (hp : p < m) : singularCohomologyB ℚ (X.obj ⟨p, hp⟩).points ℚ q →ₗ[ℚ]
    singularCohomologyB ℚ (D.obj ⟨p, hp⟩).points ℚ q :=
  singularCohomologyB.map ℚ ℚ q ⟨f.toFun p hp, f.continuous p hp⟩

/-- The pull-back commutes with the alternating sums of the faces. -/
theorem pull_firstPageD (q p : ℕ) (hp : p + 1 < m)
    (c : singularCohomologyB ℚ (X.obj ⟨p, Nat.lt_of_succ_lt hp⟩).points ℚ q) :
    f.pull q (p + 1) hp (firstPageD X q p hp c) =
      firstPageD D q p hp (f.pull q p (Nat.lt_of_succ_lt hp) c) := by
  simp only [firstPageD, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, pull]
  refine sum_congr rfl fun i _ => congrArg _ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    ← singularCohomologyB.map_comp]
  exact congrArg (fun g => singularCohomologyB.map ℚ ℚ q g c)
    (ContinuousMap.ext (f.face_toFun p hp i))

end TruncationHom

namespace Extension

variable {R Q : SmoothTruncation pointPair m} (E : Extension R) (ψ : TruncationHom le_rfl R Q)
  (q : ℕ)

/-- The restriction of a class on a level of a push-out to the new points. -/
theorem map_sumInlMap_pull (p : ℕ) (hp : p < m)
    (c : singularCohomologyB ℚ ((E.map ψ).total.obj ⟨p, hp⟩).points ℚ q) :
    singularCohomologyB.map ℚ ℚ q (sumInlMap (E.obj p hp) (R.obj ⟨p, hp⟩))
        ((E.mapHom ψ).pull q p hp c) =
      singularCohomologyB.map ℚ ℚ q (sumInlMap (E.obj p hp) (Q.obj ⟨p, hp⟩)) c :=
  (LinearMap.congr_fun (singularCohomologyB.map_comp ℚ ℚ q _ _) c).symm.trans
    (congrArg (fun g => singularCohomologyB.map ℚ ℚ q g c)
      (ContinuousMap.ext (E.totalMap_inl ψ p hp)))

/-- The restriction of a class on a level of a push-out to the summand. -/
theorem pull_incl_pull (p : ℕ) (hp : p < m)
    (c : singularCohomologyB ℚ ((E.map ψ).total.obj ⟨p, hp⟩).points ℚ q) :
    E.incl.pull q p hp ((E.mapHom ψ).pull q p hp c) =
      ψ.pull q p hp ((E.map ψ).incl.pull q p hp c) :=
  (LinearMap.congr_fun (singularCohomologyB.map_comp ℚ ℚ q _ _) c).symm.trans
    ((congrArg (fun g => singularCohomologyB.map ℚ ℚ q g c)
      (ContinuousMap.ext (E.totalMap_inr ψ p hp))).trans
        (LinearMap.congr_fun (singularCohomologyB.map_comp ℚ ℚ q _ _) c))

/-- A class on a level of a push-out vanishes when its pull-backs to the two parts do. -/
theorem eq_zero_of_pull {p : ℕ} {hp : p < m}
    {c : singularCohomologyB ℚ ((E.map ψ).total.obj ⟨p, hp⟩).points ℚ q}
    (h1 : (E.mapHom ψ).pull q p hp c = 0) (h2 : (E.map ψ).incl.pull q p hp c = 0) : c = 0 :=
  eq_zero_of_map_sumInlMap ((E.map_sumInlMap_pull ψ q p hp c).symm.trans
    ((congrArg _ h1).trans (map_zero _))) h2

/-- The classes on the summand of a level are restrictions. -/
theorem pull_incl_surjective (p : ℕ) (hp : p < m) : Function.Surjective (E.incl.pull q p hp) :=
  fun d => (exists_map_sumInlMap_eq (N := E.obj p hp) 0 d).imp fun _ h => h.2

/-- The dimensions in the square of the levels of a push-out, for subspaces. -/
theorem finrank_add_finrank_level {p : ℕ} {hp : p < m}
    {A : Submodule ℚ (singularCohomologyB ℚ ((E.map ψ).total.obj ⟨p, hp⟩).points ℚ q)}
    {B : Submodule ℚ (singularCohomologyB ℚ (E.total.obj ⟨p, hp⟩).points ℚ q)}
    {C : Submodule ℚ (singularCohomologyB ℚ (Q.obj ⟨p, hp⟩).points ℚ q)}
    {D : Submodule ℚ (singularCohomologyB ℚ (R.obj ⟨p, hp⟩).points ℚ q)}
    (hA : ∀ c, c ∈ A ↔ (E.mapHom ψ).pull q p hp c ∈ B ∧ (E.map ψ).incl.pull q p hp c ∈ C)
    (hC : ∀ c ∈ C, ψ.pull q p hp c ∈ D) (hB : ∀ c ∈ B, E.incl.pull q p hp c ∈ D)
    (hD : ∀ d ∈ D, ∃ b ∈ B, E.incl.pull q p hp b = d) :
    finrank ℚ A + finrank ℚ D = finrank ℚ B + finrank ℚ C := by
  refine finrank_add_finrank_of_square (u := (E.mapHom ψ).pull q p hp)
    (v := (E.map ψ).incl.pull q p hp) (s := E.incl.pull q p hp) (t := ψ.pull q p hp)
    (fun c => E.eq_zero_of_pull ψ q) (E.pull_incl_pull ψ q p hp) (fun c d h => ?_) hA hC hB hD
  obtain ⟨e, he, rfl⟩ := exists_map_sumInlMap_eq (N := E.obj p hp) (S := Q.obj ⟨p, hp⟩)
    (singularCohomologyB.map ℚ ℚ q (sumInlMap (E.obj p hp) (R.obj ⟨p, hp⟩)) c) d
  exact ⟨e, sub_eq_zero.1 (eq_zero_of_map_sumInlMap
    ((map_sub _ _ _).trans (sub_eq_zero.2 ((E.map_sumInlMap_pull ψ q p hp e).trans he)))
    ((map_sub _ _ _).trans (sub_eq_zero.2 ((E.pull_incl_pull ψ q p hp e).trans h.symm)))), rfl⟩

/-- The dimensions of the cohomology of the levels of a push-out. -/
theorem finrank_add_finrank_obj (p : ℕ) (hp : p < m) :
    finrank ℚ (singularCohomologyB ℚ ((E.map ψ).total.obj ⟨p, hp⟩).points ℚ q) +
        finrank ℚ (singularCohomologyB ℚ (R.obj ⟨p, hp⟩).points ℚ q) =
      finrank ℚ (singularCohomologyB ℚ (E.total.obj ⟨p, hp⟩).points ℚ q) +
        finrank ℚ (singularCohomologyB ℚ (Q.obj ⟨p, hp⟩).points ℚ q) := by
  simpa only [finrank_top] using E.finrank_add_finrank_level ψ q (A := ⊤) (B := ⊤) (C := ⊤)
    (D := ⊤) (fun _ => iff_of_true trivial ⟨trivial, trivial⟩) (fun _ _ => trivial)
    (fun _ _ => trivial) fun d _ => (E.pull_incl_surjective q p hp d).imp fun _ h => ⟨trivial, h⟩

/-- The dimensions of the kernels on the levels of a push-out. -/
theorem finrank_add_finrank_ker (p : ℕ) (hp : p + 1 < m) [hR : Subsingleton (secondPage R q p hp)] :
    finrank ℚ (LinearMap.ker (firstPageD (E.map ψ).total q p hp)) +
        finrank ℚ (LinearMap.ker (firstPageD R q p hp)) =
      finrank ℚ (LinearMap.ker (firstPageD E.total q p hp)) +
        finrank ℚ (LinearMap.ker (firstPageD Q q p hp)) := by
  refine E.finrank_add_finrank_level ψ q (fun c => ⟨fun hc => ⟨?_, ?_⟩, fun hc => ?_⟩)
    (fun c hc => ?_) (fun c hc => ?_) fun d hd => ?_
  · exact ((E.mapHom ψ).pull_firstPageD q p hp c).symm.trans ((congrArg _ hc).trans (map_zero _))
  · exact ((E.map ψ).incl.pull_firstPageD q p hp c).symm.trans ((congrArg _ hc).trans (map_zero _))
  · exact E.eq_zero_of_pull ψ q (((E.mapHom ψ).pull_firstPageD q p hp c).trans hc.1)
      (((E.map ψ).incl.pull_firstPageD q p hp c).trans hc.2)
  · exact (ψ.pull_firstPageD q p hp c).symm.trans ((congrArg _ hc).trans (map_zero _))
  · exact (E.incl.pull_firstPageD q p hp c).symm.trans ((congrArg _ hc).trans (map_zero _))
  · have hd' : d ∈ faceRange R q p (Nat.lt_of_succ_lt hp) :=
      (Submodule.Quotient.mk_eq_zero ((faceRange R q p (Nat.lt_of_succ_lt hp)).submoduleOf
        (LinearMap.ker (firstPageD R q p hp)))).1 (hR.elim (Submodule.Quotient.mk ⟨d, hd⟩) 0)
    rcases p with _ | p
    · obtain rfl : d = 0 := hd'
      exact ⟨0, zero_mem _, map_zero _⟩
    · obtain ⟨c, rfl⟩ := hd'
      obtain ⟨c, rfl⟩ := E.pull_incl_surjective q p _ c
      exact ⟨firstPageD E.total q p _ c, firstPageD_firstPageD E.total q p hp c,
        E.incl.pull_firstPageD q p _ c⟩

/-- **The second pages of a push-out.**  Let `g₁, …, g₄` be the dimensions of the second pages, in
one row up to `M`, of the push-out, of `R`, of the extension of `R` and of `Q`.  If the second page
of `R` vanishes at `M`, then the alternating sum of `g₁ + g₂ - (g₃ + g₄)` up to `M` vanishes. -/
theorem sum_finrank_secondPage {M : ℕ} (hM : M + 1 < m) [Subsingleton (secondPage R q M hM)]
    {g₁ g₂ g₃ g₄ : ℕ → ℕ}
    (h₁ : ∀ p hp, p ≤ M → finrank ℚ (secondPage (E.map ψ).total q p hp) = g₁ p)
    (h₂ : ∀ p hp, p ≤ M → finrank ℚ (secondPage R q p hp) = g₂ p)
    (h₃ : ∀ p hp, p ≤ M → finrank ℚ (secondPage E.total q p hp) = g₃ p)
    (h₄ : ∀ p hp, p ≤ M → finrank ℚ (secondPage Q q p hp) = g₄ p) :
    ∑ p ∈ range (M + 1), (-1 : ℤ) ^ p * (g₁ p + g₂ p - (g₃ p + g₄ p)) = 0 := by
  suffices h : ∀ N (hN : N + 1 < m), N ≤ M →
      ∑ p ∈ range (N + 1), (-1 : ℤ) ^ p * (g₁ p + g₂ p - (g₃ p + g₄ p)) =
        (-1) ^ N * (finrank ℚ (LinearMap.ker (firstPageD (E.map ψ).total q N hN)) +
          finrank ℚ (LinearMap.ker (firstPageD R q N hN)) -
            (finrank ℚ (LinearMap.ker (firstPageD E.total q N hN)) +
              finrank ℚ (LinearMap.ker (firstPageD Q q N hN)))) by
    rw [h M hM le_rfl, mul_eq_zero, sub_eq_zero]
    exact Or.inr (by exact_mod_cast E.finrank_add_finrank_ker ψ q M hM)
  intro N hN hNM
  induction N with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul, ← h₁ 0 hN hNM,
      ← h₂ 0 hN hNM, ← h₃ 0 hN hNM, ← h₄ 0 hN hNM, finrank_secondPage_zero]
  | succ N ih =>
    have h := congrArg (Nat.cast : ℕ → ℤ) (E.finrank_add_finrank_obj ψ q N (by omega))
    rw [Nat.cast_add, Nat.cast_add] at h
    have e₁ := finrank_secondPage_succ (E.map ψ).total q N hN
    have e₂ := finrank_secondPage_succ R q N hN
    have e₃ := finrank_secondPage_succ E.total q N hN
    have e₄ := finrank_secondPage_succ Q q N hN
    rw [h₁ _ _ hNM] at e₁
    rw [h₂ _ _ hNM] at e₂
    rw [h₃ _ _ hNM] at e₃
    rw [h₄ _ _ hNM] at e₄
    rw [sum_range_succ]
    linear_combination ih (by omega) (by omega) + (-1) ^ N * h +
      (-1) ^ (N + 1) * (e₁ + e₂ - e₃ - e₄)

end Extension

end FurtherNotions.WeightFiltration
