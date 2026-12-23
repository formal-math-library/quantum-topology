/-
The number of a class of triangles of a triple with a handle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Maslov.TripleSignature
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.TripleClasses
import Canon.Lemmas.FloerTheory.AbsoluteGrading.PermutedBoundary
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.PeriodicSplit
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Triple
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TopTorsion
import Canon.Lemmas.FloerTheory.GradingAgreement.DualSpan
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Inertia.Gram

/-!
# The number of a class of triangles of a triple with a handle

The periodic domains of the three circles of a handle are, rationally, the multiples of one, and
those of the sums are glued from these and the ones of the old triple, orthogonally for the
intersection numbers.  So a class of triangles of the sums whose index differs from that of a
class of the old triple by an amount that depends on the part on the torus alone has the Chern
values of the old class next to one more value, and the number `(c₁² - 2 χ - 3 σ) / 4` of the two
classes differ by a constant of the handle.

## Main results

* `FloerTheory.AbsoluteGrading.IsHandleTriple.eq_zero_of_coefficient`: a domain of the circles of a
  handle is determined by one of its coefficients.
* `FloerTheory.AbsoluteGrading.IsHandleSetting.exists_handlePeriod`: the domain of the handle.
* `FloerTheory.AbsoluteGrading.IsHandleSetting.hasTriangleShift`: the number of the class.
-/

open Set Function Metric FloerAnalysis FloerAnalysis.Stab HeegaardFloer Manifold3 Bruschlinsky
open FloerTheory.GradingAgreement (IsDualPair)
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {δ : Fin 3 → Circle → AngleTorus}

/-- A domain of the circles of a handle without jump across the first has none across the others. -/
theorem IsHandleTriple.eq_zero_of_coefficient (hδ : IsHandleTriple δ) {R : AngleTorus → ℤ}
    {ka kb kc : Fin 1 → ℤ}
    (hR : HasPeriodicBoundary (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter R
      ka kb kc) : (ka = 0 → kb = 0 ∧ kc = 0) ∧ (kb = 0 → ka = 0) := by
  have hone : ∀ (i j : Fin 3), i ≠ j → (range (δ i) ∩ range (δ j)).ncard = 1 := fun i j hij => by
    obtain ⟨p, hp⟩ := hδ.meet_once i j hij
    rw [hp, ncard_singleton]
  have hkey : ∀ {σ : Equiv.Perm (Fin 3)} {jb jc : Fin 1 → ℤ},
      HasPeriodicBoundary (fun _ : Fin 1 => δ (σ 0)) (fun _ => δ (σ 1)) (fun _ => δ (σ 2))
        torusCenter R 0 jb jc → jb = 0 := fun {σ jb jc} h => funext fun i => by
    rw [Subsingleton.elim i 0]
    exact eq_zero_of_meet_once (hδ.reindex σ).isPointedTriple (j := 0) h
      (fun l hl => absurd (Subsingleton.elim l 0) hl) (hone _ _ (σ.injective.ne (by decide)))
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨hkey (σ := 1) hR, hkey (σ := Equiv.swap 1 2)
      (by simpa [Equiv.swap_apply_def] using hasPeriodicBoundary_comm₂₃ hR)⟩
  · rintro rfl
    exact hkey (σ := Equiv.swap 0 1)
      (by simpa [Equiv.swap_apply_def] using hasPeriodicBoundary_comm₁₂ hR)

/-- **Two domains of the circles of a handle are proportional.** -/
theorem IsHandleTriple.proportional (hδ : IsHandleTriple δ) {R R' : AngleTorus → ℤ}
    {ka kb kc ka' kb' kc' : Fin 1 → ℤ}
    (hR : HasPeriodicBoundary (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter R
      ka kb kc)
    (hR' : HasPeriodicBoundary (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter R'
      ka' kb' kc') :
    ka 0 * kb' 0 = ka' 0 * kb 0 ∧ ka 0 * kc' 0 = ka' 0 * kc 0 ∧
      ∀ y ∈ offTriple (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2),
        ka 0 * R' y = ka' 0 * R y := by
  have h := hR'.combination (ka 0) (-(ka' 0)) hR
  have h0 : (ka 0 • ka' + -(ka' 0) • ka) = 0 := funext fun i => by
    rw [Subsingleton.elim i 0]
    simp [mul_comm]
  rw [h0] at h
  obtain ⟨hb, hc⟩ := (hδ.eq_zero_of_coefficient h).1 rfl
  have hzero := hδ.isPointedTriple.eq_zero_of_boundary_zero (hc ▸ hb ▸ h)
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · have := congrFun hb 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linarith
  · have := congrFun hc 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linarith
  · have := hzero y hy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith

variable {D : PointedDiagram} {C : BoundaryCoordinates D.Surface 1} {z : D.Surface}
  {a b c : Fin D.d → Circle → D.Surface}

/-- Glued functions add. -/
theorem handleDomain_add (f f' : D.Surface → ℤ) (g g' : AngleTorus → ℤ) :
    handleDomain C (f + f') (g + g') = handleDomain C f g + handleDomain C f' g' := by
  funext q
  simp only [handleDomain, Pi.add_apply]
  split_ifs <;> ring

/-- Multiples of glued functions are glued. -/
theorem handleDomain_zsmul (n : ℤ) (f : D.Surface → ℤ) (g : AngleTorus → ℤ) :
    handleDomain C (n • f) (n • g) = n • handleDomain C f g := by
  funext q
  simp only [handleDomain, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The opposite of a glued function is glued. -/
theorem handleDomain_neg (f : D.Surface → ℤ) (g : AngleTorus → ℤ) :
    handleDomain C (-f) (-g) = -handleDomain C f g := by
  simpa only [neg_one_zsmul] using handleDomain_zsmul (C := C) (-1) f g

/-- Glued functions of functions that agree off the circles agree off the circles of the sums. -/
theorem IsHandleSetting.eqOn_handleDomain (h : IsHandleSetting C z a b c δ)
    {f f' : D.Surface → ℤ} {g g' : AngleTorus → ℤ} (hf : EqOn f f' (offTriple a b c))
    (hg : EqOn g g' (offTriple (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2))) :
    EqOn (handleDomain C f g) (handleDomain C f' g')
      (offTriple (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
        (modelCircles D C c (δ 2))) := by
  intro q hq
  simp only [handleDomain]
  split_ifs with ht
  · refine hf fun hm => hq ?_
    rcases hm with (hm | hm) | hm
    · refine Or.inl (Or.inl ?_)
      rw [circleSet_modelCircles]
      exact Or.inl ⟨_, hm, (oldPiece C).right_inv ht⟩
    · refine Or.inl (Or.inr ?_)
      rw [circleSet_modelCircles]
      exact Or.inl ⟨_, hm, (oldPiece C).right_inv ht⟩
    · refine Or.inr ?_
      rw [circleSet_modelCircles]
      exact Or.inl ⟨_, hm, (oldPiece C).right_inv ht⟩
  · obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (newMap C).source, newMap C y = q := by
      by_cases hb' : q ∈ torusBand C
      · obtain ⟨y, hy, rfl⟩ := hb'
        exact ⟨y, hy.1, rfl⟩
      · obtain ⟨y, hy, -, e⟩ := exists_newMap_eq C h.target (fun hm => hm.elim ht hb')
        exact ⟨y, hy, e⟩
    rw [hf (connectedComponentIn_subset _ _ (h.subset (C.point_mem 0))), (newMap C).left_inv hy,
      hg fun hm => hq ?_]
    simp only [circleSet, iUnion_const] at hm
    rcases hm with (hm | hm) | hm
    · refine Or.inl (Or.inl ?_)
      rw [circleSet_modelCircles]
      exact Or.inr ⟨_, hm, rfl⟩
    · refine Or.inl (Or.inr ?_)
      rw [circleSet_modelCircles]
      exact Or.inr ⟨_, hm, rfl⟩
    · refine Or.inr ?_
      rw [circleSet_modelCircles]
      exact Or.inr ⟨_, hm, rfl⟩

/-- **The intersection numbers of glued domains** are the sums of those of the two sides. -/
theorem IsHandleSetting.hasIntersectionPairing_handleDomain (h : IsHandleSetting C z a b c δ)
    {P P' : D.Surface → ℤ} {ja jb jc ja' jb' jc' : Fin D.d → ℤ}
    (hP : HasPeriodicBoundary a b c z P ja jb jc)
    (hP' : HasPeriodicBoundary a b c z P' ja' jb' jc') {R R' : AngleTorus → ℤ}
    {ka kb kc ka' kb' kc' : Fin 1 → ℤ}
    (hR : HasPeriodicBoundary (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter R
      ka kb kc)
    (hR' : HasPeriodicBoundary (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter R'
      ka' kb' kc') :
    HasIntersectionPairing (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
      (modelCircles D C c (δ 2)) (oldMap C z) (handleDomain C P R) (handleDomain C P' R')
      ((∑ i, ∑ j, jb i * jc' j * algebraicIntersection (b i) (c j)) +
        kb 0 * kc' 0 * algebraicIntersection (δ 1) (δ 2)) := by
  refine ⟨_, _, _, _, _, _, hasPeriodicBoundary_handleDomain h hP hR,
    hasPeriodicBoundary_handleDomain h hP' hR', ?_⟩
  have hb := fun i t => (h.mem_source i t).2.1
  have hc := fun i t => (h.mem_source i t).2.2
  have e₁ := fun i j => algebraicIntersection_oldMap (C := C) (hb i) (hc j)
  have e₂ := algebraicIntersection_newMap (C := C) h.target (h.handle.notMem 1) (h.handle.notMem 2)
  have e₃ := fun i => (algebraicIntersection_mixed h.target (hb i) (h.handle.notMem 2)).1
  have e₄ := fun i => (algebraicIntersection_mixed h.target (hc i) (h.handle.notMem 1)).2
  simp [Fin.sum_univ_castSucc, modelCircles, e₁, e₂, e₃, e₄]

/-- **The domain of the handle.**  With dual families some domain of the three circles on the
torus has coefficient one at the first. -/
theorem IsHandleSetting.exists_handlePeriod [Nonempty D.Surface]
    (h : IsHandleSetting C z a b c δ) (hd : IsDualPair b c)
    {x' y' v' : SymmetricProductSpace (ModelSurface C) (D.d + 1)}
    (ψ' : TriangleClass (torus (range ∘ modelCircles D C a (δ 0)))
      (torus (range ∘ modelCircles D C b (δ 1))) (torus (range ∘ modelCircles D C c (δ 2)))
      x' y' v') :
    ∃ (R : AngleTorus → ℤ) (ka kb kc : Fin 1 → ℤ),
      HasPeriodicBoundary (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter R
        ka kb kc ∧ ka 0 = 1 := by
  obtain ⟨hS, ha, hb, hc, -⟩ := id h.isPointedTriple
  have := hS.compactSpace
  obtain ⟨n, m, hnm⟩ := (h.isDualPair hd).exists_degree_eq_sum hS hb hc
    ⟨_, (ha.1 (Fin.last D.d)).isEmbedding.continuous⟩
  obtain ⟨P, -, hP, -⟩ := exists_periodicBoundary_of_forall h.isPointedTriple (Nat.succ_pos _) ψ'
    (ja := Pi.single (Fin.last D.d) 1) (jb := -n) (jc := -m) fun u => by
      obtain ⟨w, rfl⟩ := Bruschlinsky.cls_surjective u
      simp [circleSum_cls, Pi.single_apply, hnm w, Finset.sum_neg_distrib]
  obtain ⟨-, R, -, hR, -⟩ := h.exists_split hP
  exact ⟨R, _, _, _, hR, by simp⟩

/-- **The number of a class of triangles of a triple with a handle.**  If the translates of a class
of the old triple and of one of the sums by a periodic domain glued to `j` times a domain `R₁` of
the handle have numbers `μ - 2 n_z` that differ by `g j`, then the numbers `(c₁² - 2 χ - 3 σ) / 4`
of the two classes differ by the constant of `g` and `R₁`. -/
theorem IsHandleSetting.hasTriangleShift [Nonempty D.Surface]
    (h : IsHandleSetting C z a b c δ) (hd : IsDualPair b c) {R₁ : AngleTorus → ℤ}
    {ka kb kc : Fin 1 → ℤ}
    (hR₁ : HasPeriodicBoundary (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter R₁
      ka kb kc) (hka : ka 0 ≠ 0)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {x' y' v' : SymmetricProductSpace (ModelSurface C) (D.d + 1)}
    (hQ' : HasQuadraticIndex (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
      (modelCircles D C c (δ 2)) (oldMap C z) x' y' v')
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {ψ' : TriangleClass (torus (range ∘ modelCircles D C a (δ 0)))
      (torus (range ∘ modelCircles D C b (δ 1))) (torus (range ∘ modelCircles D C c (δ 2)))
      x' y' v'}
    {F : ℤ} (hF : HasShiftedIndex z ψ F) (g : ℤ → ℤ)
    (hindex : ∀ (P : D.Surface → ℤ) (j : ℤ) ψ₁ ψ₁' G G', IsTriplyPeriodicDomain a b c z P →
      IsTranslatedBy ψ ψ₁ P → IsTranslatedBy ψ' ψ₁' (handleDomain C P (j • R₁)) →
      HasShiftedIndex z ψ₁ G → HasShiftedIndex (oldMap C z) ψ₁' G' → G' = G + g j)
    {r : ℚ} (hr : HasTriangleShift z D.d ψ r) :
    HasTriangleShift (oldMap C z) (D.d + 1) ψ'
      (r + (((g 1 - g (-1) : ℤ) : ℚ) ^ 2 /
          (4 * (kb 0 * kc 0 * algebraicIntersection (δ 1) (δ 2) : ℤ)) - 2 -
        3 * ((kb 0 * kc 0 * algebraicIntersection (δ 1) (δ 2)).sign : ℚ)) / 4) := by
  classical
  obtain ⟨-, q, σ, hq, hσ, rfl⟩ := hr
  obtain ⟨hS, ha, hb, hc, -, -, hbc, -⟩ := id h.triple
  have hfree := hasFreeSides_of_isPointedTriple h.triple
  set I := algebraicIntersection (δ 1) (δ 2) with hI
  set q₀ : ℤ := kb 0 * kc 0 * I with hq₀
  -- the domain of the handle has a non-zero square
  have hI0 : I ≠ 0 := by
    obtain ⟨p, hp⟩ := h.handle.meet_once 1 2 (by decide)
    have hT := h.handle.isPointedTriple
    have := algebraicIntersection_mul_self_of_meet_once (h.handle.injective 1)
      (h.handle.injective 2) hp (fun s t e => hT.2.2.2.2.2.2.1 0 0 s t e)
    intro h0
    rw [← hI, h0] at this
    simp at this
  have hkb : kb 0 ≠ 0 := fun h0 => hka (congrFun ((h.handle.eq_zero_of_coefficient hR₁).2
    (funext fun i => by rw [Subsingleton.elim i 0]; exact h0)) 0)
  have hkc : kc 0 ≠ 0 := by
    intro h0
    have h' := (h.handle.reindex (Equiv.swap 1 2)).eq_zero_of_coefficient (R := R₁)
      (by simpa [Equiv.swap_apply_def] using hasPeriodicBoundary_comm₂₃ hR₁)
    exact hka (congrFun (h'.2 (funext fun i => by rw [Subsingleton.elim i 0]; exact h0)) 0)
  have hq0 : q₀ ≠ 0 := mul_ne_zero (mul_ne_zero hkb hkc) hI0
  have hzero : HasPeriodicBoundary a b c z 0 0 0 0 := by
    obtain ⟨R, m, Q, -, hQ, -⟩ := hq
    obtain ⟨_, _, _, _, _, _, hR, -⟩ := hQ
    simpa using hR.combination 0 0 hR
  have hzero₁ : HasPeriodicBoundary (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2)
      torusCenter 0 0 0 0 := by
    simpa using hR₁.combination 0 0 hR₁
  -- the Chern values
  obtain ⟨L, hadd, hcongr, hL⟩ := hQ'.exists_pairing ψ'
  let V : AddSubgroup (ModelSurface C → ℤ) :=
    { carrier := {T | IsTriplyPeriodicDomain (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
        (modelCircles D C c (δ 2)) (oldMap C z) T}
      add_mem' := fun u u' => u.add u'
      zero_mem' := by
        simpa using (show IsTriplyPeriodicDomain (modelCircles D C a (δ 0))
          (modelCircles D C b (δ 1)) (modelCircles D C c (δ 2)) (oldMap C z) _ from
            ⟨_, _, _, hasPeriodicBoundary_handleDomain h hzero hR₁⟩).combination 0 0
          ⟨_, _, _, hasPeriodicBoundary_handleDomain h hzero hR₁⟩
      neg_mem' := fun u => u.neg }
  let Lh : V →+ ℤ := AddMonoidHom.mk' (fun T => L T) fun T T' => hadd _ _ T.2 T'.2
  set l₀ : ℤ := L (handleDomain C 0 R₁) with hl₀
  have hrefl : IsTranslatedBy ψ ψ 0 := by
    refine ⟨0, fun p hp => ?_⟩
    simp only [offTriple, circleSet, mem_compl_iff, mem_union, mem_iUnion, not_or,
      not_exists] at hp
    obtain ⟨n, hn⟩ := exists_isTriangleMultiplicity (a := range ∘ a) (b := range ∘ b)
      (c := range ∘ c) hp.1.1 hp.1.2 hp.2 ψ
    exact ⟨n, hn, by simpa using hn⟩
  have hnew : 2 * l₀ = g 1 - g (-1) := by
    obtain ⟨ψ₁, ψ₂, G₁, G₂, t₁, t₂, f₁, f₂, e⟩ :=
      (hL _ ⟨_, _, _, hasPeriodicBoundary_handleDomain h hzero hR₁⟩ l₀).2 rfl
    have e₁ := hindex 0 1 ψ ψ₁ F G₁ ⟨_, _, _, hzero⟩ hrefl (by rwa [one_zsmul]) hF f₁
    rw [← handleDomain_neg, neg_zero] at t₂
    have e₂ := hindex 0 (-1) ψ ψ₂ F G₂ ⟨_, _, _, hzero⟩ hrefl (by rwa [neg_one_zsmul]) hF f₂
    linarith
  have hold : ∀ P l, IsTriplyPeriodicDomain a b c z P → HasTriangleChernPairing z ψ P l →
      L (handleDomain C P 0) = l := by
    rintro P l hP ⟨ψ₁, ψ₂, G₁, G₂, t₁, t₂, f₁, f₂, e⟩
    obtain ⟨ja, jb, jc, hPb⟩ := id hP
    have hper : IsTriplyPeriodicDomain (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
        (modelCircles D C c (δ 2)) (oldMap C z) (handleDomain C P 0) :=
      ⟨_, _, _, hasPeriodicBoundary_handleDomain h hPb hzero₁⟩
    obtain ⟨χ₁, u₁⟩ := hQ'.exists_translate ψ' _ hper
    obtain ⟨χ₂, u₂⟩ := hQ'.exists_translate ψ' _ hper.neg
    obtain ⟨K₁, k₁⟩ := hQ'.exists_index χ₁
    obtain ⟨K₂, k₂⟩ := hQ'.exists_index χ₂
    have e₁ := hindex P 0 ψ₁ χ₁ G₁ K₁ hP t₁ (by rwa [zero_smul]) f₁ k₁
    have e0 : handleDomain C (-P) 0 = -handleDomain C P 0 := by rw [← handleDomain_neg, neg_zero]
    have e₂ := hindex (-P) 0 ψ₂ χ₂ G₂ K₂ hP.neg t₂ (by rwa [zero_smul, e0]) f₂ k₂
    exact ((hL _ hper l).1 ⟨χ₁, χ₂, K₁, K₂, u₁, u₂, k₁, k₂, by linarith⟩).symm
  refine ⟨h.isTwoHandleTriple hd, q + (l₀ : ℚ) ^ 2 / q₀, σ + q₀.sign, ?_, ?_, ?_⟩
  · -- the square of the class
    obtain ⟨R, m, Q, hm, hQ, hRl, rfl⟩ := hq
    obtain ⟨ja, jb, jc, ja', jb', jc', hR, hR', rfl⟩ := id hQ
    have hbig := hR.combination (q₀ * q₀) 0 hR
    simp only [zero_smul, add_zero] at hbig
    have hbig' := hR'.combination (q₀ * q₀) 0 hR
    simp only [zero_smul, add_zero] at hbig'
    have hsmall := hR₁.combination (m * l₀ * q₀) 0 hR₁
    simp only [zero_smul, add_zero] at hsmall
    refine ⟨handleDomain C ((q₀ * q₀) • R) ((m * l₀ * q₀) • R₁), m * (q₀ * q₀), _,
      mul_pos hm (mul_self_pos.2 hq0),
      h.hasIntersectionPairing_handleDomain hbig hbig' hsmall hsmall,
      fun T hT => ?_, ?_⟩
    · obtain ⟨ta, tb, tc, hTb⟩ := id hT
      obtain ⟨P, R', hP, hR₂, heq⟩ := h.exists_split hTb
      have hP' : IsTriplyPeriodicDomain a b c z P := ⟨_, _, _, hP⟩
      obtain ⟨l, hl, hlq⟩ := hRl P hP'
      refine ⟨L T, (hL T hT _).2 rfl, _, _, _, ta, tb, tc,
        hasPeriodicBoundary_handleDomain h hbig hsmall, hTb, ?_⟩
      have key := hlq.eq_sum hfree hR hP (fun _ _ => rfl) fun _ _ => rfl
      -- the value splits
      obtain ⟨hpb, hpc, hpR⟩ := h.handle.proportional hR₁ hR₂
      let u : V := ⟨handleDomain C P 0, _, _, _, hasPeriodicBoundary_handleDomain h hP hzero₁⟩
      let w : V := ⟨handleDomain C 0 R', _, _, _, hasPeriodicBoundary_handleDomain h hzero hR₂⟩
      let w₁ : V := ⟨handleDomain C 0 R₁, _, _, _, hasPeriodicBoundary_handleDomain h hzero hR₁⟩
      have hsplit : L T = l + Lh w := by
        rw [← hold P l hP' hl, show L (handleDomain C P 0) = Lh u from rfl, ← map_add]
        refine hcongr _ _ hT (u + w).2 fun p hp => ?_
        simp only [u, w, AddMemClass.coe_add, ← handleDomain_add, add_zero, zero_add]
        exact heq hp
      have hw : ka 0 * Lh w = ta (Fin.last D.d) * l₀ := by
        rw [show ka 0 * Lh w = Lh (ka 0 • w) by simp,
          show ta (Fin.last D.d) * l₀ = Lh (ta (Fin.last D.d) • w₁) by
            rw [map_zsmul, smul_eq_mul]; rfl]
        refine hcongr _ _ (ka 0 • w).2 (ta (Fin.last D.d) • w₁).2 fun p hp => ?_
        simp only [w, w₁, AddSubgroupClass.coe_zsmul, ← handleDomain_zsmul, smul_zero]
        exact h.eqOn_handleDomain (fun _ _ => rfl) (fun s hs => by simpa using hpR s hs) hp
      have hb' := fun i t => (h.mem_source i t).2.1
      have hc' := fun i t => (h.mem_source i t).2.2
      have e₁ := fun i j => algebraicIntersection_oldMap (C := C) (hb' i) (hc' j)
      have e₂ := algebraicIntersection_newMap (C := C) h.target (h.handle.notMem 1)
        (h.handle.notMem 2)
      have e₃ := fun i => (algebraicIntersection_mixed h.target (hb' i) (h.handle.notMem 2)).1
      have e₄ := fun i => (algebraicIntersection_mixed h.target (hc' i) (h.handle.notMem 1)).2
      simp only [Fin.sum_univ_castSucc, modelCircles, Fin.snoc_castSucc, Fin.snoc_last, e₁, e₂,
        e₃, e₄, mul_zero, add_zero, Finset.sum_const_zero, zero_add, Pi.smul_apply, smul_eq_mul,
        ← hI, hsplit]
      simp only [mul_assoc, ← Finset.mul_sum] at key ⊢
      rw [← key]
      refine mul_left_cancel₀ hka ?_
      linear_combination (-(m * l₀ * q₀ * kb 0 * I)) * hpc + (m * q₀ * q₀) * hw +
        (m * l₀ * ta (Fin.last D.d) * q₀) * hq₀
    · have hsum : ∑ i, ∑ j, ((q₀ * q₀) • jb) i * ((q₀ * q₀) • jc') j *
          algebraicIntersection (b i) (c j) = q₀ * q₀ * (q₀ * q₀) *
            ∑ i, ∑ j, jb i * jc' j * algebraicIntersection (b i) (c j) := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hone : ((m * l₀ * q₀) • kb) 0 * ((m * l₀ * q₀) • kc) 0 * I =
          (m * l₀ * q₀) ^ 2 * q₀ := by
        simp only [hq₀, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsum, hone]
      have hm' : (m : ℚ) ≠ 0 := Int.cast_ne_zero.2 hm.ne'
      have hq' : (q₀ : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq0
      push_cast
      field_simp
  · -- the signature
    obtain ⟨N, P, M, hP, hspan, hM, rfl⟩ := hσ
    choose ja jb jc hPb using hP
    set e : Fin (N + 1) ≃ Fin N ⊕ Unit :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finOneEquiv)
    set T : Fin N ⊕ Unit → ModelSurface C → ℤ :=
      Sum.elim (fun i => handleDomain C (P i) 0) (fun _ => handleDomain C 0 R₁) with hT
    refine ⟨N + 1, T ∘ e, (Matrix.fromBlocks M 0 0 (Matrix.diagonal fun _ : Unit => q₀)).submatrix
      e e, fun i => ?_, fun U hU => ?_, fun i j => ?_, ?_⟩
    · rcases hi : e i with i' | i'
      · simp only [comp_apply, hi, hT, Sum.elim_inl]
        exact ⟨_, _, _, hasPeriodicBoundary_handleDomain h (hPb i') hzero₁⟩
      · simp only [comp_apply, hi, hT, Sum.elim_inr]
        exact ⟨_, _, _, hasPeriodicBoundary_handleDomain h hzero hR₁⟩
    · obtain ⟨ta, tb, tc, hUb⟩ := id hU
      obtain ⟨P', R', hP', hR₂, heq⟩ := h.exists_split hUb
      obtain ⟨m, w, hm, hw⟩ := hspan P' ⟨_, _, _, hP'⟩
      obtain ⟨-, -, hpR⟩ := h.handle.proportional hR₁ hR₂
      refine ⟨m * ka 0,
        Sum.elim (fun i => ka 0 * w i) (fun _ => m * ta (Fin.last D.d)) ∘ e,
        mul_ne_zero hm hka, fun p hp => ?_⟩
      rw [heq hp]
      simp only [comp_apply]
      rw [Equiv.sum_comp e (fun s => Sum.elim (fun i => ka 0 * w i)
        (fun _ => m * ta (Fin.last D.d)) s * T s p)]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, hT, Sum.elim_inl, Sum.elim_inr]
      have h1 := h.eqOn_handleDomain (f := (m * ka 0) • P')
        (f' := fun p => ka 0 * ∑ i, w i * P i p) (g := (m * ka 0) • R')
        (g' := (m * ta (Fin.last D.d)) • R₁)
        (fun s hs => by simp only [Pi.smul_apply, smul_eq_mul, ← hw s hs]; ring)
        (fun s hs => by
          simp only [Pi.smul_apply, smul_eq_mul]
          linear_combination m * hpR s hs) hp
      rw [handleDomain_zsmul] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      rw [h1]
      simp only [handleDomain, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero, zero_add]
      split_ifs <;> simp [Finset.mul_sum, mul_assoc]
    · simp only [comp_apply, Matrix.submatrix_apply]
      rcases e i with i' | i' <;> rcases e j with j' | j' <;>
        simp only [hT, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, Matrix.diagonal_apply_eq]
      · have := h.hasIntersectionPairing_handleDomain (hPb i') (hPb j') hzero₁ hzero₁
        simpa [(hM i' j').eq_sum hfree (hPb i') (hPb j') (fun _ _ => rfl) fun _ _ => rfl]
          using this
      · simpa using h.hasIntersectionPairing_handleDomain (hPb i') hzero hzero₁ hR₁
      · simpa using h.hasIntersectionPairing_handleDomain hzero (hPb j') hR₁ hzero₁
      · simpa [hq₀, hI] using h.hasIntersectionPairing_handleDomain hzero hzero hR₁ hR₁
    · have hmap : ((Matrix.fromBlocks M 0 0 (Matrix.diagonal fun _ : Unit => q₀)).submatrix
          e e).map (Int.cast : ℤ → ℝ) = (Matrix.fromBlocks (M.map Int.cast) 0 0
            (Matrix.diagonal fun _ : Unit => (q₀ : ℝ))).submatrix e e := by
        ext i j
        simp only [Matrix.map_apply, Matrix.submatrix_apply]
        rcases e i with i' | i' <;> rcases e j with j' | j' <;> simp
      rw [hmap, Matrix.signature_submatrix_equiv]
      simp only [Matrix.signature, Matrix.posInertia_fromBlocks_zero,
        Matrix.negInertia_fromBlocks_zero, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal,
        Fintype.card_subtype]
      rcases lt_or_gt_of_ne hq0 with hlt | hlt
      · rw [Int.sign_eq_neg_one_of_neg hlt]
        have hR' : (q₀ : ℝ) < 0 := Int.cast_lt_zero.2 hlt
        simp [hR', not_lt.2 hR'.le]
        ring
      · rw [Int.sign_eq_one_of_pos hlt]
        have hR' : (0 : ℝ) < q₀ := Int.cast_pos.2 hlt
        simp [hR', not_lt.2 hR'.le]
        ring
  · have hl : ((g 1 - g (-1) : ℤ) : ℚ) = 2 * (l₀ : ℚ) := by exact_mod_cast hnew.symm
    have hq' : (q₀ : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq0
    rw [hl]
    push_cast
    field_simp
    ring

end FloerTheory.AbsoluteGrading

end
