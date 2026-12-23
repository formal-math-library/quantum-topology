/-
Terms as directions in which a perturbation of the equation is changed.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.FiniteFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Universal
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsSeries

/-!
# Terms as directions

Finitely many terms which live on a compact set off the ends of a four-orbifold are added to a
perturbation of the equation of anti-self-duality, with coefficients which are parameters.  The
linearised problem of this family is onto at a solution if and only if the linearised equation is
onto there together with the terms.  If the linearised equation is onto together with infinitely
many terms, then finitely many of them suffice.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreDirections W K R`: the terms `R j` live on `K`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreDirections.family`: the family.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.solutionsUpTo W Q j`: the solutions of dimension
  at most `j`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreDirections.isOntoWith_iff`
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_finite_isOntoWith`
-/

open scoped Manifold ContDiff NNReal RealInnerProductSpace
open Set Function MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (ImaginaryForm Represents imaginaryPart toForm
  toForm_imaginaryPart)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {K : Set M}

/-- The terms `R j` live on the compact set `K`, which does not meet the ends. -/
structure QuaternionBundle.Ends.AreDirections (W : F.Ends N ε) (K : Set M) {β : Type*}
    (R : β → Perturbation F) : Prop where
  isCompact : IsCompact K
  time_le {x : M} : x ∈ K → W.time x ≤ 0
  support_subset (j : β) : (R j).support ⊆ K
  hasCompactDomain (j : β) : (R j).HasCompactDomain
  isLocalOver (j : β) : (R j).IsLocalOver fun x => max 0 (W.time x)

namespace QuaternionBundle.Ends.AreDirections

theorem comp {β γ : Type*} {R : β → Perturbation F} (h : W.AreDirections K R) (f : γ → β) :
    W.AreDirections K fun j => R (f j) where
  isCompact := h.isCompact
  time_le := h.time_le
  support_subset j := h.support_subset (f j)
  hasCompactDomain j := h.hasCompactDomain (f j)
  isLocalOver j := h.isLocalOver (f j)

variable {β : Type} [Fintype β] {R : β → Perturbation F} (h : W.AreDirections K R)
  (Q : Perturbation F)

/-- The family of the sums of `Q` with multiples of the terms `R j`. -/
def family : Family F (β → ℝ) :=
  (Q.family (β → ℝ)).addTerms h.hasCompactDomain h.isCompact h.support_subset
    (b := fun j c => c j) fun j => contDiff_apply ℝ ℝ j

theorem family_term (c : β → ℝ) (A : M → FormSpace) :
    (h.family Q).term c A = Q.toFun A + ∑ j, c j • (R j).toFun A :=
  ((Q.family (β → ℝ)).addTerms_term _ _ _ _ c A).trans
    (congrArg (· + ∑ j, c j • (R j).toFun A) (Q.family_term c ▸ rfl))

/-- The family is cylindrical if `Q` is so. -/
theorem isCylindricalAfter {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hQ : (Q.family Unit).IsCylindricalAfter W R₀) :
    (h.family Q).IsCylindricalAfter W R₀ where
  isStraight _ := hQ.isStraight ()
  time_le hx := hx.elim hQ.time_le fun hx => (h.time_le hx).trans hR₀
  isSliceTermAfter := hQ.isSliceTermAfter
  isLocalOver := hQ.isLocalOver
  isLocalOver_localTerm := Sum.rec (fun m => m.elim) fun j =>
    (h.isLocalOver j).mono fun x y hxy => by rw [← max_eq_left hR₀, max_assoc, hxy, max_assoc]

variable {Q}
include h

omit [Fintype β] in
/-- The terms are zero on the ends. -/
theorem toFun_map_eq_zero (j : β) (A : M → FormSpace) {k : κ} {t : ℝ} (ht : 0 < ε k * t)
    (y : (N k).Slice) : (R j).toFun A ((W.endAt k).map (t, y)) = 0 :=
  (R j).eq_zero fun hx => (h.time_le (h.support_subset j hx)).not_gt
    (ht.trans_eq (W.time_map k (p := (t, y)) ht).symm)

/-- Perturbations which differ from `Q` by multiples of the terms are those of the slices far out,
if `Q` is so. -/
theorem isAdapted (hW : (Q.family Unit).IsAdapted W) {Q' : Perturbation F} {c : β → ℝ}
    (hQ : ∀ A, F.IsConnection A → Q'.toFun A = Q.toFun A + ∑ j, c j • (R j).toFun A) :
    (Q'.family Unit).IsAdapted W := by
  obtain ⟨r, hr⟩ := hW
  refine ⟨max r 0, fun k A hA t y ht => (congrFun (hQ A hA) _).trans ?_⟩
  have h1 (j : β) := h.toFun_map_eq_zero j A ((le_max_right r 0).trans_lt ht) y
  refine (congrArg₂ (· + ·) (hr k A hA t y ((le_max_left r 0).trans_lt ht)) ?_).trans (add_zero _)
  exact (Finset.sum_apply _ _ _).trans (Finset.sum_eq_zero fun j _ =>
    (congrArg (c j • ·) (h1 j)).trans (smul_zero _))

variable [I.Boundaryless]

/-- The linearised problem in the direction of the terms. -/
theorem represents_linearization {A : M → FormSpace} {c : β → ℝ}
    {L : (β → ℝ) × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : ((h.family Q).problem fun _ _ => ()).IsLinearization (c, A) L) (a : β → ℝ) :
    Represents (L (a, 0)).1 (∑ j, a j • (R j).toFun A) := by
  obtain ⟨h1, -⟩ := hL a 0 0 .zero
  have h0 : (fun x => F.theory.inclusion ((0 : M → ImaginaryForm 4) x)) = 0 :=
    funext fun x => map_zero _
  rw [h0] at h1
  refine h1.mono fun x hx => hx.unique ?_
  have h2 (s : ℝ) : ((h.family Q).problem fun _ _ => ()).sliceEquation (c, A) (s • (a, 0)) x =
      ((h.family Q).problem fun _ _ => ()).sliceEquation (c, A) (0, 0) x +
        s • (∑ j, a j • (R j).toFun A) x := by
    rw [Prod.smul_mk, smul_zero]
    show F.theory.equation 1 (A + 0) x + (h.family Q).term (c + s • a) (A + 0) x + _ =
      F.theory.equation 1 (A + 0) x + (h.family Q).term (c + 0) (A + 0) x + _ + _
    rw [h.family_term, h.family_term]
    simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    abel
  simp only [h2]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((∑ j, a j • (R j).toFun A) x)).const_add
    (((h.family Q).problem fun _ _ => ()).sliceEquation (c, A) (0, 0) x)

end QuaternionBundle.Ends.AreDirections

variable [I.Boundaryless] [J.Boundaryless]

/-- The solutions for the perturbation `Q` with limits at the ends and at most of the
dimension `j`. -/
def QuaternionBundle.Ends.solutionsUpTo (W : F.Ends N ε) (Q : Perturbation F) (j : ℤ) :
    Set (M → FormSpace) :=
  {A | ∃ x, ∃ d ≤ j, ((), A) ∈ Q.problem.solutions (W.ofDimension Q.problem x d)}

variable [T2Space M] {A : M → FormSpace}

/-- The values of a perturbation with compact support are square integrable. -/
private theorem exists_represents_toFun {R : Perturbation F} (hK : IsCompact K)
    (hRK : R.support ⊆ K) (hA : F.IsConnection A) :
    ∃ r : Lp (ImaginaryForm 4) 2 T.volume, Represents r (R.toFun A) := by
  have h1 : HasCompactSupport (R.toFun A) := .intro hK fun x hx => R.eq_zero fun h => hx (hRK h)
  have h2 := imaginaryPart.comp_memLp' ((R.isSmooth hA).memLp (p := 2) h1)
  refine ⟨h2.toLp _, ?_⟩
  filter_upwards [h2.coeFn_toLp] with x hx
  exact (congrArg toForm hx).trans (toForm_imaginaryPart fun i => R.re_eq_zero x i hA)

omit [T2Space M] [I.Boundaryless] in
private theorem inner_eq_integral {r : Lp (ImaginaryForm 4) 2 T.volume} {ψ : M → FormSpace}
    (h : Represents r ψ) (p : Lp (ImaginaryForm 4) 2 T.volume) :
    ⟪p, r⟫ = ∫ x, ⟪toForm (p x), ψ x⟫ ∂T.volume := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [← toForm.inner_map_map, hx]

variable [Finite κ]

/-- **The linearised equation is onto together with the directions** `R j` if and only if the
linearised problem of the family with these directions is onto. -/
theorem QuaternionBundle.Ends.AreDirections.isOntoWith_iff {β : Type} [Fintype β]
    {R : β → Perturbation F} (h : W.AreDirections K R) (hN : ∀ k, (N k).term.IsRegular)
    {Q Q' : Perturbation F} (hW : (Q.family Unit).IsAdapted W) {c : β → ℝ}
    (hQ : ∀ A, F.IsConnection A → Q'.toFun A = Q.toFun A + ∑ j, c j • (R j).toFun A)
    (hA : F.theory.IsField A) (hs : F.IsSolution Q'.toFun A)
    {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x) :
    Q'.IsOntoWith (range R) A ↔
      Surjective (((h.family Q).problem fun _ _ => ()).linearization (c, A)) := by
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hC
  obtain ⟨Q₀, -, hQ₀, -⟩ := (h.family Q).exists_perturbation c
  have h1 (B) (hB : F.IsConnection B) : Q'.toFun B = Q₀.toFun B := by
    rw [hQ B hB, hQ₀, h.family_term]
  have h2 : Q'.IsOntoWith (range R) A ↔ Q₀.IsOntoWith (range R) A :=
    ⟨fun h => h.congr h1 fun R hR => ⟨R, hR, rfl⟩,
      fun h => h.congr (fun B hB => (h1 B hB).symm) fun R hR => ⟨R, hR, rfl⟩⟩
  have hs₀ : F.IsSolution Q₀.toFun A := ⟨hA.1, fun i y => by
    rw [← h1 A hA.1, hs.selfDualCurvature_add]⟩
  have hD := W.isFredholm_of_isSolution hN (h.isAdapted hW fun B hB =>
    (h1 B hB).symm.trans (hQ B hB)) hs₀ hA.2 hx hC
  obtain ⟨L, hL⟩ : ∃ L : (β → ℝ) × F.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × Unit,
        ((h.family Q).problem fun _ _ => ()).IsLinearization (c, A) L :=
    (h.family Q).exists_isLinearization (F.theory.isCondition_of_subsingleton fun _ _ => ()) hA hC
  have h3 {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) (y) :
      (L y).1 = (L (y.1, 0)).1 + Q₀.sliceDeriv hA.1 hA.2 hC 0 y.2 := by
    have h3 := Family.linearization_apply_zero (P := h.family Q) (fun _ => rfl) hQ₀ hA.1 hL hA.2 hC
      y.2
    rw [← h3, ← Prod.fst_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  choose r hr using fun j => exists_represents_toFun h.isCompact (h.support_subset j) hA.1
  have h4 (a : β → ℝ) : (L (a, 0)).1 = ∑ j, a j • r j := (h.represents_linearization hL a).eq
    (.sum Finset.univ fun j => (hr j).smul (a j))
  rw [h2, hL.linearization_eq]
  refine ⟨fun h5 y => ?_, fun h5 hA' hb C hC p hp hpR => ?_⟩
  · classical
    obtain ⟨z, hz⟩ := hD.surjective_coprod (L := .fst ℝ _ _ ∘L L ∘L .inl ℝ _ _) (fun p hp hpL =>
      h5 hA.1 hA.2 hC p hp (forall_mem_range.2 fun j => by
        rw [← inner_eq_integral (hr j)]
        simpa [h4, Pi.single_apply] using hpL (Pi.single j 1))) y.1
    exact ⟨z, Prod.ext ((h3 hC z).trans hz) rfl⟩
  · obtain ⟨y, hy⟩ := h5 (p, ())
    have h6 : p = _ := (congrArg Prod.fst hy).symm.trans (h3 hC y)
    refine (inner_self_eq_zero (𝕜 := ℝ)).1 ((congrArg (inner ℝ p) h6).trans ?_)
    rw [inner_add_right, hp, h4, add_zero, inner_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [inner_smul_right, inner_eq_integral (hr j), hpR _ (mem_range_self j), mul_zero]

/-- **Finitely many directions suffice** at one solution. -/
theorem QuaternionBundle.Ends.exists_finite_isOntoWith (W : F.Ends N ε)
    (hN : ∀ k, (N k).term.IsRegular) {Q : Perturbation F}
    (hW : (Q.family Unit).IsAdapted W) {𝓢 : Set (Perturbation F)}
    (h𝓢 : ∀ R ∈ 𝓢, ∃ K, IsCompact K ∧ R.support ⊆ K)
    (hA : F.theory.IsField A) (hs : F.IsSolution Q.toFun A) {x : ∀ k, (N k).CriticalClass}
    (hx : A ∈ W.withLimits x) (h : Q.IsOntoWith 𝓢 A) :
    ∃ 𝓣 ⊆ 𝓢, 𝓣.Finite ∧ Q.IsOntoWith 𝓣 A := by
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hC
  have h1 (R : 𝓢) : ∃ r : Lp (ImaginaryForm 4) 2 T.volume, Represents r (R.1.toFun A) := by
    obtain ⟨K, hK, hRK⟩ := h𝓢 R R.2
    exact exists_represents_toFun hK hRK hA.1
  choose r hr using h1
  obtain ⟨t, ht, h2⟩ := (W.isFredholm_of_isSolution hN hW hs hA.2 hx hC).exists_finite (q := r)
    fun p hp hpr => h hA.1 hA.2 hC p hp fun R hR =>
      (inner_eq_integral (hr ⟨R, hR⟩) p).symm.trans (hpr _)
  refine ⟨Subtype.val '' t, by simp, ht.image _, fun hA' hb C' hC' p hp hpt => h2 p (fun J => ?_)
    fun R hR => (inner_eq_integral (hr R) p).trans (hpt _ (mem_image_of_mem _ hR))⟩
  obtain ⟨L, hL⟩ := (Q.family Unit).exists_isLinearization
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) (z := ((), A)) hA hC
  have h3 : Q.sliceDeriv hA.1 hA.2 hC 0 J = Q.sliceDeriv hA.1 hA.2 hC' 0 J :=
    congrArg Prod.fst ((Perturbation.linearization_apply hL hA.1 hA.2 hC
      ((), J)).symm.trans (Perturbation.linearization_apply hL hA.1 hA.2 hC' ((), J)))
  exact (congrArg (inner ℝ p) h3).trans (hp J)

end FurtherProofs.Orbifold
