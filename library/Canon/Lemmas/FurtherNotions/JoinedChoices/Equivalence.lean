/-
Being joined by regular choices is an equivalence relation.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.SmoothDependence
import Canon.Lemmas.FloerAnalysis.Naturality.PushVertex
import Canon.Lemmas.FurtherNotions.JoinedChoices.Agreement
import Canon.Lemmas.FurtherProofs.FloerNaturality.Joined.SmoothPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.SmoothFamily

/-!
# Choices joined by regular choices

A smooth path of regular choices can be read on each record of the embedded diagram, run backwards,
and continued by another one.  So being joined by regular choices is symmetric and transitive.

## Main definition

* `FurtherNotions.AreJoinedOn s D c c'`: a smooth path of regular choices, read on `D`, leads from `c`
  to `c'`.

## Main results

* `FurtherNotions.areJoinedByRegularChoices_symm` and `FurtherNotions.areJoinedByRegularChoices_trans`.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer FloerAnalysis FurtherProofs.FloerNaturality

noncomputable section

namespace FurtherNotions

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {c c' c'' : (C : AnalyticDiagram X.orientation) × C.StructurePath}

/-- A smooth path of regular choices for the embedded diagram of `D`, read on `D`, leads from `c` to
`c'`. -/
def AreJoinedOn (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) (D : AnalyticDiagram X.orientation)
    (c c' : (C : AnalyticDiagram X.orientation) × C.StructurePath) : Prop :=
  ∃ (E : ℝ → AnalyticDiagram X.orientation) (K : ∀ t, (E t).StructurePath)
    (h : ∀ t, D.Surface ≃ₜ (E t).Surface) (F : ∀ t, D.SymProduct → (E t).SymProduct),
    (⟨E 0, K 0⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = c ∧
    (⟨E 1, K 1⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = c' ∧
    (∀ t ∈ Icc (0 : ℝ) 1, AgreeUpToStructure D (E t) (h t) (F t) ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk (E t).nearDiagonal (E t).metric (K t) ∧
      HasRegularLowDiscs (range ∘ (E t).lower) (range ∘ (E t).upper)
        (Subtype.val '' (E t).spinGenerators s) (K t)) ∧
    DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := fun t => (E t).Surface) (fun t => h t)
      (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) (Icc (0 : ℝ) 1) univ ∧
    DependsSmoothly (E := Fin (D.genus + 1 - 1) → ℂ)
      (E' := fun p : ℝ × ℝ => Fin ((E p.1).genus + 1 - 1) → ℂ)
      (Y := fun p => (E p.1).SymProduct) (fun p => F p.1) (fun p => K p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ

/-- A path can be read on another record of the embedded diagram. -/
theorem AreJoinedOn.of_agree {h : D.Surface ≃ₜ D'.Surface} {F : D.SymProduct → D'.SymProduct}
    (hA : AgreeUpToStructure D D' h F) (H : AreJoinedOn s D' c c') : AreJoinedOn s D c c' := by
  obtain ⟨E, K, k, G, h0, h1, hc, hj, hK⟩ := H
  refine ⟨E, K, fun t => h.trans (k t), fun t => G t ∘ F, h0, h1, fun t ht =>
    ⟨agreeUpToStructure_trans hA (hc t ht).1, (hc t ht).2⟩, ?_, ?_⟩
  · exact hj.comp (m := h) (mapsTo_univ _ _)
      (fun z _ => (identityDiffeo hA.1).isLocalDiffeomorph z)
      fun t ht z _ => (identityDiffeo (hc t ht).1.1).mdifferentiable (by simp) z
  · exact hK.comp (m := F) (fun x hx => (isLocalDiffeomorphAt_of_agree hA hx).1)
      (fun x hx => (isLocalDiffeomorphAt_of_agree hA hx).2)
      fun q hq x hx => (isLocalDiffeomorphAt_of_agree (hc q.1 hq.1).1 hx).2.mdifferentiableAt
        (by simp)

/-- A path can be run backwards. -/
theorem AreJoinedOn.symm (H : AreJoinedOn s D c c') : AreJoinedOn s D c' c := by
  obtain ⟨E, K, h, F, h0, h1, hc, hj, hK⟩ := H
  have hI : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) :=
    fun t ht => ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have key : ∀ t u : ℝ, t = u →
      (⟨E t, K t⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨E u, K u⟩ := by
    rintro t _ rfl
    rfl
  exact ⟨fun t => E (1 - t), fun t => K (1 - t), fun t => h (1 - t), fun t => F (1 - t),
    (key _ _ (sub_zero 1)).trans h1, (key _ _ (sub_self 1)).trans h0,
    fun t ht => hc _ (hI ht), hj.comp_param (contDiff_const.sub contDiff_id) hI,
    hK.comp_param (φ := fun q : ℝ × ℝ => (1 - q.1, q.2))
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd) fun q hq => ⟨hI hq.1, hq.2⟩⟩

/-! ### Continued paths -/

section Continued

variable {Q E Z : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ, E) ∞ Z]

/-- Smoothly dependent fields are read on the first manifold as such fields. -/
theorem exists_dependsSmoothly_id {E' Y : Q → Type*} [∀ p, NormedAddCommGroup (E' p)]
    [∀ p, NormedSpace ℝ (E' p)] [∀ p, TopologicalSpace (Y p)] [∀ p, ChartedSpace (E' p) (Y p)]
    {F : ∀ p, Z → Y p}
    {N : ∀ p (y : Y p), TangentSpace 𝓘(ℝ, E' p) y →L[ℝ] TangentSpace 𝓘(ℝ, E' p) y}
    {T : Set Q} {A : Set Z} (h : DependsSmoothly (E := E) (E' := E') F N T A) :
    ∃ J : Q → ∀ z : Z, TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z,
      DependsSmoothly (E := E) (E' := fun _ => E) (Y := fun _ => Z) (fun _ => id) J T A ∧
        ∀ p ∈ T, ∀ z ∈ A, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) z (J p z v) =
          N p (F p z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) z v) := by
  obtain ⟨K, hK, hs⟩ := h
  refine ⟨K, ⟨K, fun p _ z _ v => ?_, hs⟩, hK⟩
  rw [mfderiv_id]
  rfl

/-- **A smooth family of fields is continued by another one** with the same fields at the common
time, after a change of the time. -/
theorem dependsSmoothly_continued
    {J J' : ℝ × Q → ∀ z : Z, TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z} {B : Set Q}
    {A : Set Z}
    (h : DependsSmoothly (E := E) (E' := fun _ => E) (Y := fun _ => Z) (fun _ => id) J
      (Icc (0 : ℝ) 1 ×ˢ B) A)
    (h' : DependsSmoothly (E := E) (E' := fun _ => E) (Y := fun _ => Z) (fun _ => id) J'
      (Icc (0 : ℝ) 1 ×ˢ B) A)
    (hJ : ∀ b ∈ B, ∀ z ∈ A, J (1, b) z = J' (0, b) z) :
    DependsSmoothly (E := E) (E' := fun _ => E) (Y := fun _ => Z) (fun _ => id)
      (fun q : ℝ × Q => if q.1 ≤ 1 / 2 then J (Real.smoothTransition (3 * q.1), q.2) else
        J' (Real.smoothTransition (3 * q.1 - 2), q.2)) (Icc (0 : ℝ) 1 ×ˢ B) A := by
  have hI : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  obtain ⟨K, hK, hs⟩ := h.comp_param (φ := fun q : ℝ × Q => (Real.smoothTransition (3 * q.1), q.2))
    (T' := univ ×ˢ B)
    ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)
    fun q hq => ⟨hI _, hq.2⟩
  obtain ⟨K', hK', hs'⟩ := h'.comp_param
    (φ := fun q : ℝ × Q => (Real.smoothTransition (3 * q.1 - 2), q.2)) (T' := univ ×ˢ B)
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub
      contDiff_const)).prodMk contDiff_snd) fun q hq => ⟨hI _, hq.2⟩
  simp only [mfderiv_id] at hK hK'
  have hKK : ∀ q : ℝ × Q, q.2 ∈ B → 1 / 2 < q.1 → q.1 < 2 / 3 → ∀ z ∈ A, ∀ v,
      K q z v = K' q z v := fun q hq h1 h2 z hz v => by
    have e1 : Real.smoothTransition (3 * q.1) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have e2 : Real.smoothTransition (3 * q.1 - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have h3 := hK q ⟨mem_univ _, hq⟩ z hz v
    have h4 := hK' q ⟨mem_univ _, hq⟩ z hz v
    rw [e1] at h3
    rw [e2] at h4
    exact (show K q z v = J (1, q.2) z v from h3).trans
      ((DFunLike.congr_fun (hJ q.2 hq z hz) v).trans (show K' q z v = J' (0, q.2) z v from h4).symm)
  refine ⟨fun q => if q.1 ≤ 1 / 2 then K q else K' q, fun q hq z hz v => ?_, fun q₀ hq₀ => ?_⟩
  · rw [mfderiv_id]
    dsimp only
    split_ifs
    exacts [hK q ⟨mem_univ _, hq.2⟩ z hz v, hK' q ⟨mem_univ _, hq.2⟩ z hz v]
  · have ht : Continuous fun q : (ℝ × Q) × TangentBundle 𝓘(ℝ, E) Z => q.1.1 :=
      continuous_fst.comp continuous_fst
    by_cases h₀ : q₀.1.1 < 2 / 3
    · have hn : {q : (ℝ × Q) × TangentBundle 𝓘(ℝ, E) Z | q.1.1 < 2 / 3} ∈ 𝓝 q₀ :=
        ht.continuousAt (Iio_mem_nhds h₀)
      refine (contMDiffWithinAt_inter hn).1 (((hs q₀ ⟨⟨mem_univ _, hq₀.1.2⟩, hq₀.2⟩).mono
        fun q hq => ⟨⟨mem_univ _, hq.1.1.2⟩, hq.1.2⟩).congr_of_mem (fun q hq => ?_) ⟨hq₀, h₀⟩)
      dsimp only
      split_ifs with h1
      · rfl
      · exact Bundle.TotalSpace.ext rfl
          (heq_of_eq (hKK q.1 hq.1.1.2 (not_le.1 h1) hq.2 _ hq.1.2 _).symm)
    · have hn : {q : (ℝ × Q) × TangentBundle 𝓘(ℝ, E) Z | 1 / 2 < q.1.1} ∈ 𝓝 q₀ :=
        ht.continuousAt (Ioi_mem_nhds (by linarith))
      refine (contMDiffWithinAt_inter hn).1 (((hs' q₀ ⟨⟨mem_univ _, hq₀.1.2⟩, hq₀.2⟩).mono
        fun q hq => ⟨⟨mem_univ _, hq.1.1.2⟩, hq.1.2⟩).congr_of_mem (fun q hq => ?_)
          ⟨hq₀, show 1 / 2 < q₀.1.1 by linarith⟩)
      dsimp only
      rw [if_neg (not_le.2 hq.2)]

end Continued

/-- One choice is read by one pair of fields. -/
theorem eq_of_carried (e : c = c') {h : D.Surface ≃ₜ c.1.Surface} {h' : D.Surface ≃ₜ c'.1.Surface}
    {F : D.SymProduct → c.1.SymProduct} {F' : D.SymProduct → c'.1.SymProduct}
    (hA : AgreeUpToStructure D c.1 h F) (hA' : AgreeUpToStructure D c'.1 h' F') :
    (∀ (z : D.Surface) (v w w' : TangentSpace 𝓘(ℝ, ℂ) z),
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z w =
          (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z v) →
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h' z w' =
          (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h' z v) →
        w = w') ∧
    ∀ (r : ℝ) (x : D.SymProduct), x ∉ repeatedTuples D.Surface (D.genus + 1 - 1) →
      ∀ v w w' : TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x,
      mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (c.1.genus + 1 - 1) → ℂ) F x w =
          c.2 r (F x) (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
            𝓘(ℝ, Fin (c.1.genus + 1 - 1) → ℂ) F x v) →
        mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (c'.1.genus + 1 - 1) → ℂ) F' x w' =
          c'.2 r (F' x) (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
            𝓘(ℝ, Fin (c'.1.genus + 1 - 1) → ℂ) F' x v) → w = w' := by
  subst e
  obtain rfl := eq_of_isImageDiagram hA.1 hA'.1
  obtain rfl : F = F' := funext fun x => (hA.2.1 x).unique (hA'.2.1 x)
  exact ⟨fun z v w w' h1 h2 => ((identityDiffeo hA.1).mfderivToContinuousLinearEquiv (by simp)
    z).injective (h1.trans h2.symm), fun r x hx v w w' h1 h2 =>
    ((isLocalDiffeomorphAt_of_agree hA hx).2.mfderivToContinuousLinearEquiv (by simp)).injective
      (h1.trans h2.symm)⟩

/-- **A path is continued by another one.** -/
theorem AreJoinedOn.trans (H : AreJoinedOn s D c c') (H' : AreJoinedOn s D c' c'') :
    AreJoinedOn s D c c'' := by
  obtain ⟨E, K, h, F, h0, h1, hc, hj, hK⟩ := H
  obtain ⟨E', K', h', F', h0', h1', hc', hj', hK'⟩ := H'
  obtain ⟨i, his, hi⟩ := exists_dependsSmoothly_id (hj.comp_param (φ := Prod.fst (α := ℝ) (β := ℝ))
    (T' := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) contDiff_fst fun q hq => hq.1)
  obtain ⟨i', his', hi'⟩ := exists_dependsSmoothly_id (hj'.comp_param
    (φ := Prod.fst (α := ℝ) (β := ℝ)) (T' := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) contDiff_fst
      fun q hq => hq.1)
  obtain ⟨M, hMs, hM⟩ := exists_dependsSmoothly_id hK
  obtain ⟨M', hMs', hM'⟩ := exists_dependsSmoothly_id hK'
  have hI : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmid := eq_of_carried (h1.trans h0'.symm) (hc 1 h1I).1 (hc' 0 h0I).1
  have hi₂ := dependsSmoothly_continued his his' fun b hb z _ => ContinuousLinearMap.ext fun v =>
    hmid.1 z v _ _ (hi (1, b) ⟨h1I, hb⟩ z (mem_univ z) v) (hi' (0, b) ⟨h0I, hb⟩ z (mem_univ z) v)
  have hM₂ := dependsSmoothly_continued hMs hMs' fun b hb z hz => ContinuousLinearMap.ext fun v =>
    hmid.2 b z hz v _ _ (hM (1, b) ⟨h1I, hb⟩ z hz v) (hM' (0, b) ⟨h0I, hb⟩ z hz v)
  have key : ∀ t : ℝ, ∃ (C : (C : AnalyticDiagram X.orientation) × C.StructurePath)
      (k : D.Surface ≃ₜ C.1.Surface) (G : D.SymProduct → C.1.SymProduct),
      (t = 0 → C = c) ∧ (t = 1 → C = c'') ∧
      (AgreeUpToStructure D C.1 k G ∧
        IsNearlySymmetricPathFor SymmetricProductSpace.mk C.1.nearDiagonal C.1.metric C.2 ∧
        HasRegularLowDiscs (range ∘ C.1.lower) (range ∘ C.1.upper)
          (Subtype.val '' C.1.spinGenerators s) C.2) ∧
      (∀ z v, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k z ((if t ≤ 1 / 2 then i (Real.smoothTransition (3 * t), 0)
          else i' (Real.smoothTransition (3 * t - 2), 0)) z v) =
        (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k z v)) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∉ repeatedTuples D.Surface (D.genus + 1 - 1), ∀ v,
        mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (C.1.genus + 1 - 1) → ℂ) G x
          ((if t ≤ 1 / 2 then M (Real.smoothTransition (3 * t), r) else
            M' (Real.smoothTransition (3 * t - 2), r)) x v) =
          C.2 r (G x) (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
            𝓘(ℝ, Fin (C.1.genus + 1 - 1) → ℂ) G x v) := fun t => by
    by_cases ht : t ≤ 1 / 2
    · simp only [if_pos ht]
      refine ⟨⟨E (Real.smoothTransition (3 * t)), K _⟩, h _, F _, fun e => ?_,
        fun e => absurd ht (by norm_num [e]), hc _ (hI _),
        fun z v => hi (_, 0) ⟨hI _, h0I⟩ z (mem_univ z) v, fun r hr x hx v =>
          hM (_, r) ⟨hI _, hr⟩ x hx v⟩
      rw [e, mul_zero, Real.smoothTransition.zero]
      exact h0
    · simp only [if_neg ht]
      refine ⟨⟨E' (Real.smoothTransition (3 * t - 2)), K' _⟩, h' _, F' _,
        fun e => absurd ht (by norm_num [e]), fun e => ?_, hc' _ (hI _),
        fun z v => hi' (_, 0) ⟨hI _, h0I⟩ z (mem_univ z) v, fun r hr x hx v =>
          hM' (_, r) ⟨hI _, hr⟩ x hx v⟩
      rw [e, show (3 * 1 - 2 : ℝ) = 1 by norm_num, Real.smoothTransition.one]
      exact h1'
  choose C k G hC0 hC1 hC hk hG using key
  exact ⟨fun t => (C t).1, fun t => (C t).2, k, G, hC0 0 rfl, hC1 1 rfl, fun t _ => hC t,
    dependsSmoothly_of_carried (hi₂.comp_param (φ := fun t : ℝ => (t, (0 : ℝ)))
      (contDiff_id.prodMk contDiff_const) fun t ht => ⟨ht, h0I⟩) fun t _ z _ v => hk t z v,
    dependsSmoothly_of_carried hM₂ fun q hq x hx v => hG q.1 q.2 hq.2 x hx v⟩

/-- For a strongly admissible diagram being joined by regular choices says that such a path leads
from the one to the other: the identities of its surfaces and of their tuples of distinct points are
local diffeomorphisms. -/
theorem areJoinedByRegularChoices_iff {J : D.StructurePath} {J' : D'.StructurePath} :
    AreJoinedByRegularChoices s D J D' J' ↔
      D.IsAdmissibleFor Flavour.minus s ∧ AreJoinedOn s D ⟨D, J⟩ ⟨D', J'⟩ := by
  refine and_congr_right fun _ =>
    ⟨fun ⟨E, K, h, F, h0, h1, hc, _, H⟩ => ⟨E, K, h, F, h0, h1, hc, H⟩,
      fun ⟨E, K, h, F, h0, h1, hc, H⟩ => ⟨E, K, h, F, h0, h1, hc, fun t ht =>
        ⟨(identityDiffeo (hc t ht).1.1).isLocalDiffeomorph, fun x =>
          (isLocalDiffeomorphAt_of_agree (hc t ht).1 x.2).2⟩, H⟩⟩

/-- Joined choices are choices for one embedded diagram. -/
theorem exists_agree {J : D.StructurePath} {J' : D'.StructurePath}
    (H : AreJoinedByRegularChoices s D J D' J') : ∃ h F, AgreeUpToStructure D D' h F := by
  obtain ⟨-, E, K, h, F, -, h1, hc, -⟩ := H
  obtain ⟨hA, -⟩ := hc 1 ⟨zero_le_one, le_rfl⟩
  obtain rfl : E 1 = D' := congrArg Sigma.fst h1
  exact ⟨_, _, hA⟩

/-- **Being joined by regular choices is symmetric.** -/
theorem areJoinedByRegularChoices_symm {J : D.StructurePath} {J' : D'.StructurePath}
    (H : AreJoinedByRegularChoices s D J D' J') : AreJoinedByRegularChoices s D' J' D J := by
  obtain ⟨i, G, hA⟩ := exists_agree H
  obtain ⟨G', hA'⟩ := agreeUpToStructure_symm hA
  rw [areJoinedByRegularChoices_iff] at H ⊢
  exact ⟨IsImageDiagram.isAdmissibleFor (d := .id X) hA.1 (BasedDiffeomorphism.pushesForward_id s)
    H.1, .of_agree hA' H.2.symm⟩

/-- **Being joined by regular choices is transitive.** -/
theorem areJoinedByRegularChoices_trans {D'' : AnalyticDiagram X.orientation}
    {J : D.StructurePath} {J' : D'.StructurePath} {J'' : D''.StructurePath}
    (H : AreJoinedByRegularChoices s D J D' J') (H' : AreJoinedByRegularChoices s D' J' D'' J'') :
    AreJoinedByRegularChoices s D J D'' J'' := by
  obtain ⟨i, G, hA⟩ := exists_agree H
  rw [areJoinedByRegularChoices_iff] at H H' ⊢
  exact ⟨H.1, H.2.trans (.of_agree hA H'.2)⟩

end FurtherNotions
