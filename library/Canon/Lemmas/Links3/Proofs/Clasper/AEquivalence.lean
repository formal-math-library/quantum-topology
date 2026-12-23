import Canon.Clasper.AEquivalence
import Canon.Lemmas.Clasper.TreeSurgery.CurveOps
import Canon.Lemmas.Links3.Proofs.Clasper.BoundarySurgery
import Canon.Other.Proofs.FiniteType.Clasper.AkEquivalence

/-!
# A_k-equivalence of links in star charts and in hairpin charts

In every 3-manifold, with or without boundary, an admissible graph clasper in star charts and one in
hairpin charts change links in the same ways: for each of them there is one of the other kind with
the same A-degree and the same results of surgery.  So the A_k-moves of the two kinds agree, and so
do the equivalence relations that they generate.

## Main results

* `Published3.Links.ClasperSurgery.exists_isSurgery_iff_isSurgeryResult`,
  `Published3.Links.ClasperSurgery.exists_isSurgeryResult_iff`: the results of surgery.
* `Published3.Links.ClasperSurgery.isAkMove_toProperLink_iff`: the moves.
* `Published3.Links.ClasperSurgery.isAkEquivalent_toProperLink_iff`: the equivalence relations.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.ClasperSurgery

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold J ∞ M]
  {o : Manifold.Orientation J M} {a c : ℕ} {P₀ : Fin a × Bool → M}

omit [T2Space M] [IsManifold J ∞ M] in
/-- Inside the manifold a link is covered by finitely many smooth curves. -/
theorem exists_curves (γ : Clasper.Link J M P₀ c) :
    ∃ (n : ℕ) (d : Fin n → ℝ → M) (D : Fin n → Set ℝ), (∀ i, IsOpen (D i)) ∧
      (∀ i, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (d i) (D i)) ∧
      γ.carrier ∩ J.interior M ⊆ ⋃ i, d i '' D i := by
  let d : Fin a ⊕ Fin c → ℝ → M :=
    Sum.elim (fun i => γ.arc i ∘ projIcc 0 1 zero_le_one) γ.toFun
  let D : Fin a ⊕ Fin c → Set ℝ := Sum.elim (fun _ => Ioo 0 1) fun _ => univ
  refine ⟨a + c, fun i => d (finSumFinEquiv.symm i), fun i => D (finSumFinEquiv.symm i),
    fun i => ?_, fun i => ?_, ?_⟩
  · dsimp only
    rcases finSumFinEquiv.symm i with i | i
    exacts [isOpen_Ioo, isOpen_univ]
  · dsimp only
    rcases finSumFinEquiv.symm i with i | i
    · exact (γ.arc_contMDiff i).comp_contMDiffOn
        ((contMDiffOn_projIcc (h := ⟨zero_lt_one⟩)).mono Ioo_subset_Icc_self)
    · exact (γ.toLink.contMDiff i).contMDiffOn
  · rintro x ⟨hx | hx, hxi⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨finSumFinEquiv (.inl i), t,
        by simpa [D] using (γ.arc_mem_interior_iff i t).1 hxi, by simp [d]⟩
    · obtain ⟨j, s, rfl⟩ := Knot.Link.mem_carrier.1 hx
      exact mem_iUnion.2 ⟨finSumFinEquiv (.inr j), s, by simp [D], by simp [d]⟩

/-- The ends of the arcs of a converted link are those of the pattern. -/
theorem toProperLink_arc_fromEnd (γ : Clasper.Link J M P₀ c) (i : Fin a) (b : Bool) :
    γ.toProperLink.arc i (Clasper.fromEnd b 0) = P₀ (i, b) := by
  cases b
  · simpa [Clasper.fromEnd] using γ.arc_zero i
  · simpa [Clasper.fromEnd] using γ.arc_one i

/-- **An admissible clasper in hairpin charts changes a link as an admissible graph clasper** with
the same A-degree does. -/
theorem exists_isSurgery_iff_isSurgeryResult {γ : Clasper.Link J M P₀ c}
    {P : Canon.GraphClasper o.toOther} (hA : P.IsAdmissible) (hP : P.IsFor γ.carrier) :
    ∃ G : Clasper.GraphClasper o γ.carrier, G.IsAdmissible ∧ G.aDegree = P.aDegree ∧
      ∀ γ' : Clasper.Link J M P₀ c, P.IsSurgeryResult γ.toProperLink γ'.toProperLink ↔
        ∃ γ₁, γ.IsSurgery G γ₁ ∧ γ₁.Equivalent γ' := by
  obtain ⟨n, d, D, hD, hd, hcov⟩ := exists_curves γ
  obtain ⟨G, f, hG, hGk, hf, hB⟩ :=
    exists_graphClasper_of_isAdmissible hA hP (isClosed_carrier γ) hD hd hcov
  obtain ⟨γ₁, h₁, h₁a, h₁c⟩ := Clasper.Link.exists_isSurgery_of_isSurgeryMap hf
  refine ⟨G, hG, hGk, fun γ' => ⟨?_, ?_⟩⟩
  · rintro ⟨-, ψ, hψ, L, hLc, hLa, hL⟩
    obtain ⟨B, hB⟩ := hB ψ hψ
    have hends : ∀ i b, L.arc i (Clasper.fromEnd b 0) = P₀ (i, b) := fun i b => by
      obtain ⟨_, _, _, _, hψ'⟩ := hψ
      rw [hLa i _ (Clasper.fromEnd_mem_Icc (by simp)), toProperLink_arc_fromEnd]
      exact hψ' _ fun hm => (J.isBoundaryPoint_iff_not_isInteriorPoint _).1
        (γ.pattern_mem_boundary (i, b)) (P.isInteriorPoint_of_mem_region hm)
    have hγ₂ : (γ.ofProperLink L hends).Equivalent γ' := Clasper.Link.equivalent_iff_isIsotopic.2
      (.trans _ _ _ (Clasper.Link.isIsotopic_toProperLink_ofProperLink _ _ _) hL)
    refine ⟨γ₁, h₁, .trans (.symm
      (Clasper.TreeSurgery.equivalent_of_curves_eq_comp B (funext fun p => ?_))) hγ₂⟩
    rcases p with ⟨i, t⟩ | ⟨j, s⟩
    · show γ₁.arc i t = B.toFun 1 (L.arc i t)
      rw [hLa i t t.2, Clasper.Link.toProperLink_arc, projIcc_val,
        hB _ (γ.arc_mem_carrier i t), h₁a]
    · show γ₁.toFun j s = B.toFun 1 (L.circle j ((2 * Real.pi)⁻¹ * s))
      rw [hLc, Clasper.Link.toProperLink_circle, mul_inv_cancel_left₀ (by positivity),
        hB _ (γ.circle_mem_carrier j s), h₁c]
  · rintro ⟨γ₁', h₁', h⟩
    obtain ⟨ψ, hψ⟩ : ∃ ψ, P.IsTamingMap ψ := exists_isTamingMap hA
    obtain ⟨B, hB⟩ := hB ψ hψ
    obtain ⟨γ₂, hγ₂⟩ := Clasper.TreeSurgery.exists_link_supportedIsotopy B.symm 1 γ₁
    refine ⟨by rwa [Clasper.Link.image_toProperLink], ψ, hψ, γ₂.toProperLink, fun j t => ?_,
      fun i t _ => ?_, Clasper.Link.equivalent_iff_isIsotopic.1 (.trans (.symm
        (Clasper.TreeSurgery.equivalent_of_curves_eq_comp B.symm hγ₂))
        ((h₁.equivalent h₁').trans h))⟩
    · have h2 : γ₂.toFun j (2 * Real.pi * t) = B.invFun 1 (γ₁.toFun j (2 * Real.pi * t)) :=
        congrFun hγ₂ (Sum.inr (j, _))
      rw [Clasper.Link.toProperLink_circle, Clasper.Link.toProperLink_circle, h2, h₁c,
        ← hB _ (γ.circle_mem_carrier _ _), B.left_inv]
    · have h2 : γ₂.arc i (projIcc 0 1 zero_le_one t) =
          B.invFun 1 (γ₁.arc i (projIcc 0 1 zero_le_one t)) := congrFun hγ₂ (Sum.inl (i, _))
      rw [Clasper.Link.toProperLink_arc, Clasper.Link.toProperLink_arc, h2, h₁a,
        ← hB _ (γ.arc_mem_carrier _ _), B.left_inv]

/-- **An admissible graph clasper changes a link as an admissible clasper in hairpin charts** with
the same A-degree does. -/
theorem exists_isSurgeryResult_iff {γ : Clasper.Link J M P₀ c}
    (G : Clasper.GraphClasper o γ.carrier) (hG : G.IsAdmissible) :
    ∃ P : Canon.GraphClasper o.toOther, P.IsAdmissible ∧ P.aDegree = G.aDegree ∧
      ∀ γ' : Clasper.Link J M P₀ c, P.IsSurgeryResult γ.toProperLink γ'.toProperLink ↔
        ∃ γ₁, γ.IsSurgery G γ₁ ∧ γ₁.Equivalent γ' := by
  obtain ⟨P, f, ψ, hA, hPk, hP, hf, hψ, hfψ⟩ :=
    exists_boxClasper_of_isAdmissible G hG (isClosed_carrier γ)
  obtain ⟨γ₂, h₂, h₂a, h₂c⟩ := Clasper.Link.exists_isSurgery_of_isSurgeryMap hf
  have hres : ∀ γ' : Clasper.Link J M P₀ c, γ₂.Equivalent γ' →
      P.IsSurgeryResult γ.toProperLink γ'.toProperLink := fun γ' h =>
    ⟨by rwa [Clasper.Link.image_toProperLink], ψ, hψ, γ₂.toProperLink, fun j t => by
      rw [Clasper.Link.toProperLink_circle, Clasper.Link.toProperLink_circle, h₂c,
        hfψ _ (γ.circle_mem_carrier _ _)], fun i t _ => by
      rw [Clasper.Link.toProperLink_arc, Clasper.Link.toProperLink_arc, h₂a,
        hfψ _ (γ.arc_mem_carrier _ _)], Clasper.Link.equivalent_iff_isIsotopic.1 h⟩
  obtain ⟨G', -, -, hG'⟩ := exists_isSurgery_iff_isSurgeryResult hA hP
  refine ⟨P, hA, hPk, fun γ' => ⟨fun h => ?_, fun ⟨γ₁, h₁, h⟩ =>
    hres γ' ((h₂.equivalent h₁).trans h)⟩⟩
  obtain ⟨γ₃, h₃, h₃'⟩ := (hG' γ').1 h
  obtain ⟨γ₄, h₄, h₄'⟩ := (hG' γ₂).1 (hres γ₂ (.refl _))
  exact ⟨γ₂, h₂, h₄'.symm.trans ((h₄.equivalent h₃).trans h₃')⟩

/-- **An A_k-move in hairpin charts is one in star charts.** -/
theorem isAkMove_toProperLink_iff {k : ℕ} {γ γ' : Clasper.Link J M P₀ c} :
    γ.toProperLink.IsAkMove o.toOther k γ'.toProperLink ↔ γ.IsAMove o k γ' := by
  constructor
  · rintro ⟨P, hA, hk, h⟩
    obtain ⟨G, hG, hGk, hG'⟩ := exists_isSurgery_iff_isSurgeryResult (γ := γ) hA
      (by rw [← Clasper.Link.image_toProperLink]; exact h.1)
    obtain ⟨γ₁, h₁⟩ := (hG' γ').1 h
    exact ⟨G, γ₁, hG, hGk.trans hk, h₁⟩
  · rintro ⟨G, γ₁, hG, hk, h⟩
    obtain ⟨P, hA, hPk, hP⟩ := exists_isSurgeryResult_iff G hG
    exact ⟨P, hA, hPk.trans hk, (hP γ').2 ⟨γ₁, h⟩⟩

/-- An isotopy keeps the ends of the arcs. -/
theorem arc_fromEnd_eq_of_isIsotopic {L L' : Canon.ProperLink J M c a} (h : L.IsIsotopic L')
    (i : Fin a) (b : Bool) :
    L.arc i (Clasper.fromEnd b 0) = L'.arc i (Clasper.fromEnd b 0) := by
  induction h with
  | rel L L' h =>
    obtain ⟨Φ, Ψ, -, -, -, hE, -, hΨ⟩ := h
    have h1 := (hΨ i _ (Clasper.fromEnd_mem_Icc (b := b) (by simp : (0 : ℝ) ∈ Icc 0 1))).2
    rw [← h1]
    cases b
    · simpa [Clasper.fromEnd] using (hE i 1).1.symm
    · simpa [Clasper.fromEnd] using (hE i 1).2.symm
  | refl L => rfl
  | symm L L' _ ih => exact ih.symm
  | trans L L' L'' _ _ ih ih' => exact ih.trans ih'

/-- A move keeps the ends of the arcs. -/
theorem arc_fromEnd_eq_of_isAkMove {o' : Canon.ManifoldOrientation J M} {k : ℕ}
    {L L' : Canon.ProperLink J M c a} (h : L.IsAkMove o' k L') (i : Fin a) (b : Bool) :
    L.arc i (Clasper.fromEnd b 0) = L'.arc i (Clasper.fromEnd b 0) := by
  obtain ⟨P, -, -, -, ψ, ⟨_, _, _, _, hψ⟩, L'', -, ha, hL⟩ := h
  have hI : Clasper.fromEnd b 0 ∈ Icc (0 : ℝ) 1 := Clasper.fromEnd_mem_Icc (by simp)
  rw [← arc_fromEnd_eq_of_isIsotopic hL, ha i _ hI]
  refine (hψ _ fun hm => (J.isBoundaryPoint_iff_not_isInteriorPoint _).1 ?_
    (P.isInteriorPoint_of_mem_region hm)).symm
  exact (L.isProperLinkFamily.arc_boundary i _ hI).2 (Clasper.fromEnd_zero_mem b)

/-- A move depends on the links only up to isotopy of the second and the values of the first. -/
theorem isAkMove_congr {o' : Canon.ManifoldOrientation J M} {k : ℕ}
    {L L' L₁ L₁' : Canon.ProperLink J M c a} (h : L.IsAkMove o' k L')
    (hc : ∀ i t, L₁.circle i t = L.circle i t)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L₁.arc i t = L.arc i t) (hL : L'.IsIsotopic L₁') :
    L₁.IsAkMove o' k L₁' := by
  obtain ⟨P, hA, hk, hP, ψ, hψ, L'', hc', ha', hL'⟩ := h
  have himage : L₁.image = L.image := by
    unfold Canon.ProperLink.image
    refine congrArg₂ (· ∪ ·) (iUnion_congr fun i => congrArg range (funext (hc i)))
      (iUnion_congr fun i => image_congr (ha i))
  exact ⟨P, hA, hk, himage ▸ hP, ψ, hψ, L'', fun i t => by rw [hc', hc],
    fun i t ht => by rw [ha' i t ht, ha i t ht], .trans _ _ _ hL' hL⟩

/-- **A_k-equivalence is the same in both parts of the library**, in every 3-manifold with or without
boundary. -/
theorem isAkEquivalent_toProperLink_iff {k : ℕ} {γ γ' : Clasper.Link J M P₀ c} :
    γ.toProperLink.IsAkEquivalent o.toOther k γ'.toProperLink ↔ γ.AEquivalent o k γ' := by
  constructor
  · intro h
    have hconv : ∀ (L : Canon.ProperLink J M c a) hL,
        (∀ i t, (γ.ofProperLink L hL).toProperLink.circle i t = L.circle i t) ∧
          ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (γ.ofProperLink L hL).toProperLink.arc i t = L.arc i t :=
      fun L hL => ⟨fun i t => by
        rw [Clasper.Link.toProperLink_circle, Clasper.Link.ofProperLink_toFun,
          inv_mul_cancel_left₀ (by positivity)], fun i t ht => by simp [projIcc_of_mem _ ht]⟩
    suffices H : ∀ L L' : Canon.ProperLink J M c a, L.IsAkEquivalent o.toOther k L' →
        (∀ i b, L.arc i (Clasper.fromEnd b 0) = L'.arc i (Clasper.fromEnd b 0)) ∧
          ∀ hL hL', (γ.ofProperLink L hL).AEquivalent o k (γ.ofProperLink L' hL') by
      have h₁ : ∀ γ₁ : Clasper.Link J M P₀ c,
          γ₁.Equivalent (γ.ofProperLink γ₁.toProperLink (toProperLink_arc_fromEnd γ₁)) :=
        fun γ₁ => Clasper.Link.equivalent_iff_isIsotopic.2
          (.symm _ _ (Clasper.Link.isIsotopic_toProperLink_ofProperLink _ _ _))
      exact .trans _ _ _ (.rel _ _ (.inr (h₁ γ))) (.trans _ _ _ ((H _ _ h).2 _ _)
        (.rel _ _ (.inr (h₁ γ').symm)))
    intro L L' hL
    induction hL with
    | rel L L' h =>
      rcases h with h | h
      · refine ⟨arc_fromEnd_eq_of_isAkMove h, fun hL hL' => .rel _ _ (.inl ?_)⟩
        exact isAkMove_toProperLink_iff.1 (isAkMove_congr h (hconv L hL).1 (hconv L hL).2
          (.symm _ _ (Clasper.Link.isIsotopic_toProperLink_ofProperLink _ _ _)))
      · refine ⟨arc_fromEnd_eq_of_isIsotopic h, fun hL hL' => .rel _ _ (.inr ?_)⟩
        exact Clasper.Link.equivalent_iff_isIsotopic.2
          (.trans _ _ _ (Clasper.Link.isIsotopic_toProperLink_ofProperLink _ _ _)
            (.trans _ _ _ h (.symm _ _ (Clasper.Link.isIsotopic_toProperLink_ofProperLink _ _ _))))
    | refl L => exact ⟨fun _ _ => rfl, fun _ _ => .refl _⟩
    | symm L L' _ ih => exact ⟨fun i b => (ih.1 i b).symm, fun hL hL' => .symm _ _ (ih.2 hL' hL)⟩
    | trans L L' L'' _ _ ih ih' =>
      refine ⟨fun i b => (ih.1 i b).trans (ih'.1 i b), fun hL hL'' => ?_⟩
      have hL' : ∀ i b, L'.arc i (Clasper.fromEnd b 0) = P₀ (i, b) := fun i b =>
        (ih.1 i b).symm.trans (hL i b)
      exact .trans _ _ _ (ih.2 hL hL') (ih'.2 hL' hL'')
  · intro h
    induction h with
    | rel γ₁ γ₂ h => exact .rel _ _ (h.imp isAkMove_toProperLink_iff.2
        Clasper.Link.equivalent_iff_isIsotopic.1)
    | refl γ₁ => exact .refl _
    | symm γ₁ γ₂ _ ih => exact .symm _ _ ih
    | trans γ₁ γ₂ γ₃ _ _ ih ih' => exact .trans _ _ _ ih ih'

end Published3.Links.ClasperSurgery
