/-
The class of the distinguished generator of a diagram of an open book.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.FrameExists
import Canon.Lemmas.FloerAnalysis.SpinClass.TransitionFactors
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.Existence
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.FactorTurns
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.PageLifts
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.Proofs.LineTurns
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.Proofs.PageCrossing
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.Proofs.PositiveClass
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.Proofs.PushedField
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.SideFactor
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerAnalysis.SpinClass.GeneratorClasses

/-!
# The class of the distinguished generator

The distinguished generator of a diagram of an open book has the class of the fields across the
pages, hence the class of the contact structure that the book supports.

## Main results

* `FurtherProofs.ContactClass.mk_eq_mk_of_isBookDiagram`: the class is that of the book.
* `FurtherProofs.ContactClass.mem_spinGenerators_of_isBookDiagram`: it is that of the structure.
* `FurtherProofs.ContactClass.exists_isContactDiagram_mem_spinGenerators`: every positive contact
  form has an admissible contact diagram with this property.
-/

open Set Function Filter PoleDegree EulerVect FarFloer.Contact FloerAnalysis FloerAnalysis.SpinClass
  HeegaardFloer HeegaardFloer.IsGeneratorSpinClass Manifold3
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {θ : M → ℂ}
  {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {δ c : ℝ}

/-- **The class of the distinguished generator** is that of the fields across the pages. -/
theorem mk_eq_mk_of_isBookDiagram {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [PreconnectedSpace S] [Nonempty S] {ι : S → M}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) {H₁ H₂ : Set M} (hr : range ι = H₁ ∩ H₂)
    (hB : IsSupportingOpenBook.IsOpenBook o L θ) (hT : T.PreservesOrientation o)
    (hθT : ∀ i t (w : ℂ), w ≠ 0 → θ (T i (t, w)) = w / (‖w‖ : ℂ))
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
    (hadd : ∀ s t x, H (s + t) x = H s (H t x))
    (hH : IsContactDiagram.IsPageTurn L θ fun t => (H t).toHomeomorph)
    (hHT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
      H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2)) {g : ℕ} {F : Fin g → ℝ × ℝ → M}
    {α β : Fin g → Circle → M} {z : M} (h : IsBookDiagram θ T δ (H π) c F H₁ H₂ α β z)
    {w : ∀ q : M, TangentSpace (𝓡 3) q} (hw : IsCompatibleField H₁ H₂ α β w) {x : Fin g → M}
    (hx : ∀ i, x i = F i (crossTime c, stripHeight c)) {v : ∀ q : M, TangentSpace (𝓡 3) q}
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hball : FloerAnalysis.SpinBalls.IsBallChange w z x v) {u : ∀ q : M, TangentSpace (𝓡 3) q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) (hu' : IsBookField L θ u) :
    Manifold.VectorFieldClass.mk v hv = Manifold.VectorFieldClass.mk u hu := by
  have hsm := hB.1
  have hθ : ContinuousOn θ (⋃ i, range (L i))ᶜ := fun q hq =>
    (hsm q hq).1.continuousAt.continuousWithinAt
  have hθ1 : ∀ q ∉ ⋃ i, range (L i), ‖θ q‖ = 1 := fun q hq => (hsm q hq).2.1
  have hF := h.isStripSystem
  have hK : IsHalfTurn θ T (H π) := isHalfTurn_of_isPageTurn hH hHT (by simp [Circle.coe_exp])
  have hK' : IsHalfTurn θ T (H (-π)) := isHalfTurn_of_isPageTurn hH hHT (by simp [Circle.coe_exp])
  have hU : H₁ ∪ H₂ = univ := by
    rw [h.lowerBody_eq, h.upperBody_eq]
    exact eq_univ_of_forall fun q => (le_total (θ q).im 0).imp Or.inr Or.inr
  obtain ⟨e, he⟩ := exists_isLocalFrameOn o
  have hE := continuous_frameMap he
  have hEi := injective_frameMap he
  obtain ⟨r, m, b, v', hv', hmk, hv'w, hb, hlow, hup⟩ :=
    exists_pushedField hE hEi hι hr hθ hθ1 hadd hH hHT h hw hx hv hball
  obtain rfl := h.lowerBody_eq
  obtain rfl := h.upperBody_eq
  obtain ⟨F₁, hFb, hFl, hFc⟩ := exists_lowerFlow hw hU
  obtain ⟨G, hGb, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hU)
  have hsurf := halfBook_inter hθ1
  have hlevel : F₁.level = {q | q ∈ ⋃ i, range (L i) ∨ (θ q).im = 0} := by
    rw [hFl]
    ext q
    exact ⟨fun ⟨h1, h2⟩ => by_contra fun h3 => h3 (h1.elim Or.inl fun h1 => h2.elim Or.inl
      fun h2 => Or.inr (le_antisymm h1 h2)), fun h1 => ⟨h1.imp id le_of_eq, h1.imp id ge_of_eq⟩⟩
  -- the field across the pages
  obtain ⟨u₀, hu₀c, hu₀, hu₀w⟩ := exists_isBookField_eqOn hsm hθT hw.1
    (K := ⋃ i, (H π '' (F i '' (Icc δ (1 - δ) ×ˢ Icc (-1) 1)) ∪
      H (-π) '' (F i '' (Icc δ (1 - δ) ×ˢ Icc (-1) 1))))
    (isCompact_iUnion fun i => (isCompact_turned hF _ i).union (isCompact_turned hF _ i))
    (disjoint_left.2 fun q hq => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      exact (union_subset (turned_subset hF hK i) (turned_subset hF hK' i) hi).1)
    fun q hq => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      obtain ⟨h1, h2⟩ := union_subset (turned_subset hF hK i) (turned_subset hF hK' i) hi
      exact angularSpeed_pos_of_lowerFlow F₁ hB hFb hlevel h1 h2
  have hu₀' := hu₀.isRelativeVectorField hu₀c
  -- the lifts
  have hE0 : ∀ {y : ∀ q : M, TangentSpace (𝓡 3) q}, (∀ q, y q ≠ 0) →
      ∀ q, frameMap he q (y q) ≠ 0 := fun hy q e => hy q (hEi q (e.trans (map_zero _).symm))
  have hPb : (⋃ i, range (L i)) ∪ {q | θ q = 1} ⊆ F₁.below := by
    rw [hFb]
    rintro q (h1 | h1)
    · exact Or.inl h1
    · exact Or.inr (by rw [show θ q = 1 from h1, Complex.one_im])
  obtain ⟨σ, hσ, hσu⟩ := F₁.exists_lift_below (n := fun q => frameMap he q (u₀ q))
    (continuous_frame hE hu₀c) (hE0 hu₀.ne_zero)
  obtain ⟨s, s', t, t', ⟨hs, hsu⟩, ⟨hs', hsu'⟩, ⟨ht, htv⟩, ⟨ht', htv'⟩, heq⟩ :=
    exists_halfBook_lifts hH hθ hθ1 (u := fun q => frameMap he q (u₀ q))
      (v := fun q => frameMap he q (v' q)) (continuous_frame hE hu₀c) (continuous_frame hE hv'.1)
      (hE0 hu₀.ne_zero) (hE0 hv'.2.1) (fun q hq τ hτ e => by
        rw [← map_smul, ← map_smul, ← map_add, hv'w q hq] at e
        exact segment_ne_zero_of_lowerFlow F₁ hB hFb hlevel hu₀ hq hτ
          (hEi q (e.trans (map_zero _).symm))) (hσ.mono hPb) fun q hq => hσu q (hPb hq)
  have hρ : ContinuousOn (transition s s' t t') F₁.level := by
    rw [hFl]
    exact (continuousOn_spinorFactor (ht.mono inter_subset_left) (ht'.mono inter_subset_right)
      fun q hq => (htv q hq.1).2).div (continuousOn_spinorFactor (hs.mono inter_subset_left)
        (hs'.mono inter_subset_right) fun q hq => (hsu q hq.1).2) fun q hq =>
          spinorFactor_ne_zero (hE0 hu₀.ne_zero q) (hsu q hq.1).1 (hsu q hq.1).2 (hsu' q hq.2).1
            (hsu' q hq.2).2
  have hρ0 : ∀ q ∈ F₁.level, transition s s' t t' q ≠ 0 := fun q hq => by
    rw [hFl] at hq
    exact div_ne_zero (spinorFactor_ne_zero (hE0 hv'.2.1 q) (htv q hq.1).1 (htv q hq.1).2
      (htv' q hq.2).1 (htv' q hq.2).2) (spinorFactor_ne_zero (hE0 hu₀.ne_zero q) (hsu q hq.1).1
        (hsu q hq.1).2 (hsu' q hq.2).1 (hsu' q hq.2).2)
  -- the turns of the quotient along the lines
  have hband : ∀ i p, turnBand (F i) (H (-π)) p ∈ F₁.level := fun i p => by
    rw [hlevel]
    rcases turnBand_mem hF hK' i p with ⟨-, h1⟩ | ⟨-, -, h1⟩ | ⟨-, -, h1⟩
    · exact Or.inl h1
    all_goals exact Or.inr (by simp [h1])
  have hbc : ∀ i, Continuous (turnBand (F i) (H (-π))) := fun i =>
    continuous_iff_continuousAt.2 fun p => (isImmersedAt_turnBand hF hK' i p).1.continuousAt
  have hper : ∀ i a, Periodic (fun x => turnBand (F i) (H (-π)) (x, a)) (2 * π) := fun i a x => by
    simp [turnBand]
  have hfar : ∀ i, ∀ q ∈ H π '' (F i '' (Icc δ (1 - δ) ×ˢ Icc (-1) 1)) ∪
      H (-π) '' (F i '' (Icc δ (1 - δ) ×ˢ Icc (-1) 1)),
      t q = s q ∧ t' q = s' q ∧ transition s s' t t' q = 1 := fun i q hq => by
    obtain ⟨h1, h2⟩ := union_subset (turned_subset hF hK i) (turned_subset hF hK' i) hq
    obtain ⟨e1, e2, e3⟩ := heq q (Or.inr h2)
    have e4 := e3 (by rw [hu₀w q (mem_iUnion.2 ⟨i, hq⟩), hv'w q (Or.inr h2)])
    have h3 := hsu q (hFb.le (hPb (Or.inr h2)))
    rw [transition, e1, e2, e4]
    exact ⟨rfl, rfl, div_self (spinorFactor_ne_zero (hE0 hu₀.ne_zero q) h3.1 h3.2 h3.1 h3.2)⟩
  have hline : ∀ i, Winds (fun x => transition s s' t t' (turnBand (F i) (H (-π)) (x, r))) 0 := by
    intro i
    have hmem : ∀ x, turnBand (F i) (H (-π)) (x, r) ∈ _ := fun x => hFl.le (hband i (x, r))
    refine winds_transition_zero (n := fun q => frameMap he q (u₀ q))
      (m := fun q => frameMap he q (v' q))
      (hu₀.winds_line he (fun q hq => (hsm q hq).1.mdifferentiableAt (by simp)) hT hHs hH hHT hF
        (Or.inl rfl) (one_mul π) hK (by simpa using hs) (by simpa using hsu) i r)
      (hu₀.winds_line he (fun q hq => (hsm q hq).1.mdifferentiableAt (by simp)) hT hHs hH hHT hF
        (Or.inr rfl) (neg_one_mul π) hK' (by simpa using hs') (by simpa using hsu') i r)
      (hlow t ht htv i) (hup t' ht' htv' i)
      (fun x => ⟨hE0 hu₀.ne_zero _, hsu _ (hmem x).1, hsu' _ (hmem x).2⟩)
      (fun x => ⟨hE0 hv'.2.1 _, htv _ (hmem x).1, htv' _ (hmem x).2⟩)
      (hρ.comp_continuous ((hbc i).comp (by fun_prop)) fun x => hband i _) (hper i r) fun x => ?_
    rcases turnBand_eventuallyEq_or hF hK hK' i x r with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨(hfar i _ (Or.inl h1)).1, (hfar i _ (Or.inr h2)).2⟩
  have hcirc : ∀ i, Winds (fun x => transition s s' t t' (b i (Circle.exp x))) 0 := fun i => by
    have h1 := winds_of_homotopy (n := 0)
      (G := fun τ x => transition s s' t t' (turnBand (F i) (H (-π)) (x, (1 - τ) * r + τ * c)))
      (hρ.comp_continuous (f := fun p : ℝ × ℝ => turnBand (F i) (H (-π))
        (p.2, (1 - p.1) * r + p.1 * c)) ((hbc i).comp (by fun_prop))
        fun p => hband i _).continuousOn (fun τ _ x => hρ0 _ (hband i _))
      (fun τ _ x => congrArg (transition s s' t t') (hper i _ x)) (by simpa using hline i)
    simpa [(hb i).2.2.2] using h1
  -- the extension over the upper half
  have hlev : G.level = F₁.level := by rw [hGl, hFl, inter_comm]
  obtain ⟨A, hA, hA0, hAe⟩ := exists_extension_of_winds G (fun i => (hb i).1) (fun i => (hb i).2.1)
    (fun i => (hb i).2.2.1.trans (hGc i).symm) (z := z)
    (by
      rw [hlev, hlevel]
      exact Or.inr (by rw [show θ z = -1 from h.basepoint_mem.1.1]; simp))
    (fun i hi => by
      rw [hGc, ← (hb i).2.2.1] at hi
      obtain ⟨x, hx⟩ := hi
      obtain ⟨x, rfl⟩ := Circle.exp_surjective x
      rw [(hb i).2.2.2] at hx
      exact turnBand_ne_basepoint hF hK' h.basepoint_mem i (h.abs_lt.trans (by norm_num)) hx)
    (hlev ▸ hρ) (hlev ▸ hρ0) hcirc
  rw [hGb] at hA hA0
  rw [← hmk]
  simp only [frameMap_apply] at hsu hsu' htv htv'
  refine (mk_eq_mk_of_factor he hu₀' hv' (hFb ▸ F₁.isClosed_below) (hGb ▸ G.isClosed_below) hU
    hs hs' ht ht' hsu hsu' htv htv' (c₁ := fun _ => 1) continuousOn_const
    (fun _ _ => one_ne_zero) hA hA0 fun q hq => ?_).symm.trans (hu₀.mk_eq_mk hu₀' hu hu')
  rw [hAe q (hGl ▸ ⟨hq.2, hq.1⟩), transition, one_mul, div_mul_cancel₀]
  exact spinorFactor_ne_zero (frameCoord_ne_zero he (hu₀.ne_zero q)) (hsu q hq.1).1 (hsu q hq.1).2
    (hsu' q hq.2).1 (hsu' q hq.2).2

omit [ConnectedSpace M] in
/-- **The distinguished generator has the class of the contact structure**: that of the fields on
which a contact form is positive, if the book supports it. -/
theorem mem_spinGenerators_of_isBookDiagram {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSupportingOpenBook o α L θ) (hT : T.PreservesOrientation o)
    (hθT : ∀ i t (w : ℂ), w ≠ 0 → θ (T i (t, w)) = w / (‖w‖ : ℂ))
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
    (hadd : ∀ s t x, H (s + t) x = H s (H t x))
    (hH : IsContactDiagram.IsPageTurn L θ fun t => (H t).toHomeomorph)
    (hHT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
      H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2)) {o' : Manifold.Orientation (𝓡 3) M}
    {D : AnalyticDiagram o'} {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M}
    (h : IsBookDiagram θ T δ (H π) c F D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint)) {x : D.Generator}
    {p : Fin (D.genus + 1 - 1) → D.Surface} (hp : SymmetricProductSpace.mk p = x.1)
    (hpF : ∀ i, D.inclusion (p i) = F i (crossTime c, stripHeight c))
    {u : ∀ q : M, TangentSpace (𝓡 3) q} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hαu : ∀ q, 0 < α q fun _ => u q) :
    x ∈ D.spinGenerators (Manifold.VectorFieldClass.mk u hu) := by
  have hC := D.isDiagram.complexStructure
  have := hC.isHeegaardSplitting.connectedSpace
  have := HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  have : T2Space D.Surface := hC.isEmbedding.t2Space
  have : CompactSpace D.Surface := (hC.isHeegaardSplitting.isOfType_inter.of_homeomorph
    (hC.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hC.range_eq)).symm).compactSpace
  have : PreconnectedSpace D.Surface := ⟨hC.isEmbedding.isInducing.isPreconnected_image.1 (by
    rw [image_univ, hC.range_eq]
    exact hC.isHeegaardSplitting.isConnected_inter.isPreconnected)⟩
  have hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ D.inclusion :=
    (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨hC.contMDiff, hC.isEmbedding.injective, hC.injective_mfderiv⟩
  obtain ⟨b, hb, hb'⟩ := exists_isBookField hα.2.1.1 hθT
  have hbr := hb'.isRelativeVectorField hb.continuous
  obtain ⟨s, ⟨q, hq, hs⟩, -⟩ := existsUnique_mem_spinGenerators' D x
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 (hq.trans hp.symm)
  have hs' := isGeneratorSpinClass_comp_perm σ hs
  obtain ⟨w, hw, v, hv, hball, rfl⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hs'
  refine ⟨q, hq, ?_⟩
  rw [mk_eq_mk_of_isSupportingOpenBook hα hu hbr hαu hb', ← mk_eq_mk_of_isBookDiagram hι hC.range_eq
    hα.2.1 hT hθT hHs hadd hH hHT h hw (fun i => ?_) hv hball hbr hb']
  · exact hs
  · rw [← hpF, hσ]
    rfl

/-- **Every positive contact structure has an admissible contact diagram** whose distinguished
generator has the class of the structure. -/
theorem exists_isContactDiagram_mem_spinGenerators
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsContactForm o α) :
    ∃ (D : AnalyticDiagram (-o)) (x : D.Generator), D.IsAdmissible ∧ IsContactDiagram o α D x ∧
      ∀ (u : ∀ q : M, TangentSpace (𝓡 3) q)
        (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u), (∀ q, 0 < α q fun _ => u q) →
          x ∈ D.spinGenerators (Manifold.VectorFieldClass.mk u hu) := by
  obtain ⟨B, hB⟩ := ContactOpenBook.exists_supportingOpenBook hα
  obtain ⟨T, H, δ, c, D, F, x, p, hT, hθT, hHs, hadd, hH, hHT, h, hx, hp, hpF⟩ :=
    exists_bookDiagram hB
  exact ⟨D, x, isAdmissible_of_isContactDiagram hx, hx, fun u hu hαu =>
    mem_spinGenerators_of_isBookDiagram hB hT hθT hHs hadd hH hHT h hp hpF hu hαu⟩

end FurtherProofs.ContactClass
