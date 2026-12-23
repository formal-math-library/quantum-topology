/-
Fields that are joined off one disc of the diagram of a frame have one class.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.Stab.ModelTurns
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.Proofs.ClassOffDisc
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FrameDiagram

/-!
# One class from a homotopy on a frame

Let a winding frame lie on a surface in a closed manifold, its lower circles with some upper circles
a Heegaard diagram.  Two fields that are joined without zeros on the surface, on discs of the lower
circles and on discs of all upper circles but one have one class, if some periodic domain jumps
across this one and has one pairing with both.

## Main results

* `FurtherProofs.ContactClass.mk_eq_mk_of_frame`: the fields have one class.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.SpinClass FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.ContactClass

/-- A function constant on the regions of two families that jumps nowhere across a circle does not
jump when it is carried back by a homeomorphism. -/
theorem hasJump_zero_comp {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d : ℕ}
    {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {a' b' : Fin d → Circle → S'} (ha' : IsCurveFamily a') (hb' : IsCurveFamily b') (e : S ≃ₜ S')
    (hea : ∀ i t, a' i t = e (a i t)) (heb : ∀ i t, b' i t = e (b i t)) {P : S' → ℤ}
    (hP : ∀ u ∈ (circleSet a' ∪ circleSet b')ᶜ,
      ∀ v ∈ connectedComponentIn (circleSet a' ∪ circleSet b')ᶜ u, P v = P u) {j : Fin d} {θ : ℝ}
    (hθ : ∀ i, b j (Circle.exp θ) ∉ range (a i)) (h : HasJump P (b' j) θ 0) :
    HasJump (P ∘ e) (b j) θ 0 := by
  have hcl : ∀ {c : Fin d → Circle → S'}, IsCurveFamily c → IsClosed (circleSet c) := fun hc =>
    isClosed_iUnion_of_finite hc.isClosed_range
  have hmem : ∀ {c : Fin d → Circle → S} {c' : Fin d → Circle → S'}, (∀ i t, c' i t = e (c i t)) →
      ∀ {p : S}, e p ∈ circleSet c' → p ∈ circleSet c := fun {c c'} hc {p} hp => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨i, t, e.injective ((hc i t).symm.trans ht)⟩
  obtain ⟨-, l, hl⟩ := HS.exists_eventually_eq_of_hasJump_zero ((hcl ha').union (hcl hb')) hP hb'
    (hcl ha') subset_union_right (union_comm _ _).le (k := j) (θ := θ) (fun hp => by
      rw [heb] at hp
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hmem hea hp)
      exact hθ i hi) h
  rw [heb] at hl
  have ht := (e.continuous.tendsto _).eventually hl
  have hs := tendsto_sidePoint (b j) θ
  filter_upwards [Stab.eventually_sidePoint_mem_offCurves hb ha hθ,
    nhdsWithin_le_nhds (hs.eventually ht),
    nhdsWithin_le_nhds ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually (hs.eventually ht))]
    with ε h₁ h₂ h₃
  rw [comp_apply, comp_apply, h₂ fun h => ?_, h₃ fun h => ?_, sub_self]
  · exact h.elim (fun h => h₁.2 (Or.inr (hmem hea h))) fun h => h₁.2 (Or.inl (hmem heb h))
  · exact h.elim (fun h => h₁.1 (Or.inr (hmem hea h))) fun h => h₁.1 (Or.inl (hmem heb h))

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- **One class.** -/
theorem mk_eq_mk_of_frame {g : ℕ} {H₁ H₂ : Set Y} {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (g + 1 - 1)}
    {β : Fin (g + 1 - 1) → Circle → S} (hβ : IsCurveFamily β) {w : S}
    (h : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ F.lower i) (fun i => ι ∘ β i)
      (fun _ => ι w) ι)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u u' : ∀ x : Y, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u')
    {K : Set Y} {n : ℝ × Y → ℝ × ℂ} (hn : ContinuousOn n (Icc 0 1 ×ˢ K))
    (hn0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K, n p ≠ 0) (h0 : ∀ q ∈ K, n (0, q) = frameCoord he q (u q))
    (h1 : ∀ q ∈ K, n (1, q) = frameCoord he q (u' q)) (hK : range ι ⊆ K)
    (hl : ∀ i, ∃ d : ℂ → Y, ContinuousOn d (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ H₁ ∩ K) ∧ ∀ z : Circle, d z = ι (F.lower i z))
    {j₀ : Fin (g + 1 - 1)} (hup : ∀ j ≠ j₀, ∃ d : ℂ → Y, ContinuousOn d (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ H₂ ∩ K) ∧ ∀ z : Circle, d z = ι (β j z)) {P : S → ℤ}
    (hP : IsPeriodicDomain univ (circleSet F.lower) (circleSet β) {w} P) {θ₀ : ℝ}
    (hθ₀ : ∀ i, β j₀ (Circle.exp θ₀) ∉ range (F.lower i)) (hj₀ : ¬ HasJump P (β j₀) θ₀ 0) {m : ℤ}
    (hm : HasChernPairing o H₁ H₂ (fun i => ι ∘ F.lower i) (fun i => ι ∘ β i) (extend ι P 0)
      (Manifold.VectorFieldClass.mk u hu) m)
    (hm' : HasChernPairing o H₁ H₂ (fun i => ι ∘ F.lower i) (fun i => ι ∘ β i) (extend ι P 0)
      (Manifold.VectorFieldClass.mk u' hu') m) :
    Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk u' hu' := by
  obtain ⟨D, F', f, hf, rfl, rfl, rfl, hDι, hF', hlow, hup', hDw⟩ :=
    exists_analyticDiagram_of_frame h
  obtain rfl := eq_of_heq hF'
  have hup' := eq_of_heq hup'
  have hla : ∀ i t, D.lower i t = f (F.lower i t) := fun i t => congrFun (congrFun hlow i) t
  have hub : ∀ i t, D.upper i t = f (β i t) := fun i t => congrFun (congrFun hup' i) t
  have hia : (fun i => D.inclusion ∘ D.lower i) = fun i => ι ∘ F.lower i :=
    funext fun i => funext fun t => (congrArg D.inclusion (hla i t)).trans (hDι _)
  have hib : (fun i => D.inclusion ∘ D.upper i) = fun i => ι ∘ β i :=
    funext fun i => funext fun t => (congrArg D.inclusion (hub i t)).trans (hDι _)
  have hDi : ∀ q, D.inclusion q = ι (f.symm q) := fun q => by rw [← hDι, f.apply_symm_apply]
  have hinj : Injective D.inclusion := D.isDiagram.complexStructure.isEmbedding.injective
  have hιi : Injective ι := fun p q hpq => 
    f.injective (hinj ((hDι p).trans (hpq.trans (hDι q).symm)))
  have hext : extend D.inclusion (P ∘ f.symm) 0 = extend ι P 0 := by
    funext q
    by_cases hq : ∃ p, ι p = q
    · obtain ⟨p, rfl⟩ := hq
      rw [hιi.extend_apply, ← hDι, hinj.extend_apply, comp_apply, f.symm_apply_apply]
    · rw [extend_apply' _ _ _ hq, extend_apply' _ _ _ fun ⟨p, hp⟩ => hq ⟨_, (hDi p).symm.trans hp⟩]
  have hcirc : ∀ {c : Fin (D.genus + 1 - 1) → Circle → S}
      {c' : Fin (D.genus + 1 - 1) → Circle → D.Surface}, (∀ i t, c' i t = f (c i t)) →
      f.symm '' (⋃ k, range (c' k)) = circleSet c := fun {c c'} hc => by
    rw [image_iUnion, circleSet]
    refine iUnion_congr fun i => ?_
    rw [← range_comp]
    exact congrArg range (funext fun t => by rw [comp_apply, hc, f.symm_apply_apply])
  have hP' : IsPeriodicDomain univ (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k)) {D.basepoint}
      (P ∘ f.symm) := by
    refine IsPeriodicDomain.comp f.symm.toHomeomorph.isEmbedding ?_
    show IsPeriodicDomain (f.symm '' _) (f.symm '' _) (f.symm '' _) (f.symm '' _) P
    rw [hcirc hla, hcirc hub, image_univ, show range f.symm = univ from f.symm.surjective.range_eq,
      image_singleton, hDw, f.symm_apply_apply]
    exact hP
  obtain ⟨-, hda, hdb, -⟩ := FloerTheory.GradingAgreement.isAttachingFamily_diagram D
  refine mk_eq_mk_of_homotopy_off_disc D he ho hu hu' hn hn0 h0 h1 ?_ (fun i => ?_) (j₀ := j₀)
    (fun j hj => ?_) hP' (θ₀ := θ₀) (fun i => ?_) (fun hj => hj₀ ?_) (m := m) ?_ ?_
  · rintro _ ⟨q, rfl⟩
    exact hK ⟨_, (hDi q).symm⟩
  · obtain ⟨d, hd, hdm, hdb⟩ := hl i
    exact ⟨d, hd, hdm, fun z => (hdb z).trans (congrFun (congrFun hia i) z).symm⟩
  · obtain ⟨d, hd, hdm, hdb⟩ := hup j hj
    exact ⟨d, hd, hdm, fun z => (hdb z).trans (congrFun (congrFun hib j) z).symm⟩
  · rintro ⟨t, ht⟩
    rw [hla, hub] at ht
    exact hθ₀ i ⟨t, f.injective ht⟩
  · have := hasJump_zero_comp F.isCurveFamily_lower hβ hda.isCurveFamily hdb.isCurveFamily
      f.toHomeomorph hla hub (P := P ∘ f.symm) (by
        rw [compl_eq_univ_sdiff]
        exact hP'.1) hθ₀ hj
    convert this using 1
    funext q
    exact congrArg P (f.symm_apply_apply q).symm
  · rw [hia, hib, hext]
    exact hm
  · rw [hia, hib, hext]
    exact hm'

end FurtherProofs.ContactClass

end
