/-
The boundary of a complete family over an orbifold whose faces are joined from complete families.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Reindexed
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.StretchedData
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Faces
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FamilyNumbers
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.Step
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Along
import Canon.Lemmas.FurtherProofs.Orbifold.Triangle.EndOrder

/-!
# The boundary of a complete family over an orbifold

The parameters of a complete family of metrics and perturbations on an orbifold have several faces
at infinity.  Near some of them a neck becomes longer and longer, and the family is joined from
complete families on the halves.  The necks of different faces may be straight in the frames of
different metrics.  The number of solutions on such a face is a sum of products of numbers of the
halves.  Near the other faces the family does not change any more.  The numbers of all the faces are
the boundary of the number of all solutions.

## Main result

* `FurtherProofs.Orbifold.Bordism.ComparisonLaws.eventually_sum_mul_eq`
-/

open scoped Manifold ContDiff Topology NNReal
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.SingularCube (faceTime faceMap contDiff_faceMap faceMap_faceTime)

noncomputable section

namespace FurtherProofs.Orbifold

namespace Bordism

open QuaternionBundle.Ends
open FurtherProofs.InstantonKnot (Slab basisSign lastSign productSign)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {N N' : FloerSlice}
  {W : F.Ends (slice (fun _ : Unit => N) fun _ : Unit => N') (endSign Unit Unit)}
  {Q : Perturbation F} {n m : Unit → ℕ}
  {σ : SignSystem W Q n m} {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
  {β : Type} [Fintype β] {G : β → T.Stretch} {hG : ∀ w x, 0 < W.time x → (G w).toFun x = 1}
  {V : ∀ w, (F.stretch (G w)).Ends (Sum.elim (fun _ : Unit => N.datum) fun _ : Unit => N'.datum)
    (Sum.elim (fun _ => -1) fun _ => 1)}
  {σ₁ : ∀ w, SignSystem (W.inFrames (hG w)) (Q.inFrames W (hG w)) n m}
  {L : β → Type*} [∀ w, TopologicalSpace (L w)] [∀ w, OrbifoldSpace I (L w)]
  [∀ w, MeasurableSpace (L w)] [∀ w, BorelSpace (L w)] [∀ w, T2Space (L w)]
  {R : β → Type*} [∀ w, TopologicalSpace (R w)] [∀ w, OrbifoldSpace I (R w)]
  [∀ w, MeasurableSpace (R w)] [∀ w, BorelSpace (R w)] [∀ w, T2Space (R w)]
  {T' : ∀ w, MetricFrame I (L w) 4} {T'' : ∀ w, MetricFrame I (R w) 4}
  {F' : ∀ w, QuaternionBundle (T' w)} {F'' : ∀ w, QuaternionBundle (T'' w)} {s : ∀ w, L w → ℝ}
  {s' : ∀ w, R w → ℝ} {r : β → ℝ}
  {X : ∀ w, LongNeck (T' w) (s w) (T'' w) (s' w) (T.stretch (G w)) (r w)}
  {K : β → FloerSlice}
  {W' : ∀ w, (F' w).Ends (slice (fun _ : Unit => N) fun _ : Unit => K w) (endSign Unit Unit)}
  {W'' : ∀ w, (F'' w).Ends (slice (fun _ : Unit => K w) fun _ : Unit => N') (endSign Unit Unit)}
  {V' : ∀ w, (F' w).Ends (Sum.elim (fun _ : Unit => (K w).datum) fun _ : Unit => N.datum)
    (Sum.elim (fun _ => 1) fun _ => -1)}
  {V'' : ∀ w, (F'' w).Ends (Sum.elim (fun _ : Unit => (K w).datum) fun _ : Unit => N'.datum)
    (Sum.elim (fun _ => -1) fun _ => 1)}
  {Q' : ∀ w, Perturbation (F' w)} {Q'' : ∀ w, Perturbation (F'' w)} {n₁ m₁ n₂ m₂ : β → Unit → ℕ}
  {σ' : ∀ w, SignSystem (W' w) (Q' w) (n₁ w) (m₁ w)}
  {σ'' : ∀ w, SignSystem (W'' w) (Q'' w) (n₂ w) (m₂ w)}
  {hX : ∀ w, (X w).JoinsEnds (F.stretch (G w)) (V' w) (V'' w)}
  {hX' : ∀ w, (X w).HasOuterEnds (V' w) (V'' w) (V w)}
  {S : ∀ w, Slab (r w)} {hV : ∀ w, (V w).IsReindexed (W.inFrames (hG w)) (Equiv.refl _)}
  {hV' : ∀ w, (V' w).IsReindexed (W' w) (Equiv.sumComm Unit Unit)}
  {hV'' : ∀ w, (V'' w).IsReindexed (W'' w) (Equiv.refl _)} {χ : β → ℝ≥0 → ℤ}
  {Λ' Λ'' : β → Type} [∀ w, NormedAddCommGroup (Λ' w)] [∀ w, NormedSpace ℝ (Λ' w)]
  [∀ w, FiniteDimensional ℝ (Λ' w)] [∀ w, NormedAddCommGroup (Λ'' w)] [∀ w, NormedSpace ℝ (Λ'' w)]
  [∀ w, FiniteDimensional ℝ (Λ'' w)] {P' : ∀ w, Family (F' w) (Λ' w)}
  {P'' : ∀ w, Family (F'' w) (Λ'' w)} {e : ∀ w, ((Λ' w × Λ'' w) × ℝ) ≃L[ℝ] Λ}
  {g : ∀ w, Λ' w × Λ'' w → ℝ} {a : β → ℝ} {ρ₀ ρ₁ : ℝ} {γ : Type} [Fintype γ] {Λ₀ : γ → Type}
  [∀ w, NormedAddCommGroup (Λ₀ w)] [∀ w, NormedSpace ℝ (Λ₀ w)] [∀ w, FiniteDimensional ℝ (Λ₀ w)]
  {P₀ : ∀ w, Family F (Λ₀ w)} {e₀ : ∀ w, (Λ₀ w × ℝ) ≃L[ℝ] Λ} {g₀ : ∀ w, Λ₀ w → ℝ}

/-- **The boundary of a family whose parameters have faces at infinity** of two kinds. -/
private theorem eventually_sum_add_sum_face_eq (h : ComparisonLaws σ 𝒟) (hP : P.IsOver W Q)
    (h1 : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1) {Λ₁ : β → Type}
    [∀ w, NormedAddCommGroup (Λ₁ w)] [∀ w, NormedSpace ℝ (Λ₁ w)] [∀ w, FiniteDimensional ℝ (Λ₁ w)]
    (e₁ : ∀ w, (Λ₁ w × ℝ) ≃L[ℝ] Λ) (e₀ : ∀ w, (Λ₀ w × ℝ) ≃L[ℝ] Λ)
    (he : Pairwise fun w w' : β ⊕ γ => ¬SameRay ℝ
      (Sum.elim (fun w => e₁ w (0, 1)) (fun w => e₀ w (0, 1)) w)
      (Sum.elim (fun w => e₁ w (0, 1)) (fun w => e₀ w (0, 1)) w'))
    {g₁ : ∀ w, Λ₁ w → ℝ} (hg₁ : ∀ w, ContDiff ℝ ∞ (g₁ w)) (hg₀ : ∀ w, ContDiff ℝ ∞ (g₀ w))
    {U₁ : ∀ w, Set (Λ₁ w)} (hU₁ : ∀ w, IsOpen (U₁ w)) (hU₁' : ∀ w, IsCompact (closure (U₁ w)))
    {U₀ : ∀ w, Set (Λ₀ w)} (hU₀ : ∀ w, IsOpen (U₀ w)) (hU₀' : ∀ w, IsCompact (closure (U₀ w)))
    (hfar : ∀ᶠ l in cocompact Λ, P.HasDimensionsFrom W {l} 2 ∨
      (∃ w, ((e₁ w).symm l).1 ∈ U₁ w ∧ 0 < faceTime (e₁ w) (g₁ w) l) ∨
      ∃ w, ((e₀ w).symm l).1 ∈ U₀ w ∧ 0 < faceTime (e₀ w) (g₀ w) l)
    (h0₁ : ∀ w x, ∀ᶠ t in atTop, ((P.comp (contDiff_faceMap (e₁ w) (hg₁ w) t)).problem
      fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U₁ w} 0)
    (h0₀ : ∀ w x, ∀ᶠ t in atTop, ((P.comp (contDiff_faceMap (e₀ w) (hg₀ w) t)).problem
      fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U₀ w} 0) (x y) :
    let K : Entries (fun _ : Unit => N) fun _ : Unit => N' := fun x y =>
      σ.number hP univ (limits x y)
    ∀ᶠ t in atTop, ∑ w, basisSign (e₁ w) * (lastSign (Λ₁ w) * lastSign Unit) *
        σ.number (hP.comp (contDiff_faceMap (e₁ w) (hg₁ w) t)) (U₁ w) (limits x y) +
      ∑ w, basisSign (e₀ w) * (lastSign (Λ₀ w) * lastSign Unit) *
        σ.number (hP.comp (contDiff_faceMap (e₀ w) (hg₀ w) t)) (U₀ w) (limits x y) =
      boundarySign Λ *
        (K.differentialRight n x y + (-1) ^ (finrank ℝ Λ + 1) * K.differentialLeft m x y) := by
  let i1 (w) : NormedAddCommGroup (Sum.elim Λ₁ Λ₀ w) := w.rec
    (fun w => inferInstanceAs (NormedAddCommGroup (Λ₁ w)))
    fun w => inferInstanceAs (NormedAddCommGroup (Λ₀ w))
  let i2 (w) : NormedSpace ℝ (Sum.elim Λ₁ Λ₀ w) := w.rec
    (fun w => inferInstanceAs (NormedSpace ℝ (Λ₁ w)))
    fun w => inferInstanceAs (NormedSpace ℝ (Λ₀ w))
  have i3 (w) : FiniteDimensional ℝ (Sum.elim Λ₁ Λ₀ w) := w.rec
    (fun w => inferInstanceAs (FiniteDimensional ℝ (Λ₁ w)))
    fun w => inferInstanceAs (FiniteDimensional ℝ (Λ₀ w))
  have h2 := h.eventually_sum_face_eq hP h1 (β := β ⊕ γ) (Λ' := Sum.elim Λ₁ Λ₀)
    (fun w => w.rec e₁ e₀) (fun w w' hw => ?_) (g := fun w => w.rec g₁ g₀)
    (fun w => w.rec hg₁ hg₀) (U := fun w => w.rec U₁ U₀) (fun w => w.rec hU₁ hU₀)
    (fun w => w.rec hU₁' hU₀') ?_ (fun w => w.rec h0₁ h0₀) x y
  · exact h2.mono fun t ht => (Fintype.sum_sum_type _).symm.trans ht
  · have h3 := he hw
    rcases w with w | w <;> rcases w' with w' | w' <;> exact h3
  · refine hfar.mono fun l => .imp_right ?_
    rintro (⟨w, hw⟩ | ⟨w, hw⟩)
    exacts [⟨.inl w, hw⟩, ⟨.inr w, hw⟩]

/-- **The boundary of a complete family.**  Near each of the faces `w : β` of its parameters the
family is joined from complete families, in the frames of a metric `G w`; near each of the faces
`w : γ` it is the family `P₀ w`, which does not change along the face; and on the rest of infinity,
along `ℱ`, there are no solutions of dimension one.  Then the sum of the numbers of the faces is the
boundary of the number of solutions. -/
theorem ComparisonLaws.eventually_sum_mul_eq (h : ComparisonLaws σ 𝒟)
    (hχ : ∀ w, LongNeck.IsNeckSign (hX w) (hX' w) (S w) atTop (fun t : ℝ≥0 => t.2)
      (incomingFirst (σ₁ w) (hV w)) (outgoingFirst (σ' w) (hV' w)) (incomingFirst (σ'' w) (hV'' w))
      (χ w))
    {ν ν' : β → ℕ} (hL : ∀ w, HasIndexStep (ν w) I (L w)) (hR : ∀ w, HasIndexStep (ν' w) I (R w))
    (hL' : ∀ w, ∀ U : Set (L w), IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < (W' w).time y)
    (hR' : ∀ w, ∀ U : Set (R w), IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < (W'' w).time y)
    (hJ : ∀ w a b, (V' w).CanBeJoined (V'' w) a b)
    (hρ₀ : 0 < ρ₀) (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁)
    (hP : P.IsOver W Q) (hPc : P.IsComplete W)
    (hσ : ∀ w, (σ₁ w).IsInFrames (hG w) σ)
    (hP' : ∀ w, (P' w).IsOver (W' w) (Q' w))
    (hPm' : ∀ w l x, 0 < (W' w).time x → ((P' w).metric l).toFun x = 1)
    (hPc' : ∀ w, (P' w).IsComplete (W' w))
    (hP'' : ∀ w, (P'' w).IsOver (W'' w) (Q'' w))
    (hPm'' : ∀ w l x, 0 < (W'' w).time x → ((P'' w).metric l).toFun x = 1)
    (hPc'' : ∀ w, (P'' w).IsComplete (W'' w)) (hg : ∀ w, ContDiff ℝ ∞ (g w))
    (hP₁ : ∀ w, ∀ᶠ t in atTop, ((P.comp (contDiff_faceMap (e w) (hg w) t)).inFrames W (hG w)).IsOver
      (W.inFrames (hG w)) (Q.inFrames W (hG w)))
    (hPG : ∀ w, ∀ᶠ t in atTop, (P.comp (contDiff_faceMap (e w) (hg w) t)).IsStraightFrom (G w))
    (hPP : ∀ w, (hX w).IsJoinedAlong (hX' w) (S w) (P.inFrames W (hG w)) (P' w) (P'' w) (e w) (g w)
      (a w)) (hP₀ : ∀ w, (P₀ w).IsOver W Q) {U₀ : ∀ w, Set (Λ₀ w)}
    (hU₀ : ∀ w, (P₀ w).IsRegularOver W (fun _ _ => ()) (U₀ w) 0)
    (hU₀' : ∀ w, (P₀ w).HasDimensionsAlong W (𝓟 (U₀ w)ᶜ) 1) (hg₀ : ∀ w, ContDiff ℝ ∞ (g₀ w))
    (hPP₀ : ∀ w, ∀ᶠ t in atTop, ∀ l, P.CoincidesAt (faceMap (e₀ w) (g₀ w) t l) (P₀ w) l)
    (he : Pairwise fun w w' : β ⊕ γ => ¬SameRay ℝ
      (Sum.elim (fun w => e w (0, 1)) (fun w => e₀ w (0, 1)) w)
      (Sum.elim (fun w => e w (0, 1)) (fun w => e₀ w (0, 1)) w')) {ℱ : Filter Λ}
    (hℱ : P.HasDimensionsAlong W ℱ 2)
    (hΛ : cocompact Λ ≤ (⨆ w, comap (faceTime (e w) (g w)) atTop) ⊔
      (⨆ w, comap (faceTime (e₀ w) (g₀ w)) atTop) ⊔ ℱ) (x : N.Generator) (y : N'.Generator) :
    let k : Entries (fun _ : Unit => N) fun _ : Unit => N' := fun x y =>
      σ.number hP univ (limits x y)
    ∀ᶠ t in atTop, ∑ w, basisSign (e w) * (lastSign (Λ' w × Λ'' w) * lastSign Unit) *
      (productSign (Λ' w) (Λ'' w) * (χ w t * ∑ u : (K w).Generator,
        (σ' w).number (hP' w) univ (limits (fun _ => x) fun _ => u) *
          (σ'' w).number (hP'' w) univ (limits (fun _ => u) fun _ => y))) +
        ∑ w, basisSign (e₀ w) * (lastSign (Λ₀ w) * lastSign Unit) *
          σ.number (hP₀ w) univ (limits (fun _ => x) fun _ => y) =
      boundarySign Λ * (k.differentialRight n (fun _ => x) (fun _ => y) +
        (-1) ^ (finrank ℝ Λ + 1) * k.differentialLeft m (fun _ => x) fun _ => y) := by
  intro k
  have hLc (w) : SigmaCompactSpace (L w) := OrbifoldSpace.sigmaCompactSpace_quotient I (L w)
  have hRc (w) : SigmaCompactSpace (R w) := OrbifoldSpace.sigmaCompactSpace_quotient I (R w)
  choose U' _ hU' g1 using fun w => (hPc' w).exists_isRegularOver (hL w)
    (fun _ => FloerSlice.isMorse _) (hP' w).toIsCylindrical (hL' w) isCompact_empty
  choose U'' _ hU'' g2 using fun w => (hPc'' w).exists_isRegularOver (hR w)
    (fun _ => FloerSlice.isMorse _) (hP'' w).toIsCylindrical (hR' w) isCompact_empty
  have h0 (w) : (V w).time = W.time := (hV w).time_eq.trans (funext fun x => sub_zero _)
  have h1 (w) := LongNeck.IsNeckSign.eventually_number_face_eq (hχ w) (hPP w) (hg w) hρ₀
    (fun x hx => (hQ x hx).trans_eq (by rw [h0])) (h0 w ▸ hQl.stretch _ _)
    ((hV w).isSliceTermAfter_iff.2 fun k => W.isSliceTermAfter_stretch le_rfl (hG w) (hQ₁ k))
    (fun _ => (K w).isMorse) (fun _ => N.isMorse) (fun _ => N'.isMorse) (hL w) (hR w)
    ((hV' w).time_eq ▸ hL' w) ((hV'' w).time_eq ▸ hR' w) (hJ w)
    ((hV' w).isOver_iff.2 (hP' w)) ((hV'' w).isOver_iff.2 (hP'' w))
    (fun l x hx => hPm' w l x ((hV' w).time_eq ▸ hx))
    (fun l x hx => hPm'' w l x ((hV'' w).time_eq ▸ hx))
    ((hV' w).isRegularOver (hU' w)) ((hV'' w).isRegularOver (hU'' w))
  have hP₁' (w) := (NNReal.tendsto_coe_atTop.2 tendsto_id).eventually ((hP₁ w).and (hPG w))
  have h2 (w) : IsCompact (closure (U' w ×ˢ U'' w)) := by
    rw [closure_prod_eq]
    exact (hU' w).isCompact_closure.prod (hU'' w).isCompact_closure
  have h3 := eventually_sum_add_sum_face_eq h hP hPc.isRegularTo e e₀ he hg hg₀
    (fun w => (hU' w).isOpen.prod (hU'' w).isOpen) h2 (fun w => (hU₀ w).isOpen)
    (fun w => (hU₀ w).isCompact_closure) ?_ ?_ ?_ (fun _ => x) fun _ => y
  · filter_upwards [(NNReal.tendsto_coe_atTop.2 tendsto_id).eventually h3, eventually_all.2 h1,
      eventually_all.2 hP₁', (NNReal.tendsto_coe_atTop.2 tendsto_id).eventually
        (eventually_all.2 hPP₀)] with t h3 h1 hP₁ hPP₀
    refine Eq.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ => congrArg _ ?_)
      (Finset.sum_congr rfl fun w _ => congrArg _ ?_)) h3
    · refine Eq.trans ?_ ((h1 w ((hV w).isOver_iff.2 (hP₁ w).1) (fun _ => x)
        fun _ => y).2.symm.trans (((hV w).number_signSystem _ _ _ (σ₁ w) _ _
          (x := limits (fun _ => x) fun _ => y) (Sum.rec (fun _ => .rfl) fun _ => .rfl)).trans
            (SignSystem.IsInFrames.number_eq (hP.comp _) (hσ w) (hP₁ w).1 (hP₁ w).2 _ _)))
      refine congrArg (fun a => productSign (Λ' w) (Λ'' w) * (χ w t * a)) (Eq.trans ?_
        ((finsum_comp_equiv (Equiv.funUnique Unit (K w).Generator).symm).symm.trans
          (finsum_eq_sum_of_fintype _)).symm)
      refine Finset.sum_congr rfl fun u _ => congrArg₂ (· * ·) ?_ ?_
      · refine .trans ?_ ((hV' w).number_signSystem _ _ _ (σ' w) _ _
          (x := limits (fun _ => x) fun _ => u) (Sum.rec (fun _ => .rfl) fun _ => .rfl)).symm
        exact (σ' w).number_univ_eq (hP' w) (fun _ => FloerSlice.isMorse _) (g1 w) _
      · refine .trans ?_ ((hV'' w).number_signSystem _ _ _ (σ'' w) _ _
          (x := limits (fun _ => u) fun _ => y) (Sum.rec (fun _ => .rfl) fun _ => .rfl)).symm
        exact (σ'' w).number_univ_eq (hP'' w) (fun _ => FloerSlice.isMorse _) (g2 w) _
    · exact (σ.number_univ_eq (hP₀ w) (fun _ => FloerSlice.isMorse _) (hU₀' w) _).trans
        (σ.number_eq_of_coincidesAt (hP₀ w) (hP.comp _) (hPP₀ w) _ _)
  · refine hΛ (eventually_sup.2 ⟨eventually_sup.2 ⟨eventually_iSup.2 fun w => ?_,
      eventually_iSup.2 fun w => ?_⟩, (hℱ.eventually
        (fun _ => FloerSlice.isMorse _) hP.toIsCylindrical).mono fun l => .inl⟩)
    · obtain ⟨r, hr⟩ := hP.isAdapted
      have hr' (k) := W.isSliceTermAfter_stretch le_rfl (hG w) (hr k)
      have h3 := (hPP w).hasDimensionsAlong_two (fun _ => (K w).isMorse) (fun _ => N.isMorse)
        (fun _ => N'.isMorse) ⟨_, (hV w).isSliceTermAfter_iff.2 hr'⟩
        ((hV' w).isCylindrical (hP' w).toIsCylindrical)
        ((hV'' w).isCylindrical (hP'' w).toIsCylindrical) (hL w) (hR w) ((hV' w).time_eq ▸ hL' w)
        ((hV'' w).time_eq ▸ hR' w) ((hV' w).isComplete (hPc' w)).isAlmostComplete
        ((hV'' w).isComplete (hPc'' w)).isAlmostComplete ((hV' w).hasDimensionsAlong (g1 w))
        ((hV'' w).hasDimensionsAlong (g2 w))
      have h4 : ∀ᶠ l in comap (faceTime (e w) (g w)) atTop,
          ((P.inFrames W (hG w)).single l).IsCylindrical (W.inFrames (hG w)) := by
        filter_upwards [tendsto_comap.eventually (hP₁ w)] with l h4
        refine ⟨fun _ x => ?_, h4.isAdapted, h4.exists_isLocalOver⟩
        have h5 := h4.isStraight ((e w).symm l).1 x
        change IsStraight (((G w).relative (P.metric (faceMap (e w) (g w) _ _))).toFun x) at h5
        rwa [faceMap_faceTime] at h5
      have h5 := ((hV w).symm.hasDimensionsAlong h3).eventually_of_single
        (fun _ => FloerSlice.isMorse _) (h4.filter_mono inf_le_left)
      filter_upwards [eventually_inf_principal.1 h5, tendsto_comap.eventually_gt_atTop 0]
        with l h3 h4
      refine or_iff_not_imp_right.2 fun h5 => ?_
      exact (h3 fun h6 => h5 (.inl ⟨w, h6, h4⟩)).of_stretch _ _ le_rfl (hG w)
    · have h3 : ContDiff ℝ ∞ fun l => ((e₀ w).symm l).1 := contDiff_fst.comp (e₀ w).symm.contDiff
      have h4 := ((hU₀' w).comp h3 (𝒢 := comap (faceTime (e₀ w) (g₀ w)) atTop ⊓
        𝓟 {l | ((e₀ w).symm l).1 ∉ U₀ w}) (tendsto_principal.2
          (mem_inf_of_right (mem_principal_self _)))).congr_of_coincidesAt (P' := P)
            (hP.fixedTerm_eq.trans (hP₀ w).fixedTerm_eq.symm) ?_
      · have h5 := (h4.mono le_rfl (n' := 2) ?_).eventually (fun _ => FloerSlice.isMorse _)
          hP.toIsCylindrical
        · filter_upwards [eventually_inf_principal.1 h5, tendsto_comap.eventually_gt_atTop 0]
            with l h3 h4
          exact or_iff_not_imp_right.2 fun h5 => h3 fun h6 => h5 (.inr ⟨w, h6, h4⟩)
        · have h5 := (e₀ w).toLinearEquiv.finrank_eq
          rw [finrank_prod, finrank_self] at h5
          omega
      · filter_upwards [(tendsto_comap.eventually (hPP₀ w)).filter_mono inf_le_left] with l h4
        have h5 := h4 ((e₀ w).symm l).1
        rwa [faceMap_faceTime] at h5
  · intro w x
    filter_upwards [Real.tendsto_toNNReal_atTop.eventually (h1 w), hP₁ w, eventually_ge_atTop 0]
      with t h1 hP₁ ht
    rw [Real.coe_toNNReal t ht] at h1
    refine (Family.isRegularTo_stretch_iff (P.comp (contDiff_faceMap (e w) (hg w) t))
      (W.isEndSystem.isCompact_le 0) (fun y hy => hG w y (not_le.1 hy)) (hG w)).1
        ((h1 ((hV w).isOver_iff.2 hP₁) (fun k => x (.inl k)) fun k => x (.inr k)).1.mono
          fun z hz => ⟨((hV w).withLimits_eq
            (Sum.rec (fun _ => .rfl) fun _ => .rfl)).superset hz.1, ?_⟩)
    exact ⟨subset_closure hz.2.1, subset_closure hz.2.2⟩
  · intro w x
    filter_upwards [hPP₀ w] with t h1
    exact (Family.coincides (P := P₀ w) (P' := P.comp (contDiff_faceMap (e₀ w) (hg₀ w) t))
      h1).isRegularTo_iff.2 (((hU₀ w).isRegularTo x).mono fun z hz => ⟨hz.1, subset_closure hz.2⟩)

end Bordism

end FurtherProofs.Orbifold
