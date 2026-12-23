/-
Exchanges of neighbouring strands of tangles at one banded point.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.NestedTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.CrossedLinks
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DrawnTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.TurnbackArcs
import Canon.Lemmas.FurtherNotions.PointAction.IntervalCharts
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingValue

/-!
# Exchanges of strands

A tangle at one banded point is continued by strands of which two neighbours cross.  The crossing is
`A` times the straight strands and `A⁻¹` times strands which turn back, and the latter have no
vectors.  So the exchange multiplies the vector by `A`.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_exchange`: neighbouring strands may be exchanged.
* `FurtherTheorems.GraphLikeBasis.exists_nested`: all vectors come from nested tangles.
-/

noncomputable section

open BordismB Function GilmerMasbaum Manifold FurtherNotions.PointAction Set
open Canon (FramedLink SkeinModule)
open WRT (BandedPoints PointFilling PointStateSpace)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

/-- A crossing and its smoothings in the skein module. -/
theorem mk_eq_of_isKauffmanTriple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {o : Canon.ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ} {L LA LB : FramedLink I M}
    (h : Canon.Skein.IsKauffmanTriple o L LA LB) :
    SkeinModule.mk o R A L =
      (A : R) • SkeinModule.mk o R A LA + ((A⁻¹ : Rˣ) : R) • SkeinModule.mk o R A LB := by
  have h1 := (Submodule.Quotient.mk_eq_zero (Canon.Skein.relations o R A)).2
    (Submodule.subset_span (Or.inl ⟨L, LA, LB, h, rfl⟩))
  rw [← sub_eq_zero, ← sub_sub, ← h1]
  simp only [SkeinModule.mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
    Finsupp.smul_single, smul_eq_mul, mul_one]

variable {S : ExtendedSurface} {P : BandedPoints S} {i : Fin P.count} {p : ℕ} {A : ℂˣ}

/-- **The exchange of two strands of one point** multiplies the vector by `A`. -/
theorem exists_exchange_at (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hP : ∀ l, l = i)
    {k k' : Fin (P.colour i)} (hk : (k : ℕ) + 1 = k') (F : PointFilling P)
    (hF : ConnectedSpace F.2.1.toBordismB.carrier) :
    ∃ F' : PointFilling P, ConnectedSpace F'.2.1.toBordismB.carrier ∧
      PointStateSpace.mk p A F' = (A : ℂ) • PointStateSpace.mk p A F ∧
      ∀ r r', FillingJoins F (finSigmaFinEquiv ⟨i, r⟩) (finSigmaFinEquiv ⟨i, r'⟩) →
        FillingJoins F' (finSigmaFinEquiv ⟨i, Equiv.swap k k' r⟩)
          (finSigmaFinEquiv ⟨i, Equiv.swap k k' r'⟩) := by
  obtain ⟨N, M, b, a, hT, hU, hS⟩ := exists_turnbackArcs hk
  obtain ⟨hθ, hθτ⟩ := stripLevel_spec
  obtain ⟨E, hEs, hEi, hEd, hEo, hE⟩ := exists_intervalCharts P
  obtain ⟨j₁, j₂, hj, hset⟩ := F.exists_isGluing_cylinder_self
  let F' : PointFilling P := ⟨F.1, F.2.1, _,
    (isThrough_crossedStrip hθ (hEs i) (hEi i) (hE i) hP hk).isTangle hj⟩
  refine ⟨F', hF, ?_, fun r r' h => ?_⟩
  · have hT' : ∀ l, IsFlatPicture (P.colour l) (P.colour l) (turnbackLines (P.colour i) k k') b a :=
      fun l => by rw [hP l]; exact hT
    let FB : PointFilling P := ⟨F.1, F.2.1, _, (isThrough_pictures (fun _ => hθ) hT').isTangle hj⟩
    have h0 : PointStateSpace.mk p A FB = 0 := mk_pictures_eq_zero hp hA (fun _ => hθ) hT' hk
      (v := 7 / 2) (by norm_num) hU hS hj _ rfl
    have hraw := sum_smul_rawMk_eq hp hA (s := {()}) (a := fun _ => 1) (F := fun _ => F')
      (s' := (Finset.univ : Finset (Fin 2))) (b := ![(A : ℂ), ((A⁻¹ : ℂˣ) : ℂ)]) (G := ![F, FB])
      fun t => by
        obtain ⟨X, g₁, g₂, hX⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 t.2.1
        obtain ⟨L, LA, LB, hK, hL, hLA, hLB⟩ :=
          exists_crossedLinks hθ hθτ hEs hEi hEo hEd hE hP hk hT F t F.2.1 hj hX
        have := F.1.2
        have := t.1.2
        obtain ⟨ev, hev⟩ := WRT.exists_skeinFunctional hp hA X
        rw [← hset] at hLA
        rw [← iUnion_of_forall_eq hP fun l => pictureChart P stripLevel l ''
          (Skein.bandSet b ∪ Skein.arcSet a)] at hLB
        have e := congrArg ev (mk_eq_of_isKauffmanTriple (A := A) hK)
        rw [map_add, map_smul, map_smul, ← testValue_eq_of_isSwept (G := F') hp hA hX hev hL,
          ← testValue_eq_of_isSwept (G := F) hp hA hX hev hLA,
          ← testValue_eq_of_isSwept (G := FB) hp hA hX hev hLB] at e
        simpa using e
    have e := congrArg (toState p A P) hraw
    simp only [Finset.sum_singleton, Fin.sum_univ_two, map_add, map_smul, one_smul] at e
    refine e.trans ((congrArg₂ _ rfl ?_).trans (add_zero _))
    exact (congrArg _ h0).trans (smul_zero _)
  · obtain ⟨δ, hδ, -, hcol⟩ := exists_movedStrip_collar (π := Equiv.swap k k')
      (ξ := crossPlace k k') (η := crossHeight k') hθ (hE i)
      (fun r v hv => crossPlace_of_le r (by linarith))
      fun r v hv => crossPlace_of_ge r (by linarith)
    have hstrip : ∀ r, ∃ V ⊆ F'.2.2.1, IsPreconnected V ∧
        F.2.1.toBordismB.outCollar
          (halfLineMk 0, P.cable (finSigmaFinEquiv ⟨i, Equiv.swap k k' r⟩) 0) ∈ V ∧
        j₁ (F.2.1.toBordismB.outCollar
          (halfLineMk 0, P.cable (finSigmaFinEquiv ⟨i, r⟩) 0)) ∈ V := by
      intro r
      obtain ⟨h1, h2⟩ := hcol r 0 (left_mem_Icc.2 hδ.le) 0 (by norm_num)
      rw [mul_zero, neg_zero] at h1 h2
      rw [sub_zero] at h2
      set s := crossedStrip stripLevel (E i) k k' r
      have hm : ∀ x ∈ Icc (0 : ℝ) 1, s (x, 0) ∈ s '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
        fun x hx => mem_image_of_mem s ⟨hx, by norm_num⟩
      refine ⟨j₂ '' (s '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)), ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        exact .inr ⟨_, ⟨r, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩, rfl⟩
      · exact ((isPreconnected_Icc.prod isPreconnected_Icc).image _ (contMDiffOn_movedStrip hθ
          (hEs i).contMDiff (contDiff_crossPlace r) (contDiff_crossHeight r)).continuousOn).image _
          hj.1.continuous_right.continuousOn
      · rw [← hj.1.outCollar_zero]
        exact h1 ▸ mem_image_of_mem _ (hm 0 (by norm_num))
      · rw [hj.1.seam]
        exact h2 ▸ mem_image_of_mem _ (hm 1 (by norm_num))
    obtain ⟨V, hV, hVc, h1, h2⟩ := hstrip r
    obtain ⟨V', hV', hVc', h1', h2'⟩ := hstrip r'
    have hr := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
    have hc := isPreconnected_connectedComponentIn.image (s := connectedComponentIn F.2.2.1
      (F.2.1.toBordismB.outCollar (halfLineMk 0, P.cable (finSigmaFinEquiv ⟨i, r⟩) 0))) j₁
      hj.1.continuous_left.continuousOn
    refine ((hVc.union _ h2 (mem_image_of_mem _ (mem_connectedComponentIn hr)) hc).union _
      (.inr (mem_image_of_mem _ h)) h2' hVc').subset_connectedComponentIn (.inl (.inl h1)) ?_
      (.inr h1')
    exact union_subset (union_subset hV ((image_mono (connectedComponentIn_subset _ _)).trans
      subset_union_left)) hV'

/-- **Exchanges of neighbouring strands** of a tangle at one banded point multiply its vector by
`A`. -/
theorem exists_exchange (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hP : P.count = 1)
    {k k' : Fin P.strandCount} (hk : (k : ℕ) + 1 = k') (F : PointFilling P)
    (hF : ConnectedSpace F.2.1.toBordismB.carrier) :
    ∃ F' : PointFilling P, ConnectedSpace F'.2.1.toBordismB.carrier ∧
      PointStateSpace.mk p A F' = (A : ℂ) • PointStateSpace.mk p A F ∧
      ∀ r r', FillingJoins F r r' → FillingJoins F' (Equiv.swap k k' r) (Equiv.swap k k' r') := by
  obtain ⟨i, hi⟩ : ∃ i : Fin P.count, (i : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hPi : ∀ l, l = i := fun l => Fin.ext (by omega)
  let f : Fin (P.colour i) → Fin P.strandCount := fun r => finSigmaFinEquiv ⟨i, r⟩
  have hval : ∀ r, (f r : ℕ) = r := fun r => by
    rw [finSigmaFinEquiv_apply]
    have : IsEmpty (Fin (i : ℕ)) := by rw [hi]; infer_instance
    simp
  have hf : Injective f := fun r r' h => Fin.ext (by rw [← hval, ← hval, h])
  have hfs : ∀ x, ∃ r, f r = x := fun x => by
    obtain ⟨⟨l, r⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    obtain rfl := hPi l
    exact ⟨r, rfl⟩
  obtain ⟨κ, rfl⟩ := hfs k
  obtain ⟨κ', rfl⟩ := hfs k'
  rw [hval, hval] at hk
  obtain ⟨F', h1, h2, h3⟩ := exists_exchange_at hp hA hPi hk F hF
  refine ⟨F', h1, h2, fun r r' h => ?_⟩
  obtain ⟨r, rfl⟩ := hfs r
  obtain ⟨r', rfl⟩ := hfs r'
  rw [hf.swap_apply, hf.swap_apply]
  exact h3 r r' h

/-- **Nested tangles.**  At one banded point every vector is a unit times that of a tangle which
joins the first strand to the last one, the second to the last but one, and so on. -/
theorem exists_nested (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hP : P.count = 1)
    (F : PointFilling P) (hF : ConnectedSpace F.2.1.toBordismB.carrier) :
    ∃ (F' : PointFilling P) (n : ℤ), ConnectedSpace F'.2.1.toBordismB.carrier ∧
      PointStateSpace.mk p A F = ((A ^ n : ℂˣ) : ℂ) • PointStateSpace.mk p A F' ∧
      ∀ r, FillingJoins F' r r.rev :=
  exists_fillingJoins_rev (fun _ _ hk => exists_exchange hp hA hP hk) F hF

end FurtherTheorems.GraphLikeBasis
