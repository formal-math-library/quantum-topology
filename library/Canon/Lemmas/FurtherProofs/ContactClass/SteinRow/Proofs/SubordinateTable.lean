/-
Lemmas only: the table of lenses of a pair in subordinate position.
-/
import Canon.FloerAnalysis.Naturality.TopGenerator
import Canon.Lemmas.FloerAnalysis.ISO.LensClosure
import Canon.Lemmas.FloerAnalysis.SURG.Plus.LensOperators
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.CrossedComplement
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SubordinateBands
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.SingleCrossing

/-!
# The table of lenses of a pair in subordinate position

In the normal form of a pair in subordinate position the regions without the basepoint are the two
lenses of each band.  A generator takes one of the two corners in each band and the one point of
the meridian, so that exactly one generator takes only upper corners.

## Main results

* `FurtherProofs.ContactClass.exists_isTorsionAt`: a generator with torsion.
* `FurtherProofs.ContactClass.IsOnceCrossed.exists_lensTable`: the table with its top.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Isotopy FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherProofs.ContactClass

/-- A pair of families with a top generator has a generator with torsion. -/
theorem exists_isTorsionAt {P : PointedDiagram} (hk : P.k = 1) (m : Fin P.k)
    {J : ℝ → ∀ x : SymmetricProductSpace P.Surface P.d,
      TangentSpace 𝓘(ℝ, Fin P.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin P.d → ℂ) x}
    {θ : ↥(torus (range ∘ P.lower) ∩ torus (range ∘ P.upper)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) J θ) :
    ∃ x : P.Generator, IsTorsionAt P x := by
  have : Subsingleton (Fin P.k) := by rw [hk]; infer_instance
  obtain ⟨-, M, e, -, hhom, -, hne, -⟩ := hθ
  obtain ⟨p, hp⟩ : θ.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h0 =>
    hne (h0 ▸ zero_mem _)
  refine ⟨p.1, ?_⟩
  rintro _ ⟨φ, μ, nw, hμ, hn, rfl⟩
  rw [maslovDifference, Fintype.sum_subsingleton _ m, (hhom p hp).1 φ μ (nw m) hμ (hn m), sub_self]

variable {B : PointedDiagram} {n : ℕ} {σ : Equiv.Perm (Fin B.d)} {l : Fin B.d}
  {em : Fin n → Fin B.d} {H : Fin n → ℝ × ℝ → B.Surface}

/-- **The table of lenses of a pair in subordinate position.**  The corner of a band in a generator
can be changed to the other one, and one generator takes the upper corner in every band. -/
theorem IsOnceCrossed.exists_lensTable (h : IsOnceCrossed B σ l em H) (hk : B.k = 1) :
    ∃ T : RegionTable (range ∘ B.lower) (range ∘ B.upper) (range B.w) (Fin n × Bool)
        ((Fin n × Bool) ⊕ Unit),
      (∀ c, T.region c = bandLenses (H c.1) c.2 ∧
        (T.crossing (.inl c) : B.Surface) = H c.1 (cornerAngle c.2, 0)) ∧
      (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
      (∀ j, T.quarter (.inr ()) j = none) ∧ (Nonempty (Fin n) → 2 ≤ B.d) ∧
      (∀ c, Nonempty (closure (T.region c) ≃ₜ Metric.closedBall (0 : ℂ) 1)) ∧
      (∀ x : B.Generator, LensTable.IsBandChoice T Sum.inl x.1) ∧
      (∀ (x : B.Generator) i,
        ((T.crossing (.inl (i, false)) : B.Surface) ∈ SymmetricProductSpace.points x.1 →
          ∃ y : B.Generator, LensTable.IsFlip T Sum.inl y.1 x.1 i) ∧
        ((T.crossing (.inl (i, true)) : B.Surface) ∈ SymmetricProductSpace.points x.1 →
          ∃ y : B.Generator, LensTable.IsFlip T Sum.inl x.1 y.1 i)) ∧
      ∃ top : B.Generator, LensTable.lowerCount T Sum.inl top.1 = 0 ∧
        ∀ x : B.Generator, LensTable.lowerCount T Sum.inl x.1 = 0 → x = top := by
  classical
  have : Subsingleton (Fin B.k) := by rw [hk]; infer_instance
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have := B.isOfType.t2Space
  let m : Fin B.k := ⟨0, by omega⟩
  have hne : ∀ i, em i ≠ l := fun i => (h.exists_iff _).1 ⟨i, rfl⟩
  have hb := isAttachingFamily_of_isDiagramFamily hk (isDiagramFamily_lower B) m
  obtain ⟨q, hq⟩ := ncard_eq_one.1 h.once
  obtain ⟨hqb, hqc⟩ : q ∈ range (B.lower l) ∩ range (B.upper (σ l)) := hq ▸ rfl
  have hex : ∀ i, i ≠ l → ∃ k, em k = i := fun i => (h.exists_iff i).2
  -- the surface is connected off the first system and the partner of the meridian
  set A : Set B.Surface := ⋃ k, range (B.lower (em k))
  have hAl : A ∪ range (B.lower l) = circleSet B.lower := by
    refine Subset.antisymm (union_subset (iUnion_subset fun k => ?_) ?_) (iUnion_subset fun i => ?_)
    · exact subset_iUnion (fun i => range (B.lower i)) (em k)
    · exact subset_iUnion (fun i => range (B.lower i)) l
    · rcases eq_or_ne i l with rfl | hi
      · exact subset_union_right
      · obtain ⟨k, rfl⟩ := hex i hi
        exact (subset_iUnion (fun k => range (B.lower (em k))) k).trans subset_union_left
  have hconn : IsPreconnected (circleSet B.lower ∪ range (B.upper (σ l)))ᶜ := by
    rw [← hAl, union_assoc]
    refine isPreconnected_compl_union_crossing (hb.1 l) (B.upper_isSmoothEmbedding _) h.once
      (fun u v e => B.transverse _ _ u v e)
      (isClosed_iUnion_of_finite fun k => (isCompact_range
        (B.isCurveFamily_lower.continuous _)).isClosed)
      (disjoint_iUnion_right.2 fun k => B.lower_disjoint (hne k).symm)
      (disjoint_iUnion_right.2 fun k => (h.disjoint _ _ fun e => hne k (σ.injective e).symm).symm)
      (hAl ▸ hb.2.2.1)
  obtain ⟨T, hreg, hT0, hTq, hT, hT'⟩ := exists_lensTable_of_pairing σ B.isCurveFamily_lower
    B.isCurveFamily_upper B.crosses (fun k => (B.contMDiff_lower k).of_le (by simp))
    (fun k => (B.contMDiff_upper k).of_le (by simp))
    (by
      ext i
      exact h.exists_iff i)
    h.bands h.positive h.core h.wave hq (mem_range_self m) (B.w_notMem m) hconn
  -- every crossing lies on one circle of the first system
  set circ : (Fin n × Bool) ⊕ Unit → Fin B.d := Sum.elim (fun c => em c.1) fun _ => l with hcirc'
  have hcirc : ∀ c, (T.crossing c : B.Surface) ∈ range (B.lower (circ c)) := by
    rintro (c | ⟨⟩)
    · simp only [hT0, hcirc', Sum.elim_inl, h.core]
      exact mem_range_self _
    · simpa only [hTq, hcirc', Sum.elim_inr] using hqb
  have hone : ∀ {x : B.Surface} {i j : Fin B.d}, x ∈ range (B.lower i) → x ∈ range (B.lower j) →
      i = j := fun hi hj => by
    by_contra hij
    exact disjoint_left.1 (B.lower_disjoint hij) hi hj
  have hcount : ∀ (P : Fin B.d → B.Surface), (∀ i, P i ∈ range (B.lower i)) → ∀ c,
      (SymmetricProductSpace.points (SymmetricProductSpace.mk P)).count
          (T.crossing c : B.Surface) =
        if P (circ c) = (T.crossing c : B.Surface) then 1 else 0 := by
    intro P hP c
    refine (DomainBoundary.count_points_mk P _).trans ?_
    have hk' : ∀ i, P i = (T.crossing c : B.Surface) → i = circ c := fun i hi =>
      hone (hP i) (hi ▸ hcirc c)
    split_ifs with hc
    · exact Finset.card_eq_one.2 ⟨circ c, Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩,
          fun i hi => hk' i (Finset.mem_filter.1 hi).2⟩⟩
    · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => hc (hk' i hi ▸ hi))
  have hne' : ∀ i, (T.crossing (.inl (i, true)) : B.Surface) ≠ T.crossing (.inl (i, false)) :=
    fun i he => by simpa using T.crossing.injective (Subtype.ext he)
  -- the points of a generator are crossings
  have hgen : ∀ x : B.Generator, ∃ P : Fin B.d → B.Surface, (∀ i, P i ∈ range (B.lower i)) ∧
      SymmetricProductSpace.mk P = x.1 ∧
        ∀ i, ∃ c, circ c = i ∧ (T.crossing c : B.Surface) = P i := by
    rintro ⟨_, ⟨P, hP, rfl⟩, Q, hQ, hQP⟩
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hQP
    refine ⟨P, hP, rfl, fun i => ?_⟩
    obtain ⟨c, hc⟩ := T.crossing.surjective ⟨P i, mem_iUnion.2 ⟨i, hP i⟩,
      mem_iUnion.2 ⟨τ i, (congrFun hτ i).symm ▸ hQ (τ i)⟩⟩
    have hc' := congrArg Subtype.val hc
    exact ⟨c, hone (hcirc c) (hc' ▸ hP i), hc'⟩
  -- a point of a circle lies on its partner
  have hpart : ∀ {P : Fin B.d → B.Surface}, (∀ i, P i ∈ range (B.lower i)) →
      (∀ i, ∃ c, (T.crossing c : B.Surface) = P i) → ∀ i, P i ∈ range (B.upper (σ i)) :=
    fun {P} hP hc i => by
    obtain ⟨c, hc⟩ := hc i
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hc ▸ (T.crossing c).2.2)
    by_contra hne
    exact disjoint_left.1 (h.disjoint i j fun e => hne (e ▸ hj)) (hP i) hj
  have hmemU : ∀ {P : Fin B.d → B.Surface}, (∀ i, P i ∈ range (B.upper (σ i))) →
      SymmetricProductSpace.mk P ∈ torus (range ∘ B.upper) := fun {P} hP =>
    ⟨P ∘ σ.symm, fun i => by simpa using hP (σ.symm i),
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, by simp [comp_assoc]⟩⟩
  -- the other corner of a band
  have hturn : ∀ (x : B.Generator) i s,
      (T.crossing (.inl (i, s)) : B.Surface) ∈ SymmetricProductSpace.points x.1 →
      ∃ y : B.Generator, ∀ c, (SymmetricProductSpace.points y.1).count (T.crossing c : B.Surface) +
          (if c = .inl (i, s) then 1 else 0) =
        (SymmetricProductSpace.points x.1).count (T.crossing c : B.Surface) +
          if c = .inl (i, !s) then 1 else 0 := fun x i s hi => by
    obtain ⟨P, hP, hx, hc⟩ := hgen x
    rw [← hx, SymmetricProductSpace.points_mk] at hi
    obtain ⟨r, hr⟩ : ∃ r, P r = (T.crossing (.inl (i, s)) : B.Surface) := by
      simpa [List.mem_ofFn] using hi
    obtain rfl : r = em i := hone (hP r) (hr ▸ hcirc (.inl (i, s)))
    set P' := update P (em i) (T.crossing (.inl (i, !s)))
    have hself : P' (em i) = (T.crossing (.inl (i, !s)) : B.Surface) := update_self ..
    have hoff : ∀ {r}, r ≠ em i → P' r = P r := fun hr' => update_of_ne hr' ..
    have hP' : ∀ r, P' r ∈ range (B.lower r) := fun r => by
      rcases eq_or_ne r (em i) with rfl | hr'
      · exact hself ▸ hcirc (.inl (i, !s))
      · exact hoff hr' ▸ hP r
    have hU := hmemU (hpart hP' fun r => by
      rcases eq_or_ne r (em i) with rfl | hr'
      · exact ⟨_, hself.symm⟩
      · exact (hc r).imp fun c h => h.2.trans (hoff hr').symm)
    refine ⟨⟨_, ⟨P', hP', rfl⟩, hU⟩, fun c => ?_⟩
    rw [← hx]
    dsimp only
    rw [hcount P hP, hcount P' hP']
    by_cases hci : circ c = em i
    · rcases c with ⟨k, s'⟩ | ⟨⟩
      · obtain rfl := h.injective hci
        rw [hci, hr, hself]
        cases s <;> cases s' <;> simp [hne' k, (hne' k).symm]
      · exact absurd hci.symm (hne i)
    · have hc' : ∀ s, c ≠ .inl (i, s) := fun s hs => hci (by rw [hs]; rfl)
      simp [hc', hoff hci]
  refine ⟨T, fun c => ⟨hreg c, hT0 c⟩, hT, hT', fun ⟨i⟩ => ?_, fun c => ?_, fun x => ?_,
    fun x i => ⟨fun hi => (hturn x i false hi).imp fun y hy c => by
      convert (hy c).symm
      rfl, fun hi => (hturn x i true hi).imp fun y hy c => by
      convert hy c
      rfl⟩, ?_⟩
  · by_contra hd
    exact hne i (Fin.ext (by omega))
  · rw [hreg]
    exact (h.bands.isBand c.1).nonempty_homeomorph_closure_lenses c.2
  · obtain ⟨P, hP, hx, hc⟩ := hgen x
    rw [← hx]
    refine ⟨fun p hp => ?_, fun i => ?_⟩
    · rw [SymmetricProductSpace.points_mk] at hp
      obtain ⟨i, rfl⟩ : ∃ i, P i = p := by simpa [List.mem_ofFn] using hp
      exact (hc i).imp fun _ h => h.2
    · obtain ⟨c, hci, hcP⟩ := hc (em i)
      rw [hcount P hP, hcount P hP]
      simp only [hcirc', Sum.elim_inl, ← hcP]
      rcases c with ⟨i', _ | _⟩ | ⟨⟩
      · obtain rfl := h.injective hci
        simp [(hne' i').symm]
      · obtain rfl := h.injective hci
        simp [hne' i']
      · exact absurd hci.symm (hne i)
  -- the generator of the upper corners
  have hcases : ∀ i, i = l ∨ ∃ k, em k = i := fun i => or_iff_not_imp_left.2 (hex i)
  have ht : ∀ i, ∃ c : (Fin n × Bool) ⊕ Unit, (i = l → c = .inr ()) ∧
      ∀ k, em k = i → c = .inl (k, true) := fun i => by
    rcases hcases i with rfl | ⟨k, rfl⟩
    · exact ⟨_, fun _ => rfl, fun k hk => absurd hk (hne k)⟩
    · exact ⟨_, fun hk => absurd hk (hne k), fun k' hk' => by rw [h.injective hk']⟩
  choose t htl' htk' using ht
  have htl := htl' l rfl
  have htk := fun k => htk' (em k) k rfl
  set P₀ : Fin B.d → B.Surface := fun i => T.crossing (t i)
  have hP₀ : ∀ i, P₀ i ∈ range (B.lower i) := fun i => by
    rcases hcases i with rfl | ⟨k, rfl⟩
    · simpa only [P₀, htl, hcirc', Sum.elim_inr] using hcirc (.inr ())
    · simpa only [P₀, htk, hcirc', Sum.elim_inl] using hcirc (.inl (k, true))
  have hP₀' : ∀ i, P₀ i ∈ range (B.upper (σ i)) := fun i => by
    rcases hcases i with rfl | ⟨k, rfl⟩
    · simpa only [P₀, htl, hTq] using hqc
    · simp only [P₀, htk, hT0, h.wave]
      exact ⟨0, by simp [lensHeight, Isotopy.cornerAngle]⟩
  refine ⟨⟨_, ⟨P₀, hP₀, rfl⟩, hmemU hP₀'⟩, Finset.sum_eq_zero fun k _ => ?_, fun x hx => ?_⟩
  · rw [hcount P₀ hP₀, if_neg]
    simpa only [hcirc', Sum.elim_inl, P₀, htk] using hne' k
  · obtain ⟨P, hP, hPx, hc⟩ := hgen x
    refine Subtype.ext (hPx.symm.trans (congrArg _ (funext fun i => ?_)))
    obtain ⟨c, hci, hcP⟩ := hc i
    rw [← hcP]
    refine congrArg (fun c => (T.crossing c : B.Surface)) ?_
    rcases c with ⟨k, _ | _⟩ | ⟨⟩
    · have h0 := Finset.sum_eq_zero_iff.1 hx k (Finset.mem_univ _)
      rw [← hPx, hcount P hP, if_pos (by rw [hci, hcP])] at h0
      exact absurd h0 one_ne_zero
    · rw [← hci]
      exact (htk k).symm
    · rw [← hci]
      exact htl.symm

end FurtherProofs.ContactClass

end
