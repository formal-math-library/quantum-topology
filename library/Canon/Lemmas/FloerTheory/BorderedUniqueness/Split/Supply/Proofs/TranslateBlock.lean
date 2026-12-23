/-
Lemmas only: the block of triangles of a small translate in a glued diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Parameters
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Proofs.ThinMarks
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.UpperStep

/-!
# The block of a small translate

In the left core the middle and the last family of a step are two waves of one band family, in
either order, and in the right core they are arbitrary.  At chosen crossings with regions at the
tops there are finitely many test points; for finite marks that hold them, right families that are
multiplication by `i` at finitely many interior times, and a small switch, the scaled products
form a block of triangles.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.exists_isTriangleBlock_translate`: the block.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric SymmetricProductSpace HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open Manifold3 BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FarFloer.Signs (HasWaveRegion)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W) (i : Fin 2)

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The neck marks are finitely many, off both parts, both cores and the lower circles. -/
theorem neckMarks_spec :
    (neckMarks L H).Finite ∧ ∀ z ∈ neckMarks L H, z ∉ leftCore L H ∧ z ∉ rightCore L H ∧
      z ∉ rightPart L H ∧ z ∉ circleSet (lowerCircle L H) := by
  refine ⟨(finite_range _).insert _, fun z hz => ?_⟩
  obtain ⟨θ, rfl, hoff⟩ := exists_of_mem_neckMarks L H hz
  obtain ⟨hC, hK⟩ := neckAt_notMem_cores L H (r := 1 / 4) ⟨by norm_num, by norm_num⟩ θ
  refine ⟨hC, hK, ?_, fun h => hoff (Or.inl h)⟩
  have hn := norm_neckAt (θ := θ) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  rintro ⟨y, hy, he⟩
  obtain ⟨w, -, hw, hzw, rfl⟩ := (left_eq_right_iff L H
    (neckAt_mem L H (r := 1 / 4) (θ := θ) ⟨by norm_num, by norm_num⟩)
    (mem_right_of_notMem L H (by norm_num) hy)).1 he.symm
  rw [← L.endChart.symm.injOn (mem_endChart_target L (hn.trans_lt (by norm_num)))
    (mem_endChart_target L hw) hzw] at hy
  refine hy ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, hn]
  norm_num

/-- **The block of a small translate.** -/
theorem exists_isTriangleBlock_translate {K₀ : Set (GluedSurface L H)}
    {G : Fin L.genus → ℝ × ℝ → GluedSurface L H} (hG : IsBandFamily K₀ G)
    (hGC : ∀ l (q : ℝ × ℝ), |q.2| < 1 → G l q ∈ interior (leftCore L H)) {v v' : ℝ × ℝ}
    (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) {ε : ℝ} (σ : Equiv.Perm (Fin L.genus))
    {x y : Fin L.genus → GluedSurface L H}
    (hreg : ∀ l, HasWaveRegion G (leftLower L H i) ε v v' l (σ l) (x l) (y l))
    {b γR : Fin H.genus → Circle → GluedSurface L H}
    (hb : ∀ a, range (b a) ⊆ rightCore L H) (hγR : ∀ a, range (γR a) ⊆ rightCore L H)
    (hB : IsCurveFamily (Fin.append b (bandCurve G v ∘ σ)))
    (hΓ : IsCurveFamily (Fin.append γR (bandCurve G v' ∘ σ)))
    (hAB : Crosses (Fin.append (cappedBased L H i).lower (leftLower L H i))
      (Fin.append b (bandCurve G v ∘ σ)))
    (hAΓ : Crosses (Fin.append (cappedBased L H i).lower (leftLower L H i))
      (Fin.append γR (bandCurve G v' ∘ σ)))
    (hBΓ : Crosses (Fin.append b (bandCurve G v ∘ σ)) (Fin.append γR (bandCurve G v' ∘ σ)))
    (h3 : circleSet (leftLower L H i) ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅)
    {X : Set (GluedSurface L H)} (hXi : interior X = ∅) :
    ∃ (Ψ : Fin L.genus → C(closedBall (0 : ℂ) 1, GluedSurface L H))
      (Q : Set (GluedSurface L H)), Q.Finite ∧ Q ⊆ leftPart L H ∧
      Disjoint Q (X ∪ (circleSet (lowerCircle L H) ∪ circleSet (Fin.append b (bandCurve G v ∘ σ)) ∪
        circleSet (Fin.append γR (bandCurve G v' ∘ σ)))) ∧
      ∀ M : Set (GluedSurface L H), M.Finite → Q ⊆ M →
        Disjoint M (circleSet (leftLower L H i) ∪ circleSet (bandCurve G v) ∪
          circleSet (bandCurve G v')) →
        ∃ Z : Set ℂ, Z.Finite ∧ Z ⊆ ball (0 : ℂ) 1 ∧ ∀ T : Set ℂ, IsOpen T → Z ⊆ T →
          ∃ N : Set (SymmetricProductSpace (GluedSurface L H) L.genus), IsClosed N ∧
            switchSet L H M ⊆ interior N ∧
            ∀ {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
                fun p : GluedSurface L H => TangentSpace 𝓘(ℝ, ℂ) p},
            (∀ (p : GluedSurface L H) (u w : ℂ),
              g.inner p (Complex.I * u) (Complex.I * w) = g.inner p u w) →
            ∀ {V : Set (SymmetricProductSpace (GluedSurface L H) H.genus)}, IsOpen V →
            SymmetricProductSpace.mk ''
              {p : Fin H.genus → GluedSurface L H | ¬ Function.Injective p} ⊆ V →
            ∀ {KR : ℂ → ∀ x : SymmetricProductSpace (GluedSurface L H) H.genus,
              TangentSpace 𝓘(ℝ, Fin H.genus → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin H.genus → ℂ) x},
            (∀ z ∈ puncturedTriangle,
              IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => KR z) →
            (∀ z ∈ puncturedTriangle, ∀ y : SymmetricProductSpace (GluedSurface L H) H.genus,
              (∃ p ∈ points y, p ∉ rightCore L H) → ∀ u : Fin H.genus → ℂ,
                KR z y u = Complex.I • u) →
            (∀ z ∈ T ∩ puncturedTriangle, ∀ y (u : Fin H.genus → ℂ),
              KR z y u = Complex.I • u) →
            ∀ {χ : SymmetricProductSpace (GluedSurface L H) L.genus → ℝ},
            ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ q, χ q ∈ Icc (0 : ℝ) 1) →
            ∀ {V₁ : Set (SymmetricProductSpace (GluedSurface L H) L.genus)}, IsOpen V₁ →
            SymmetricProductSpace.mk ''
              {p : Fin L.genus → GluedSurface L H | ¬ Function.Injective p} ⊆ V₁ →
            (∀ q ∈ V₁, χ q = 0) → (∀ q, (∃ p ∈ points q, p ∉ leftCore L H) → q ∈ V₁) →
            (∀ q, (∃ p ∈ points q, p ∈ M) → q ∈ V₁) → (∀ q ∉ interior N, χ q = 1) →
            ∃ (k : ℕ) (w : Fin k → GluedSurface L H), range w = Q ∪ neckMarks L H ∧
              IsTriangleBlock (inclusion L H) (leftPart L H) (cappedBased L H i).lower b γR
                (cappedBased L H i).w (Fin.append (cappedBased L H i).lower (leftLower L H i))
                (Fin.append b (bandCurve G v ∘ σ)) (Fin.append γR (bandCurve G v' ∘ σ)) w
                (leftLower L H i) (bandCurve G v ∘ σ) (bandCurve G v' ∘ σ) x
                (fun l => Isotopy.topPoint G v v' (σ l)) y Ψ KR
                fun z => castStructure (Nat.add_comm L.genus H.genus)
                  (blockMap (isOpen_leftPart L H) (isOpen_rightPart L H)
                    (disjoint_leftPart_rightPart L H) χ (KR z)) := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  obtain ⟨hA, -, -, hsetA⟩ := append_spec L H i
  obtain ⟨hCU, -⟩ := cores_subset_parts L H
  obtain ⟨hnf, hnm⟩ := neckMarks_spec L H
  have hsnd : ∀ {c : Fin L.genus → Circle → GluedSurface L H}
      {a : Fin H.genus → Circle → GluedSurface L H}, IsCurveFamily (Fin.append a c) →
      IsCurveFamily c := fun {c a} h => by
    have he : c = Fin.append a c ∘ Fin.natAdd H.genus :=
      funext fun l => (Fin.append_right a c l).symm
    rw [he]
    exact ⟨fun l => h.injective _, h.disjoint.comp_of_injective (Fin.natAdd_injective _ _),
      fun l => h.contMDiff _, fun l s => h.velocity_ne_zero _ s⟩
  have hsub : ∀ w : ℝ × ℝ, |w.1| + |w.2| < 1 → ∀ l,
      range (bandCurve G w l) ⊆ interior (leftCore L H) := fun w hw l p hp => by
    obtain ⟨t, rfl⟩ := (hG.range_bandCurve w l).le hp
    exact hGC l _ ((Isotopy.abs_wave_le w t).trans_lt hw)
  have hcross : ∀ {a a' : Fin H.genus → Circle → GluedSurface L H}
      {c c' : Fin L.genus → Circle → GluedSurface L H},
      Crosses (Fin.append a c) (Fin.append a' c') → Crosses c c' :=
    fun {a a' c c'} h k l s t he => by
      have := h (Fin.natAdd H.genus k) (Fin.natAdd H.genus l) s t
      rw [Fin.append_right, Fin.append_right] at this
      exact this he
  have hper : ∀ {c c' : Fin L.genus → Circle → GluedSurface L H}, Crosses c (c' ∘ σ) →
      Crosses c c' := fun {c c'} h k l s t he => by
    have := h k (σ.symm l) s t
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    exact this he
  have hbc : Crosses (bandCurve G v) (bandCurve G v') := fun k l s t he => by
    have := hcross hBΓ (σ.symm k) (σ.symm l) s t
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    exact this he
  have hdense : interior (X ∪ (circleSet (lowerCircle L H) ∪
      circleSet (Fin.append b (bandCurve G v ∘ σ)) ∪
      circleSet (Fin.append γR (bandCurve G v' ∘ σ)))) = ∅ := by
    have hcl : ∀ {a : Fin (H.genus + L.genus) → Circle → GluedSurface L H}, IsCurveFamily a →
        IsClosed (circleSet a) ∧ interior (circleSet a) = ∅ := fun ha =>
      ⟨isClosed_iUnion_of_finite fun j => (isCompact_range (ha.continuous j)).isClosed,
        interior_eq_empty_iff_dense_compl.2 (dense_compl_iUnion_range ha)⟩
    obtain ⟨hA1, hA2⟩ := hcl hA
    obtain ⟨hB1, hB2⟩ := hcl hB
    obtain ⟨hΓ1, hΓ2⟩ := hcl hΓ
    rw [← hsetA, union_comm, interior_union_isClosed_of_interior_empty
      ((hA1.union hB1).union hΓ1) hXi, interior_union_isClosed_of_interior_empty
      (hA1.union hB1) hΓ2, interior_union_isClosed_of_interior_empty hA1 hB2, hA2]
  obtain ⟨Ψ, Q, hQ, hQU, hΨQ, hΨi, hΨG, hthin⟩ :=
    exists_isThinTriangles_of_waveRegions (U := leftPart L H) hG hv hv' (hsnd hA)
      (fun l => (((lowerCircle_spec L H).1 _).contMDiff).comp contMDiff_circleExp)
      (hper (hcross hAB)) hbc (hper (hcross hAΓ)) h3 σ hreg
      (fun l q hq => hCU (interior_subset (hGC l q hq))) hdense
  refine ⟨Ψ, Q, hQ, fun q hq => (hQU hq).1, disjoint_left.2 fun q hq h => (hQU hq).2 (Or.inl h),
    fun M hM hQM hMoff => ?_⟩
  have hP : ∀ l, Disjoint (range (Ψ l)) (Q ∪ neckMarks L H) := fun l => by
    refine disjoint_union_right.2 ⟨hΨQ l, disjoint_left.2 ?_⟩
    rintro _ ⟨z, rfl⟩ hz
    obtain ⟨q, hq, hqz⟩ := hΨG l z
    exact (hnm _ hz).1 (interior_subset (hqz ▸ hGC (σ l) q hq))
  have hT' := hthin (Q ∪ neckMarks L H) subset_union_left hP
  have hset : ∀ w : ℝ × ℝ, circleSet (bandCurve G w ∘ σ) = circleSet (bandCurve G w) :=
    fun w => σ.surjective.iUnion_comp fun k => range (bandCurve G w k)
  obtain ⟨hZ, hZb⟩ := finite_passageTimes hT' hΨi hM (by simpa only [hset] using hMoff)
  refine ⟨_, hZ, hZb, fun T hT hZT => ?_⟩
  obtain ⟨N, hN, hsw, hthinN⟩ := exists_switch_nhds hT'.disjoint hM.isClosed hT
    (fun z _ l => by
      obtain ⟨q, hq, hqz⟩ := hΨG l z
      exact hqz ▸ hGC (σ l) q hq)
    fun z hz l h => hz (hZT ⟨z.2, l, h⟩)
  refine ⟨N, hN, fun q hq => hsw ?_, ?_⟩
  · rcases hq with hq | hq
    · exact Or.inr hq
    · obtain ⟨r, rfl⟩ := mk_surjective q
      refine Or.inl ⟨r, fun hr => hq ?_, rfl⟩
      rw [points_mk, Multiset.coe_nodup, List.nodup_ofFn]
      exact hr
  intro g hg V hVo hV KR hKR hKRK hKRT χ hχ hχI V₁ hV₁o hV₁ hχ0 hV₁C hV₁M hχ1
  obtain ⟨k, w, -, hw⟩ := (hQ.union hnf).fin_param
  refine ⟨k, w, hw, isTriangleBlock_upperStep L H i hb
    (fun l => (hsub v hv (σ l)).trans interior_subset) hγR
    (fun l => (hsub v' hv' (σ l)).trans interior_subset) hB hΓ hAB hAΓ hBΓ (hw.symm ▸ hT')
    (fun a => ?_) (hw.symm ▸ subset_union_right) hg hVo hV hKR hKRK hχ hχI hV₁o hV₁ hχ0 hV₁C
    (fun a q hq => ?_) hN (fun q hq => hχ1 q fun h => hq (interior_subset h)) hT hKRT hthinN⟩
  · rcases (hw ▸ mem_range_self a : w a ∈ Q ∪ neckMarks L H) with h | h
    · obtain ⟨hU, hoff⟩ := hQU h
      exact ⟨disjoint_left.1 (disjoint_leftPart_rightPart L H) hU,
        fun hh => hoff (Or.inl (Or.inr (Or.inl (Or.inl hh)))),
        fun hh => hoff (Or.inl (Or.inr (Or.inl (Or.inr hh)))),
        fun hh => hoff (Or.inl (Or.inr (Or.inr hh)))⟩
    · obtain ⟨hC, hK, hR, hL⟩ := hnm _ h
      have hnot : ∀ {a' : Fin H.genus → Circle → GluedSurface L H} {w' : ℝ × ℝ},
          (∀ c, range (a' c) ⊆ rightCore L H) → |w'.1| + |w'.2| < 1 →
          w a ∉ circleSet (Fin.append a' (bandCurve G w' ∘ σ)) := fun ha hw' hh =>
        (circleSet_append_subset_cores L H ha
          (fun l => (hsub _ hw' (σ l)).trans interior_subset) hh).elim hC hK
      exact ⟨hR, hL, hnot hb hv, hnot hγR hv'⟩
  · rcases (hw ▸ mem_range_self a : w a ∈ Q ∪ neckMarks L H) with h | h
    · exact hV₁M q ⟨_, hq, hQM h⟩
    · exact hV₁C q ⟨_, hq, (hnm _ h).1⟩

end FloerTheory.BorderedUniqueness.Cap

end
