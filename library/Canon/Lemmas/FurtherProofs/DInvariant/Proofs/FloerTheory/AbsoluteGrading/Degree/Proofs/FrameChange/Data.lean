import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Dual.Data
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Number

/-!
# Data for a change of the moved tether

For `s` and `s` after a symmetry `k`, both in general position, one choice of data serves the two
tethers of the moved system.  With the orientations pulled back by `k` it gives data for the second
pair, and pulled back by `s` data for the change of the standard tether by `k`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.exists_isMovedData`: the data.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.IsMovedData.isPairData`: the
  second pair.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.IsMovedData.isChangeData`: the
  standard system. -/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.TransverseField SymmetricProductSpace

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {I : IndexData S}
  {W W' : Set S} {z : S} {g : Fin d → Circle → S}

/-- Data serve fewer points at a shorter time. -/
theorem IsSystemData.restrict (h : IsSystemData I W z g) (hW : W' ⊆ W) {u : ℝ}
    (hu : |u| ≤ |I.time|) : IsSystemData { I with time := u } W' z g :=
  ⟨h.family, h.pointsTo, h.sect_ne_zero, h.basepoint_notMem,
    fun t t' ht ht' => h.self t t' (ht.trans hu) (ht'.trans hu),
    fun t t' ht ht' hts h0 p hp => h.points t t' (ht.trans hu) (ht'.trans hu) hts h0 p (hW hp)⟩

omit [ChartedSpace ℂ S] in
/-- A tether serves fewer points that hold its ends. -/
theorem IsTether.restrict {τ : Tether S d} {Φ : ℝ → S → S} {s u : ℝ}
    (h : IsTether Φ s W g z τ) (hW : W' ⊆ W) (hu : |u| ≤ |s|)
    (hb : ∀ k, g k (Circle.exp (τ.base k)) ∈ W')
    (he : ∀ γ ∈ τ.chain.support, γ 0 ∈ W' ∧ γ 1 ∈ W') : IsTether Φ u W' g z τ :=
  ⟨h.boundary, fun γ hγ => ⟨(h.pushable γ hγ).continuous, (he γ hγ).1, (he γ hγ).2,
    fun t t' ht ht' hts h0 p hp =>
      (h.pushable γ hγ).apart t t' (ht.trans hu) (ht'.trans hu) hts h0 p (hW hp)⟩, hb⟩

end

namespace GradingModel

variable {n : ℕ} {M : GradingModel n} {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
  {k : Symmetry M} {x : SymmetricProductSpace M.Surface n} {θ θ' : Fin n → ℝ}

/-- The corners of the two pairs. -/
def movedCorners (M : GradingModel n) (s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface)
    (k : Symmetry M) (x : SymmetricProductSpace M.Surface n) : Set M.Surface :=
  M.cornerSet s x ∪ range fun j => s (k.map (M.basePoint j))

/-- Data for a generator of the standard system and the one moved by `s`, that also serve the tether
moved by `s` after `k`. -/
structure IsMovedData (M : GradingModel n) (s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface)
    (k : Symmetry M) (x : SymmetricProductSpace M.Surface n) (ε ε' : Fin n → Bool)
    (I : IndexData M.Surface) : Prop where
  /-- The data. -/
  index : IsIndexData I (M.movedCorners s k x) M.base
  /-- The section. -/
  sect_eq : I.sect = M.sect
  /-- Its zeros. -/
  zeros_eq : I.zeros = M.zeros
  /-- Their signs. -/
  sign_eq : I.sign = M.sign
  /-- The standard system. -/
  standard : IsSystemData I (M.movedCorners s k x) M.base (orient ε M.circle)
  /-- The moved system. -/
  moved : IsSystemData I (M.movedCorners s k x) M.base (orient ε' (M.movedCircle s))
  /-- The stems. -/
  tether : IsTether I.push I.time (M.movedCorners s k x) (orient ε M.circle) M.base (M.tether ε)
  /-- The moved stems. -/
  moved_tether : IsTether I.push I.time (M.movedCorners s k x) (orient ε' (M.movedCircle s)) M.base
    (M.movedTether s ε')
  /-- The stems moved by `s` after `k`. -/
  changed_tether : IsTether I.push I.time (M.movedCorners s k x) (orient ε' (M.movedCircle s))
    M.base ((Symmetry.orientTether ε' k).map s)
  /-- The side of the stems at the basepoint. -/
  stem_side : 0 < (conj M.stemDir * I.field M.base).im

/-- A path of a chain of stems is one of them. -/
theorem exists_stem_of_mem_support {f : Fin n → ℝ → M.Surface} {γ : ℝ → M.Surface}
    (hγ : γ ∈ (∑ j, Finsupp.single (f j) (1 : ℚ)).support) : ∃ j, γ = f j := by
  classical
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hγ)
  exact ⟨j, Finset.mem_singleton.1 (Finsupp.support_single_subset hj)⟩

/-- The moved tether of a symmetry, moved, is the chain of the twice moved stems. -/
theorem map_orientTether_moved (ε : Fin n → Bool) :
    ((Symmetry.orientTether ε k).map s).chain = (M.movedTether (k.map.trans s) ε).chain := by
  simp only [Tether.map, Symmetry.orientTether, Symmetry.tether, movedTether,
    Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
  rfl

/-- The corners meet the stems only at their ends. -/
theorem movedCorners_stems (hs : M.IsGeneral s) (hk : M.IsGeneral (k.map.trans s))
    (hx : SymmetricProductSpace.mk (fun j => M.circle j (Circle.exp (θ j))) = x)
    (hx' : SymmetricProductSpace.mk (fun j => M.movedCircle s j (Circle.exp (θ' j))) = x) :
    (∀ p ∈ M.movedCorners s k x, p = M.base ∨ ∀ i j,
      p ∈ range (M.pairMaps s i ∘ M.stem j) → p = M.pairMaps s i (M.basePoint j)) ∧
    ∀ p ∈ M.movedCorners s k x, ∀ j, p ∈ range (s ∘ k.map ∘ M.stem j) →
      p = M.base ∨ p = s (k.map (M.basePoint j)) := by
  have hm : ∀ {p : M.Surface} {l j : Fin n}, p ∈ range (M.circle l) →
      ∀ a : Symmetry M, p ∈ range (a.map ∘ M.stem j) → p = a.map (M.basePoint j) :=
    fun hp a hq => a.eq_moved_of_mem hp hq
  have hsm : ∀ {p : M.Surface} {l j : Fin n}, p ∈ range (M.movedCircle s l) →
      p ∈ range (s ∘ k.map ∘ M.stem j) → p = s (k.map (M.basePoint j)) := by
    rintro p l j ⟨t, rfl⟩ ⟨u, hu⟩
    exact congrArg s (hm (mem_range_self t) k ⟨u, s.injective hu⟩)
  have hkmem : ∀ j, s (k.map (M.basePoint j)) ∈ range (M.movedCircle s (k.perm j)) := fun j => by
    obtain ⟨t, ht⟩ := k.moved_mem_range j
    exact ⟨t, congrArg s ht⟩
  refine ⟨fun p hp => ?_, fun p hp j h => ?_⟩
  · rcases hp with hp | ⟨a, rfl⟩
    · exact cornerSet_stems hs hx hx' p hp
    · refine Or.inr (Fin.forall_fin_two.2
        ⟨fun j h => absurd (Or.inr h) (hk.moved_off a j), fun j h => ?_⟩)
      obtain ⟨u, hu⟩ := h
      obtain ⟨t, ht⟩ := k.moved_mem_range a
      exact congrArg s (eq_basePoint_of_mem ⟨t, ht⟩ ⟨u, s.injective hu⟩)
  · rcases hp with (rfl | (⟨a, rfl⟩ | ⟨a, rfl⟩) | hp) | ⟨a, rfl⟩
    · exact Or.inl rfl
    · exact absurd (Or.inr h) (hk.base_off a j)
    · exact Or.inr (hsm ⟨_, rfl⟩ h)
    · obtain ⟨l, hl⟩ := SymmetricProductSpace.mem_points_mk.1 (hx'.symm ▸ hp)
      exact Or.inr (hsm ⟨_, hl⟩ h)
    · exact Or.inr (hsm (hkmem a) h)

/-- **The data exist.** -/
theorem exists_isMovedData (hs : M.IsGeneral s) (hk : M.IsGeneral (k.map.trans s))
    (hx : SymmetricProductSpace.mk (fun j => M.circle j (Circle.exp (θ j))) = x)
    (hx' : SymmetricProductSpace.mk (fun j => M.movedCircle s j (Circle.exp (θ' j))) = x)
    (ε ε' : Fin n → Bool) : ∃ I, M.IsMovedData s k x ε ε' I := by
  classical
  obtain ⟨hstems, hnew⟩ := movedCorners_stems hs hk hx hx'
  have hfin : (M.movedCorners s k x).Finite := (finite_cornerSet hx).union (finite_range _)
  obtain ⟨I, hI⟩ := exists_isSystemsData (pairMaps_mem hs.mem) (pairMaps_crosses hs)
    (fun _ => ⟨0, 1, zero_ne_one, fun i _ => by fin_cases i <;> simp⟩) hfin
    (Or.inl (Or.inl rfl))
    (Fin.forall_fin_two.2 ⟨fun j => Or.inl (Or.inr (Or.inl (Or.inl ⟨j, rfl⟩))),
      fun j => Or.inl (Or.inr (Or.inl (Or.inr ⟨j, rfl⟩)))⟩) hstems ![ε, ε']
  have hA := hI.system 0
  have hB : IsSystemData I (M.movedCorners s k x) M.base (orient ε' (M.movedCircle s)) :=
    hI.system 1
  have hτ := hI.tether 0
  have hτ' : IsTether I.push I.time (M.movedCorners s k x) (orient ε' (M.movedCircle s)) M.base
      (M.movedTether s ε') := hI.tether 1
  have hfixk := k.mem
  have hkz : s (k.map M.base) = M.base := by
    rw [k.map_base]
    exact hs.mem.2 (mem_of_mem_nhds M.disc_mem)
  -- the new stems leave the corners at a shorter time
  have hside : ∀ p ∈ M.movedCorners s k x, ∀ j, p ∈ range (s ∘ k.map ∘ M.stem j) →
      ∃ w, IsTangentTo (range (s ∘ k.map ∘ M.stem j)) p w ∧ (conj w * I.field p).im ≠ 0 := by
    intro p hp j hj
    rcases hnew p hp j hj with rfl | rfl
    · refine ⟨_, (M.stem_start j).of_inter M.disc_mem ?_, hI.stem_side.ne'⟩
      rintro q ⟨⟨t, rfl⟩, hq⟩
      exact ⟨t, ((k.map.trans s).injective (hk.mem.2 hq)).symm⟩
    · refine ⟨(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (k.map.trans s) (M.basePoint j) : ℂ →L[ℝ] ℂ)
        (velocity (M.circle j) (Circle.exp (M.baseAngle j))), ?_, ?_⟩
      · rw [show (s : M.Surface → M.Surface) ∘ k.map ∘ M.stem j =
          (k.map.trans s) ∘ M.stem j from rfl, range_comp]
        exact (M.stem_tangent j).image (k.map.trans s)
      have e := MOV.velocity_comp (M.circle_attaching.1 j).contMDiff (k.map.trans s).contMDiff
        (Circle.exp (M.baseAngle j))
      have hR : IsReparametrised (M.movedCircle s) (fun l => ⇑(k.map.trans s) ∘ M.circle l)
          k.perm k.lift :=
        ⟨k.isReparametrised.contDiff, k.isReparametrised.deriv_ne_zero,
          fun l v => congrArg s (k.isReparametrised.curve l v)⟩
      rw [← basePoint] at e
      rw [← e, hR.velocity_eq (M.isCurveFamily_movedCircle s)
          (M.isCurveFamily_movedCircle (k.map.trans s)) j (M.baseAngle j), Complex.real_smul,
        map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul,
        show s (k.map (M.basePoint j)) = M.movedCircle s (k.perm j)
          (Circle.exp (k.lift j (M.baseAngle j))) from
          congrArg s (k.isReparametrised.curve j _)]
      exact mul_ne_zero (k.isReparametrised.deriv_ne_zero _ _)
        (im_ne_zero_of_pointsTo_orient (M.isCurveFamily_movedCircle s) hB.pointsTo _ _)
  have hcompact : ∀ j, IsCompact (range (s ∘ k.map ∘ M.stem j)) := fun j => by
    rw [show (s : M.Surface → M.Surface) ∘ k.map ∘ M.stem j = (k.map.trans s) ∘ M.stem j from rfl,
      range_comp]
    exact (M.isCompact_range_stem j).image (k.map.trans s).continuous
  obtain ⟨δ, hδ, hap⟩ := Metric.eventually_nhds_iff.1
    (eventually_pushApart_points hI.index.push hfin hcompact hside)
  set u := min (δ / 2) |I.time|
  have hu0 : 0 < u := lt_min (by linarith) (abs_pos.2 hI.index.ne_zero)
  have hu : |u| ≤ |I.time| := (abs_of_pos hu0).le.trans (min_le_right _ _)
  have hnewu := hap (y := u) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
    exact (min_le_left _ _).trans_lt (by linarith))
  have hmem : ∀ j, s (k.map (M.basePoint j)) ∈ M.movedCorners s k x := fun j => Or.inr ⟨j, rfl⟩
  refine ⟨{ I with time := u }, ⟨hI.index.push, hI.index.field, hu0.ne', hI.index.sect,
    hI.index.zero_iff, hI.index.sign, hI.index.basepoint_mem⟩, hI.sect_eq, hI.zeros_eq, hI.sign_eq,
    IsSystemData.restrict (g := orient ε M.circle) hA subset_rfl hu, hB.restrict subset_rfl hu,
    IsTether.restrict (g := orient ε M.circle) (τ := M.tether ε) hτ subset_rfl hu hτ.base_mem
      fun γ hγ => ⟨(hτ.pushable γ hγ).start_mem, (hτ.pushable γ hγ).end_mem⟩,
    hτ'.restrict subset_rfl hu hτ'.base_mem
      fun γ hγ => ⟨(hτ'.pushable γ hγ).start_mem, (hτ'.pushable γ hγ).end_mem⟩,
    ⟨fun f => ?_, fun γ hγ => ?_, fun j => ?_⟩, hI.stem_side⟩
  · have e := Symmetry.chainBoundary_tether k fun p => f (s p)
    have hz : s M.base = M.base := hs.mem.2 (mem_of_mem_nhds M.disc_mem)
    simp only [hz] at e
    refine Eq.trans ?_ (e.trans ?_)
    · simp only [Tether.map, Symmetry.orientTether, chainBoundary,
        Finsupp.linearCombination_mapDomain]
      rfl
    · simp only [Tether.map, Symmetry.orientTether, orient_exp_signAngle, movedCircle, comp_apply]
  · rw [map_orientTether_moved] at hγ
    obtain ⟨j, rfl⟩ := exists_stem_of_mem_support hγ
    refine ⟨(k.map.trans s).continuous.comp (M.stem_continuous j), ?_, ?_, hnewu j⟩
    · simpa [M.stem_of_nonpos j 0 le_rfl, hkz] using hI.index.basepoint_mem
    · simpa [M.stem_of_one_le j 1 le_rfl, basePoint] using hmem j
  · obtain ⟨l, rfl⟩ := k.perm.surjective j
    simp only [Tether.map, Symmetry.orientTether, orient_exp_signAngle, movedCircle, comp_apply,
      k.circle_base]
    exact hmem l

variable {ε ε' : Fin n → Bool} {I : IndexData M.Surface}

/-- The data are data of the first pair. -/
theorem IsMovedData.isPairData_left (h : M.IsMovedData s k x ε ε' I) (hs : s ∈ M.fixedGroup) :
    M.IsPairData s x ε ε' I := by
  have hW : M.cornerSet s x ⊆ M.movedCorners s k x := subset_union_left
  have hb : ∀ j, M.basePoint j ∈ M.cornerSet s x ∧ s (M.basePoint j) ∈ M.cornerSet s x := fun j =>
    ⟨Or.inr (Or.inl (Or.inl ⟨j, rfl⟩)), Or.inr (Or.inl (Or.inr ⟨j, rfl⟩))⟩
  have hz : s M.base = M.base := hs.2 (mem_of_mem_nhds M.disc_mem)
  refine ⟨⟨h.index.push, h.index.field, h.index.ne_zero, h.index.sect, h.index.zero_iff,
      h.index.sign, Or.inl rfl⟩, h.sect_eq, h.zeros_eq, h.sign_eq,
    h.standard.restrict hW le_rfl, h.moved.restrict hW le_rfl,
    h.tether.restrict hW le_rfl (fun j => ?_) fun γ hγ => ?_,
    h.moved_tether.restrict hW le_rfl (fun j => ?_) fun γ hγ => ?_, h.stem_side⟩
  · simpa [GradingModel.tether, orient_exp_signAngle, basePoint] using (hb j).1
  · obtain ⟨j, rfl⟩ := exists_stem_of_mem_support hγ
    exact ⟨by simp [M.stem_of_nonpos j 0 le_rfl, cornerSet],
      by simpa [M.stem_of_one_le j 1 le_rfl, basePoint] using (hb j).1⟩
  · simpa [movedTether, movedCircle, orient_exp_signAngle, basePoint] using (hb j).2
  · obtain ⟨j, rfl⟩ := exists_stem_of_mem_support hγ
    exact ⟨by simp [M.stem_of_nonpos j 0 le_rfl, hz, cornerSet],
      by simpa [M.stem_of_one_le j 1 le_rfl, basePoint] using (hb j).2⟩

/-- The oriented system moved by `s` after `k` is a change of parameter of the one moved by `s`. -/
theorem isReparametrised_moved (ε' : Fin n → Bool) :
    IsReparametrised (orient ε' (M.movedCircle s))
      (orient (k.pullOrient ε') (M.movedCircle (k.map.trans s))) k.perm (k.orientLift ε') :=
  ⟨(k.isReparametrised_orient ε').contDiff, (k.isReparametrised_orient ε').deriv_ne_zero,
    fun j v => congrArg s ((k.isReparametrised_orient ε').curve j v)⟩

/-- The moved base angles of the second pair. -/
theorem reparamAngles_movedTether (ε' : Fin n → Bool) :
    reparamAngles k.perm (k.orientLift ε')
        (M.movedTether (k.map.trans s) (k.pullOrient ε')).base =
      ((Symmetry.orientTether ε' k).map s).base := by
  have h := k.reparamAngles_orient ε' 1
  rw [mul_one] at h
  exact h

/-- The systems moved by `s` and by `s` after `k` have the same points. -/
theorem iUnion_range_moved (ε' δ : Fin n → Bool) :
    (⋃ j, range (orient δ (M.movedCircle (k.map.trans s)) j)) =
      ⋃ j, range (orient ε' (M.movedCircle s) j) := by
  simp only [range_orient]
  rw [← k.perm.surjective.iUnion_comp fun j => range (M.movedCircle s j)]
  refine iUnion_congr fun j => ?_
  simp only [movedCircle, range_comp, ← Symmetry.image_range_circle k j]
  rw [← image_comp]
  exact range_comp (s ∘ k.map) (M.circle j) ▸ rfl

/-- **The data of the second pair**, with the orientations pulled back. -/
theorem IsMovedData.isPairData (h : M.IsMovedData s k x ε ε' I)
    (hk : k.map.trans s ∈ M.fixedGroup) :
    M.IsPairData (k.map.trans s) x ε (k.pullOrient ε') I := by
  have hW : M.cornerSet (k.map.trans s) x ⊆ M.movedCorners s k x := by
    rintro p (rfl | (⟨a, rfl⟩ | ⟨a, rfl⟩) | hp)
    exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr (Or.inl (Or.inl ⟨a, rfl⟩))), Or.inr ⟨a, rfl⟩,
      Or.inl (Or.inr (Or.inr hp))]
  have hb : ∀ j, M.basePoint j ∈ M.cornerSet (k.map.trans s) x ∧
      s (k.map (M.basePoint j)) ∈ M.cornerSet (k.map.trans s) x := fun j =>
    ⟨Or.inr (Or.inl (Or.inl ⟨j, rfl⟩)), Or.inr (Or.inl (Or.inr ⟨j, rfl⟩))⟩
  have hz : k.map.trans s M.base = M.base := hk.2 (mem_of_mem_nhds M.disc_mem)
  have hg' := isCurveFamily_orient (M.isCurveFamily_movedCircle (k.map.trans s)) (k.pullOrient ε')
  have hR := isReparametrised_moved (s := s) (k := k) ε'
  have hpt : ∀ j t, ∃ l u, orient (k.pullOrient ε') (M.movedCircle (k.map.trans s)) j t =
      orient ε' (M.movedCircle s) l u := fun j t => by
    obtain ⟨v, rfl⟩ := Circle.exp_surjective t
    exact ⟨_, _, hR.curve j v⟩
  have hsys : IsSystemData I (M.cornerSet (k.map.trans s) x) M.base
      (orient (k.pullOrient ε') (M.movedCircle (k.map.trans s))) := by
    refine ⟨hg', fun j t => ?_, fun j t => ?_, ?_, ?_, ?_⟩
    · obtain ⟨v, rfl⟩ := Circle.exp_surjective t
      rw [one_mul, hR.velocity_eq h.moved.family hg', hR.curve, Complex.real_smul, map_mul,
        Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul]
      exact mul_pos (k.deriv_orientLift_pos ε' j v)
        (by simpa only [one_mul] using h.moved.pointsTo _ _)
    · obtain ⟨l, u, e⟩ := hpt j t
      rw [e]
      exact h.moved.sect_ne_zero l u
    · rw [iUnion_range_moved ε']
      exact h.moved.basepoint_notMem
    · rw [iUnion_range_moved ε']
      exact h.moved.self
    · rw [iUnion_range_moved ε']
      exact (h.moved.restrict hW le_rfl).points
  refine ⟨⟨h.index.push, h.index.field, h.index.ne_zero, h.index.sect, h.index.zero_iff,
      h.index.sign, Or.inl rfl⟩, h.sect_eq, h.zeros_eq, h.sign_eq,
    h.standard.restrict hW le_rfl, hsys,
    h.tether.restrict hW le_rfl (fun j => ?_) fun γ hγ => ?_,
    ⟨fun f => ?_, fun γ hγ => ?_, fun j => ?_⟩, h.stem_side⟩
  · simpa [GradingModel.tether, orient_exp_signAngle, basePoint] using (hb j).1
  · obtain ⟨j, rfl⟩ := exists_stem_of_mem_support hγ
    exact ⟨by simp [M.stem_of_nonpos j 0 le_rfl, cornerSet],
      by simpa [M.stem_of_one_le j 1 le_rfl, basePoint] using (hb j).1⟩
  · simp [movedTether, movedCircle, chainBoundary_single, orient_exp_signAngle,
      fun l => M.stem_of_nonpos l 0 le_rfl, fun l => M.stem_of_one_le l 1 le_rfl,
      show s (k.map M.base) = M.base from hz]
  · have hγ' : γ ∈ ((Symmetry.orientTether ε' k).map s).chain.support := by
      rwa [map_orientTether_moved, show (M.movedTether (k.map.trans s) ε').chain =
        (M.movedTether (k.map.trans s) (k.pullOrient ε')).chain from rfl]
    obtain ⟨j, rfl⟩ := exists_stem_of_mem_support hγ
    exact ⟨(h.changed_tether.pushable _ hγ').continuous,
      by
        simp [M.stem_of_nonpos j 0 le_rfl, show s (k.map M.base) = M.base from hz, cornerSet],
      by simpa [M.stem_of_one_le j 1 le_rfl, basePoint] using (hb j).2,
      fun a b ha hb' hab h0 p hp =>
        (h.changed_tether.pushable _ hγ').apart a b ha hb' hab h0 p (hW hp)⟩
  · simpa [movedTether, movedCircle, orient_exp_signAngle, basePoint] using (hb j).2

/-- **The data pulled back by `s`** serve the change of the standard tether. -/
theorem IsMovedData.isChangeData (h : M.IsMovedData s k x ε ε' I) (hs : s ∈ M.fixedGroup) :
    Symmetry.IsChangeData ε' {1, k} (I.conjugate s.symm) := by
  have ht := symm_mem_fixedGroup hs
  have hz := symm_base hs
  have hW : Symmetry.corners {1, k} ⊆ s.symm '' M.movedCorners s k x := by
    rintro p (rfl | hp)
    · exact ⟨_, h.index.basepoint_mem, hz⟩
    · obtain ⟨a, ha, j, rfl⟩ := mem_iUnion₂.1 hp
      rcases ha with rfl | rfl
      · exact ⟨s (M.basePoint j), Or.inl (Or.inr (Or.inl (Or.inr ⟨j, rfl⟩))),
          s.symm_apply_apply _⟩
      · exact ⟨_, Or.inr ⟨j, rfl⟩, s.symm_apply_apply _⟩
  have hI := h.index.conjugate s.symm
  have hg := h.moved.conjugate s.symm (fun q => ht.1 q (mem_univ q))
    ((symm_comp_orient_movedCircle (s := s) ε').symm ▸
      isCurveFamily_orient M.circle_attaching.isCurveFamily ε')
    fun j t => h.sect_eq ▸
      (M.isFixedNearZeros ht).apply_ne_zero (h.sect_eq ▸ h.moved.sect_ne_zero j t)
  have h₁ := h.moved_tether.conjugate s.symm
  have hk := h.changed_tether.conjugate s.symm
  rw [hz] at hI hg h₁ hk
  rw [symm_comp_orient_movedCircle] at hg h₁ hk
  rw [map_symm_movedTether] at h₁
  have hmap : ((Symmetry.orientTether ε' k).map s).map s.symm = Symmetry.orientTether ε' k := by
    simp only [Tether.map, Symmetry.orientTether, ← Finsupp.mapDomain_comp]
    congr 1
    exact (Finsupp.mapDomain_congr fun γ _ => funext fun t => s.symm_apply_apply _).trans
      Finsupp.mapDomain_id
  rw [hmap] at hk
  refine ⟨⟨hI.push, hI.field, hI.ne_zero, hI.sect, hI.zero_iff, hI.sign, Or.inl rfl⟩, h.sect_eq,
    hg.restrict hW le_rfl, fun a ha => ?_, ?_⟩
  · have ha' : IsTether (I.conjugate s.symm).push (I.conjugate s.symm).time
        (s.symm '' M.movedCorners s k x) (orient ε' M.circle) M.base
        (Symmetry.orientTether ε' a) := by
      rcases ha with rfl | rfl
      exacts [Symmetry.orientTether_one ε' ▸ h₁, hk]
    refine ha'.restrict hW le_rfl (fun j => ?_) fun γ hγ => ?_
    · obtain ⟨l, rfl⟩ := a.perm.surjective j
      simp only [Symmetry.orientTether, orient_exp_signAngle, a.circle_base]
      exact Symmetry.moved_mem_corners ha l
    · obtain ⟨j, rfl⟩ := exists_stem_of_mem_support hγ
      exact ⟨Or.inl (by simp [M.stem_of_nonpos j 0 le_rfl, a.map_base]),
        by simpa [M.stem_of_one_le j 1 le_rfl, basePoint] using Symmetry.moved_mem_corners ha j⟩
  · have e := I.conjugate_field s.symm M.base
    rw [hz, (eventuallyEq_base ht).mfderiv_eq, mfderiv_id] at e
    rw [e]
    exact h.stem_side

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
