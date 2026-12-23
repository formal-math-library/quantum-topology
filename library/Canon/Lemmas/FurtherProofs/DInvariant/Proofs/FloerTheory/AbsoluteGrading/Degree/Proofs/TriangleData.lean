import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Dual.Value

/-!
# Data for a triple

In general position the standard system and those moved by `s` and by `s` after `u` have common
data at the corners of a class of triangles.  The inverse of `s` carries them on the last two
systems to data of a generator of the standard system and the one moved by `u`, and the crossing
value grows by the form against the crossed vector of `s` and the change of the turns of the
tethers.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.tripleMaps`: the three maps.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.IsGeneralTriple`: general
  position of the three systems.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.tripleCorners`: the corners.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.IsGeneralTriple.exists_data`:
  common data.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.IsSystemsData.conjugate`: moved
  data.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.crossingValue_second`: the
  value on the last two systems. -/

open Set Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.Increment FloerAnalysis.TransverseField
  FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

variable {n : ℕ} {M : GradingModel n} {s u : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}

/-- The maps of the three systems. -/
def tripleMaps (M : GradingModel n) (s u : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface) :
    Fin 3 → M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface :=
  ![Diffeomorph.refl 𝓘(ℝ, ℂ) M.Surface ∞, s, u.trans s]

/-- The three pairs of systems are in general position, no point lies on three of the systems, and
a common point of two of them is off the stems of the third. -/
structure IsGeneralTriple (M : GradingModel n)
    (s u : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface) : Prop where
  /-- The first pair. -/
  first : M.IsGeneral s
  /-- The last pair, moved to the standard system. -/
  second : M.IsGeneral u
  /-- The outer pair. -/
  third : M.IsGeneral (u.trans s)
  /-- No point on three systems. -/
  no_triple : ∀ i j k, Disjoint (range (M.circle i) ∩ range (M.movedCircle s j))
    (range (M.movedCircle (u.trans s) k))
  /-- The points of the first pair against the stems of the last system. -/
  stem_third : ∀ i j k, Disjoint (range (M.circle i) ∩ range (M.movedCircle s j))
    (range (u.trans s ∘ M.stem k))
  /-- The points of the outer pair against the stems of the middle system. -/
  stem_second : ∀ i j k, Disjoint (range (M.circle i) ∩ range (M.movedCircle (u.trans s) j))
    (range (s ∘ M.stem k))
  /-- The points of the last pair against the standard stems. -/
  stem_first : ∀ i j k,
    Disjoint (range (M.movedCircle s i) ∩ range (M.movedCircle (u.trans s) j)) (range (M.stem k))

/-- The corners of a class of triangles from `x` and the image of `y` under `s` to `v`. -/
def tripleCorners (M : GradingModel n) (s u : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface)
    (x y v : SymmetricProductSpace M.Surface n) : Set M.Surface :=
  M.cornerSet s x ∪ s '' M.cornerSet u y ∪ M.cornerSet (u.trans s) v

variable {x y v : SymmetricProductSpace M.Surface n}

/-- Points on two systems of a generator. -/
theorem mem_ranges_of_mem_points {g g' : Fin n → Circle → M.Surface} {θ θ' : Fin n → ℝ}
    (hx : SymmetricProductSpace.mk (fun k => g k (Circle.exp (θ k))) = x)
    (hx' : SymmetricProductSpace.mk (fun k => g' k (Circle.exp (θ' k))) = x) {p : M.Surface}
    (hp : p ∈ SymmetricProductSpace.points x) : ∃ i j, p ∈ range (g i) ∩ range (g' j) := by
  obtain ⟨i, hi⟩ := SymmetricProductSpace.mem_points_mk.1 (hx.symm ▸ hp)
  obtain ⟨j, hj⟩ := SymmetricProductSpace.mem_points_mk.1 (hx'.symm ▸ hp)
  exact ⟨i, j, ⟨_, hi⟩, _, hj⟩

/-- The maps fix the disc. -/
theorem tripleMaps_mem (hs : s ∈ M.fixedGroup) (hu : u ∈ M.fixedGroup) (i : Fin 3) :
    M.tripleMaps s u i ∈ M.fixedGroup := by
  fin_cases i
  exacts [refl_mem_fixedGroup, hs, trans_mem_fixedGroup hs hu]

/-- The systems cross in pairs. -/
theorem IsGeneralTriple.crosses (h : M.IsGeneralTriple s u) (i j : Fin 3) (hij : i ≠ j) :
    Crosses (M.movedCircle (M.tripleMaps s u i)) (M.movedCircle (M.tripleMaps s u j)) := by
  have h01 := SmallTranslate.crosses_of_isTransversePair h.first.transverse
  have h02 := SmallTranslate.crosses_of_isTransversePair h.third.transverse
  have h12 : Crosses (M.movedCircle s) (M.movedCircle (u.trans s)) :=
    MOV.crosses_comp s (fun k => (M.circle_attaching.1 k).contMDiff)
      (fun k => u.contMDiff.comp (M.circle_attaching.1 k).contMDiff :
        ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (M.movedCircle u k))
      (SmallTranslate.crosses_of_isTransversePair h.second.transverse)
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, h01, h02, MOV.crosses_symm h01, absurd rfl hij, h12,
    MOV.crosses_symm h02, MOV.crosses_symm h12, absurd rfl hij]

/-- No point is on three of the systems. -/
theorem IsGeneralTriple.two_systems (h : M.IsGeneralTriple s u) (p : M.Surface) :
    ∃ i j, i ≠ j ∧
      ∀ k, p ∈ ⋃ l, range (M.movedCircle (M.tripleMaps s u k) l) → k = i ∨ k = j := by
  by_cases h0 : p ∈ ⋃ l, range (M.movedCircle (M.tripleMaps s u 0) l)
  · by_cases h1 : p ∈ ⋃ l, range (M.movedCircle (M.tripleMaps s u 1) l)
    · refine ⟨0, 1, by decide, fun k hk => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h0
      obtain ⟨j, hj⟩ := mem_iUnion.1 h1
      obtain ⟨l, hl⟩ := mem_iUnion.1 hk
      fin_cases k
      exacts [Or.inl rfl, Or.inr rfl, (disjoint_left.1 (h.no_triple i j l) ⟨hi, hj⟩ hl).elim]
    · exact ⟨0, 2, by decide, fun k hk => by
        fin_cases k
        exacts [Or.inl rfl, absurd hk h1, Or.inr rfl]⟩
  · exact ⟨1, 2, by decide, fun k hk => by
      fin_cases k
      exacts [absurd hk h0, Or.inl rfl, Or.inr rfl]⟩

/-- A stem meets its system only at its base point. -/
theorem eq_basePoint_moved {r : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface} {p : M.Surface}
    {i k : Fin n} (hp : p ∈ range (M.movedCircle r i)) (hk : p ∈ range (r ∘ M.stem k)) :
    p = r (M.basePoint k) := by
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨w, hw⟩ := hk
  exact congrArg r (eq_basePoint_of_mem (mem_range_self t) ⟨w, r.injective hw⟩)

/-- The corners meet the stems at base points. -/
theorem IsGeneralTriple.stems (h : M.IsGeneralTriple s u) {ax bx ay cy av cv : Fin n → ℝ}
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (ax k))) = x)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (bx k))) = x)
    (hy : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (ay k))) = y)
    (hy' : SymmetricProductSpace.mk (fun k => M.movedCircle u k (Circle.exp (cy k))) = y)
    (hv : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (av k))) = v)
    (hv' : SymmetricProductSpace.mk (fun k => M.movedCircle (u.trans s) k (Circle.exp (cv k))) = v) :
    ∀ p ∈ M.tripleCorners s u x y v, p = M.base ∨ ∀ i k,
      p ∈ range (M.tripleMaps s u i ∘ M.stem k) → p = M.tripleMaps s u i (M.basePoint k) := by
  have hbase : s M.base = M.base := h.first.mem.2 (mem_of_mem_nhds M.disc_mem)
  have hmv : ∀ {r : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface} {a i j : Fin n},
      M.basePoint a ∉ range (M.movedCircle r i) ∪ range (r ∘ M.stem j) →
      M.basePoint a ∉ range (r ∘ M.stem j) := fun h h' => h (Or.inr h')
  -- the base points of the three systems
  have b0 : ∀ a, ∀ i k, M.basePoint a ∈ range (M.tripleMaps s u i ∘ M.stem k) →
      M.basePoint a = M.tripleMaps s u i (M.basePoint k) := fun a i => by
    fin_cases i
    · exact fun k hk => eq_basePoint_of_mem (mem_range_self _) hk
    · exact fun k hk => absurd (Or.inr hk) (h.first.base_off a k)
    · exact fun k hk => absurd (Or.inr hk) (h.third.base_off a k)
  have b1 : ∀ a, ∀ i k, s (M.basePoint a) ∈ range (M.tripleMaps s u i ∘ M.stem k) →
      s (M.basePoint a) = M.tripleMaps s u i (M.basePoint k) := fun a i => by
    fin_cases i
    · exact fun k hk => absurd (Or.inr hk) (h.first.moved_off a k)
    · exact fun k hk => eq_basePoint_moved ⟨_, rfl⟩ hk
    · exact fun k ⟨w, hw⟩ => absurd (Or.inr ⟨w, s.injective hw⟩) (h.second.base_off a k)
  have b2 : ∀ a, ∀ i k, s (u (M.basePoint a)) ∈ range (M.tripleMaps s u i ∘ M.stem k) →
      s (u (M.basePoint a)) = M.tripleMaps s u i (M.basePoint k) := fun a i => by
    fin_cases i
    · exact fun k hk => absurd (Or.inr hk) (h.third.moved_off a k)
    · exact fun k ⟨w, hw⟩ => absurd (Or.inr ⟨w, s.injective hw⟩) (h.second.moved_off a k)
    · exact fun k hk => eq_basePoint_moved (r := u.trans s) ⟨_, rfl⟩ hk
  rintro p ((hp | hp) | hp)
  · rcases hp with rfl | (⟨a, rfl⟩ | ⟨a, rfl⟩) | hp
    · exact Or.inl rfl
    · exact Or.inr (b0 a)
    · exact Or.inr (b1 a)
    · obtain ⟨a, b, hp⟩ := mem_ranges_of_mem_points hx hx' hp
      refine Or.inr fun i => ?_
      fin_cases i
      exacts [fun k hk => eq_basePoint_of_mem hp.1 hk, fun k hk => eq_basePoint_moved hp.2 hk,
        fun k hk => absurd hk (disjoint_left.1 (h.stem_third a b k) hp)]
  · obtain ⟨q, hq, rfl⟩ := hp
    rcases hq with rfl | (⟨a, rfl⟩ | ⟨a, rfl⟩) | hq
    · exact Or.inl hbase
    · exact Or.inr (b1 a)
    · exact Or.inr (b2 a)
    · obtain ⟨a, b, ⟨t, ht⟩, t', ht'⟩ := mem_ranges_of_mem_points hy hy' hq
      have ha : s q ∈ range (M.movedCircle s a) := ⟨t, congrArg s ht⟩
      have hb : s q ∈ range (M.movedCircle (u.trans s) b) := ⟨t', congrArg s ht'⟩
      refine Or.inr fun i => ?_
      fin_cases i
      exacts [fun k hk => absurd hk (disjoint_left.1 (h.stem_first a b k) ⟨ha, hb⟩),
        fun k hk => eq_basePoint_moved ha hk, fun k hk => eq_basePoint_moved hb hk]
  · rcases hp with rfl | (⟨a, rfl⟩ | ⟨a, rfl⟩) | hp
    · exact Or.inl rfl
    · exact Or.inr (b0 a)
    · exact Or.inr (b2 a)
    · obtain ⟨a, b, hp⟩ := mem_ranges_of_mem_points hv hv' hp
      refine Or.inr fun i => ?_
      fin_cases i
      exacts [fun k hk => eq_basePoint_of_mem hp.1 hk,
        fun k hk => absurd hk (disjoint_left.1 (h.stem_second a b k) hp),
        fun k hk => eq_basePoint_moved hp.2 hk]

/-- **Common data exist** at the corners of a triangle. -/
theorem IsGeneralTriple.exists_data (h : M.IsGeneralTriple s u) {ax bx ay cy av cv : Fin n → ℝ}
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (ax k))) = x)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (bx k))) = x)
    (hy : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (ay k))) = y)
    (hy' : SymmetricProductSpace.mk (fun k => M.movedCircle u k (Circle.exp (cy k))) = y)
    (hv : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (av k))) = v)
    (hv' : SymmetricProductSpace.mk (fun k => M.movedCircle (u.trans s) k (Circle.exp (cv k))) = v)
    (ε : Fin 3 → Fin n → Bool) :
    ∃ K, M.IsSystemsData (M.tripleMaps s u) (M.tripleCorners s u x y v) ε K := by
  refine exists_isSystemsData (tripleMaps_mem h.first.mem h.second.mem) h.crosses h.two_systems
    (((finite_cornerSet hx).union ((finite_cornerSet hy).image _)).union (finite_cornerSet hv))
    (Or.inl (Or.inl (Or.inl rfl))) (fun i k => ?_) (h.stems hx hx' hy hy' hv hv') ε
  fin_cases i
  exacts [Or.inl (Or.inl (Or.inr (Or.inl (Or.inl ⟨k, rfl⟩)))),
    Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨k, rfl⟩)))),
    Or.inr (Or.inr (Or.inl (Or.inr ⟨k, rfl⟩)))]

/-- A moved tether carried by a map. -/
theorem map_movedTether (r : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface) (ε : Fin n → Bool) :
    (M.movedTether s ε).map r = M.movedTether (s.trans r) ε := by
  simp only [Tether.map, movedTether, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
  rfl

/-- **Data of several systems moved** by a map that fixes the disc. -/
theorem IsSystemsData.conjugate {ι : Type*} {t : ι → M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
    {W : Set M.Surface} {ε : ι → Fin n → Bool} {K : IndexData M.Surface}
    (h : M.IsSystemsData t W ε K) {r : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
    (hr : r ∈ M.fixedGroup) :
    M.IsSystemsData (fun i => (t i).trans r) (r '' W) ε (K.conjugate r) := by
  have hz : r M.base = M.base := hr.2 (mem_of_mem_nhds M.disc_mem)
  have hI := h.index.conjugate r
  rw [hz] at hI
  refine ⟨hI, h.sect_eq, h.zeros_eq, h.sign_eq, fun i => ?_, fun i => ?_, ?_⟩
  · have e := (h.system i).conjugate r (fun q => hr.1 q (mem_univ q))
      (isCurveFamily_orient (M.isCurveFamily_movedCircle ((t i).trans r)) (ε i))
      fun k u => h.sect_eq ▸ (M.isFixedNearZeros hr).apply_ne_zero
        (h.sect_eq ▸ (h.system i).sect_ne_zero k u)
    rw [hz] at e
    exact e
  · have e := (h.tether i).conjugate r
    rw [hz, map_movedTether] at e
    exact e
  · have e := K.conjugate_field r M.base
    rw [hz, (eventuallyEq_base hr).mfderiv_eq, mfderiv_id] at e
    rw [e]
    exact h.stem_side

variable {p : Fin n → M.Surface} {ε : Fin 3 → Fin n → Bool} {K : IndexData M.Surface}

/-- The inverse carries common data to data of a generator of the last pair. -/
theorem IsSystemsData.isPairData_second (hs : s ∈ M.fixedGroup) (hu : u ∈ M.fixedGroup)
    (hK : M.IsSystemsData (M.tripleMaps s u) (M.tripleCorners s u x y v) ε K) :
    M.IsPairData u y (ε 1) (ε 2) (K.conjugate s.symm) := by
  have h := (hK.conjugate (symm_mem_fixedGroup hs))
  have e2 : (M.tripleMaps s u 2).trans s.symm = u :=
    Diffeomorph.ext fun q => s.symm_apply_apply (u q)
  have e1 : (M.tripleMaps s u 1).trans s.symm = Diffeomorph.refl 𝓘(ℝ, ℂ) M.Surface ∞ :=
    Diffeomorph.ext fun q => s.symm_apply_apply q
  have h' := h.isPairData (i := 1) (j := 2) (x := y) e1 (by rw [e2]; exact hu) (by
    rw [e2]
    exact fun q hq => ⟨s q, Or.inl (Or.inr (mem_image_of_mem s hq)), s.symm_apply_apply q⟩)
  rwa [e2] at h'

variable {ay cy : Fin n → ℝ}

/-- **The crossing value on the last two systems.** -/
theorem crossingValue_second (hs : s ∈ M.fixedGroup) (hu : u ∈ M.fixedGroup)
    (hy : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (ay k))) =
      SymmetricProductSpace.mk p)
    (hy' : SymmetricProductSpace.mk (fun k => M.movedCircle u k (Circle.exp (cy k))) =
      SymmetricProductSpace.mk p)
    (hK : M.IsSystemsData (M.tripleMaps s u)
      (M.tripleCorners s u x (SymmetricProductSpace.mk p) v) ε K) :
    crossingValue K (M.movedTether s (ε 1)) (M.movedTether (u.trans s) (ε 2))
        (orient (ε 1) (M.movedCircle s)) (orient (ε 2) (M.movedCircle (u.trans s)))
        (signAngle (ε 1) ay) (signAngle (ε 2) cy) =
      crossingValue (K.conjugate s.symm) (M.tether (ε 1)) (M.movedTether u (ε 2))
          (orient (ε 1) M.circle) (orient (ε 2) (M.movedCircle u)) (signAngle (ε 1) ay)
          (signAngle (ε 2) cy) -
        M.form (M.classMap ℚ (windingCrossed (M.reading s)))
          (M.pushClass s (M.positionClass u ay cy)) +
        ((M.tetherTurns s : ℚ) + M.tetherTurns u - M.tetherTurns (u.trans s)) / 4 := by
  have hJ := hK.isPairData_second hs hu
  have hsmooth := fun k => (M.circle_attaching.1 k).contMDiff
  have hmap : (M.tether (ε 1)).map s = M.movedTether s (ε 1) := by
    simp only [Tether.map, tether, movedTether, Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_single]
  have hd : ∀ q, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s (s.symm q) : ℂ →L[ℝ] ℂ).comp
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s.symm q : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ := fun q => by
    have e := mfderiv_comp q (s.mdifferentiable (by simp) (s.symm q))
      (s.symm.mdifferentiable (by simp) q)
    rw [show (s ∘ s.symm : M.Surface → M.Surface) = id from funext s.apply_symm_apply,
      mfderiv_id] at e
    exact e.symm
  have e := crossingValue_moved (φ := s) (I := K.conjugate s.symm) (I' := K)
    (W' := M.tripleCorners s u x (SymmetricProductSpace.mk p) v) (z' := M.base)
    (fun q => hs.1 q (mem_univ q)) hJ.index hK.index rfl (hJ.sect_eq ▸ M.isFixedNearZeros hs) rfl
    (fun r _ q => by
      show _ = s (s.symm (K.push r (s q)))
      rw [s.apply_symm_apply])
    (fun q => by
      show K.field (s q) = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s q : ℂ →L[ℝ] ℂ)
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s.symm (s q) : ℂ →L[ℝ] ℂ) (K.field (s q)))
      have e := DFunLike.congr_fun (hd (s q)) (K.field (s q))
      rw [s.symm_apply_apply] at e
      exact e.symm)
    hJ.standard hJ.moved (hK.system 1) (hK.system 2)
    (contMDiff_orient hsmooth (ε 1))
    (contMDiff_orient (fun k => u.contMDiff.comp (hsmooth k)) (ε 2)) hJ.tether hJ.moved_tether
    (orient_mem_cornerSet (s := u) hy (ε 1)) (orient_mem_cornerSet (s := u) hy' (ε 2))
    (mk_orient hy hy')
  rw [hmap, map_movedTether] at e
  obtain ⟨hc, hcl⟩ := chainClass_moved (s := s) (hJ.isCycle hy hy')
  have hinc : chainIncrement (shiftRatio s (K.conjugate s.symm).sect) (Finsupp.mapDomain (s ∘ ·)
      (position (M.movedTether u (ε 2)) (orient (ε 2) (M.movedCircle u)) (signAngle (ε 2) cy) -
        position (M.tether (ε 1)) (orient (ε 1) M.circle) (signAngle (ε 1) ay))) =
      ((-4 * M.form (M.classMap ℚ (windingCrossed (M.reading s)))
        (M.pushClass s (M.positionClass u ay cy)) : ℚ) : ℂ) * (2 * π * Complex.I) := by
    rw [hJ.sect_eq, ← neg_sub (position (M.tether (ε 1)) _ _), position_sub_orient,
      ← zero_sub (position _ _ _ - position _ _ _), Finsupp.mapDomain_sub,
      Finsupp.mapDomain_zero, zero_sub, map_neg, chainIncrement_shift hs hc, hcl]
    simp only [positionClass]
    push_cast
    ring
  have hturn : shiftedTurns s M.sect (orient (ε 2) (M.movedCircle u)) (M.movedTether u (ε 2)) =
      ((M.tetherTurns (u.trans s) : ℂ) - M.tetherTurns u) * (2 * π * Complex.I) := by
    have h := shiftedTurns_standard_trans (s := s) (u := u) hs hu
    rw [← tetherTurns_mul_two_pi (trans_mem_fixedGroup hs hu), ← tetherTurns_mul_two_pi hu] at h
    refine (shiftedTurns_orient hs (M.isCurveFamily_movedCircle u)
      (fun k => u.contMDiff.comp (hsmooth k))
      (fun k t => (M.isFixedNearZeros hu).apply_ne_zero (M.sect_circle_ne_zero k t)) (ε 2)
      M.baseAngle _).trans ?_
    rw [sub_mul, h, add_sub_cancel_right]
    rfl
  rw [hinc, hJ.sect_eq, shiftedTurns_standard hs, hturn,
    show (fun k => ⇑s ∘ orient (ε 1) M.circle k) = orient (ε 1) (M.movedCircle s) from rfl,
    show (fun k => ⇑s ∘ orient (ε 2) (M.movedCircle u) k) =
      orient (ε 2) (M.movedCircle (u.trans s)) from rfl] at e
  refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  push_cast at e ⊢
  linear_combination e

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
