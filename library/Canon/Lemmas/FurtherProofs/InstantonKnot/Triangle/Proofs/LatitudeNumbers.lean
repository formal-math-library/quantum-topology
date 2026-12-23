/-
The numbers of solutions on paths between sums along circles of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CobordismData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CobordismEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.LowestPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.ContinuationImages
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.LatitudePaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeContinuation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.LateReflection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Reflections

/-!
# The numbers of solutions on the sums along circles of latitude

A cylinder and the projective plane are joined along a circle of latitude, which moves from one pole
to the other.  There are two reflections, whose lines the circle meets at its two last places.  On
the path along all circles there is one solution of lowest energy from each generator to itself, and
on the paths from the last places to their images there is none.  So the matrices of these paths are
triangular.  By the relation of the two reflections the numbers of the paths from late data to their
images differ by a bijective map, up to homotopy.

## Main results

* `FurtherProofs.InstantonKnot.LatitudeSum.IsThin.exists_isPathNumber`: **the matrices**.
* `FurtherProofs.InstantonKnot.LatitudeSum.IsThin.exists_bijective`: **the bijective map**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Module
open Kirby (ProjectivePlane)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LatitudeSum

open QuaternionBundle.Ends Bordism

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {K : FloerSlice}
  {W : F.Cobordism (fun _ : Fin 1 => K.datum) fun _ : Fin 1 => K.datum}

variable {D : LatitudeSum W} [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane]
  {i : Fin 2 → Equiv.Perm M} {U : Fin 2 → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C L : Fin 2 → Set M}

omit [SigmaCompactSpace M] [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane] in
/-- Late terms are added to the terms of the sums. -/
private theorem exists_isOver_isOff (hL : ∀ j, IsCompact (L j)) {r₀ : ℝ}
    (hDL : ∀ j, (D.family r₀).IsOff (L j)) :
    ∃ ρ ≥ 0, ∀ {R}, ρ < R → ∀ {Q : Perturbation F}, (∀ x ∈ Q.support, R ≤ W.time x) →
      Q.IsLocalOver W.time → (∃ R', ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R') →
        (∀ j, ∀ x ∈ L j, W.time x < R) ∧ ∃ P : Family F ℝ, P.IsOver W Q ∧ P.metric = D.metric ∧
          (∀ l A, F.IsConnection A → P.term l A = (D.family r₀).term l A) ∧ ∀ j, P.IsOff (L j) := by
  have ht := W.isEndSystem.contMDiff.continuous
  obtain ⟨ρ, hρ⟩ := (((D.family r₀).isCompact_core.union (isCompact_iUnion hL)).image ht).bddAbove
  refine ⟨max ρ 0, le_max_right _ _, fun {R} hR {Q} hQs hQl ⟨R', hQ'⟩ => ?_⟩
  replace hR := (le_max_left ρ 0).trans_lt hR
  have hLR (j) (x) (hx : x ∈ L j) : W.time x < R :=
    (hρ ⟨x, .inr (mem_iUnion.2 ⟨j, hx⟩), rfl⟩).trans_lt hR
  obtain ⟨P, hP, h1, h2⟩ := (D.isOver r₀).toIsCylindrical.exists_isOver_support_subset (R := R)
    (Q := Q) (fun {x} hx => by
      filter_upwards [(D.family r₀).isCompact_core.isClosed.isOpen_compl.mem_nhds
        fun h => ((hρ ⟨x, .inl h, rfl⟩).trans_lt hR).not_ge hx] with y hy l
          using (D.family r₀).metric_eq_one l hy) hQs hQl hQ'
  refine ⟨hLR, P, hP, (funext fun l => (h1 l).1).trans (D.metric_family r₀), fun l => (h1 l).2,
    fun j => ?_⟩
  have h3 : Disjoint (closure Q.support) (L j) := disjoint_left.2 fun x hx hx' =>
    (hLR j x hx').not_ge (closure_minimal hQs (isClosed_le continuous_const ht) hx)
  refine ⟨hP.fixedTerm_eq ▸ h3, fun m => ?_, fun hA hB hAB l => ?_⟩
  · refine (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨h3, (hDL j).fixedTerm⟩,
      disjoint_iUnion_left.2 (hDL j).localTerm⟩).mono_left ((closure_mono (h2 m)).trans ?_)
    rw [closure_union, closure_union, closure_iUnion_of_finite]
  · rw [(h1 l).2 _ hA, (h1 l).2 _ hB, (hDL j).term_eq hA hB hAB]

variable (h : ∀ j, F.IsSymmetry (fun _ : ℝ => i j) (fun _ => U j) (C j))

/-- **The path along all circles of latitude and the paths from its ends to their images**, in the
class of equations with unique continuation.  The solutions of lowest energy are known. -/
private theorem IsThin.exists_latitudePaths (hD : D.IsThin)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x)
    (hT : ∀ B, K.datum.term.IsCritical B →
      K.datum.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B)
    (hd : ∀ j : Fin 2, D.HasDiscs j.castSucc) (hC : ∀ j, IsCompact (C j))
    (hi : ∀ j : Fin 2, D.IsReflection j.castSucc (i j)) (hL : ∀ j, IsCompact (L j))
    (hCL : ∀ j, C j ⊆ interior (L j)) (hDL : ∀ j r₀, (D.family r₀).IsOff (L j)) :
    ∃ ρ ≥ 0, ∀ {R}, ρ < R → ∀ {Q : Perturbation F}, (ofCobordism W).IsLateTerm Q R →
      (∀ j, ∀ x ∈ L j, W.time x < R) ∧ ∃ O : Option (Fin 2) → Family F (Unit × ℝ),
        (∀ o, (O o).IsIn (ofCobordism W) Q ((ofCobordism W).continuationData R)) ∧
        (∀ o, ∀ t ≤ -1, ∀ᶠ m in 𝓝 ((), t), (O o).AgreesAt m (O o) ((), -1)) ∧
        (∀ o, ∀ t ≥ 1, ∀ᶠ m in 𝓝 ((), t), (O o).AgreesAt m (O o) ((), 1)) ∧
        (∀ o, (ofCobordism W).HasLowest ((O o).problem fun _ _ => ()) (Real.pi ^ 2 / 2) (o.elim
          {x | ∃ s, (isReindexed_ofCobordism (W := W)).limits x = SliceDatum.limits s s}
            fun _ => ∅)) ∧
        ∀ j : Fin 2, F.IsTermOff (L j) ((O none).term ((), ![-1, 1] j)) ∧
          (O (some j)).AgreesAt ((), -1) (O none) ((), ![-1, 1] j) ∧
          ((O (some j)).metric ((), 1), (O (some j)).term ((), 1)) =
            (h j).image ((O none).metric ((), ![-1, 1] j), (O none).term ((), ![-1, 1] j)) := by
  have hV := isReindexed_ofCobordism (W := W)
  obtain ⟨r₀, hr₀, g, hg, hg0, hg1, h1⟩ := hD.exists_paths (by simp) K.isRegular hM hT
    (fun B hB _ hφ h0 => K.isRegular.eq_zero_of_covForm hB ⟨hφ, .of_compactSpace _, h0⟩) hd h hC hi
  obtain ⟨ρ, hρ, h2⟩ := exists_isOver_isOff hL fun j => hDL j r₀
  refine ⟨ρ, hρ, fun {R} hR {Q} hQ => ?_⟩
  have hR0 := hρ.trans_lt hR
  obtain ⟨R', hQ'⟩ := hQ.exists_isSliceTermAfter
  obtain ⟨hLR, P, hP, hPm, hPt, hPL⟩ := h2 hR hQ.le_time hQ.isLocalOver ⟨R', fun k => by
    rcases k with k | k <;> obtain rfl := Subsingleton.elim 0 k
    exacts [hQ' (.inl ()), hQ' (.inr ())]⟩
  refine ⟨hLR, ?_⟩
  have hPC (j) : P.IsOff (C j) := by
    have h3 : C j ⊆ L j := (hCL j).trans interior_subset
    exact ⟨(hPL j).fixedTerm.mono_right h3, fun m => ((hPL j).localTerm m).mono_right h3,
      fun hA hB hAB => (hPL j).term_eq hA hB fun x hx => hAB x fun h => hx (h3 h)⟩
  obtain ⟨h3, h4⟩ := h1 Q P hP hPm hPt hPC
  choose S hS hSl hSt hSm using h4
  have hj (j : Fin 2) : (2 * (j : ℕ) - 1 : ℝ) = ![-1, 1] j := by
    fin_cases j <;> norm_num
  simp only [hj] at hSt hSm
  have hSm0 (j) {l : Unit × ℝ} (hl : l.2 ≤ 0) : (S j).metric l = P.metric (g (![-1, 1] j)) := by
    refine MetricFrame.Stretch.ext (funext fun x => (hSm j l x).trans ?_)
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, one_smul, zero_smul, add_zero]
  have hSm1 (j) {l : Unit × ℝ} (hl : 1 / 2 ≤ l.2) : (S j).metric l =
      ((h j).image (P.metric (g (![-1, 1] j)), P.term (g (![-1, 1] j)))).1 := by
    refine MetricFrame.Stretch.ext (funext fun x => (hSm j l x).trans ?_)
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, one_smul, zero_smul, zero_add]
  have hsnd (t : ℝ) : Tendsto (fun m : Unit × ℝ => m.2) (𝓝 ((), t)) (𝓝 t) :=
    continuous_snd.tendsto' _ _ rfl
  -- unique continuation from the ends
  have h5 (t) : (P.metric t, P.term t) ∈ (ofCobordism W).continuationData R := by
    rw [continuationData_ofCobordism]
    exact D.mem_continuationData hr₀ t (empty_disjoint _) (fun _ _ => by rw [hPm]) (hPt t) hR0
  have h6 (j l) : ((S j).metric l, (S j).term l) ∈ (ofCobordism W).continuationData R := by
    have h6 := h5 (g (![-1, 1] j))
    have ⟨⟨r, h0, h7, h8⟩, _⟩ := h6
    obtain ⟨⟨r', -, h7', h8'⟩, -⟩ := image_mem_continuationData h6 (h j) (hC j)
      fun x hx => hLR j x (interior_subset (hCL j hx))
    refine hSt j l ▸ mem_continuationData_of_eq_one h6 (h0.trans (le_max_left r r'))
      (max_lt h7 h7') fun x hx => (hSm j l x).trans ?_
    rw [h8 x ((le_max_left _ _).trans_lt hx), h8' x ((le_max_right _ _).trans_lt hx), ← add_smul,
      sub_add_cancel, one_smul]
  refine ⟨fun o => o.elim (P.comp hg) S, ?_, ?_, ?_, ?_, fun j => ⟨⟨fun A x hx =>
    (hPL j).term_eq_zero hx _ A, fun hA hB hAB => (hPL j).term_eq hA hB hAB _⟩,
      ⟨hSm0 j (by norm_num), hSt j _⟩, Prod.ext (hSm1 j (by norm_num)) (hSt j _)⟩⟩
  · rintro (_ | j)
    exacts [⟨hV.isOver_iff.2 (hP.comp hg), fun l => h5 _⟩, ⟨hV.isOver_iff.2 (hS j), h6 j⟩]
  · rintro (_ | j) t ht
    · exact ((hsnd t).eventually_lt_const (show t < -1 / 2 by linarith)).mono fun m hm =>
        ⟨congrArg P.metric (hg0 _ hm.le), congrArg P.term (hg0 _ hm.le)⟩
    · exact ((hsnd t).eventually_lt_const (show t < 0 by linarith)).mono fun m hm =>
        ⟨(hSm0 j hm.le).trans (hSm0 j (by norm_num)).symm, (hSt j m).trans (hSt j _).symm⟩
  · rintro (_ | j) t ht
    · exact ((hsnd t).eventually_const_lt (show 1 / 2 < t by linarith)).mono fun m hm =>
        ⟨congrArg P.metric (hg1 _ hm.le), congrArg P.term (hg1 _ hm.le)⟩
    · exact ((hsnd t).eventually_const_lt (show 1 / 2 < t by linarith)).mono fun m hm =>
        ⟨(hSm1 j hm.le).trans (hSm1 j (by norm_num)).symm, (hSt j m).trans (hSt j _).symm⟩
  · rintro (_ | j)
    exacts [h3.of_isReindexed hV, (hSl j).of_isReindexed hV]

/-- **The matrices of the paths.**  The matrix `b` of the path along all circles of latitude has
entries on the diagonal.  All others, and those of the paths from the ends `p j` of this path to
their images, go down with `e`. -/
theorem IsThin.exists_isPathNumber (hD : D.IsThin)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x)
    (hT : ∀ B, K.datum.term.IsCritical B →
      K.datum.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B)
    (hd : ∀ j : Fin 2, D.HasDiscs j.castSucc) (hC : ∀ j, IsCompact (C j))
    (hi : ∀ j : Fin 2, D.IsReflection j.castSucc (i j)) (hL : ∀ j, IsCompact (L j))
    (hCL : ∀ j, C j ⊆ interior (L j)) (hDL : ∀ j r₀, (D.family r₀).IsOff (L j)) :
    ∃ ρ ≥ 0, ∀ {R}, ρ < R → ∀ {Q : Perturbation F}, (ofCobordism W).IsLateTerm Q R →
      (∀ j, ∀ x ∈ L j, W.time x < R) ∧
      ∀ {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r r' : Unit → ℕ}
        (σ : SignSystem (ofCobordism W) Q o₀ r r'),
      ∃ (e : K.Generator → ℝ) (p q : Fin 2 → Family F Unit)
        (b : Entries (fun _ : Unit => K) fun _ : Unit => K)
        (c : Fin 2 → Entries (fun _ : Unit => K) fun _ : Unit => K),
        (∀ j, (p j).IsRegularIn (ofCobordism W) Q
          {z ∈ (ofCobordism W).continuationData R | F.IsTermOff (L j) z.2} 0) ∧
        (∀ j, ((q j).metric (), (q j).term ()) = (h j).image ((p j).metric (), (p j).term ())) ∧
        IsPathNumber σ ((ofCobordism W).continuationData R) (p 0) (p 1) b ∧ (∀ x, b x x ≠ 0) ∧
        (∀ x y, x ≠ y → e (x ()) ≤ e (y ()) → b x y = 0) ∧
        ∀ j, IsPathNumber σ ((ofCobordism W).continuationData R) (p j) (q j) (c j) ∧
          ∀ x y, e (x ()) ≤ e (y ()) → c j x y = 0 := by
  obtain ⟨ρ, hρ, h1⟩ := hD.exists_latitudePaths h hM hT hd hC hi hL hCL hDL
  refine ⟨ρ, hρ, fun {R} hR {Q} hQ => ?_⟩
  obtain ⟨hLR, O, hO, hO0, hO1, hOl, hOj⟩ := h1 hR hQ
  refine ⟨hLR, fun {o₀ r r'} σ => ?_⟩
  -- one generic term far out on the ends
  choose 𝓣 h𝓣 hdet using fun e =>
    (Sum.elim (fun _ : Unit => K) (fun _ : Unit => K) e).exists_detects
  obtain ⟨R₁, hR₁R, hR₁⟩ := ((eventually_ge_atTop R).and (eventually_all.2 fun o =>
    (hO o).toIsCylindrical.eventually)).exists
  obtain ⟨D', hD'⟩ := (ofCobordism W).exists_isDetecting h𝓣 R₁
  have hOD (o) : Disjoint (O o).core D'.domain := disjoint_left.2 fun x hx hx' =>
    ((hR₁ o).time_le hx).not_gt (hD'.lt_time hx')
  have hlate (v) : (1, (D'.perturbation v).toFun) ∈ (ofCobordism W).lateData R :=
    ⟨fun _ _ => rfl, fun A x hx => (D'.perturbation v).eq_zero fun h =>
      (hD'.lt_time h).not_gt (hx.trans_le hR₁R), (isLate_of_isDetecting hD' v).mono fun x hx =>
        hx.trans_le hR₁R⟩
  have h𝒟 (o l v) : ((O o).metric l, fun A => (O o).term l A + (D'.perturbation v).toFun A) ∈
      (ofCobordism W).continuationData R :=
    isContinuationClass_continuationData.add_mem ((hO o).mem l)
      (fun x hx => hR₁R.trans (hD'.lt_time hx).le) (hlate v).2.2
  have hconn (e) : ConnectedSpace (slice (fun _ : Unit => K) (fun _ : Unit => K) e).Slice :=
    inferInstanceAs (ConnectedSpace
      (Sum.elim (fun _ => K) (fun _ => K) e : FloerSlice).datum.Slice)
  have hreg (e) : (slice (fun _ : Unit => K) (fun _ : Unit => K) e).term.IsRegular :=
    (Sum.elim (fun _ => K) (fun _ => K) e : FloerSlice).isRegular
  obtain ⟨v, hv⟩ := exists_isPathNumber_of_hasLowest σ hM hreg (by simp)
    (fun e B hB _ hφ h0 => (hreg e).eq_zero_of_covForm hB ⟨hφ, .of_compactSpace _, h0⟩)
      (fun o => (hO o).toIsOver) hO0 hO1 hOl hOD hD'.isLocalOver (fun o =>
        Family.isUniversallyRegular_of_mem_continuationData (hOD o)
          (fun l _ => continuationData_mono hR₁R ((hO o).mem l)) (fun x => (hR₁ o).time_le)
            (hR₁ o).isSliceTermAfter hM hreg hD' hdet) h𝒟
  choose a ha ha1 ha0 using hv
  -- the data with this term
  have hb (_ : Unit) : ContDiff ℝ ∞ fun _ : Unit × ℝ => (1 : ℝ) := contDiff_const
  let Y (o : Option (Fin 2)) (t : ℝ) : Family F Unit :=
    ((O o).withTerms D' (fun _ => v) (hOD o) hb).comp (f := fun _ => ((), t)) contDiff_const
  have hYt (o t A) : (Y o t).term () A = (O o).term ((), t) A + (D'.perturbation v).toFun A := by
    have h2 : ((O o).withTerms D' (fun _ => v) (hOD o) hb).term ((), t) A =
        (O o).term ((), t) A + ∑ _ : Unit, (1 : ℝ) • (D'.perturbation v).toFun A :=
      (O o).addTerms_term _ _ _ _ _ _ A
    refine Eq.trans h2 ?_
    rw [Fintype.sum_unique, one_smul]
  have hYo (o t) : (Y o t).IsOver (ofCobordism W) Q := Family.IsOver.comp
    ⟨(hO o).toIsCylindrical.withTerms _ _ _ hD'.isLocalOver, (hO o).fixedTerm_eq,
      (hO o).eventually_eq_one⟩ _
  have hYL (j) : F.IsTermOff (L j) ((Y none (![-1, 1] j)).term ()) :=
    (hOj j).1.add (isTermOff_of_mem_lateData (hlate v) (hρ.trans_lt hR) (hLR j)) (a := 1) (b := 1)
      fun A x => (congrFun (hYt none _ A) x).trans (by simp)
  have ha' (o) := ha o (Y o (-1)) (Y o 1) rfl (hYt o (-1)) rfl (hYt o 1)
  -- the energies
  obtain ⟨c, e, he⟩ := exists_limitEnergy_ofCobordism hQ
  have hc (x : Unit → K.Generator) : c = Real.pi ^ 2 / 2 := by
    obtain ⟨z, hz, hle⟩ := (hOl none).exists_le (x := limits x x) ⟨_, limits_ofCobordism x x⟩
    obtain ⟨-, h2, h3⟩ := (hOl none).of_le hz hle
    linarith [he (hO none).toIsOver hz h3.hasDimension]
  have hlow (x y : Unit → K.Generator) (hxy : e (x ()) ≤ e (y ())) (S : Family F (Unit × ℝ)) (z)
      (hS : S.IsOver (ofCobordism W) Q) (hz : z ∈ (S.problem fun _ _ => ()).solutions
        {z | z.2 ∈ (ofCobordism W).withLimits (limits x y)})
      (hd : (S.problem fun _ _ => ()).HasDimension z 0) :
      (ofCobordism W).limitEnergy (limits x y) (F.charge z.2) ≤ Real.pi ^ 2 / 2 := by
    linarith [he hS hz hd, hc x]
  refine ⟨e, fun j => Y none (![-1, 1] j), fun j => Y (some j) 1, a none, fun j => a (some j),
    fun j => ⟨⟨hYo _ _, fun _ => ⟨?_, hYL j⟩⟩, fun x => ?_⟩, fun j => Prod.ext
      (congrArg Prod.fst (hOj j).2.2 :) (funext fun A => ?_), (ha' none).1, fun x => ha1 none x x
        ⟨_, limits_ofCobordism x x⟩, fun x y hxy => ha0 none x y ?_ ∘ hlow x y, fun j =>
          ⟨(ha (some j) _ _ (hOj j).2.1.1.symm (fun A => ?_) rfl (hYt _ _)).1, fun x y =>
            ha0 (some j) x y (notMem_empty _) ∘ hlow x y⟩⟩
  · rw [show (Y none (![-1, 1] j)).term () = _ from funext (hYt _ _)]
    exact h𝒟 none _ v
  · fin_cases j
    exacts [((ha' none).2 x).1, ((ha' none).2 x).2]
  · show (Y (some j) 1).term () A = (Y none (![-1, 1] j)).term () A
    rw [hYt, hYt, show (O (some j)).term ((), 1) = _ from congrArg Prod.snd (hOj j).2.2]
    rfl
  · rintro ⟨s, hs⟩
    rw [limits_ofCobordism] at hs
    have h2 : K.classEquiv.symm (x ()) = s := congrFun hs (.inl 0)
    have h3 : K.classEquiv.symm (y ()) = s := congrFun hs (.inr 0)
    exact hxy (funext fun _ => K.classEquiv.symm.injective (h2.trans h3.symm))
  · rw [hYt, (hOj j).2.1.2]

/-- **Late data and their images.**  The numbers of the paths from late data to their images under
the two reflections differ by a bijective map, up to homotopy. -/
theorem IsThin.exists_bijective (hD : D.IsThin)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x)
    (hT : ∀ B, K.datum.term.IsCritical B →
      K.datum.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B)
    (hd : ∀ j : Fin 2, D.HasDiscs j.castSucc) (hC : ∀ j, IsCompact (C j))
    (hs : ∀ j, ((h j).isEquivalence 0 (hC j)).HasSign (-1))
    (hi : ∀ j : Fin 2, D.IsReflection j.castSucc (i j)) (hL : ∀ j, IsCompact (L j))
    (hCL : ∀ j, C j ⊆ interior (L j)) (hDL : ∀ j r₀, (D.family r₀).IsOff (L j))
    {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r r' : Unit → ℕ}
    (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N)) :
    ∃ ρ, ∀ {R}, ρ < R → ∀ {Q : Perturbation F}, (ofCobordism W).IsLateTerm Q R →
      ∀ (σ : SignSystem (ofCobordism W) Q o₀ r r') {p : Family F Unit} {q : Fin 2 → Family F Unit}
        {n : Fin 2 → Module.End ℂ (K.Generator →₀ ℂ)},
        p.IsRegularIn (ofCobordism W) Q ((ofCobordism W).slicedData R) 0 →
        (1, p.term ()) ∈ (ofCobordism W).lateData R →
        (∀ j, ((q j).metric (), (q j).term ()) = (h j).image (p.metric (), p.term ())) →
        (∀ j, IsPathMap σ ((ofCobordism W).slicedData R) p (q j) (n j)) →
        ∃ B G : Module.End ℂ (K.Generator →₀ ℂ), Function.Bijective B ∧ n 1 - n 0 =
          B + K.orientation.differential ∘ₗ G - G ∘ₗ K.orientation.differential := by
  obtain ⟨ρ, hρ, h1⟩ := hD.exists_isPathNumber h hM hT hd hC hi hL hCL hDL
  refine ⟨ρ, fun {R} hR {Q} hQ σ p q n hp hpt hq hn => ?_⟩
  have hR0 := hρ.trans_lt hR
  obtain ⟨hLR, h1⟩ := h1 hR hQ
  obtain ⟨e, p', q', b, c, hp', hq', hb, hb0, hbe, hc⟩ := h1 σ
  have hQL (j) : F.IsTermOff (L j) Q.toFun := isTermOff_of_mem_lateData (z := (1, Q.toFun))
    ⟨fun _ _ => rfl, fun A x hx => Q.eq_zero fun h => (hQ.le_time x h).not_gt hx, hQ.isLate⟩ hR0
      (hLR j)
  have hE : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  have hconn (e) : ConnectedSpace (slice (fun _ : Unit => K) (fun _ : Unit => K) e).Slice :=
    inferInstanceAs (ConnectedSpace
      (Sum.elim (fun _ => K) (fun _ => K) e : FloerSlice).datum.Slice)
  have hpc := isPathClosed_continuationData (W := ofCobordism W) hM hQ.isLate
  have hlaw := comparisonLaws_of_isContinuationClass ho₀ σ hE hM
    isContinuationClass_continuationData hpc
  have hlaw' (j) := comparisonLaws_of_isContinuationClass ho₀ σ hE hM
    (isContinuationClass_continuationData.sep_isTermOff hR0 (hLR j)) (hpc.sep_isTermOff (hQL j))
  have hsub : (ofCobordism W).slicedData R ⊆ (ofCobordism W).continuationData R :=
    slicedData_subset hM
  have hp0 (j) : p.IsRegularIn (ofCobordism W) Q
      {z ∈ (ofCobordism W).continuationData R | F.IsTermOff (L j) z.2} 0 :=
    ⟨⟨hp.toIsOver, fun l => ⟨hsub (hp.mem l),
      isTermOff_of_mem_lateData (z := (1, p.term ())) hpt hR0 (hLR j)⟩⟩, hp.isRegularTo⟩
  obtain ⟨G, hG⟩ := hlaw.exists_eq_of_reflections (fun l : Fin 2 => hlaw' l.rev)
    (fun l => h l.rev) (fun l => hC l.rev) (fun l => hs l.rev) (fun l => hCL l.rev)
    (fun l => disjoint_left.2 fun x hx hx' => (hQ.le_time x hx).not_gt (hLR _ x hx'))
    (fun l z hz => ⟨hz.1, hz.2, image_mem_continuationData hz.1 (h l.rev) (hC _) fun x hx =>
      hLR _ x (interior_subset (hCL _ hx))⟩) (g := fun _ => p) (fun l => hp0 l.rev)
    (fun l => hq l.rev) (fun l => hp' l.rev) (fun l => hq' l.rev) (fun l => (hn l.rev).mono hsub)
    (hlaw.isPathMap_zero ⟨⟨hp.toIsOver, fun l => hsub (hp.mem l)⟩, hp.isRegularTo⟩)
    (fun l => (hc l.rev).1.isPathMap) hb.isPathMap
  refine ⟨_, G, Entries.bijective_of_reflections e hb0 hbe (hc 1).2 (hc 0).2, ?_⟩
  rw [add_sub_assoc _ (K.orientation.differential ∘ₗ G)]
  refine Eq.trans ?_ hG
  rw [smul_zero]
  exact (sub_zero (n 1 - n 0)).symm

end FurtherProofs.InstantonKnot.LatitudeSum
