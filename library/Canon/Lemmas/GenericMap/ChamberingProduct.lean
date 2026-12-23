import Canon.Lemmas.GenericMap.CompactChambering
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# The product of a chambering graph with the interval

* If a filtered subset of the plane has the shape `M` at a point, its product with `[0, 1]`,
  with the filtration raised by one, has the shape `ℝ × M`
  (`Stratified.ConeProduct.IsModelAt.prodReal`).
* Tangent vectors of a subset of the plane are the horizontal tangent vectors of its product
  with `[0, 1]` (`GenericMap.mem_tangentConeAt_prism_iff`).
* A chambering graph times `[0, 1]` is a chambering foam, for every spatial graphic that is the
  product of a planar graphic without special points and without crossings
  (`GenericMap.exists_chamberingFoam_prism`).
* Its chambers are those of the chambering graph times `[0, 1]`
  (`GenericMap.chambers_eq_image_prism`).
-/

open Set Filter
open scoped Topology ContDiff

namespace Stratified.ConeProduct

/-- The product of a filtered subset of the plane, of the shape `M` at `x`, with `[0, 1]` has the
shape `ℝ × M` at the points over `x` of height in `(0, 1)`. -/
theorem IsModelAt.prodReal {n : ℕ} {M : ConeProduct.{0} n} {s : ℕ → Set (Fin 2 → ℝ)}
    {s' : ℕ → Set (Fin 3 → ℝ)} (h0 : s' 0 = ∅)
    (hs : ∀ j q, q ∈ s' (j + 1) ↔ ![q 0, q 1] ∈ s j ∧ q 2 ∈ Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (h : M.IsModelAt s ![p 0, p 1]) (hp : p 2 ∈ Ioo (0 : ℝ) 1) :
    (LocalModel.prodReal M).IsModelAt s' p := by
  obtain ⟨V, hV, e, he, hse⟩ := h
  obtain ⟨θ, hθ⟩ : ∃ θ : Ioo (0 : ℝ) 1 ≃ₜ ℝ, θ ⟨p 2, hp⟩ = 0 := by
    let θ₁ : Ioo (0 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 :=
      (affineHomeomorph (2 : ℝ) (-1) two_ne_zero).sets (by
        ext t; simp only [mem_Ioo, mem_preimage, affineHomeomorph_apply]
        constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith)
    let θ₂ : Ioo (0 : ℝ) 1 ≃ₜ ℝ := θ₁.trans (orderIsoIooNegOneOne ℝ).toHomeomorph.symm
    exact ⟨θ₂.trans (Homeomorph.addRight (-θ₂ ⟨p 2, hp⟩)), by simp⟩
  have hπ : Continuous fun q : Fin 3 → ℝ => (![q 0, q 1] : Fin 2 → ℝ) := by fun_prop
  have hV' : IsOpen {q : Fin 3 → ℝ | ![q 0, q 1] ∈ V ∧ q 2 ∈ Ioo (0 : ℝ) 1} :=
    (hV.preimage hπ).inter (isOpen_Ioo.preimage (continuous_apply 2))
  refine ⟨_, hV', ?_⟩
  let a : ↥({q : Fin 3 → ℝ | ![q 0, q 1] ∈ V ∧ q 2 ∈ Ioo (0 : ℝ) 1} ∩ s' (n + 1)) → ↥(V ∩ s n) :=
    fun v => ⟨![v.1 0, v.1 1], v.2.1.1, ((hs n v.1).1 v.2.2).1⟩
  let b : (Fin (M.k + 1) → ℝ) × ((i : Fin M.m) → PointedOpenCone (M.link i).carrier) →
      ↥(V ∩ s n) := fun z => e.symm (fun i => z.1 (Fin.succ i), z.2)
  have hab : ∀ (w : ↥(V ∩ s n)) (t : ℝ), (![![w.1 0, w.1 1, t] 0, ![w.1 0, w.1 1, t] 1] :
      Fin 2 → ℝ) = w.1 := fun w t => by
    ext i; fin_cases i <;> rfl
  have hmem : ∀ (w : ↥(V ∩ s n)) (t : Ioo (0 : ℝ) 1), (![w.1 0, w.1 1, (t : ℝ)] : Fin 3 → ℝ) ∈
      {q : Fin 3 → ℝ | ![q 0, q 1] ∈ V ∧ q 2 ∈ Ioo (0 : ℝ) 1} ∩ s' (n + 1) := fun w t => by
    refine ⟨⟨?_, t.2⟩, (hs n _).2 ⟨?_, Ioo_subset_Icc_self t.2⟩⟩
    · rw [hab]; exact w.2.1
    · rw [hab]; exact w.2.2
  let E : ↥({q : Fin 3 → ℝ | ![q 0, q 1] ∈ V ∧ q 2 ∈ Ioo (0 : ℝ) 1} ∩ s' (n + 1)) ≃ₜ
      (Fin (M.k + 1) → ℝ) × ((i : Fin M.m) → PointedOpenCone (M.link i).carrier) :=
    { toFun := fun v => (Fin.cons (θ ⟨v.1 2, v.2.1.2⟩) (e (a v)).1, (e (a v)).2)
      invFun := fun z => ⟨![(b z).1 0, (b z).1 1, (θ.symm (z.1 0) : ℝ)], hmem _ _⟩
      left_inv := fun v => by
        have hb : b (Fin.cons (θ ⟨v.1 2, v.2.1.2⟩) (e (a v)).1, (e (a v)).2) = a v := by
          simp [b]
        apply Subtype.ext
        simp only [hb]
        ext i
        fin_cases i
        · rfl
        · rfl
        · simp
      right_inv := fun z => by
        have ha : ∀ h, a ⟨![(b z).1 0, (b z).1 1, (θ.symm (z.1 0) : ℝ)], h⟩ = b z :=
          fun h => Subtype.ext (hab _ (θ.symm (z.1 0) : ℝ))
        simp only [ha]
        refine Prod.ext ?_ ?_
        · funext i
          refine Fin.cases ?_ (fun i => ?_) i
          · simp
          · simp [b]
        · simp [b]
      continuous_toFun := by
        have h1 : Continuous a := Continuous.subtype_mk (hπ.comp continuous_subtype_val) _
        have h2 : Continuous fun v : ↥({q : Fin 3 → ℝ | ![q 0, q 1] ∈ V ∧ q 2 ∈ Ioo (0 : ℝ) 1} ∩
            s' (n + 1)) => θ ⟨v.1 2, v.2.1.2⟩ :=
          θ.continuous.comp (Continuous.subtype_mk
            ((continuous_apply 2).comp continuous_subtype_val) _)
        exact (h2.finCons (continuous_fst.comp (e.continuous.comp h1))).prodMk
          (continuous_snd.comp (e.continuous.comp h1))
      continuous_invFun := by
        have h1 : Continuous b := e.symm.continuous.comp
          ((continuous_pi fun i => (continuous_apply _).comp continuous_fst).prodMk continuous_snd)
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        fin_cases i
        · exact ((continuous_apply 0).comp (continuous_subtype_val.comp h1) :
            Continuous fun z => (b z).1 0)
        · exact ((continuous_apply 1).comp (continuous_subtype_val.comp h1) :
            Continuous fun z => (b z).1 1)
        · exact continuous_subtype_val.comp
            (θ.symm.continuous.comp ((continuous_apply 0).comp continuous_fst)) }
  refine ⟨E, ?_, fun j v => ?_⟩
  · have hb : b (0, fun _ => PointedOpenCone.apex) = e.symm M.origin := rfl
    show (![(b (0, fun _ => PointedOpenCone.apex)).1 0, (b (0, fun _ => PointedOpenCone.apex)).1 1,
      (θ.symm 0 : ℝ)] : Fin 3 → ℝ) = p
    rw [hb, he, θ.symm_apply_eq.2 hθ.symm]
    ext i
    fin_cases i <;> rfl
  · rcases j with _ | j
    · rw [h0]
      refine ⟨fun h => h.elim, fun ⟨d, hd, _⟩ => ?_⟩
      have : M.k + 1 + ∑ i, d i ≤ 0 := hd
      omega
    · rw [hs j, and_iff_left ((hs n v.1).1 v.2.2).2]
      refine (hse j (a v)).trans ⟨fun ⟨d, hd, h⟩ => ⟨d, ?_, h⟩, fun ⟨d, hd, h⟩ => ⟨d, ?_, h⟩⟩
      · show M.k + 1 + ∑ i : Fin M.m, d i ≤ j + 1
        omega
      · have : M.k + 1 + ∑ i : Fin M.m, d i ≤ j + 1 := hd
        show M.k + ∑ i : Fin M.m, d i ≤ j
        omega

end Stratified.ConeProduct

namespace GenericMap

/-- The horizontal tangent vectors of a product are the tangent vectors of its base. -/
theorem mem_tangentConeAt_prism_iff {S : Set (Fin 2 → ℝ)} {T : Set ℝ} {p : Fin 3 → ℝ}
    (hp : p 2 ∈ T) {w : Fin 2 → ℝ} :
    ![w 0, w 1, 0] ∈ tangentConeAt ℝ (prism S T) p ↔ w ∈ tangentConeAt ℝ S ![p 0, p 1] := by
  constructor
  · intro h
    let π : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ :=
      ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1]
    have hπ : ∀ q : Fin 3 → ℝ, π q = ![q 0, q 1] := fun q => by
      ext i; fin_cases i <;> rfl
    have h1 := HasFDerivWithinAt.mapsTo_tangent_cone
      (π.hasFDerivWithinAt (s := prism S T) (x := p)) h
    rw [hπ, hπ] at h1
    have h2 := tangentConeAt_mono (t := S) (by
      rintro _ ⟨q, hq, rfl⟩
      rw [hπ]; exact hq.1) h1
    convert h2 using 1
    ext i; fin_cases i <;> rfl
  · intro h
    let ι : (Fin 2 → ℝ) →L[ℝ] Fin 3 → ℝ :=
      ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, 0]
    have hι : ∀ q : Fin 2 → ℝ, ι q = ![q 0, q 1, 0] := fun q => by
      ext i; fin_cases i <;> rfl
    have hp' : ι ![p 0, p 1] + ![0, 0, p 2] = p := by
      rw [hι]; ext i; fin_cases i <;> simp
    have h1 := HasFDerivWithinAt.mapsTo_tangent_cone
      ((ι.hasFDerivWithinAt (s := S) (x := ![p 0, p 1])).add_const ![0, 0, p 2]) h
    rw [hp', hι] at h1
    refine tangentConeAt_mono (t := prism S T) ?_ h1
    rintro _ ⟨q, hq, rfl⟩
    have hq' : ι q + ![0, 0, p 2] = ![q 0, q 1, p 2] := by
      rw [hι]; ext i; fin_cases i <;> simp
    show ι q + ![0, 0, p 2] ∈ prism S T
    rw [hq']
    refine ⟨?_, hp⟩
    have : (![![q 0, q 1, p 2] 0, ![q 0, q 1, p 2] 1] : Fin 2 → ℝ) = q := by
      ext i; fin_cases i <;> rfl
    rwa [this]

/-- At each of its points a product with `[0, 1]` has a vertical tangent vector. -/
theorem exists_vertical_mem_tangentConeAt_prism {S : Set (Fin 2 → ℝ)} {p : Fin 3 → ℝ}
    (hp : p ∈ prism S (Icc 0 1)) :
    ∃ v ∈ tangentConeAt ℝ (prism S (Icc 0 1)) p, v 2 ≠ 0 := by
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, c ≠ 0 ∧ p 2 + c ∈ Icc (0 : ℝ) 1 := by
    rcases le_total (p 2) (1 / 2) with h | h
    · exact ⟨1 / 2, by norm_num, by have := hp.2.1; linarith, by linarith⟩
    · exact ⟨-1 / 2, by norm_num, by linarith, by have := hp.2.2; linarith⟩
  refine ⟨p + ![0, 0, c] - p, mem_tangentConeAt_of_segment_subset ?_, ?_⟩
  swap
  · show p 2 + c - p 2 ≠ 0
    rwa [add_sub_cancel_left]
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have h0 : (a • p + b • (p + ![0, 0, c])) 0 = p 0 := by
    show a * p 0 + b * (p 0 + 0) = p 0
    rw [add_zero, ← add_mul, hab, one_mul]
  have h1 : (a • p + b • (p + ![0, 0, c])) 1 = p 1 := by
    show a * p 1 + b * (p 1 + 0) = p 1
    rw [add_zero, ← add_mul, hab, one_mul]
  refine ⟨by rw [h0, h1]; exact hp.1, ?_⟩
  exact (convex_Icc (0 : ℝ) 1) hp.2 hc ha hb hab

/-- A product with `[0, 1]` has no point at which the time is critical. -/
theorem timeCritical_prism (S : Set (Fin 2 → ℝ)) : timeCritical (prism S (Icc 0 1)) = ∅ :=
  eq_empty_of_forall_notMem fun _ hp =>
    let ⟨v, hv, h⟩ := exists_vertical_mem_tangentConeAt_prism hp.1
    h (hp.2 v hv)

/-- A product with `[0, 1]` is transverse to the two ends of the prism. -/
theorem not_tangentConeAt_prism_subset_ends {S : Set (Fin 2 → ℝ)} {p : Fin 3 → ℝ}
    (hp : p ∈ prism S (Icc 0 1) ∩ prism univ {0, 1}) :
    ¬ tangentConeAt ℝ (prism S (Icc 0 1)) p ⊆ tangentConeAt ℝ (prism univ {0, 1}) p := by
  intro h
  obtain ⟨v, hv, hv2⟩ := exists_vertical_mem_tangentConeAt_prism hp.1
  refine hv2 (tangentConeAt_subset_ker
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) ?_ (h hv))
  have hU : {y : Fin 3 → ℝ | |y 2 - p 2| < 1} ∈ 𝓝 p :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  refine eventually_nhdsWithin_iff.2 (Filter.mem_of_superset hU fun y hy hyT => ?_)
  have hy1 : |y 2 - p 2| < 1 := hy
  show y 2 = p 2
  rcases hyT.2 with h | h <;> rcases hp.2.2 with h' | h' <;> rw [h, h'] at hy1 ⊢ <;>
    norm_num at hy1

theorem prism_diff (S S' : Set (Fin 2 → ℝ)) (T : Set ℝ) :
    prism S T \ prism S' T = prism (S \ S') T := by
  ext q
  exact ⟨fun h => ⟨⟨h.1.1, fun h' => h.2 ⟨h', h.1.2⟩⟩, h.1.2⟩,
    fun h => ⟨⟨h.1.1, h.2⟩, fun h' => h.1.2 h'.1⟩⟩

theorem prism_inter (S S' : Set (Fin 2 → ℝ)) (T : Set ℝ) :
    prism S T ∩ prism S' T = prism (S ∩ S') T := by
  ext q
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, h.2⟩⟩

theorem prism_eq_image (S : Set (Fin 2 → ℝ)) (T : Set ℝ) :
    prism S T = (fun z : (Fin 2 → ℝ) × ℝ => ![z.1 0, z.1 1, z.2]) '' S ×ˢ T := by
  ext q
  constructor
  · exact fun hq => ⟨(![q 0, q 1], q 2), hq, by ext i; fin_cases i <;> rfl⟩
  · rintro ⟨⟨y, t⟩, hz, rfl⟩
    refine ⟨?_, hz.2⟩
    have : (![![y 0, y 1, t] 0, ![y 0, y 1, t] 1] : Fin 2 → ℝ) = y := by
      ext i; fin_cases i <;> rfl
    exact this ▸ hz.1

theorem continuous_prism :
    Continuous fun z : (Fin 2 → ℝ) × ℝ => (![z.1 0, z.1 1, z.2] : Fin 3 → ℝ) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact ((continuous_apply 0).comp continuous_fst : Continuous fun z : (Fin 2 → ℝ) × ℝ => z.1 0)
  · exact ((continuous_apply 1).comp continuous_fst : Continuous fun z : (Fin 2 → ℝ) × ℝ => z.1 1)
  · exact continuous_snd

theorem isCompact_prism {S : Set (Fin 2 → ℝ)} {T : Set ℝ} (hS : IsCompact S) (hT : IsCompact T) :
    IsCompact (prism S T) := by
  rw [prism_eq_image]
  exact (hS.prod hT).image continuous_prism

/-- A chambering graph times `[0, 1]` is a chambering foam, for every spatial graphic that is
the product of the planar graphic with `[0, 1]`, when the latter has no special points and its
curves do not cross. -/
theorem exists_chamberingFoam_prism {X : Set (Fin 2 → ℝ)} {Ψ : Graphic2D X} (Γ : ChamberingGraph Ψ)
    (hmorse : Ψ.morse = ∅) (hcusp : Ψ.cusp = ∅) (Φ : Graphic3D X) [IsEmpty Φ.Arc]
    (hpoint : Φ.point = ∅) (e : Φ.Sheet ≃ Ψ.Curve)
    (he : ∀ σ, Φ.sheet σ = prism (Ψ.curve (e σ)) (Icc 0 1))
    (hbranch : ∀ p g g', IsLocalBranchAt Φ.sheet p g → IsLocalBranchAt Φ.sheet p g' →
      fderiv ℝ g (p 1, p 2) = fderiv ℝ g' (p 1, p 2)) :
    ∃ F : ChamberingFoam Φ, F.skeleton 0 = ∅ ∧
      ∀ j, F.skeleton (j + 1) = prism (Γ.skeleton j) (Icc 0 1) := by
  let s : ℕ → Set (Fin 3 → ℝ) := fun j => Nat.casesOn j ∅ fun i => prism (Γ.skeleton i) (Icc 0 1)
  have hs0 : s 0 = ∅ := rfl
  have hs : ∀ j, s (j + 1) = prism (Γ.skeleton j) (Icc 0 1) := fun _ => rfl
  have hempty : prism (∅ : Set (Fin 2 → ℝ)) (Icc 0 1) = ∅ :=
    eq_empty_of_forall_notMem fun _ hq => hq.1
  have hsheets : (⋃ σ, Φ.sheet σ) = prism (⋃ c, Ψ.curve c) (Icc 0 1) := by
    ext q
    simp only [mem_iUnion, he]
    exact ⟨fun ⟨σ, h⟩ => ⟨mem_iUnion.2 ⟨e σ, h.1⟩, h.2⟩, fun ⟨h, h'⟩ =>
      let ⟨c, hc⟩ := mem_iUnion.1 h
      ⟨e.symm c, by rw [e.apply_symm_apply]; exact ⟨hc, h'⟩⟩⟩
  have harcs : (⋃ a, Φ.arc a) = ∅ := iUnion_of_empty _
  have hjets : multijetEvents Φ.sheet Φ.arc = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    rcases hp with ⟨g, hg, hpw⟩ | ⟨_, a, -⟩ | ⟨g, g', hg, hg', hne, -⟩
    · exact hpw (show (0 : Fin 3) ≠ 1 by decide) (hbranch p _ _ (hg 0) (hg 1))
    · exact isEmptyElim a
    · exact hne (hbranch p _ _ hg hg')
  have hπ : Continuous fun q : Fin 3 → ℝ => (![q 0, q 1] : Fin 2 → ℝ) := by fun_prop
  have hslice : ∀ (y : Fin 2 → ℝ) (t : ℝ), (![![y 0, y 1, t] 0, ![y 0, y 1, t] 1] : Fin 2 → ℝ) =
      y := fun y t => by ext i; fin_cases i <;> rfl
  have hs1 : s 1 = prism (Γ.skeleton 0) (Icc 0 1) := rfl
  have hs2 : s 2 = prism (Γ.skeleton 1) (Icc 0 1) := rfl
  have hvertex : ∀ σ, s 1 ∩ Φ.sheet σ = ∅ := fun σ => by
    rw [hs1, he, prism_inter, (Γ.disjoint_vertex.mono_right (subset_union_left.trans'
      (subset_union_left.trans' (subset_iUnion Ψ.curve (e σ))))).inter_eq, hempty]
  have hside : ComplementaryLemmas.foamSideEvents X s = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    rcases hp with hp | ⟨hp, hpt⟩
    · rw [hs1] at hp
      exact Γ.disjoint_vertex_frontier.le_bot ⟨hp.1.1, hp.2.1⟩
    · rw [hs2, hs1, prism_diff] at hp hpt
      refine Γ.transverse_frontier ![p 0, p 1] ⟨hp.1.1, hp.2.1⟩ fun w hw => ?_
      exact (mem_tangentConeAt_prism_iff (mem_univ _)).1
        (hpt _ ((mem_tangentConeAt_prism_iff hp.1.2).2 hw) rfl)
  have hevents : chamberingEvents Φ s = ∅ := by
    have h1 : timeCritical (s 1 \ s 0) = ∅ := by
      rw [hs0, sdiff_empty, hs1, timeCritical_prism]
    have h2 : ∀ σ, timeCritical ((s 2 \ s 1) ∩ Φ.sheet σ) = ∅ := fun σ => by
      rw [hs2, hs1, he, prism_diff, prism_inter, timeCritical_prism]
    have h3 : ∀ σ, s 2 ∩ Φ.sheet σ ∩ {p | ∃ g g', IsLocalBranchAt Φ.sheet p g ∧
        IsLocalBranchAt Φ.sheet p g' ∧
        fderiv ℝ g (p 1, p 2) ≠ fderiv ℝ g' (p 1, p 2)} = ∅ := fun σ =>
      eq_empty_of_forall_notMem fun p ⟨_, g, g', hg, hg', hne⟩ => hne (hbranch p g g' hg hg')
    have h4 : ∀ σ, (⋃ (σ') (_ : σ ≠ σ'), s 2 ∩ Φ.sheet σ ∩ Φ.sheet σ') = ∅ := fun σ =>
      iUnion_eq_empty.2 fun σ' => iUnion_eq_empty.2 fun hσ => by
        rw [hs2, he, he, inter_assoc, prism_inter, prism_inter,
          (Γ.disjoint_crossing _ _ (e.injective.ne hσ)).inter_eq, hempty]
    unfold chamberingEvents
    rw [hpoint, hjets, harcs, h1, hside]
    simp only [hs0, h2, hvertex, h3, h4, inter_empty, union_empty, Finset.coe_empty,
      iUnion_empty]
  refine ⟨{
    skeleton := s
    monotone_skeleton := ?_
    skeleton_add_two := fun j => ?_
    subset := ?_
    locallyConical := fun x hx => ?_
    disjoint_vertex := empty_disjoint _
    disjoint_edge := ?_
    disjoint_face := ?_
    disjoint_crossing := fun p _ g g' => hbranch p g g'
    transverse_edge := fun σ p hp => ((hvertex σ).subset ⟨hp.1.1, hp.2⟩).elim
    transverse_arc := isEmptyElim
    transverse_sheet := fun σ p hp => ?_
    edge_isLocalGraph := fun p hp => ?_
    face_isLocalGraph := fun p hp => ?_
    disjoint_vertex_boundary := empty_disjoint _
    transverse_edge_side := fun p hp =>
      (Γ.disjoint_vertex_frontier.le_bot ⟨hp.1.1.1, hp.2.1⟩).elim
    transverse_edge_end := fun p hp => ?_
    transverse_face_side := fun p hp => ?_
    transverse_face_end := fun p hp => ?_
    foamSideEvents_subset := hside.subset.trans (empty_subset _)
    locallyFinite_events := fun x =>
      ⟨univ, univ_mem, by rw [hevents, empty_inter]; exact finite_empty⟩
    slice := fun t ht _ => ⟨Ψ, ?_, ?_, Γ, fun j => ?_⟩
    ck4 := fun p hp => (Stratified.LocalModel.mem_skeleton_zero_of_isModelAt_cone hp).elim
    cp := fun p hp => (Stratified.LocalModel.mem_skeleton_zero_of_isModelAt_cone hp).elim
    isCompact_skeleton := fun j => ?_ }, hs0, hs⟩
  · refine monotone_nat_of_le_succ fun j => ?_
    rcases j with _ | j
    · exact empty_subset _
    · exact fun q hq => ⟨Γ.monotone_skeleton j.le_succ hq.1, hq.2⟩
  · rw [hs, hs2, Γ.skeleton_succ]
  · exact fun q hq => ⟨Γ.subset hq.1, hq.2⟩
  · obtain ⟨M, hM, hx'⟩ := Γ.locallyConical ![x 0, x 1] ⟨hx.1.1, hx.2.1⟩
    refine ⟨Stratified.LocalModel.prodReal M, Or.inr (Or.inl ⟨M, ?_, rfl⟩),
      hx'.prodReal hs0 (fun j q => Iff.rfl) hx.2.2⟩
    rcases hM with rfl | hM
    · exact Or.inl rfl
    · exact hM
  · rw [harcs, hjets, hpoint]; simp
  · rw [hjets, hpoint]; simp
  · rw [hs2, hs1, he, prism_diff] at hp ⊢
    refine fun h => Γ.transverse (e σ) ![p 0, p 1] ⟨hp.1.1, hp.2.1⟩ (Set.ext fun w => ?_)
    rw [← mem_tangentConeAt_prism_iff hp.1.2, h, mem_tangentConeAt_prism_iff hp.1.2]
  · rw [hs0, sdiff_empty, hs1] at hp ⊢
    obtain ⟨V, hV, hVp⟩ := Γ.exists_isOpen_inter_skeleton_zero_eq hp.1
    have hpV : (![p 0, p 1] : Fin 2 → ℝ) ∈ V := (hVp.symm.subset rfl).1
    refine ⟨2, by decide, fun t => ![p 0, p 1, t], ?_, fun t => rfl, _,
      hπ.continuousAt.preimage_mem_nhds (hV.mem_nhds hpV), ?_⟩
    · exact contDiffAt_pi.2 fun i => by
        fin_cases i
        exacts [contDiffAt_const, contDiffAt_const, contDiffAt_id]
    · ext q
      constructor
      · rintro ⟨hq, hqV⟩
        have hqp : (![q 0, q 1] : Fin 2 → ℝ) = ![p 0, p 1] := hVp.subset ⟨hqV, hq.1⟩
        refine ⟨⟨?_, hqV⟩, Γ.subset (Γ.monotone_skeleton zero_le_one hq.1), hq.2⟩
        have h0 : q 0 = p 0 := congrFun hqp 0
        have h1 : q 1 = p 1 := congrFun hqp 1
        show q = ![p 0, p 1, q 2]
        rw [← h0, ← h1]
        ext i; fin_cases i <;> rfl
      · rintro ⟨⟨hq, hqV⟩, hqX⟩
        have hq' : q = ![p 0, p 1, q 2] := hq
        refine ⟨⟨?_, hqX.2⟩, hqV⟩
        rw [hq']
        exact hp.1
  · rw [hs2, hs1, prism_diff] at hp ⊢
    obtain ⟨g, hg, U, hU, hUg⟩ := Γ.edge_isLocalGraph ![p 0, p 1] hp.1
    refine ⟨fun b => g b.1, hg.comp (p 1, p 2) contDiffAt_fst, _,
      hπ.continuousAt.preimage_mem_nhds hU, ?_⟩
    ext q
    have h := Set.ext_iff.1 hUg ![q 0, q 1]
    constructor
    · rintro ⟨hq, hqU⟩
      obtain ⟨⟨hqg, -⟩, hqX⟩ := h.1 ⟨hq.1, hqU⟩
      exact ⟨⟨hqg, hqU⟩, hqX, hq.2⟩
    · rintro ⟨⟨hqg, hqU⟩, hqX⟩
      exact ⟨⟨(h.2 ⟨⟨hqg, hqU⟩, hqX.1⟩).1, hqX.2⟩, hqU⟩
  · rw [hs0, sdiff_empty, hs1] at hp ⊢
    exact not_tangentConeAt_prism_subset_ends hp
  · rw [hs2, hs1, prism_diff] at hp ⊢
    refine fun h => Γ.transverse_frontier ![p 0, p 1] ⟨hp.1.1, hp.2.1⟩ fun w hw => ?_
    exact (mem_tangentConeAt_prism_iff (mem_univ _)).1
      (h ((mem_tangentConeAt_prism_iff hp.1.2).2 hw))
  · rw [hs2, hs1, prism_diff] at hp ⊢
    exact not_tangentConeAt_prism_subset_ends hp
  · rw [hsheets]
    ext y
    exact ⟨fun h => ⟨by rwa [hslice], ht⟩, fun h => by rw [← hslice y t]; exact h.1⟩
  · rw [hmorse, hcusp, harcs]; simp
  · ext y
    exact ⟨fun h => ⟨by rwa [hslice], ht⟩, fun h => by rw [← hslice y t]; exact h.1⟩
  · rcases j with _ | j
    · exact isCompact_empty
    · exact isCompact_prism (Γ.isCompact_skeleton j) isCompact_Icc

theorem isPreconnected_prism {S : Set (Fin 2 → ℝ)} {T : Set ℝ} (hS : IsPreconnected S)
    (hT : IsPreconnected T) : IsPreconnected (prism S T) := by
  rw [prism_eq_image]
  exact (hS.prod hT).image _ continuous_prism.continuousOn

/-- The component of a point in a product with `[0, 1]` is the product of a component. -/
theorem connectedComponentIn_prism (K : Set (Fin 2 → ℝ)) {p : Fin 3 → ℝ}
    (hp : p ∈ prism K (Icc 0 1)) :
    connectedComponentIn (prism K (Icc 0 1)) p =
      prism (connectedComponentIn K ![p 0, p 1]) (Icc 0 1) := by
  have hπ : Continuous fun q : Fin 3 → ℝ => (![q 0, q 1] : Fin 2 → ℝ) := by fun_prop
  refine Subset.antisymm (fun q hq => ⟨?_, (connectedComponentIn_subset _ _ hq).2⟩) ?_
  · refine ((isPreconnected_connectedComponentIn (x := p) (F := prism K (Icc 0 1))).image _
      hπ.continuousOn).subset_connectedComponentIn ⟨p, mem_connectedComponentIn hp, rfl⟩ ?_
      ⟨q, hq, rfl⟩
    rintro _ ⟨r, hr, rfl⟩
    exact (connectedComponentIn_subset _ _ hr).1
  · exact (isPreconnected_prism isPreconnected_connectedComponentIn
      isPreconnected_Icc).subset_connectedComponentIn ⟨mem_connectedComponentIn hp.1, hp.2⟩
      fun q hq => ⟨connectedComponentIn_subset _ _ hq.1, hq.2⟩

/-- The chambers of the product of a chambering graph and a planar graphic with `[0, 1]` are the
products of the chambers of the graph. -/
theorem chambers_eq_image_prism {X : Set (Fin 2 → ℝ)} {Ψ : Graphic2D X} (Γ : ChamberingGraph Ψ)
    (hmorse : Ψ.morse = ∅) (hcusp : Ψ.cusp = ∅) {Φ : Graphic3D X} [IsEmpty Φ.Arc]
    (hpoint : Φ.point = ∅)
    (hsheet : (⋃ σ, Φ.sheet σ) = prism (⋃ c, Ψ.curve c) (Icc 0 1)) (F : ChamberingFoam Φ)
    (hF : F.skeleton 2 = prism (Γ.skeleton 1) (Icc 0 1)) :
    F.chambers = (fun C => prism C (Icc 0 1)) '' Γ.chambers := by
  have hK : prism X (Icc 0 1) \ (F.skeleton 2 ∪ (⋃ σ, Φ.sheet σ) ∪ (⋃ a, Φ.arc a) ∪ ↑Φ.point) =
      prism (X \ (Γ.skeleton 1 ∪ (⋃ c, Ψ.curve c) ∪ ↑Ψ.morse ∪ ↑Ψ.cusp)) (Icc 0 1) := by
    have harcs : (⋃ a, Φ.arc a) = ∅ := iUnion_of_empty _
    rw [hF, hsheet, harcs, hpoint, hmorse, hcusp, ← prism_diff]
    simp only [Finset.coe_empty, union_empty]
    congr 1
    ext q
    exact ⟨fun h => h.elim (fun h => ⟨Or.inl h.1, h.2⟩) fun h => ⟨Or.inr h.1, h.2⟩,
      fun h => h.1.elim (fun h' => Or.inl ⟨h', h.2⟩) fun h' => Or.inr ⟨h', h.2⟩⟩
  unfold ChamberingFoam.chambers ChamberingGraph.chambers
  simp only [hK]
  ext C
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨_, hp.1, rfl⟩, (connectedComponentIn_prism _ hp).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hy' : (![![y 0, y 1, 0] 0, ![y 0, y 1, 0] 1] : Fin 2 → ℝ) = y := by
      ext i; fin_cases i <;> rfl
    have hp : (![y 0, y 1, 0] : Fin 3 → ℝ) ∈
        prism (X \ (Γ.skeleton 1 ∪ (⋃ c, Ψ.curve c) ∪ ↑Ψ.morse ∪ ↑Ψ.cusp)) (Icc 0 1) :=
      ⟨hy'.symm ▸ hy, left_mem_Icc.2 zero_le_one⟩
    exact ⟨_, hp, (connectedComponentIn_prism _ hp).trans (by rw [hy'])⟩

end GenericMap
