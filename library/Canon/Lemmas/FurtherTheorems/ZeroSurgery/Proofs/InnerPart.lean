/-
A compact surface with corners deforms into its inner parts.
-/
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# The inner parts of a surface with corners

Let a compact surface in a three-manifold be the part of a level on which two functions are not
negative, transversal to both and to their corners.  A third function that vanishes on the surface
where one of the two does and whose small levels are transversal to the surface rounds its corners:
the part above a small level is homotopy equivalent to the surface, component by component.

## Main results

* `FurtherTheorems.ZeroSurgery.eventually_component_innerPart`
-/

noncomputable section

open Set Function Topology Filter Canon
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

/-- Two nested sets, the outer one deformed into the inner one, are homotopy equivalent if the inner
one is deformed into points that the first deformation does not move. -/
private theorem nonempty_homotopyEquiv_of_nested {X : Type*} [TopologicalSpace X] {C D : Set X}
    (hCD : C ⊆ D) {r : C(C, C)} (hr : r.Homotopic (ContinuousMap.id C)) {s : C(D, D)}
    (hs : s.Homotopic (ContinuousMap.id D)) (hsC : ∀ x, (s x : X) ∈ C)
    (hsr : ∀ x, (s ⟨r x, hCD (r x).2⟩ : X) = r x) : Nonempty (ContinuousMap.HomotopyEquiv C D) := by
  let ι : C(C, D) := ⟨inclusion hCD, continuous_inclusion hCD⟩
  let s' : C(D, C) :=
    ⟨fun x => ⟨s x, hsC x⟩, (continuous_subtype_val.comp s.continuous).subtype_mk hsC⟩
  refine ⟨ι, s', ?_, hs⟩
  have h1 : ((s'.comp ι).comp (ContinuousMap.id C)).Homotopic ((s'.comp ι).comp r) :=
    (ContinuousMap.Homotopic.refl _).comp hr.symm
  have h2 : (s'.comp ι).comp r = r := ContinuousMap.ext fun x => Subtype.ext (hsr x)
  rw [h2, ContinuousMap.comp_id] at h1
  exact h1.trans hr

/-- A map followed by a deformation of its target is homotopic to it. -/
private theorem exists_homotopic_deformed {X : Type*} [TopologicalSpace X] {A B : Set X}
    (g : C(A, B)) {Γ : ℝ × X → X} (hΓ : Continuous Γ) (h0 : ∀ x, Γ (0, (g x : X)) = g x)
    (hB : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, Γ (t, (g x : X)) ∈ B) :
    ∃ g' : C(A, B), g'.Homotopic g ∧ ∀ x, (g' x : X) = Γ (1, (g x : X)) := by
  have hc : Continuous fun q : unitInterval × A => Γ ((q.1 : ℝ), (g q.2 : X)) :=
    hΓ.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (g.continuous.comp continuous_snd)))
  exact ⟨⟨fun x => ⟨Γ (1, (g x : X)), hB x 1 ⟨zero_le_one, le_rfl⟩⟩,
    (hc.comp (Continuous.prodMk_right (1 : unitInterval))).subtype_mk _⟩,
    ⟨ContinuousMap.Homotopy.symm
      { toFun := fun q => ⟨Γ ((q.1 : ℝ), (g q.2 : X)), hB q.2 q.1 q.1.2⟩
        continuous_toFun := hc.subtype_mk _
        map_zero_left := fun x => Subtype.ext (h0 x)
        map_one_left := fun x => rfl }⟩, fun x => rfl⟩

/-- A deformation within a set keeps to the component. -/
private theorem mem_component_of_deformation {X : Type*} [TopologicalSpace X] {A : Set X}
    {Γ : ℝ × X → X} (hΓ : Continuous Γ) {y : X} (h0 : Γ (0, y) = y)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, Γ (t, y) ∈ A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Γ (t, y) ∈ connectedComponentIn A y := by
  have hI := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image (fun t => Γ (t, y))
    (hΓ.comp (Continuous.prodMk_left y)).continuousOn
  exact hI.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩ (image_subset_iff.2 hA)
    ⟨t, ht, rfl⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {Z O : Set N} {p q f G : N → ℝ}

/-- A differential that is onto at the zeros of a function on a compact set is onto where the
function is small. -/
private theorem exists_pos_forall_surjective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hZ : IsCompact Z) {F : N → V} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ F)
    {u : N → ℝ} (hu : Continuous u) (hu0 : ∀ x ∈ Z, 0 ≤ u x)
    (h : ∀ x ∈ Z, u x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) F x)) :
    ∃ μ > (0 : ℝ), ∀ x ∈ Z, u x < μ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) F x) := by
  set S := {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) F x)}
  have hS : IsOpen S := isOpen_iff_mem_nhds.2 fun x hx => eventually_surjective_mfderiv hF hx
  obtain ⟨r, hr, hrS⟩ := (hZ.diff hS).exists_forall_le' (a := (0 : ℝ)) hu.continuousOn
    fun x hx => (hu0 x hx.1).lt_of_ne' fun h0 => hx.2 (h x hx.1 h0)
  exact ⟨r, hr, fun x hx hxr => by_contra fun hn => (hrS x ⟨hx, hn⟩).not_gt hxr⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- Two triple functions have onto differentials together if one is a rearrangement of the other, up
to a constant. -/
private theorem surjective_mfderiv_rearrange {x : N} (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ p)
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) (c : ℝ)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((p y, G y), q y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((q y, G y), p y - c)) x) := by
  have hF := ((hp.prodMk_space hG).prodMk_space hq).mdifferentiableAt (x := x) (by simp)
  let L : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
  have hL : Surjective L := fun w => ⟨((w.2, w.1.2), w.1.1), rfl⟩
  have h2 := (L.hasFDerivAt.hasMFDerivAt.comp x hF.hasMFDerivAt).sub
    (hasMFDerivAt_const (I := 𝓡 3) (((0, 0), c) : (ℝ × ℝ) × ℝ) x)
  have h3 : (fun y => ((q y, G y), p y - c)) =
      (L ∘ fun y => ((p y, G y), q y)) - fun _ => ((0, 0), c) :=
    funext fun y => by simp [L]
  rw [h3, h2.mfderiv]
  intro w
  obtain ⟨u, hu⟩ := hL w
  obtain ⟨v, hv⟩ := h u
  exact ⟨v, (sub_zero _).trans ((congrArg L hv).trans hu)⟩

variable [T2Space N]

/-- **Rounding the corners of a surface.**  What a small level of the third function leaves of a
component is connected and homotopy equivalent to it. -/
theorem eventually_component_innerPart (hZ : IsCompact Z) (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ p)
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hO : IsOpen O) (hZO : Z ⊆ O)
    (hZG : ∀ y ∈ O, y ∈ Z ↔ 0 ≤ p y ∧ 0 ≤ q y ∧ G y = 0)
    (hpG : ∀ x ∈ Z, p x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (p y, G y)) x))
    (hqG : ∀ x ∈ Z, q x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (q y, G y)) x))
    (hpq : ∀ x ∈ Z, p x = 0 → q x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((p y, G y), q y)) x))
    (hf0 : ∀ x ∈ Z, 0 ≤ f x ∧ (f x = 0 ↔ p x = 0 ∨ q x = 0))
    (hfG : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Z, f x = ε →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, G y)) x)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Z, ε ≤ f x →
      connectedComponentIn (Z ∩ {y | ε ≤ f y}) x = connectedComponentIn Z x ∩ {y | ε ≤ f y} ∧
      Nonempty (ContinuousMap.HomotopyEquiv ↥(connectedComponentIn Z x ∩ {y | ε ≤ f y})
        ↥(connectedComponentIn Z x)) := by
  have cp := hp.continuous
  have cq := hq.continuous
  have cf := hf.continuous
  have hZc := hZ.isClosed
  have hpos : ∀ x ∈ Z, 0 < f x ↔ 0 < p x ∧ 0 < q x := fun x hx => by
    obtain ⟨h1, h2, -⟩ := (hZG x (hZO hx)).1 hx
    rw [(hf0 x hx).1.lt_iff_ne', h1.lt_iff_ne', h2.lt_iff_ne', Ne, (hf0 x hx).2, not_or]
  obtain ⟨ε₀, hε₀, hreg⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hfG
  replace hε₀ : 0 < ε₀ := hε₀
  -- one bound below which the differentials are onto and above which the inner part lies
  have hA := hZ.inter_right (isClosed_le continuous_const cf : IsClosed {y | ε₀ ≤ f y})
  obtain ⟨r₁, hr₁, hpA⟩ := hA.exists_forall_le' (a := (0 : ℝ)) cp.continuousOn
    fun y hy => ((hpos y hy.1).1 (hε₀.trans_le hy.2)).1
  obtain ⟨r₂, hr₂, hqA⟩ := hA.exists_forall_le' (a := (0 : ℝ)) cq.continuousOn
    fun y hy => ((hpos y hy.1).1 (hε₀.trans_le hy.2)).2
  obtain ⟨r₃, hr₃, hpr⟩ := exists_pos_forall_surjective hZ (hp.prodMk_space hG) cp
    (fun y hy => ((hZG y (hZO hy)).1 hy).1) hpG
  obtain ⟨r₄, hr₄, hqr⟩ := exists_pos_forall_surjective hZ (hq.prodMk_space hG) cq
    (fun y hy => ((hZG y (hZO hy)).1 hy).2.1) hqG
  obtain ⟨r₅, hr₅, hpqr⟩ := exists_pos_forall_surjective hZ
    ((hp.prodMk_space hG).prodMk_space hq) (cp.max cq)
    (fun y hy => le_max_of_le_left ((hZG y (hZO hy)).1 hy).1) fun y hy h => by
      obtain ⟨h1, h2, -⟩ := (hZG y (hZO hy)).1 hy
      exact hpq y hy (h1.antisymm' ((le_max_left _ _).trans_eq h))
        (h2.antisymm' ((le_max_right _ _).trans_eq h))
  obtain ⟨m, hm, hmlt⟩ := exists_between
    (lt_min (lt_min hr₁ hr₂) (lt_min hr₃ (lt_min hr₄ hr₅)))
  simp only [lt_min_iff] at hmlt
  obtain ⟨⟨hm₁, hm₂⟩, hm₃, hm₄, hm₅⟩ := hmlt
  have hsub : ∀ {u : N → ℝ} {S : Set N}, IsCompact S → Continuous u →
      IsCompact (S ∩ u ⁻¹' Icc 0 m) := fun hS hu => hS.inter_right (isClosed_Icc.preimage hu)
  -- raise the first function, then the second
  obtain ⟨Γ, hΓ, hΓ0, hΓfix, hΓZ, hΓ1, -⟩ := exists_halfLevelRetraction (a := 0) (b := m) hp hG hq
    hZc hO (fun y hy => hZO hy.1) (fun y hy h0 _ => (hZG y hy).trans (and_iff_right h0))
    (hsub hZ cp) (fun y hy => hpr y hy.1 (hy.2.2.trans_lt hm₃)) fun y hy h0 =>
      hpqr y hy.1 (max_lt (hy.2.2.trans_lt hm₅) (h0.trans_lt hr₅))
  set Z' := Z ∩ {y | m ≤ p y}
  have hZ' : IsCompact Z' := hZ.inter_right (isClosed_le continuous_const cp)
  obtain ⟨Δ, hΔ, hΔ0, hΔfix, hΔZ, hΔ1, -⟩ := exists_halfLevelRetraction (a := 0) (b := m) hq hG
    (hp.sub (contMDiff_const (c := m))) hZ'.isClosed hO (fun y hy => hZO hy.1.1)
    (fun y hy h0 _ => by
      show y ∈ Z ∧ m ≤ p y ↔ 0 ≤ p y - m ∧ G y = 0
      rw [hZG y hy, sub_nonneg]
      exact ⟨fun h => ⟨h.2, h.1.2.2⟩, fun h => ⟨⟨hm.le.trans h.1, h0, h.2⟩, h.1⟩⟩)
    (hsub hZ' cq) (fun y hy => hqr y hy.1.1 (hy.2.2.trans_lt hm₄)) fun y hy h0 =>
      surjective_mfderiv_rearrange hp hq hG m (hpqr y hy.1.1
        (max_lt ((sub_eq_zero.1 h0).trans_lt hm₅) (hy.2.2.trans_lt hm₅)))
  -- the inner part is above a small level of the third function
  obtain ⟨r, hr, hfr⟩ := (hZ'.inter_right (isClosed_le continuous_const cq :
    IsClosed {y | m ≤ q y})).exists_forall_le' (a := (0 : ℝ)) cf.continuousOn
      fun y hy => (hpos y hy.1.1).2 ⟨hm.trans_le hy.1.2, hm.trans_le hy.2⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀ hr)] with ε ⟨hε, hεlt⟩ x hx hxε
  obtain ⟨hεε₀, hεr⟩ := lt_min_iff.1 hεlt
  obtain ⟨Λ, hΛ, hΛ0, hΛfix, hΛZ, hΛ1, -⟩ := exists_levelRetraction (a := ε) (b := ε₀) hf hG hZc
    ((hO.inter (isOpen_lt continuous_const cp)).inter (isOpen_lt continuous_const cq))
    (fun y hy => by
      obtain ⟨h1, h2⟩ := (hpos y hy.1).1 (hε.trans_le hy.2.1)
      exact ⟨⟨hZO hy.1, h1⟩, h2⟩)
    (fun y hy _ _ => by
      rw [hZG y hy.1.1]
      exact ⟨fun h => h.2.2, fun h => ⟨hy.1.2.le, hy.2.le, h⟩⟩)
    (hZ.inter_right (isClosed_Icc.preimage cf))
    fun y hy => hreg ⟨hε.trans_le hy.2.1, hy.2.2⟩ y hy.1 rfl
  set K := connectedComponentIn Z x
  have hKZ : K ⊆ Z := connectedComponentIn_subset _ _
  have hxK : x ∈ K := mem_connectedComponentIn hx
  have hK : ∀ {y}, y ∈ K → connectedComponentIn Z y = K :=
    fun hy => (connectedComponentIn_eq hy).symm
  set C := K ∩ {y | ε ≤ f y}
  have hΛC : ∀ y ∈ C, ∀ t ∈ Icc (0 : ℝ) 1, Λ (t, y) ∈ C := fun y hy t ht =>
    ⟨(hK hy.1).subset (mem_component_of_deformation hΛ (hΛ0 y)
      (fun t ht => (hΛZ y (hKZ hy.1) hy.2 t ht).1) ht),
      le_trans (show ε ≤ f y from hy.2) (hΛZ y (hKZ hy.1) hy.2 t ht).2⟩
  obtain ⟨ρ, hρ, hρv⟩ := exists_homotopic_deformed (ContinuousMap.id C) hΛ (fun y => hΛ0 y)
    fun y => hΛC y y.2
  have h0 : ∀ y ∈ Z, 0 ≤ p y ∧ 0 ≤ q y := fun y hy =>
    ⟨((hZG y (hZO hy)).1 hy).1, ((hZG y (hZO hy)).1 hy).2.1⟩
  obtain ⟨σ, hσ, hσv⟩ := exists_homotopic_deformed (ContinuousMap.id K) hΓ (fun y => hΓ0 y)
    fun y t ht => (hK y.2).subset (mem_component_of_deformation hΓ (hΓ0 y)
      (fun t ht => (hΓZ y (hKZ y.2) (h0 y (hKZ y.2)).1 t ht).1) ht)
  have hσZ : ∀ y, (σ y : N) ∈ Z' := fun y => ⟨hKZ (σ y).2, by
    show m ≤ p (σ y)
    rw [hσv]
    exact hΓ1 y (hKZ y.2) (h0 y (hKZ y.2)).1⟩
  have hΔσ : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, Δ (t, (σ y : N)) ∈ Z' := fun y t ht =>
    (hΔZ _ (hσZ y) (h0 _ (hσZ y).1).2 t ht).1
  obtain ⟨τ, hτ, hτv⟩ := exists_homotopic_deformed σ hΔ (fun y => hΔ0 _) fun y t ht =>
    (hK (σ y).2).subset (connectedComponentIn_mono _ inter_subset_left
      (mem_component_of_deformation hΔ (hΔ0 _) (hΔσ y) ht))
  have hτC : ∀ y, (τ y : N) ∈ C := fun y => ⟨(τ y).2, by
    show ε ≤ f (τ y)
    rw [hτv]
    exact hεr.le.trans (hfr _ ⟨hΔσ y 1 ⟨zero_le_one, le_rfl⟩,
      hΔ1 _ (hσZ y) (h0 _ (hσZ y).1).2⟩)⟩
  have hτρ : ∀ y, (τ ⟨ρ y, (ρ y).2.1⟩ : N) = ρ y := fun y => by
    have hy : (ρ y : N) ∈ Z ∩ {y | ε₀ ≤ f y} := ⟨hKZ (ρ y).2.1, by
      show ε₀ ≤ f (ρ y)
      rw [hρv]
      exact hΛ1 y (hKZ y.2.1) y.2.2⟩
    rw [hτv, hσv]
    show Δ (1, Γ (1, (ρ y : N))) = ρ y
    rw [hΓfix _ (hm₁.le.trans (hpA _ hy)), hΔfix _ (hm₂.le.trans (hqA _ hy))]
  have hCc : IsPreconnected C := by
    set B := range fun y => (τ y : N)
    have hKc : PreconnectedSpace K :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
    have hB : IsPreconnected B := isPreconnected_range (continuous_subtype_val.comp τ.continuous)
    refine isPreconnected_of_forall (τ ⟨x, hxK⟩ : N) fun y hy => ?_
    have hI := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image (fun t => Λ (t, y))
      (hΛ.comp (Continuous.prodMk_left y)).continuousOn
    refine ⟨B ∪ (fun t => Λ (t, y)) '' Icc 0 1, union_subset (range_subset_iff.2 hτC)
      (image_subset_iff.2 (hΛC y hy)), .inl ⟨_, rfl⟩, .inr ⟨0, ⟨le_rfl, zero_le_one⟩, hΛ0 y⟩,
      hB.union (ρ ⟨y, hy⟩ : N) ⟨_, hτρ ⟨y, hy⟩⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, (hρv ⟨y, hy⟩).symm⟩ hI⟩
  exact ⟨subset_antisymm (subset_inter (connectedComponentIn_mono _ inter_subset_left)
    fun y hy => (connectedComponentIn_subset _ _ hy).2)
    (hCc.subset_connectedComponentIn ⟨hxK, hxε⟩ (inter_subset_inter_left _ hKZ)),
    nonempty_homotopyEquiv_of_nested inter_subset_left hρ (hτ.trans hσ) hτC hτρ⟩

end FurtherTheorems.ZeroSurgery

end
