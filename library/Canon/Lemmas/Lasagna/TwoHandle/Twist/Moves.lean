/-
Diagrams of sheets joined by moving sheets and fields.
-/
import Canon.Lemmas.Lasagna.SupportedIsotopy
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Fields
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Pieces
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# Moves of diagrams of sheets

A path of families of sheets in fixed coordinates, whose points and positive bases a supported
family carries along and whose fields stay nowhere tangent and constant on the edges, joins
isotopic diagrams.  In particular fields with equal angles at the edges give isotopic diagrams,
and so does a regular family of sheets.

## Main results

* `Lasagna.TwistModel.isIsotopicRel_of_motion`: the general statement.
* `Lasagna.TwistModel.isIsotopicRel_of_angle`: fields with equal angles at the edges.
* `Lasagna.TwistModel.isIsotopicRel_of_levelFamily`: regular families of one sheet.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

/-- A function is continuous on the image of a compact set if the composite is continuous on
it. -/
theorem continuousOn_image_of_isCompact {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Z] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) {g : Y → Z} (hg : ContinuousOn (g ∘ f) K) :
    ContinuousOn g (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  obtain ⟨D, hD, hDC⟩ := continuousOn_iff_isClosed.1 hg C hC
  refine ⟨f '' (D ∩ K), ((hK.inter_left hD).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨⟨x, hDC ▸ ⟨hy, hx⟩, rfl⟩, mem_image_of_mem f hx⟩
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨(hDC.ge hx).1, h⟩

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {J : Type} [Finite J] {k k' : (Fin m → ℕ) × (Fin m → ℕ)}

omit [Finite J] in
/-- A point of the boundary of a diagram of sheets lies on an edge. -/
theorem IsPieces.windowFun_eq_zero {P : J → Piece m}
    {D : Diagram (fun _ : Unit => cable T k) (cable T k')} (hD : IsPieces T P D)
    (hP : ∀ j, (P j).IsValid) {j : J} {q : Slice} (hq : q ∈ window (P j).fn)
    (h : sheetMap T (P j).idx (P j).dir (P j).coord (lift q) ∈ D.surface.boundary) :
    windowFun q = 0 := by
  rw [D.boundary_eq'] at h
  have hn : ‖sheetMap T (P j).idx (P j).dir (P j).coord (lift q)‖ = 1 ∨
      ‖sheetMap T (P j).idx (P j).dir (P j).coord (lift q)‖ = 1 / 2 := by
    rcases h with ⟨p, -, e⟩ | h
    · refine Or.inl ?_
      rw [← e]
      exact norm_eq_of_mem_sphere p
    · obtain ⟨-, ⟨u, rfl⟩, p, -, e⟩ := h
      refine Or.inr ?_
      rw [← e, show (D.ball u).sphereMap p = (1 / 2 : ℝ) • (p : EuclideanSpace ℝ (Fin 4)) from
        hD.1 _ (sphere_subset_closedBall p.2), norm_smul, norm_eq_of_mem_sphere, mul_one]
      norm_num
  rw [(hP j).norm_of_mem_window hq] at hn
  rcases hn with h | h
  · rw [windowFun, show ‖q.1‖ = 1 by linarith]
    norm_num
  · rw [windowFun, show ‖q.1‖ = 3 / 2 by linarith]
    norm_num

/-- **Moving sheets.** -/
theorem isIsotopicRel_of_motion {P : ℝ → J → Piece m} (hval : ∀ j, (P 0 j).IsValid)
    (htr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, IsTransverse (P s j).fn (P s j).field)
    (hchart : ∀ s j, (P s j).idx = (P 0 j).idx ∧ (P s j).dir = (P 0 j).dir ∧
      (P s j).coord = (P 0 j).coord)
    (hdis : Pairwise fun i j => Disjoint ((P 0 i).points T) ((P 0 j).points T))
    {D D' : Diagram (fun _ : Unit => cable T k) (cable T k')} (hD : IsPieces T (P 0) D)
    (hD' : IsPieces T (P 1) D') {O : Set (EuclideanSpace ℝ (Fin 4))}
    {Θ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hΘ : Manifold.IsSupportedFamily O Θ) (hO : O ⊆ {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1})
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, Θ s '' (P 0 j).points T = (P s j).points T)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j,
      Prod.map (tangentMap (𝓡 4) (𝓡 4) (Θ s)) (tangentMap (𝓡 4) (𝓡 4) (Θ s)) ''
        (P 0 j).frames T = (P s j).frames T)
    (hK : ∀ j, IsCompact {p : ℝ × Slice | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ window (P p.1 j).fn})
    (hN : ∀ j, ContinuousOn (fun p : ℝ × Slice => (P p.1 j).field p.2)
      {p : ℝ × Slice | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ window (P p.1 j).fn})
    (hedge : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ window (P s j).fn, windowFun q = 0 →
      (P s j).field q = (P 0 j).field q) :
    D.IsIsotopicRel D' := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  let ψ : J → ℂ × ℂ → EuclideanSpace ℝ (Fin 4) := fun j =>
    sheetMap T (P 0 j).idx (P 0 j).dir (P 0 j).coord
  have hψ : ∀ s j, sheetMap T (P s j).idx (P s j).dir (P s j).coord = ψ j := fun s j => by
    obtain ⟨a, b, c⟩ := hchart s j
    rw [a, b, c]
  have hdis' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ q ∈ window (P s i).fn, ∀ r ∈ window (P s j).fn,
      ψ i (lift q) = ψ j (lift r) → i = j ∧ q = r := by
    intro s hs i j q hq r hr e
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, lift_injective (injOn_sheetMap (hval i).dir_eq (hval i).injective_coord
        (lift_mem_radialDomain hq) (lift_mem_radialDomain hr) e)⟩
    · have m1 : ψ i (lift q) ∈ (P s i).points T := by
        rw [Piece.points, hψ]
        exact mem_image_of_mem _ (mem_image_of_mem _ hq)
      have m2 : ψ i (lift q) ∈ (P s j).points T := by
        rw [Piece.points, hψ, e]
        exact mem_image_of_mem _ (mem_image_of_mem _ hr)
      rw [← hc s hs] at m1 m2
      obtain ⟨x, hx, rfl'⟩ := m1
      obtain ⟨y, hy, e'⟩ := m2
      obtain rfl := (hΘ.bijective s).1 (e'.trans rfl'.symm)
      exact absurd hy (disjoint_left.1 (hdis hij) hx)
  let N : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun s x =>
    if h : ∃ p : J × Slice, p.2 ∈ window (P s p.1).fn ∧ ψ p.1 (lift p.2) = x then
      fderiv ℝ (ψ h.choose.1) (lift h.choose.2) ((P s h.choose.1).field h.choose.2) else 0
  have hNq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ q ∈ window (P s j).fn,
      N s (ψ j (lift q)) = fderiv ℝ (ψ j) (lift q) ((P s j).field q) := by
    intro s hs j q hq
    have hex : ∃ p : J × Slice, p.2 ∈ window (P s p.1).fn ∧ ψ p.1 (lift p.2) = ψ j (lift q) :=
      ⟨(j, q), hq, rfl⟩
    obtain ⟨h2, e⟩ := hex.choose_spec
    obtain ⟨ej, eq'⟩ := hdis' s hs _ _ _ h2 _ hq e
    simp only [N, dif_pos hex, ej, eq']
  have hfield : ∀ s j q, (P s j).fieldAt T q =
      ⟨ψ j (lift q), fderiv ℝ (ψ j) (lift q) ((P s j).field q)⟩ := fun s j q => by
    rw [Piece.fieldAt, hψ]
    simp only [tangentMap, mfderiv_eq_fderiv]
    rfl
  have hnormal : ∀ s ∈ Icc (0 : ℝ) 1, (⋃ j, (P s j).normal T) =
      (fun x => (⟨x, N s x⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) ''
        ⋃ j, (P s j).points T := by
    intro s hs
    rw [image_iUnion]
    refine iUnion_congr fun j => ?_
    rw [Piece.normal, Piece.points, hψ, image_image, image_image]
    refine image_congr fun q hq => ?_
    rw [hfield, hNq s hs j q hq]
  have hball : ∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D.ball i).toFun p = (D'.ball i).toFun p := fun i p hp =>
    (hD.1 p hp).trans (hD'.1 p hp).symm
  refine D.isIsotopicRel_of_family D' hball hΘ
    (fun x hx => mem_ball_zero_iff.2 (hO hx).2) (fun i => disjoint_left.2 fun x hx ⟨p, hp, e⟩ => ?_)
    ?_ ?_ N ?_ ?_ ?_ ?_ ?_
  · have := (hO hx).1
    rw [← e, show (D.ball i).toFun p = (1 / 2 : ℝ) • p from hD.1 p hp, norm_smul] at this
    have := mem_closedBall_zero_iff.1 hp
    norm_num at *
    linarith
  · rw [hD.2.1, hD'.2.1, image_iUnion]
    exact iUnion_congr fun j => hc 1 h1 j
  · rw [hD.2.2.1, hD'.2.2.1, image_iUnion]
    exact iUnion_congr fun j => hf 1 h1 j
  · let K : J → Set (ℝ × Slice) := fun j => {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ window (P p.1 j).fn}
    let F : J → ℝ × Slice → ℝ × EuclideanSpace ℝ (Fin 4) := fun j p => (p.1, ψ j (lift p.2))
    have hd : ∀ j, ∀ p ∈ K j, ContDiffAt ℝ ∞ (ψ j) (lift p.2) := fun j p hp =>
      contDiffAt_sheetMap (hval j).dir_eq (hval j).contDiff_coord (lift_mem_radialDomain hp.2)
    have hF : ∀ j, ContinuousOn (F j) (K j) := fun j p hp =>
      (continuousAt_fst.prodMk (((hd j p hp).continuousAt).comp (f := fun p : ℝ × Slice => lift p.2)
        (lift.continuous.comp continuous_snd).continuousAt)).continuousWithinAt
    have hg : ∀ j, ContinuousOn (uncurry N ∘ F j) (K j) := fun j => by
      have h2 : ContinuousOn (fun p : ℝ × Slice =>
          fderiv ℝ (ψ j) (lift p.2) ((P p.1 j).field p.2)) (K j) := by
        refine ContinuousOn.clm_apply (fun p hp => ?_) (hN j)
        exact (((hd j p hp).continuousAt_fderiv (by simp)).comp
          (f := fun p : ℝ × Slice => lift p.2)
          (lift.continuous.comp continuous_snd).continuousAt).continuousWithinAt
      exact h2.congr fun p hp => hNq p.1 hp.1 j p.2 hp.2
    refine ((LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite fun j => F j '' K j)
      (fun j => ((hK j).image_of_continuousOn (hF j)).isClosed)
      fun j => continuousOn_image_of_isCompact (hK j) (hF j) (hg j))).mono ?_
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    change x ∈ Θ s '' D.surface.carrier at hx
    rw [hD.2.1, image_iUnion, mem_iUnion] at hx
    obtain ⟨j, hx⟩ := hx
    rw [hc s hs, Piece.points, hψ] at hx
    obtain ⟨-, ⟨q, hq, rfl⟩, rfl⟩ := hx
    exact mem_iUnion.2 ⟨j, (s, q), ⟨hs, hq⟩, rfl⟩
  · rw [hD.2.2.2, hD.2.1, hnormal 0 h0]
  · rw [hD'.2.2.2, hD'.2.1, hnormal 1 h1]
  · intro s hs p hp hmem
    rw [hD.2.2.1, mem_iUnion] at hp
    obtain ⟨j, hp⟩ := hp
    have hm := (hf s hs j).le (mem_image_of_mem _ hp)
    rw [Piece.frames, hψ] at hm
    obtain ⟨_, ⟨q, u, v, hq, -, hu, hv, -, rfl⟩, e⟩ := hm
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Prod.map_fst, Prod.map_snd, tangentMap,
      mfderiv_eq_fderiv, liftVec] at e1 e2
    have a1 : ψ j (lift q) = Θ s p.1.proj := congrArg Bundle.TotalSpace.proj e1
    have a2 : fderiv ℝ (ψ j) (lift q) (lift u) = fderiv ℝ (Θ s) p.1.proj p.1.snd :=
      eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e1).2
    have a3 : fderiv ℝ (ψ j) (lift q) (lift v) = fderiv ℝ (Θ s) p.2.proj p.2.snd :=
      eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e2).2
    have hpp : p.2.proj = p.1.proj := by
      obtain ⟨_, ⟨r, u', v', -, -, -, -, -, rfl⟩, rfl⟩ := hp
      rfl
    rw [← a1, hNq s hs j q hq, ← a2, show fderiv ℝ (Θ s) p.1.proj p.2.snd =
      fderiv ℝ (ψ j) (lift q) (lift v) by rw [a3, hpp]] at hmem
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hmem
    refine htr s hs j q hq (a • u + b • v)
      (by rw [map_add, map_smul, map_smul, hu, hv]; simp) ?_
    refine (bijective_fderiv_sheetMap (T := T) (i := (P 0 j).idx) (hval j).dir_eq
      (hval j).contDiff_coord (hval j).det_ne (lift_mem_radialDomain hq)).1 ?_
    simp only [map_add, map_smul]
    exact hab.symm
  · intro s hs x hx
    have hxc : x ∈ D.surface.carrier := by
      obtain ⟨X, _, _, _, _, _, oX, i, ν, -, -, -, -, -, -, hcar, hbd, -⟩ :=
        D.surface.exists_parametrization'
      rw [hbd] at hx
      rw [hcar]
      exact image_subset_range i _ hx
    rw [hD.2.1] at hxc
    obtain ⟨-, ⟨j, rfl⟩, -, ⟨q, hq, rfl⟩, rfl⟩ := hxc
    have hw := hD.windowFun_eq_zero hval hq hx
    have hfix : Θ s (ψ j (lift q)) = ψ j (lift q) := by
      refine hΘ.eq_of_notMem s fun h => ?_
      have h2 := hO h
      rw [Set.mem_ofPred_eq, (hval j).norm_of_mem_window hq] at h2
      obtain ⟨w1, w2⟩ := windowFun_nonneg_iff.1 hq.2
      rcases mul_eq_zero.1 hw with e | e
      · nlinarith
      · nlinarith
    have hqs : q ∈ window (P s j).fn := by
      have m1 : ψ j (lift q) ∈ (P s j).points T := by
        rw [← hc s hs]
        exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hq), hfix⟩
      rw [Piece.points, hψ] at m1
      obtain ⟨-, ⟨r, hr, rfl⟩, e⟩ := m1
      rwa [← lift_injective (injOn_sheetMap (hval j).dir_eq (hval j).injective_coord
        (lift_mem_radialDomain hr) (lift_mem_radialDomain hq) e)]
    show N s (ψ j (lift q)) = N 0 (ψ j (lift q))
    rw [hNq s hs j q hqs, hNq 0 h0 j q hq, hedge j s hs q hqs hw]

/-- A family in the coordinates of a sheet, supported over the shell, gives a family of the
space. -/
theorem exists_sheetFamily {i : Fin m} {d : ℝ} (hd : d = 1 ∨ d = -1) {Φ : ℂ → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦi : Injective Φ) (hΦd : ∀ z, (fderiv ℝ Φ z).det ≠ 0)
    {O : Set (ℂ × ℂ)} (hO : IsOpen O) (hOd : O ⊆ radialDomain) {Θ : ℝ → ℂ × ℂ → ℂ × ℂ}
    (hΘ : Manifold.IsSupportedFamily O Θ) :
    ∃ R : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      Manifold.IsSupportedFamily (sheetMap T i d Φ '' O) R ∧
        ∀ t, ∀ p ∈ radialDomain, R t ∘ sheetMap T i d Φ =ᶠ[𝓝 p] sheetMap T i d Φ ∘ Θ t := by
  let e : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℂ × ℂ) (F := EuclideanSpace ℝ (Fin 4))
      (by rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin])
  set ψ := sheetMap T i d Φ with hψ
  have hΘe : Manifold.IsSupportedFamily (e '' O) fun t x => e (Θ t (e.symm x)) := by
    obtain ⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, hCO, hid⟩ := hΘ
    have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (p.1, e.symm p.2) :=
      contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)
    refine ⟨e.contDiff.comp (h1.comp hs), fun x => by simp [h2],
      ⟨fun t x => e (Θ' t (e.symm x)), e.contDiff.comp (h3.comp hs),
        fun t x => by simp [h4]⟩, e '' C, hC.image e.continuous, image_mono hCO,
      fun t x hx => ?_⟩
    show e (Θ t (e.symm x)) = x
    rw [hid t _ fun h => hx ⟨_, h, e.apply_symm_apply x⟩, e.apply_symm_apply]
  have hmem : ∀ {x}, x ∈ e '' O → e.symm x ∈ O := by
    rintro _ ⟨p, hp, rfl⟩
    simpa using hp
  obtain ⟨R, hR, hRφ⟩ := hΘe.exists_conj (φ := ψ ∘ e.symm) (e.isOpenMap O hO)
    (fun x hx => ((contDiffAt_sheetMap hd hΦ (hOd (hmem hx))).comp x
      e.symm.contDiff.contDiffAt).contDiffWithinAt)
    (fun x hx y hy h => e.symm.injective
      (injOn_sheetMap hd hΦi (hOd (hmem hx)) (hOd (hmem hy)) h))
    (fun x hx => by
      rw [fderiv_comp x ((contDiffAt_sheetMap hd hΦ (hOd (hmem hx))).differentiableAt (by simp))
        e.symm.differentiableAt, e.symm.fderiv]
      exact (bijective_fderiv_sheetMap hd hΦ hΦd (hOd (hmem hx))).comp e.symm.bijective)
  simp only [image_image, Function.comp_apply, e.symm_apply_apply] at hR
  refine ⟨R, hR, fun t p hp => ?_⟩
  by_cases hpO : p ∈ O
  · filter_upwards [hO.mem_nhds hpO] with y hy
    have := hRφ t (e y) (mem_image_of_mem _ hy)
    simpa using this
  · obtain ⟨C, hC, hCO, hid⟩ := hΘ.2.2.2
    obtain ⟨C', hC', hCO', hid'⟩ := hR.2.2.2
    have h1 : ψ p ∉ C' := fun h => by
      obtain ⟨y, hy, ey⟩ := hCO' h
      exact hpO (injOn_sheetMap hd hΦi (hOd hy) hp ey ▸ hy)
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hpO (hCO h),
      (contDiffAt_sheetMap hd hΦ hp).continuousAt.preimage_mem_nhds
        (hC'.isClosed.isOpen_compl.mem_nhds h1)] with y hy hy'
    show R t (ψ y) = ψ (Θ t y)
    rw [hid' t _ hy', hid t y hy]

omit [Finite J] in
/-- The diagram only sees the fields on the sheets. -/
theorem IsPieces.congr {P P' : J → Piece m}
    {D : Diagram (fun _ : Unit => cable T k) (cable T k')} (hD : IsPieces T P D)
    (hchart : ∀ j, (P' j).idx = (P j).idx ∧ (P' j).dir = (P j).dir ∧
      (P' j).coord = (P j).coord ∧ (P' j).fn = (P j).fn)
    (hfield : ∀ j, EqOn (P' j).field (P j).field (window (P j).fn)) : IsPieces T P' D := by
  have h1 : ∀ j, (P' j).points T = (P j).points T ∧ (P' j).frames T = (P j).frames T ∧
      (P' j).normal T = (P j).normal T := fun j => by
    obtain ⟨a, b, c, f⟩ := hchart j
    refine ⟨by simp only [Piece.points, a, b, c, f], by simp only [Piece.frames, a, b, c, f], ?_⟩
    rw [Piece.normal, Piece.normal, f]
    refine image_congr fun q hq => ?_
    simp only [Piece.fieldAt, a, b, c, hfield j hq]
  exact ⟨hD.1, hD.2.1.trans (iUnion_congr fun j => (h1 j).1.symm),
    hD.2.2.1.trans (iUnion_congr fun j => (h1 j).2.1.symm),
    hD.2.2.2.trans (iUnion_congr fun j => (h1 j).2.2.symm)⟩

/-- **Fields with equal angles at the edges.** -/
theorem isIsotopicRel_of_angle {P P' : J → Piece m} (hP : ∀ j, (P j).IsValid)
    (hP' : ∀ j, (P' j).IsValid)
    (hchart : ∀ j, (P' j).idx = (P j).idx ∧ (P' j).dir = (P j).dir ∧
      (P' j).coord = (P j).coord ∧ (P' j).fn = (P j).fn)
    (hdis : Pairwise fun i j => Disjoint ((P i).points T) ((P j).points T))
    {D D' : Diagram (fun _ : Unit => cable T k) (cable T k')} (hD : IsPieces T P D)
    (hD' : IsPieces T P' D') {θ θ' : J → Slice → ℝ}
    (hθ : ∀ j, HasAngle (P j).fn (P j).field (θ j))
    (hθ' : ∀ j, HasAngle (P j).fn (P' j).field (θ' j))
    (he : ∀ j, ∀ q ∈ window (P j).fn, windowFun q = 0 →
      (P j).field q = (P' j).field q ∧ θ j q = θ' j q) :
    D.IsIsotopicRel D' := by
  choose H hHc hHt hH0 hH1 hHe using fun j => exists_fieldHomotopy (hP j).isSheet
    (hP j).contDiff_field.continuous.continuousOn (hP' j).contDiff_field.continuous.continuousOn
    (hθ j) (hθ' j) (he j)
  let Q : ℝ → J → Piece m := fun s j =>
    { P j with field := if s = 0 then (P j).field else H j s }
  have hQ : ∀ s j, EqOn (Q s j).field (H j s) (window (P j).fn) := fun s j q hq => by
    by_cases hs : s = 0
    · simp [Q, hs, hH0 j q hq]
    · simp [Q, hs]
  have hQ0 : Q 0 = P := funext fun j => by simp [Q]
  refine isIsotopicRel_of_motion (P := Q) (by rw [hQ0]; exact hP) (fun s hs j => ?_)
    (fun s j => ⟨rfl, rfl, rfl⟩) hdis (by rw [hQ0]; exact hD)
    (hD'.congr (fun j => by
      obtain ⟨a, b, c, f⟩ := hchart j
      exact ⟨a.symm, b.symm, c.symm, f.symm⟩) fun j q hq => ?_)
    (Manifold.IsSupportedFamily.refl ∅) (empty_subset _) (fun s hs j => image_id' _)
    (fun s hs j => ?_) (fun j => ?_) (fun j => ?_) fun j s hs q hq hw => ?_
  · intro q hq v hv e
    exact hHt j s hs q hq v hv ((hQ s j hq).symm.trans e)
  · rw [(hchart j).2.2.2] at hq
    rw [hQ 1 j hq, hH1 j q hq]
  · have e : (fun x : EuclideanSpace ℝ (Fin 4) => x) = id := rfl
    simp only [e, tangentMap_id, Prod.map_id, image_id]
    rfl
  · have e : {p : ℝ × Slice | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ window (Q p.1 j).fn} =
        Icc (0 : ℝ) 1 ×ˢ window (P j).fn := rfl
    rw [e]
    exact isCompact_Icc.prod (hP j).isSheet.isCompact_window
  · refine ((hHc j).congr ?_)
    rintro ⟨s, q⟩ ⟨-, hq⟩
    exact hQ s j hq
  · rw [hQ s j hq, hQ 0 j hq, hHe j s q hq hw, hH0 j q hq]

/-- **A regular family of one sheet**, apart from all the others. -/
theorem isIsotopicRel_of_levelFamily {P P' : J → Piece m} (j₀ : J) (hP : ∀ j, (P j).IsValid)
    (hchart : (P' j₀).idx = (P j₀).idx ∧ (P' j₀).dir = (P j₀).dir ∧
      (P' j₀).coord = (P j₀).coord)
    (hsame : ∀ j ≠ j₀, P' j = P j)
    (hdis : Pairwise fun i j => Disjoint ((P i).points T) ((P j).points T))
    (hfar : ∀ j ≠ j₀, Disjoint
      (sheetMap T (P j₀).idx (P j₀).dir (P j₀).coord '' radialDomain) ((P j).points T))
    {D D' : Diagram (fun _ : Unit => cable T k) (cable T k')} (hD : IsPieces T P D)
    (hD' : IsPieces T P' D') {G : ℝ × Slice → ℝ} (hG : ContDiff ℝ ∞ G)
    (hG0 : (fun q => G (0, q)) = (P j₀).fn) (hG1 : (fun q => G (1, q)) = (P' j₀).fn)
    {K : Set Slice} (hK : IsCompact K)
    (hGK : ∀ s ∈ Icc (0 : ℝ) 1, window (fun q => G (s, q)) ⊆ K)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ window (fun q => G (s, q)),
      fderiv ℝ (fun r => G (s, r)) q ≠ 0)
    (hmove : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ window (fun q => G (s, q)),
      0 < windowFun q ∨ ∀ᶠ x in 𝓝 (s, q), fderiv ℝ G x (1, 0) = 0)
    {N : ℝ → Slice → ℂ × ℂ}
    (hN : ContinuousOn (uncurry N)
      {p : ℝ × Slice | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ window (fun q => G (p.1, q))})
    (htr : ∀ s ∈ Icc (0 : ℝ) 1, IsTransverse (fun q => G (s, q)) (N s))
    (hN0 : EqOn (N 0) (P j₀).field (window (P j₀).fn))
    (hN1 : EqOn (N 1) (P' j₀).field (window (P' j₀).fn))
    (hedge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ window (fun q => G (s, q)), windowFun q = 0 →
      N s q = N 0 q) :
    D.IsIsotopicRel D' := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  set O : Set (ℂ × ℂ) := {p | 1 < ‖p.1‖ ∧ ‖p.1‖ < 3 / 2} with hOdef
  have hOo : IsOpen O := (isOpen_lt continuous_const continuous_fst.norm).inter
    (isOpen_lt continuous_fst.norm continuous_const)
  have hOd : O ⊆ radialDomain := fun p hp =>
    ⟨fun e => by have := hp.1; rw [show p.1 = 0 from e, norm_zero] at this; linarith,
      by linarith [hp.2]⟩
  obtain ⟨hd, hΦ, hΦi, hΦd⟩ :=
    (⟨(hP j₀).dir_eq, (hP j₀).contDiff_coord, (hP j₀).injective_coord, (hP j₀).det_ne⟩ :
      _ ∧ _ ∧ _ ∧ _)
  obtain ⟨Θ, hΘ, -, hlev⟩ := exists_levelFamily (H := windowFun) hG
    contDiff_windowFun.continuous hOo
    (fun q hq => windowFun_nonneg_iff.2 ⟨hq.1.le, hq.2.le⟩) hK hGK hreg
    fun s hs q hq => (hmove s hs q hq).imp_left fun h => by
      obtain ⟨a, b⟩ := windowFun_nonneg_iff.1 h.le
      constructor
      · refine lt_of_le_of_ne a fun e => ?_
        simp [windowFun, show ‖q.1‖ = 1 from e.symm] at h
      · refine lt_of_le_of_ne b fun e => ?_
        rw [windowFun, show ‖q.1‖ = 3 / 2 from e] at h
        norm_num at h
  obtain ⟨R, hR, hRψ⟩ :=
    exists_sheetFamily (T := T) (i := (P j₀).idx) hd hΦ hΦi hΦd hOo hOd hΘ
  set ψ := sheetMap T (P j₀).idx (P j₀).dir (P j₀).coord with hψ
  let Q : ℝ → J → Piece m := fun s j => if j = j₀ then
    { P j₀ with fn := fun q => G (s, q), field := if s = 0 then (P j₀).field else N s } else P j
  have hQj : ∀ s, Q s j₀ = { P j₀ with
      fn := fun q => G (s, q), field := if s = 0 then (P j₀).field else N s } := fun s => if_pos rfl
  have hQne : ∀ s, ∀ j ≠ j₀, Q s j = P j := fun s j hj => if_neg hj
  have hQ0 : ∀ j, Q 0 j = P j := fun j => by
    by_cases hj : j = j₀
    · subst hj
      simp [hQj, hG0]
    · exact hQne 0 j hj
  have hQN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ window (fun q => G (s, q)),
      (Q s j₀).field q = N s q := fun s _ q hq => by
    rw [hQj]
    by_cases h : s = 0
    · subst h
      rw [hG0] at hq
      simp [hN0 hq]
    · simp [h]
  have hwj : ∀ s, window (Q s j₀).fn = window (fun q => G (s, q)) := fun s => by rw [hQj]
  have hfr : ∀ s ∈ Icc (0 : ℝ) 1,
      Prod.map (tangentMap (𝓡 4) (𝓡 4) (R s)) (tangentMap (𝓡 4) (𝓡 4) (R s)) ''
        (P j₀).frames T = (Q s j₀).frames T := fun s hs => by
    rw [hQj, Piece.frames, Piece.frames, ← hG0]
    change _ = Prod.map (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ψ) (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ψ) ''
      levelFrames (fun q => G (s, q)) (levelPiece G windowFun s)
    rw [← (hlev s hs).2.1, image_image, image_image]
    refine image_congr ?_
    rintro ⟨a, b⟩ ⟨q, u, v, hq, -, -, -, -, hab⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hab
    simp only [Prod.map_apply, liftVec, tangentMap, mfderiv_eq_fderiv]
    have hq' : lift q ∈ radialDomain := lift_mem_radialDomain hq
    have e1 : R s (ψ (lift q)) = ψ (Θ s (lift q)) := (hRψ s _ hq').self_of_nhds
    have e2 : ∀ x : ℂ × ℂ, fderiv ℝ (R s) (ψ (lift q)) (fderiv ℝ ψ (lift q) x) =
        fderiv ℝ ψ (Θ s (lift q)) (fderiv ℝ (Θ s) (lift q) x) := fun x => by
      have hd1 := (contDiffAt_sheetMap (T := T) (i := (P j₀).idx) hd hΦ hq').differentiableAt
        (n := ∞) (by simp)
      have hd2 : DifferentiableAt ℝ ψ (Θ s (lift q)) := by
        by_cases h : lift q ∈ O
        · exact (contDiffAt_sheetMap hd hΦ (hOd (hΘ.mapsTo s h))).differentiableAt (by simp)
        · rw [hΘ.eq_of_notMem s h]
          exact hd1
      have h := (hRψ s _ hq').fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp _ ((hR.contDiff s).differentiable (by simp) _) hd1,
        fderiv_comp _ hd2 ((hΘ.contDiff s).differentiable (by simp) _)] at h
      exact DFunLike.congr_fun h x
    exact Prod.ext (Bundle.TotalSpace.ext e1 (heq_of_eq (e2 _)))
      (Bundle.TotalSpace.ext e1 (heq_of_eq (e2 _)))
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, R s '' (P j₀).points T = (Q s j₀).points T := fun s hs => by
    rw [hQj, Piece.points, Piece.points, ← hG0]
    change _ = ψ '' (lift '' levelPiece G windowFun s)
    rw [← (hlev s hs).1, image_image, image_image, image_image, image_image]
    exact image_congr fun q hq => (hRψ s _ (lift_mem_radialDomain hq)).self_of_nhds
  have hstill : ∀ t, ∀ j ≠ j₀, ∀ x ∈ (P j).points T, R t =ᶠ[𝓝 x] id := fun t j hj x hx => by
    obtain ⟨C, hC, hCO, hid⟩ := hR.2.2.2
    have hx' : x ∉ C := fun h => disjoint_left.1 (hfar j hj) (image_mono hOd (hCO h)) hx
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx'] with y hy
    exact hid t y hy
  refine isIsotopicRel_of_motion (P := Q) (fun j => by rw [hQ0]; exact hP j) (fun s hs j => ?_)
    (fun s j => ?_) (fun i j hij => by simpa only [Function.onFun, hQ0] using hdis hij)
    (by rwa [show Q 0 = P from funext hQ0]) (hD'.congr (fun j => ?_) fun j q hq => ?_) hR
    ?_ (fun s hs j => ?_) (fun s hs j => ?_) (fun j => ?_) (fun j => ?_)
    fun j s hs q hq hw => ?_
  · by_cases hj : j = j₀
    · subst hj
      intro q hq v hv e
      rw [hwj] at hq
      refine htr s hs q hq v ?_ ((hQN s hs q hq).symm.trans e)
      rwa [hQj] at hv
    · rw [hQne s j hj]
      exact (hP j).isTransverse
  · rw [hQ0]
    by_cases hj : j = j₀
    · subst hj
      simp [hQj]
    · simp [hQne s j hj]
  · by_cases hj : j = j₀
    · subst hj
      simp [hQj, hchart, hG1]
    · simp [hQne 1 j hj, hsame j hj]
  · by_cases hj : j = j₀
    · subst hj
      have hq' : q ∈ window (fun q => G (1, q)) := by rwa [hG1]
      rw [hQN 1 (by simp) q hq', hN1 hq]
    · simp [hQne 1 j hj, hsame j hj]
  · rintro _ ⟨p, hp, rfl⟩
    rw [Set.mem_ofPred_eq, norm_sheetMap hd (show ‖p.1‖ ≤ 2 by linarith [hp.2])]
    exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
  · rw [hQ0]
    by_cases hj : j = j₀
    · subst hj
      exact hpt s hs
    · rw [hQne s j hj]
      conv_rhs => rw [← image_id ((P j).points T)]
      exact image_congr fun x hx => (hstill s j hj x hx).self_of_nhds
  · rw [hQ0]
    by_cases hj : j = j₀
    · subst hj
      exact hfr s hs
    · rw [hQne s j hj]
      conv_rhs => rw [← image_id ((P j).frames T)]
      refine image_congr ?_
      intro a ha
      obtain ⟨_, ⟨q, u, v, hq, -, -, -, -, rfl⟩, rfl⟩ := ha
      have hx := hstill s j hj _ ⟨_, ⟨_, hq, rfl⟩, rfl⟩
      simp only [Prod.map_apply, liftVec, tangentMap, mfderiv_eq_fderiv, hx.fderiv_eq,
        fderiv_id, id_eq]
      exact Prod.ext (Bundle.TotalSpace.ext hx.self_of_nhds HEq.rfl)
        (Bundle.TotalSpace.ext hx.self_of_nhds HEq.rfl)
  · by_cases hj : j = j₀
    · subst hj
      simp only [hwj]
      refine (isCompact_Icc.prod hK).of_isClosed_subset ?_ fun p hp => ⟨hp.1, hGK _ hp.1 hp.2⟩
      exact (isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_eq hG.continuous continuous_const).inter
          (isClosed_le continuous_const (contDiff_windowFun.continuous.comp continuous_snd)))
    · simp only [hQne _ j hj]
      exact isCompact_Icc.prod (hP j).isSheet.isCompact_window
  · by_cases hj : j = j₀
    · subst hj
      simp only [hwj]
      exact hN.congr fun p hp => hQN p.1 hp.1 p.2 hp.2
    · simp only [hQne _ j hj]
      exact ((hP j).contDiff_field.continuous.comp continuous_snd).continuousOn
  · by_cases hj : j = j₀
    · subst hj
      rw [hwj] at hq
      have hq0 : q ∈ window (fun q => G (0, q)) := by
        have hqO : lift q ∉ O := fun h => by
          rcases mul_eq_zero.1 hw with e | e
          · have := h.1
            change 1 < ‖q.1‖ at this
            nlinarith
          · have := h.2
            change ‖q.1‖ < 3 / 2 at this
            nlinarith [norm_nonneg q.1]
        have hm : lift q ∈ lift '' levelPiece G windowFun s := mem_image_of_mem _ hq
        rw [← (hlev s hs).1] at hm
        obtain ⟨-, ⟨r, hr, rfl⟩, e⟩ := hm
        have e' := (hΘ.bijective s).1 (e.trans (hΘ.eq_of_notMem s hqO).symm)
        rwa [← lift_injective e']
      rw [hQN s hs q hq, hQN 0 h0 q hq0, hedge s hs q hq hw]
    · simp [hQne _ j hj]

end Lasagna.TwistModel

end
