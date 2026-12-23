/-
Equivariant homotopies between equivariant maps to weakly contractible spaces.
-/
import Canon.Lemmas.FusionFieldTheory.Closed.EquivariantExtension
import Mathlib.Topology.UnitInterval

/-!
# Equivariant maps to weakly contractible spaces are equivariantly homotopic

Two continuous equivariant maps from a principal bundle over a compact space that is locally
homeomorphic to `ℝ^d`, or to a retract of it such as a half-space, to a space with trivial
homotopy groups are joined by a homotopy through equivariant maps: the map given near the ends of
the product with an interval is extended over one coordinate cube after another. The same holds
relative to a compact part of the base: a family of equivariant maps given near it that runs
between the two maps extends to a homotopy.

## Main results

* `FusionFieldTheory.exists_equivariant_homotopy_rel`,
  `FusionFieldTheory.exists_equivariant_homotopy_of_retract`,
  `FusionFieldTheory.exists_equivariant_homotopy`: the homotopy.
-/

open Set Metric Topology Bundle
open scoped unitInterval

noncomputable section

namespace FusionFieldTheory

variable {G P M : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace M] {p : P → M}

/-- A trivialisation times the line. -/
def prodLine (c : Trivialization G p) : Trivialization G (Prod.map p (id : ℝ → ℝ)) where
  toFun z := (((c z.1).1, z.2), (c z.1).2)
  invFun w := (c.toOpenPartialHomeomorph.symm (w.1.1, w.2), w.1.2)
  source := c.source ×ˢ univ
  target := (c.baseSet ×ˢ univ) ×ˢ univ
  map_source' z hz := by
    refine ⟨⟨?_, mem_univ _⟩, mem_univ _⟩
    rw [c.coe_fst hz.1]
    exact c.mem_source.1 hz.1
  map_target' w hw := ⟨c.toOpenPartialHomeomorph.symm.map_source (c.mem_target.2 hw.1.1),
    mem_univ _⟩
  left_inv' z hz := Prod.ext (c.toOpenPartialHomeomorph.left_inv hz.1) rfl
  right_inv' w hw := by
    have h : c (c.toOpenPartialHomeomorph.symm (w.1.1, w.2)) = (w.1.1, w.2) :=
      c.apply_symm_apply' hw.1.1
    simp only [h]
  open_source := c.open_source.prod isOpen_univ
  open_target := (c.open_baseSet.prod isOpen_univ).prod isOpen_univ
  continuousOn_toFun := by
    have h : ContinuousOn (fun z : P × ℝ => c z.1) (c.source ×ˢ univ) :=
      c.toOpenPartialHomeomorph.continuousOn.comp continuous_fst.continuousOn fun z hz => hz.1
    exact ((continuous_fst.comp_continuousOn h).prodMk continuous_snd.continuousOn).prodMk
      (continuous_snd.comp_continuousOn h)
  continuousOn_invFun := by
    refine ContinuousOn.prodMk ?_ (continuous_snd.comp continuous_fst).continuousOn
    exact c.toOpenPartialHomeomorph.symm.continuousOn.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun w hw => c.mem_target.2 hw.1.1
  baseSet := c.baseSet ×ˢ univ
  open_baseSet := c.open_baseSet.prod isOpen_univ
  source_eq := by
    ext z
    simp [c.source_eq]
  target_eq := rfl
  proj_toFun z hz := Prod.ext (c.coe_fst hz.1) rfl

variable [IsTopologicalGroup G] [T2Space M] [CompactSpace M] {Y : Type*} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {d : ℕ}

/-- **Equivariant homotopies relative to a compact part of the base.** Let `f₀`, `f₁` be
equivariant over open sets `U₀`, `U₁` and `G₀` a family of equivariant maps over `V` that runs
between them, each of `U₀`, `U₁` covering the base together with `V`. Some homotopy runs from `f₀`
to `f₁` and is `G₀` over the compact part `K` of `V`. -/
theorem exists_equivariant_homotopy_rel {H : Type*} [TopologicalSpace H]
    {ι : H → Fin d → ℝ} {r : (Fin d → ℝ) → H} (hι : Continuous ι) (hr : Continuous r)
    (hrι : Function.LeftInverse r ι) (hp : IsPrincipalBundle G p)
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M H, x ∈ e.source) [Nonempty Y]
    (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y))
    {U₀ U₁ V K : Set M} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hVo : IsOpen V)
    (hK : IsCompact K) (hKV : K ⊆ V) (hcov₀ : U₀ ∪ V = univ) (hcov₁ : U₁ ∪ V = univ)
    {f₀ f₁ : P → Y} (hf₀ : ContinuousOn f₀ (p ⁻¹' U₀)) (hf₁ : ContinuousOn f₁ (p ⁻¹' U₁))
    (h₀ : ∀ (g : G) q, p q ∈ U₀ → f₀ (g • q) = g • f₀ q)
    (h₁ : ∀ (g : G) q, p q ∈ U₁ → f₁ (g • q) = g • f₁ q)
    {G₀ : P × ℝ → Y} (hG : ContinuousOn G₀ ((p ⁻¹' V) ×ˢ univ))
    (hGg : ∀ (g : G) q t, p q ∈ V → G₀ (g • q, t) = g • G₀ (q, t))
    (hG₀ : ∀ q t, p q ∈ U₀ → p q ∈ V → t < 1 / 3 → G₀ (q, t) = f₀ q)
    (hG₁ : ∀ q t, p q ∈ U₁ → p q ∈ V → 2 / 3 < t → G₀ (q, t) = f₁ q) :
    ∃ F : C(P × I, Y), (∀ (g : G) q t, F (g • q, t) = g • F (q, t)) ∧
      (∀ q, p q ∈ U₀ → F (q, 0) = f₀ q) ∧ (∀ q, p q ∈ U₁ → F (q, 1) = f₁ q) ∧
      ∀ q (t : I), p q ∈ K → F (q, t) = G₀ (q, (t : ℝ)) := by
  classical
  let : MulAction G (P × ℝ) :=
    { smul := fun g z => (g • z.1, z.2)
      one_smul := fun z => Prod.ext (one_smul G z.1) rfl
      mul_smul := fun g h z => Prod.ext (mul_smul g h z.1) rfl }
  let p' : P × ℝ → M × ℝ := Prod.map p id
  choose c₀ hxc₀ hc₀ using hp.exists_leftChart
  have hc : ∀ (x : M × ℝ), ∀ z ∈ (prodLine (c₀ x.1)).source, ∀ g : G,
      g • z ∈ (prodLine (c₀ x.1)).source ∧
        prodLine (c₀ x.1) (g • z) =
          ((prodLine (c₀ x.1) z).1, g * (prodLine (c₀ x.1) z).2) := fun x z hz g => by
    obtain ⟨h1, h2⟩ := hc₀ x.1 z.1 hz.1 g
    refine ⟨⟨h1, mem_univ _⟩, ?_⟩
    change (((c₀ x.1 (g • z.1)).1, z.2), (c₀ x.1 (g • z.1)).2) = _
    rw [h2]
    rfl
  have hp' : IsPrincipalBundle G p' :=
    IsPrincipalBundle.of_leftChart fun x => ⟨prodLine (c₀ x.1), ⟨hxc₀ x.1, mem_univ _⟩, hc x⟩
  choose e₀ he₀ using hM
  let L : ((Fin d → ℝ) × ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let e : M × ℝ → OpenPartialHomeomorph (M × ℝ) (H × ℝ) := fun x =>
    (e₀ x.1).prod (OpenPartialHomeomorph.refl ℝ)
  let j : H × ℝ → Fin (d + 1) → ℝ := L ∘ Prod.map ι id
  let r' : (Fin (d + 1) → ℝ) → H × ℝ := Prod.map r id ∘ L.symm
  have hj : Continuous j := L.continuous.comp (hι.prodMap continuous_id)
  have hr' : Continuous r' := (hr.prodMap continuous_id).comp L.symm.continuous
  have hrj : Function.LeftInverse r' j := fun y => by
    simp only [r', j, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact Prod.ext (hrι y.1) rfl
  have he : ∀ x, x ∈ (e x).source := fun x => by
    simp [e, he₀ x.1]
  have hRex : ∀ x, ∃ R > 0, j ⁻¹' closedBall (j (e x x)) R ⊆
      (e x).target ∩ (e x).symm ⁻¹' (prodLine (c₀ x.1)).baseSet := by
    intro x
    have hS := ((e x).continuousOn_symm.isOpen_inter_preimage
      (e x).open_target (prodLine (c₀ x.1)).open_baseSet).mem_nhds
        (x := e x x) ⟨(e x).map_source (he x), by
          rw [mem_preimage, (e x).left_inv (he x)]
          exact ⟨hxc₀ x.1, mem_univ _⟩⟩
    obtain ⟨R, hR, hRS⟩ := nhds_basis_closedBall.mem_iff.1
      (hr'.continuousAt.preimage_mem_nhds (x := j (e x x)) (by rwa [hrj]))
    exact ⟨R, hR, fun y hy => by simpa [hrj y] using hRS hy⟩
  choose R hR hRsub using hRex
  have hsub : ∀ x, j ⁻¹' closedBall (j (e x x)) (R x / 2) ⊆ j ⁻¹' closedBall (j (e x x)) (R x) :=
    fun x => preimage_mono (closedBall_subset_closedBall (by linarith [hR x]))
  let cube : M × ℝ → Set (M × ℝ) := fun x =>
    (e x).symm '' (j ⁻¹' closedBall (j (e x x)) (R x / 2))
  have hcube : ∀ x, IsCompact (cube x) := fun x =>
    (((hrj.isClosedEmbedding hr' hj).isCompact_preimage (isCompact_closedBall _ _))
      ).image_of_continuousOn
        ((e x).continuousOn_symm.mono ((hsub x).trans fun w hw => (hRsub x hw).1))
  let K₀ : Set (M × ℝ) := univ ×ˢ {0, 1} ∪ K ×ˢ Icc 0 1
  have hK₀ : IsCompact K₀ :=
    (isCompact_univ.prod ((toFinite _).isCompact)).union (hK.prod isCompact_Icc)
  let fe : P × ℝ → Y := fun z =>
    if p z.1 ∈ V then G₀ z else if z.2 < 1 / 2 then f₀ z.1 else f₁ z.1
  have hfe₀ : ∀ q t, p q ∈ U₀ → t < 1 / 3 → fe (q, t) = f₀ q := fun q t hq ht => by
    simp only [fe]
    split_ifs with hV h2
    exacts [hG₀ q t hq hV ht, rfl, absurd (ht.trans (by norm_num)) h2]
  have hfe₁ : ∀ q t, p q ∈ U₁ → 2 / 3 < t → fe (q, t) = f₁ q := fun q t hq ht => by
    simp only [fe]
    split_ifs with hV h2
    exacts [hG₁ q t hq hV ht,
      absurd h2 (not_lt.2 (le_of_lt ((by norm_num : (1 / 2 : ℝ) < 2 / 3).trans ht))), rfl]
  suffices key : ∀ T : Finset (M × ℝ), ∃ (V : Set (M × ℝ)) (f : P × ℝ → Y), IsOpen V ∧
      K₀ ∪ (⋃ x ∈ T, cube x) ⊆ V ∧ ContinuousOn f (p' ⁻¹' V) ∧
      (∀ q, p' q ∈ V → ∀ g : G, f (g • q) = g • f q) ∧ EqOn f fe (p' ⁻¹' K₀) by
    obtain ⟨T, hT⟩ := (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (s := (univ : Set M))).elim_finite_subcover
      (fun x => (e x).symm '' (j ⁻¹' ball (j (e x x)) (R x / 2)))
      (fun x => (e x).symm.isOpen_image_of_subset_source (isOpen_ball.preimage hj)
        (((preimage_mono ball_subset_closedBall).trans (hsub x)).trans fun y hy =>
          (hRsub x hy).1))
      fun x _ => mem_iUnion.2 ⟨x, e x x, mem_ball_self (x := j (e x x)) (by linarith [hR x]),
        (e x).left_inv (he x)⟩
    obtain ⟨V, f, -, hTV, hf, hfg, hfe⟩ := key T
    have hV : ∀ (q : P) (t : I), p' (q, (t : ℝ)) ∈ V := fun q t =>
      hTV (Or.inr ((iUnion₂_mono fun x _ => image_mono (preimage_mono ball_subset_closedBall))
        (hT ⟨mem_univ _, t.2⟩)))
    refine ⟨⟨fun z => f (z.1, (z.2 : ℝ)), hf.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun z => hV z.1 z.2⟩, fun g q t => hfg (q, (t : ℝ)) (hV q t) g,
      fun q hq => (hfe (x := (q, (0 : ℝ))) (Or.inl ⟨mem_univ _, Or.inl rfl⟩)).trans
        (hfe₀ q 0 hq (by norm_num)),
      fun q hq => (hfe (x := (q, (1 : ℝ))) (Or.inl ⟨mem_univ _, Or.inr rfl⟩)).trans
        (hfe₁ q 1 hq (by norm_num)),
      fun q t hq => (hfe (x := (q, (t : ℝ))) (Or.inr ⟨hq, t.2⟩)).trans (if_pos (hKV hq))⟩
  intro T
  induction T using Finset.induction with
  | empty =>
    let V₀ : Set (M × ℝ) :=
      (U₀ ×ˢ Iio (1 / 3 : ℝ) ∪ U₁ ×ˢ Ioi (2 / 3 : ℝ)) ∪ V ×ˢ univ
    refine ⟨V₀, fe, ((hU₀.prod isOpen_Iio).union (hU₁.prod isOpen_Ioi)).union
      (hVo.prod isOpen_univ), ?_, ?_, ?_, fun _ _ => rfl⟩
    · simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty]
      rintro ⟨x, t⟩ (⟨-, rfl | rfl⟩ | ⟨hx, -⟩)
      · rcases hcov₀.ge (mem_univ x) with hx | hx
        exacts [Or.inl (Or.inl ⟨hx, by norm_num⟩), Or.inr ⟨hx, mem_univ _⟩]
      · rcases hcov₁.ge (mem_univ x) with hx | hx
        exacts [Or.inl (Or.inr ⟨hx, by norm_num⟩), Or.inr ⟨hx, mem_univ _⟩]
      · exact Or.inr ⟨hKV hx, mem_univ _⟩
    · rw [preimage_union, preimage_union]
      refine ContinuousOn.union_of_isOpen (ContinuousOn.union_of_isOpen ?_ ?_
        ((hU₀.prod isOpen_Iio).preimage hp'.continuous)
        ((hU₁.prod isOpen_Ioi).preimage hp'.continuous)) ?_
        (((hU₀.prod isOpen_Iio).preimage hp'.continuous).union
          ((hU₁.prod isOpen_Ioi).preimage hp'.continuous))
        ((hVo.prod isOpen_univ).preimage hp'.continuous)
      · exact (hf₀.comp continuousOn_fst fun z (hz : p' z ∈ U₀ ×ˢ Iio (1 / 3 : ℝ)) => hz.1).congr
          fun z hz => hfe₀ z.1 z.2 hz.1 hz.2
      · exact (hf₁.comp continuousOn_fst fun z (hz : p' z ∈ U₁ ×ˢ Ioi (2 / 3 : ℝ)) => hz.1).congr
          fun z hz => hfe₁ z.1 z.2 hz.1 hz.2
      · exact hG.congr fun z hz => if_pos hz.1
    · rintro ⟨q, t⟩ hq g
      have hpg : p (g • q) = p q := hp.map_smul g q
      change fe (g • q, t) = g • fe (q, t)
      rcases hq with (⟨hq, ht⟩ | ⟨hq, ht⟩) | ⟨hq, -⟩
      · rw [hfe₀ q t hq ht, hfe₀ _ t (hpg.symm ▸ hq) ht, h₀ g q hq]
      · rw [hfe₁ q t hq ht, hfe₁ _ t (hpg.symm ▸ hq) ht, h₁ g q hq]
      · exact ((if_pos (hpg.symm ▸ hq : p (g • q) ∈ V)).trans (hGg g q t hq)).trans
          (congrArg (g • ·) (if_pos (hq : p q ∈ V)).symm)
  | insert x T _ ih =>
    obtain ⟨V, f, hV, hTV, hf, hfg, hfe⟩ := ih
    obtain ⟨V', f', hV', hsub', hf', hfg', heq⟩ := exists_extend_cube hp' hπ (prodLine (c₀ x.1))
      (hc x) hj hr' hrj (e x) (j (e x x)) (hR x) (fun y hy => (hRsub x hy).1)
      (fun y hy => (hRsub x hy).2)
      (hK₀.union (T.finite_toSet.isCompact_biUnion fun y _ => hcube y)) hV hTV hf hfg
    refine ⟨V', f', hV', ?_, hf', hfg', fun q hq => (heq (Or.inl hq)).trans (hfe hq)⟩
    rw [Finset.set_biUnion_insert, union_left_comm, union_comm]
    refine (union_subset_union subset_rfl (image_mono ?_)).trans hsub'
    exact preimage_mono (closedBall_subset_ball (by linarith [hR x]))

/-- **Equivariant maps to a space with trivial homotopy groups are equivariantly homotopic** when
the base is locally homeomorphic to a retract of `ℝ^d`, for instance to a half-space. -/
theorem exists_equivariant_homotopy_of_retract {H : Type*} [TopologicalSpace H]
    {ι : H → Fin d → ℝ} {r : (Fin d → ℝ) → H} (hι : Continuous ι) (hr : Continuous r)
    (hrι : Function.LeftInverse r ι) (hp : IsPrincipalBundle G p)
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M H, x ∈ e.source) [Nonempty Y]
    (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y)) (f₀ f₁ : C(P, Y))
    (h₀ : ∀ (g : G) q, f₀ (g • q) = g • f₀ q) (h₁ : ∀ (g : G) q, f₁ (g • q) = g • f₁ q) :
    ∃ F : C(P × I, Y), (∀ (g : G) q t, F (g • q, t) = g • F (q, t)) ∧
      (∀ q, F (q, 0) = f₀ q) ∧ ∀ q, F (q, 1) = f₁ q := by
  obtain ⟨F, hF, hF₀, hF₁, -⟩ := exists_equivariant_homotopy_rel hι hr hrι hp hM hπ
    (U₀ := univ) (U₁ := univ) (V := ∅) (K := ∅) isOpen_univ isOpen_univ isOpen_empty
    isCompact_empty subset_rfl (union_empty _) (union_empty _) f₀.continuous.continuousOn
    f₁.continuous.continuousOn (fun g q _ => h₀ g q) (fun g q _ => h₁ g q)
    (G₀ := fun z => f₀ z.1) (by simp) (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim)
    (fun _ _ _ h => h.elim)
  exact ⟨F, hF, fun q => hF₀ q trivial, fun q => hF₁ q trivial⟩

/-- Equivariant maps to a space with trivial homotopy groups are equivariantly homotopic when
the base is locally homeomorphic to `ℝ^d`. -/
theorem exists_equivariant_homotopy (hp : IsPrincipalBundle G p)
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (Fin d → ℝ), x ∈ e.source) [Nonempty Y]
    (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y)) (f₀ f₁ : C(P, Y))
    (h₀ : ∀ (g : G) q, f₀ (g • q) = g • f₀ q) (h₁ : ∀ (g : G) q, f₁ (g • q) = g • f₁ q) :
    ∃ F : C(P × I, Y), (∀ (g : G) q t, F (g • q, t) = g • F (q, t)) ∧
      (∀ q, F (q, 0) = f₀ q) ∧ ∀ q, F (q, 1) = f₁ q :=
  exists_equivariant_homotopy_of_retract continuous_id continuous_id (fun _ => rfl) hp hM hπ f₀ f₁
    h₀ h₁

end FusionFieldTheory
