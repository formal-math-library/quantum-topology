/-
Families of embedded bordisms, in the proofs and officially.
-/
import Canon.Bridge.Proofs.HigherBord.Natural.Tuples
import Canon.Bridge.Proofs.HigherBord.Smoothing.Tuples
import Canon.Lemmas.Bordism.Higher.Cup

/-!
# Families of embedded bordisms

In the proofs a family of bordisms in `ℝ^r × ℝ^d` varies continuously over the topological simplex;
officially it varies smoothly over the extended simplex.  An official family restricts to one of the
proofs.  Over a point both are the same bordisms.  Over a segment the proofs have more families, for
instance a moving point with a corner in its path, but the spaces made of the two kinds of families
are weakly equivalent.

## Main results

* `Published2.Links.HigherBordism.isBordismFamilyOfDimIn_restrict`: the restriction.
* `Published2.Links.HigherBordism.pointEquiv`: bordisms without parameters.
* `Published2.Links.HigherBordism.restrict_ne_corner`: a family which is not official.
* `Published2.Links.HigherBordism.isWeakEquivalence_restriction`: the spaces of families.
-/

open Set Canon.Bordism HigherBord
open Canon (TopologicalSimplex)
open scoped ContDiff Topology

noncomputable section

namespace Published2.Links.HigherBordism

/-- The members of a fibrewise submanifold are submanifolds: each point has a local equation, whose
derivative vanishes exactly on the tangent space of the member. -/
theorem exists_isLocalEquation {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace P] {n : ℕ} {S : Set (E × P)}
    (hS : IsFibrewiseSubmanifold n S) {p : E × P} (hp : p ∈ S) :
    ∃ (c : ℕ) (F : E → Fin c → ℝ), c + n = Module.finrank ℝ E ∧
      IsLocalEquation {e | (e, p.2) ∈ S} p.1 F ∧
        LinearMap.ker (fderiv ℝ F p.1 : E →ₗ[ℝ] Fin c → ℝ) =
          Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) := by
  obtain ⟨Φ, L, hpΦ, hL, hsnd, hs, hs', hmem⟩ := hS p hp
  obtain ⟨hT, hAB⟩ := span_tangentConeAt_eq_map hp hpΦ hsnd hs hs' hmem
  obtain ⟨L', hc⟩ := L.exists_isCompl
  let κ : E →L[ℝ] L' := LinearMap.toContinuousLinearMap (L'.projectionOnto L hc.symm)
  have hκ : ∀ e, κ e = 0 ↔ e ∈ L := fun e => Submodule.projectionOnto_apply_eq_zero_iff hc.symm
  set A := fibreDeriv (fun q => (Φ q).1) p
  set B := fibreDeriv (fun q => (Φ.symm q).1) (Φ p)
  have hBA : B.comp A = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.coe_injective ((LinearMap.comp_eq_id_comm ℝ E).1 (congrArg
      (fun f : E →L[ℝ] E => (f : E →ₗ[ℝ] E)) hAB))
  have hd : fderiv ℝ (fun e => κ (Φ (e, p.2)).1) p.1 = κ.comp A :=
    (κ.hasFDerivAt.comp p.1 (hs.hasFDerivAt hpΦ)).fderiv
  have hF : IsLocalDefiningSubmersion {e | (e, p.2) ∈ S} p.1 fun e => κ (Φ (e, p.2)).1 := by
    refine ⟨{e | (e, p.2) ∈ Φ.source}, Φ.open_source.preimage (Continuous.prodMk_left p.2), hpΦ,
      fun e he => (κ.contDiff.contDiffAt.comp e (hs.1 (e, p.2) he)).contDiffWithinAt,
      Set.ext fun e => and_congr_left fun he => (hmem _ he).trans (hκ _).symm,
      B.comp L'.subtypeL, ContinuousLinearMap.ext fun v => ?_⟩
    rw [hd]
    have h : A (B v) = v := DFunLike.congr_fun hAB (v : E)
    show κ (A (B v)) = v
    rw [h]
    exact Submodule.projectionOnto_apply_left hc.symm v
  obtain ⟨c, F, hF', hker⟩ := hF.exists_isLocalEquation
  have hker' : LinearMap.ker (fderiv ℝ F p.1 : E →ₗ[ℝ] Fin c → ℝ) =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) := by
    rw [hker, hd, hT]
    ext v
    constructor
    · exact fun hv => ⟨A v, (hκ _).1 hv, DFunLike.congr_fun hBA v⟩
    · rintro ⟨w, hw, rfl⟩
      exact (hκ _).2 ((DFunLike.congr_fun hAB w).symm ▸ hw)
  refine ⟨c, F, ?_, hF', hker'⟩
  rw [← hF'.finrank_ker_add, hker', hS.finrank_span_tangentConeAt hp, add_comm]

variable {n d l r : ℕ} {k : Fin d → ℕ}

/-- An official family of bordisms in `ℝ^r` over the extended simplex restricts to a family of the
proofs in `ℝ^r` over the topological simplex. -/
theorem isBordismFamilyOfDimIn_restrict (σ : PBordSimplex r n d k l) :
    IsBordismFamilyOfDimIn n r (toGrid σ.I) (restrictStd (Total.toInf '' σ.M)) :=
  let h := (isParamFamilyIn_paramBundle σ).pull (stdIncl l)
  ⟨h.mem_box, h.eq_zero, h.isFibrewiseSubmanifold, h.isClosed,
    fun _ hK hKB => isCompact_of_isClosed_of_bounded h.isClosed h.bounded hK hKB,
    h.bounded, h.submersive⟩

/-- The topological simplex of dimension zero is a point. -/
local instance : Unique (TopologicalSimplex 0) := inferInstanceAs (Unique (stdSimplex ℝ (Fin 1)))

/-- Intervals over a point are constant, so they are smooth. -/
def intervalsOfPoint (I : IntervalGrid k 0) (i : Fin d) : IntSimplex (k i) 0 where
  a j _ := (I i).lo j default
  b j _ := (I i).hi j default
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := (I i).lo_lt_hi j _
  a_mono _ _ h _ := (I i).monotone_lo _ h
  b_mono _ _ h _ := (I i).monotone_hi _ h

theorem toGrid_intervalsOfPoint (I : IntervalGrid k 0) : toGrid (intervalsOfPoint I) = I :=
  funext fun i => IntervalFamily.ext
    (funext fun j => funext fun s => congrArg ((I i).lo j) (Subsingleton.elim _ s))
    (funext fun j => funext fun s => congrArg ((I i).hi j) (Subsingleton.elim _ s))

/-- A family of the proofs over a point is an official bordism. -/
theorem exists_pbordSimplex {I : IntervalGrid k 0} {M : Set (Point d 0)}
    (h : IsBordismFamilyOfDimIn n r I M) :
    ∃ σ : PBordSimplex r n d k 0, toGrid σ.I = I ∧ restrictStd (Total.toInf '' σ.M) = M := by
  let N : Set ((Fin r → ℝ) × (Fin d → ℝ)) := {y | inclPoint r (y, default) ∈ M}
  have hc : Continuous fun y : (Fin r → ℝ) × (Fin d → ℝ) =>
      (inclPoint r (y, default) : Point d 0) :=
    (continuous_inclPoint r).comp (Continuous.prodMk_left _)
  have hN : ∀ y ∈ N, ∃ (c : ℕ) (F : (Fin r → ℝ) × (Fin d → ℝ) → Fin c → ℝ),
      c + n = Module.finrank ℝ ((Fin r → ℝ) × (Fin d → ℝ)) ∧ IsLocalEquation N y F ∧
        LinearMap.ker (fderiv ℝ F y : (Fin r → ℝ) × (Fin d → ℝ) →ₗ[ℝ] Fin c → ℝ) =
          Submodule.span ℝ (tangentConeAt ℝ N y) := fun y hy =>
    exists_isLocalEquation (p := (y, default)) h.isFibrewiseSubmanifold hy
  have hbdd : Bornology.IsBounded (Prod.fst '' N) := by
    refine (Bornology.forall_isBounded_image_eval_iff).1 fun i => ?_
    refine (Bornology.forall_isBounded_image_eval_iff.2 h.bounded (i : ℕ)).subset ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, hy, rfl⟩, dif_pos i.2⟩
  obtain ⟨σ, hσI, hσM⟩ := PBordSimplex.exists_of_isSubmanifold (n := n) (intervalsOfPoint I) N
    (fun y hy i => h.mem_box _ hy i) hbdd
    (fun y hy hbox => h.isClosed _ (map_mem_closure (f := fun y => inclPoint r (y, default)) hc hy
      fun _ hz => hz) hbox)
    (fun y hy => let ⟨c, F, hF, hF', _⟩ := hN y hy; ⟨c, F, hF, hF'⟩) fun i j y hy h1 h2 => by
      obtain ⟨c, F, hF, hF', hker⟩ := hN y hy
      refine ⟨hy, c, F, hF, hF', fun _ _ => Submodule.mem_top, fun w _ => ?_⟩
      obtain ⟨e, he, hew⟩ := h.submersive _ hy i j ⟨h1, h2⟩
        fun m => if hm : i ≤ m then w ⟨m, hm⟩ else 0
      rw [verticalTangent_inclPoint h.eq_zero] at he
      obtain ⟨v, hv, rfl⟩ := he
      exact ⟨v, hker.ge hv, funext fun m => (hew m m.2).trans (dif_pos m.2)⟩
  have hmem : ∀ q, inclPoint r q ∈ restrictStd (Total.toInf '' σ.M) ↔ inclPoint r q ∈ M :=
    fun q => by
      show q ∈ inclPoint r ⁻¹' restrictStd (Total.toInf '' σ.M) ↔ _
      rw [inclPoint_preimage_restrictStd, hσM]
      show inclPoint r (q.1, default) ∈ M ↔ _
      rw [Subsingleton.elim default q.2]
  refine ⟨σ, hσI ▸ toGrid_intervalsOfPoint I, Set.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · obtain ⟨q, rfl⟩ := exists_inclPoint ((isBordismFamilyOfDimIn_restrict σ).eq_zero p hp)
    exact (hmem q).1 hp
  · obtain ⟨q, rfl⟩ := exists_inclPoint (h.eq_zero p hp)
    exact (hmem q).2 hp

/-- Over a point the restriction determines the official bordism. -/
theorem restrict_injective : Function.Injective fun σ : PBordSimplex r n d k 0 =>
    (toGrid σ.I, restrictStd (Total.toInf '' σ.M)) := fun σ τ h => by
  have hs : ∀ s : ExtSimplex 0, stdToExt default = s := fun s =>
    (ExtSimplex.eq_vertex_zero _).trans (ExtSimplex.eq_vertex_zero s).symm
  have hI : ∀ i, (σ.I i).toFamily = (τ.I i).toFamily := congrFun (congrArg Prod.fst h)
  refine PBordSimplex.ext (funext fun i => IntSimplex.ext (funext fun j => funext fun s => ?_)
    (funext fun j => funext fun s => ?_)) (Set.ext fun x => ?_)
  · rw [← hs s]
    exact congrFun (congrFun (congrArg IntervalFamily.lo (hI i)) j) default
  · rw [← hs s]
    exact congrFun (congrFun (congrArg IntervalFamily.hi (hI i)) j) default
  · have hx : ∀ M : Set (Total r d 0), x ∈ M ↔
        (((x.toInf.1, x.toInf.2.1), default) : Point d 0) ∈ restrictStd (Total.toInf '' M) :=
      fun M => by
        show _ ↔ (x.toInf.1, x.toInf.2.1, stdToExt (default : TopologicalSimplex 0)) ∈
          Total.toInf '' M
        rw [hs x.2.2]
        exact (Total.toInf_injective.mem_set_image (s := M)).symm
    have hM : restrictStd (Total.toInf '' σ.M) = restrictStd (Total.toInf '' τ.M) :=
      congrArg Prod.snd h
    rw [hx, hx, hM]

/-- **Bordisms without parameters.**  Over a point the families of bordisms of the proofs, in any
`ℝ^r` and of any dimension, with any directions and intervals, are the official ones. -/
def pointEquiv : PBordSimplex r n d k 0 ≃
    {p : IntervalGrid k 0 × Set (Point d 0) // IsBordismFamilyOfDimIn n r p.1 p.2} :=
  .ofBijective (fun σ => ⟨_, isBordismFamilyOfDimIn_restrict σ⟩)
    ⟨fun _ _ h => restrict_injective (congrArg Subtype.val h), fun p =>
      let ⟨σ, hI, hM⟩ := exists_pbordSimplex p.2
      ⟨σ, Subtype.ext (Prod.ext hI hM)⟩⟩

/-- The graph of a continuous map is a family of points. -/
theorem isFibrewiseSubmanifold_graph {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace P] {f : P → E} (hf : Continuous f) :
    IsFibrewiseSubmanifold 0 {q : E × P | q.1 = f q.2} := fun p _ => by
  let Φ : (E × P) ≃ₜ (E × P) :=
    { toFun q := (q.1 - f q.2, q.2)
      invFun q := (q.1 + f q.2, q.2)
      left_inv q := by simp
      right_inv q := by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨Φ.toOpenPartialHomeomorph, ⊥, mem_univ _, finrank_bot ℝ E, fun _ _ => rfl,
    isSmoothAlongFibres_of_contDiff_prod (g := fun x : E × E => x.1 - x.2)
      (contDiff_fst.sub contDiff_snd) hf,
    isSmoothAlongFibres_of_contDiff_prod (g := fun x : E × E => x.1 + x.2)
      (contDiff_fst.add contDiff_snd) hf, fun q _ => sub_eq_zero.symm⟩

/-- A point of the line which moves over a segment of parameters towards the origin and back, with a
corner in its path. -/
def corner : Set (Point 0 1) := {p | p.1.1 = Pi.single 0 |p.2.1 0 - 1 / 2|}

/-- The moving point with a corner in its path is a family of the proofs. -/
theorem isBordismFamilyOfDimIn_corner :
    IsBordismFamilyOfDimIn 0 1 (k := Fin.elim0) (fun i => i.elim0) corner := by
  have hc : Continuous fun s : TopologicalSimplex 1 => |s.1 0 - 1 / 2| :=
    (((continuous_apply 0).comp continuous_subtype_val).sub continuous_const).abs
  have hcl : IsClosed corner := isClosed_eq (continuous_fst.comp continuous_fst)
    ((continuous_single 0).comp (hc.comp continuous_snd))
  have hb : Bornology.IsBounded ((fun p : Point 0 1 => p.1.1) '' corner) := by
    refine (Bornology.forall_isBounded_image_eval_iff).1 fun j => ?_
    have hj : Continuous fun s : TopologicalSimplex 1 =>
        (Pi.single 0 |s.1 0 - 1 / 2| : ℕ → ℝ) j :=
      (continuous_apply j).comp ((continuous_single (A := fun _ : ℕ => ℝ) 0).comp hc)
    refine (isCompact_range hj).isBounded.subset ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p.2, (congrFun hp j).symm⟩
  have hz : ∀ p ∈ corner, ∀ j, 1 ≤ j → p.1.1 j = 0 := fun p hp j hj =>
    (congrFun hp j).trans (Pi.single_eq_of_ne (Nat.one_le_iff_ne_zero.1 hj) _)
  have hs : ∀ p ∈ closure corner, timeParam p ∈
      IntervalGrid.box (k := Fin.elim0) (l := 1) (fun i => i.elim0) → p ∈ corner :=
    fun p hp _ => hcl.closure_eq ▸ hp
  refine ⟨fun _ _ i => i.elim0, hz, ?_, hs,
    fun _ hK hKB => isCompact_of_isClosed_of_bounded hs hb hK hKB, hb, fun _ _ i => i.elim0⟩
  convert isFibrewiseSubmanifold_graph (E := (Fin 1 → ℝ) × (Fin 0 → ℝ))
    (f := fun s : TopologicalSimplex 1 => (fun _ => |s.1 0 - 1 / 2|, 0))
    ((continuous_pi fun _ => hc).prodMk continuous_const) using 1
  ext q
  show (fun j => if h : j < 1 then q.1.1 ⟨j, h⟩ else 0) = Pi.single 0 |q.2.1 0 - 1 / 2| ↔
    q.1 = (fun _ => |q.2.1 0 - 1 / 2|, 0)
  constructor
  · exact fun h => Prod.ext (funext fun j => by
      rw [Subsingleton.elim j 0]
      simpa using congrFun h 0) (Subsingleton.elim _ _)
  · intro h
    rw [h]
    funext j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]

/-- The moving point with a corner in its path does not extend to an official family over the
extended segment, in any `ℝ^r`: officially a family depends smoothly on its parameter. -/
theorem restrict_ne_corner {k : Fin 0 → ℕ} (σ : PBordSimplex r 0 0 k 1) :
    restrictStd (Total.toInf '' σ.M) ≠ corner := fun hσ => by
  let s₀ : TopologicalSimplex 1 := ⟨fun _ => 1 / 2, fun _ => by norm_num, by
    rw [Fin.sum_univ_two]; norm_num⟩
  have hp₀ : (((0, 0), s₀) : Point 0 1) ∈ corner := by
    show (0 : ℕ → ℝ) = Pi.single 0 |(1 / 2 : ℝ) - 1 / 2|
    simp
  rw [← hσ] at hp₀
  obtain ⟨x, hx, hxp⟩ := hp₀
  have hxs : x.2.2.1 0 = 1 / 2 :=
    congrFun (congrArg (fun z : TotalInf 0 1 => z.2.2.1) hxp) 0
  obtain ⟨-, c, F, -, hF, -, hsub⟩ := σ.submersion x hx
  obtain ⟨e, he, hew⟩ := hsub ![1, -1] ((mem_simplexDirection _).2 (by simp))
  obtain ⟨γ, hγ, hγ0, hγM⟩ := hF.exists_curve ⟨x, hx, rfl⟩ he
  -- the parameter and the position along the curve
  let L : Ambient r 0 1 →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp
    ((ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) _).comp (ContinuousLinearMap.snd ℝ _ _))
  let K : Ambient r 0 1 →L[ℝ] ℝ := (ContinuousLinearMap.proj (φ := fun _ : ℕ => ℝ) 0).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp ((inclLinear 0 r).comp (fibrePart r 0 1)))
  have hK : ∀ a, K a = extendZero r a.1 0 := fun a =>
    congrFun (congrArg Prod.fst (inclLinear_eq _)) 0
  have hL : HasDerivAt (L ∘ γ) 1 0 := by
    have h := L.hasFDerivAt.comp_hasDerivAt 0 hγ
    rwa [show L e = 1 from congrFun hew 0] at h
  have hK' : HasDerivAt (K ∘ γ) (K e) 0 := K.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hL0 : (L ∘ γ) 0 = 1 / 2 := by
    show (γ 0).2.2 0 = _
    rw [hγ0]
    exact hxs
  have hev : ∀ᶠ t in 𝓝 0, (K ∘ γ) t = |(L ∘ γ) t - 1 / 2| := by
    have h01 := hL.continuousAt.eventually (hL0 ▸ Ioo_mem_nhds (a := 0) (b := 1) (by norm_num)
      (by norm_num) : Ioo (0 : ℝ) 1 ∈ 𝓝 ((L ∘ γ) 0))
    filter_upwards [hγM, h01] with t ht htI
    obtain ⟨y, hy, hyt⟩ := ht
    have hsum : y.2.2.1 0 + y.2.2.1 1 = 1 := (Fin.sum_univ_two _).symm.trans y.2.2.2
    have hLy : (L ∘ γ) t = y.2.2.1 0 := congrArg (fun a : Ambient r 0 1 => a.2.2 0) hyt.symm
    rw [hLy] at htI ⊢
    let s : TopologicalSimplex 1 := ⟨y.2.2.1, Fin.forall_fin_two.2 ⟨htI.1.le, by linarith [htI.2]⟩,
      y.2.2.2⟩
    have hp : (((y.toInf.1, y.toInf.2.1), s) : Point 0 1) ∈ restrictStd (Total.toInf '' σ.M) :=
      ⟨y, hy, rfl⟩
    rw [hσ] at hp
    rw [Function.comp_apply, hK, ← hyt]
    exact (congrFun hp 0).trans (Pi.single_eq_same _ _)
  have hK0 : (K ∘ γ) 0 = 0 := by rw [hev.self_of_nhds, hL0, sub_self, abs_zero]
  have hmin : K e = 0 := IsLocalMin.hasDerivAt_eq_zero (hev.mono fun t ht => by
    rw [hK0, ht]
    exact abs_nonneg _) hK'
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 hL).abs
  have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 hK').abs
  rw [hmin] at h2
  refine absurd (tendsto_nhds_unique h1 (h2.congr' ?_)) (by norm_num)
  filter_upwards [nhdsWithin_le_nhds hev] with t ht
  simp only [zero_add, hK0, hL0, ht, sub_zero, smul_eq_mul, abs_mul, abs_abs]

/-- **The spaces of families.**  For every number of labels `m` and every choice of numbers of
intervals `K`, restriction to the topological simplices is a weak equivalence from the official
space of `m` disjoint bordisms to the space made of the families of the proofs. -/
theorem isWeakEquivalence_restriction (n d : ℕ) (m : HigherCat.SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((tupleComparison n d).app m).app K) :=
  isWeakEquivalence_tupleComparison (fun m k => hasSmoothing n d m k) m K

end Published2.Links.HigherBordism
