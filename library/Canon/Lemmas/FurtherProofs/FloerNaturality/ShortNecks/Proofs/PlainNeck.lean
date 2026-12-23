/-
Plain paths are short necks.
-/
import Canon.Lemmas.FloerTheory.SuturedTests.ShrunkData
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ThetaTorus
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainPath

/-!
# Plain paths are short necks

The cut-off of a plain path is one near the crossing of the coordinate circles of the torus.

## Main definitions

* `FurtherProofs.FloerNaturality.IsCrossingCutoff`: the cut-offs.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open HeegaardFloer SymmetricProductSpace FloerAnalysis.Scaling FloerAnalysis.PairBlend
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A cut-off on the torus that is one near the crossing of the coordinate circles and has its
values in `U`, off the disc at the puncture. -/
structure IsCrossingCutoff (U : Set AngleTorus) (χ : AngleTorus → ℝ) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ
  mem_Icc : ∀ e, χ e ∈ Icc (0 : ℝ) 1
  mem_of_ne_zero : ∀ e, χ e ≠ 0 → e ∈ U ∧ e ∉ (torusCoordinates.coord 0).source
  eventually_eq_one : ∀ᶠ e in 𝓝 (AngleTorus.mk 1 1), χ e = 1

/-- Every neighbourhood of the crossing has such a cut-off. -/
theorem exists_isCrossingCutoff {U : Set AngleTorus} (hU : U ∈ 𝓝 (AngleTorus.mk 1 1)) :
    ∃ χ, IsCrossingCutoff U χ := by
  have hO : IsOpen (interior U ∩ crossNbhd 1) := isOpen_interior.inter (isOpen_crossNbhd 1)
  obtain ⟨χ, hχ, hχI, hχ0, hχ1⟩ := exists_cutoff (S' := AngleTorus)
    (A := {AngleTorus.mk 1 1}) (K := interior U ∩ crossNbhd 1) isClosed_singleton (by
      rw [hO.interior_eq, singleton_subset_iff]
      exact ⟨mem_interior_iff_mem_nhds.2 hU, mk_one_mem_crossNbhd one_pos⟩)
  rw [nhdsSet_singleton] at hχ1
  refine ⟨χ, hχ, hχI, fun e he => ?_, hχ1⟩
  have h : e ∈ interior U ∩ crossNbhd 1 := by_contra fun h => he (hχ0 e h)
  exact ⟨interior_subset h.1, fun h' =>
    disjoint_left.1 (disjoint_torusCoord_source_crossNbhd one_le_two) h' h.2⟩

variable {D : PointedDiagram} {N : NeckPlace D} {c : BoundaryCoordinates D.Surface 1} {l : ℝ}
  {hc : IsShrunkCoordinate c N.coord l} {A : AnalyticData D} {J : D.target.Path D.d}
  {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {Y : MarkedSurface (ModelSurface c)} {K : ℝ≥0}
  {A' : AnalyticData (N.model hc)} {U : Set AngleTorus} {χ : AngleTorus → ℝ}

variable (N hc A A' χ) in
/-- The path `J` of the old diagram gives plain paths for the data `A'` of the model. -/
structure IsPlainBase (J : D.target.Path D.d) : Prop where
  isPath : A.IsPath J
  /-- It is the complex structure where a point is in the unit disc. -/
  eq_I : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ N.discTuples, ∀ v : Fin D.d → ℂ, J s x v = Complex.I • v
  /-- It is the complex structure where the data ask for it. -/
  eq_I_of_mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace D.Surface D.d,
    (∀ a ∈ points x, ¬ (a ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 a‖ ≤ 1 / 2)) →
      ∀ e, χ e ≠ 0 → gluePoint (oldMap c) (x, newMap c e) ∈ A'.nearDiagonal →
        ∀ v : Fin D.d → ℂ, J s x v = Complex.I • v

/-- **Plain paths are paths of the data.** -/
theorem IsPlainBase.isPath_plainPath (hJ : IsPlainBase N hc A A' χ J) (hY : IsNeckMarking c P Y)
    (hA' : IsNeckData N hc A K A') (hl : 16 * l ≤ 1) (hχ : IsCrossingCutoff U χ) :
    (markedData (D := N.model hc) Y A').IsPath (N.plainPath χ J Y) := by
  have hl0 := hc.pos
  have hsq : 2 * √l ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩) two_pos.le
  have h4l : 4 * l ≤ 2 * √l := by nlinarith [Real.sq_sqrt hl0.le, Real.sqrt_nonneg l]
  obtain ⟨hf, hf'⟩ := hY.contMDiffOn_neckOuter N.coord (1 / 2)
  have hg := A.isInvariantI_metric
  set A'' := markedData (D := N.model hc) Y A' with hA''
  have hg' := A''.isInvariantI_metric
  set K₀ : Set D.Surface := ((N.coord.coord 0).symm '' ball 0 1)ᶜ with hK₀
  have hb1 : ball (0 : ℂ) 1 ⊆ (N.coord.coord 0).target := by
    rw [N.target]; exact ball_subset_ball (by norm_num)
  have hK₀m : ∀ a, a ∉ K₀ ↔ a ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 a‖ < 1 := by
    refine fun a => ⟨fun ha => ?_, fun ha => not_not.2
      ⟨_, mem_ball_zero_iff.2 ha.2, (N.coord.coord 0).left_inv ha.1⟩⟩
    obtain ⟨w, hw, rfl⟩ := not_not.1 ha
    exact ⟨(N.coord.coord 0).map_target (hb1 hw), by
      rw [(N.coord.coord 0).right_inv (hb1 hw)]; exact mem_ball_zero_iff.1 hw⟩
  have hK₀c : IsCompact K₀ := ((N.coord.coord 0).symm.isOpen_image_of_subset_source isOpen_ball
    hb1).isClosed_compl.isCompact
  have hK₀f : K₀ ⊆ (neckOuter N.coord Y.map.toHomeomorph (1 / 2)).source := fun a ha =>
    (mem_neckOuter_source hc (by linarith) (by norm_num) _).2 fun h =>
      (hK₀m a).2 ⟨h.1, by linarith [h.2]⟩ ha
  obtain ⟨hχs, hχ0⟩ := contMDiff_torusFunction (c := c) hc.target hχ.contMDiff (fun e he => by
    by_contra h0
    obtain ⟨w, hw, rfl⟩ := he
    exact (hχ.mem_of_ne_zero _ h0).2 ((torusCoordinates.coord 0).map_target
      (torusCoordinates_target ▸ ball_subset_ball (by norm_num) hw)))
  have hχI : ∀ z, torusFunction c χ z ∈ Icc (0 : ℝ) 1 := fun z => by
    rw [torusFunction]
    split_ifs
    exacts [hχ.mem_Icc _, ⟨le_rfl, zero_le_one⟩]
  have hcore : torusCore c ⊆ innerSide c N.coord (1 / 2) := by
    rintro _ ⟨e, he, rfl⟩
    refine Or.inl ((newMap c).map_source ?_)
    rw [newMap_source c hc.target]
    exact fun h => he (image_mono (closedBall_subset_ball (by norm_num)) h)
  have hsplit : IsNearlySymmetricPathFor SymmetricProductSpace.mk _ A''.metric
      (N.plainPath χ J Y) := isNearlySymmetricPathFor_splitPath _ _ _ hf hf' (K₀ := K₀)
    (K₁ := Y.map '' torusCore c) (V := A.nearDiagonal ∪ N.discTuples) (g := A.metric) hK₀c hK₀f
    ((isCompact_torusCore c hc.target).image Y.map.continuous) (image_mono hcore)
    (A.diagonal_subset.trans subset_union_left) (fun x ⟨a, ha, ha0⟩ => Or.inr
      ⟨a, ha, ((hK₀m a).1 ha0).1, mem_ball_zero_iff.2 ((hK₀m a).1 ha0).2⟩) hg
    (isNearlySymmetricPathFor_union hJ.isPath hJ.eq_I) (hχs.comp Y.map.symm.contMDiff)
    (fun e => hχI _) (fun e he => hχ0 _ fun h => he ⟨_, h, Y.map.apply_symm_apply e⟩) hg'
    fun x hx v w => ?_
  · exact FarFloer.Sutured.isNearlySymmetricPathFor_mono A''.diagonal_subset subset_union_right
      (isNearlySymmetricPathFor_union hsplit (V' := A''.nearDiagonal) fun s hs y hy =>
        N.plainPath_apply_of_forall hc hY (by linarith) fun x e he hx hxy h0 =>
          hJ.eq_I_of_mem s hs x hx.1 e h0 (by
            obtain ⟨y', hy', hyy⟩ := (nearDiagonal_markedData (D := N.model hc) Y A').le hy
            have h3 : y' = gluePoint (oldMap c) (x, newMap c e) :=
              (SymFamily.symmetricHomeomorph Y.map).injective
                (hyy.trans (hxy.symm.trans (map_gluePoint Y x (newMap c e)).symm))
            exact h3 ▸ hy'))
  · have hxo : x ∈ (oldMap c).source := (hK₀f hx).1.1
    have hd : ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Y.map ∘ oldMap c) x u) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map (oldMap c x) (Stab.planeDeriv (oldMap c) x u) := fun u =>
      DFunLike.congr_fun (mfderiv_comp x (Y.map.mdifferentiable (by simp) _)
        (((contMDiffOn_real (contMDiffOn_oldMap c).1).contMDiffAt
          ((oldMap c).open_source.mem_nhds hxo)).mdifferentiableAt (by simp))) u
    have h1 := metric_markedData (D := N.model hc) Y A' (oldMap c x)
      (Stab.planeDeriv (oldMap c) x (-(Complex.I * v))) (Stab.planeDeriv (oldMap c) x w)
    have h2 : Complex.I * (-(Complex.I * v)) = v := by
      rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; ring
    have h3 := hY.old x hxo (-(Complex.I * v))
    have h4 := mfderiv_mul_I (oldMap c) (contMDiffOn_oldMap c).1 hxo (-(Complex.I * v))
    have h5 := hA'.metric_old x hxo (fun h => (hK₀m x).2 ?_ hx) v w
    · rw [h2] at h3 h4
      have h6 := (hd v).symm.trans (h3.trans (congrArg (Complex.I * ·) (hd _)))
      refine Eq.trans ?_ (h1.trans ((congrArg (fun a : ℂ => A'.metric.inner (oldMap c x) a
        (Stab.planeDeriv (oldMap c) x w)) h4.symm).trans h5))
      exact congrArg₂ (fun a b : ℂ => A''.metric.inner (Y.map (oldMap c x)) a b)
        ((hd v).trans h6) (hd w)
    · obtain ⟨h7, h8⟩ := (hc.oldMap_mem_innerSide_iff h4l hxo).1 h
      exact ⟨h7, by linarith⟩

variable {b : ℝ} {X : MarkedSurface (ModelSurface c)}
  {Q : (markedDiagram (N.model hc) X).target.Path (D.d + 1)}

/-- A short neck is a product on the split tuples. -/
theorem IsShortNeck.exists_split (h : IsShortNeck N hc A J U K b P X A' Q) (hb : 4 * l ≤ 2 * √b)
    (hb4 : 2 * √b < 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : SymmetricProductSpace D.Surface D.d}
    (hx : ∀ a ∈ points x, ¬ (a ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 a‖ ≤ 2 * √b))
    {e : X.Carrier} (he : e ∈ neckInner N.coord X.map.toHomeomorph (√b / 2)) :
    ∃ L : D.target.Path D.d, A.IsPath L ∧ (e ∈ X.map '' (newMap c '' U) → L s x = J s x) ∧
      ∀ (ξ : Fin D.d → ℂ) (τ : ℂ), Q s (glueTuple X (x, e)) (glueDeriv X (x, e) (ξ, τ)) =
        glueDeriv X (x, e) (L s x ξ, Complex.I * τ) := by
  obtain ⟨L, hL, hLJ, hQ⟩ := h.split s hs (x, e) ((mem_splitChart_source _ _ _).2
    ⟨fun a ha => (mem_neckOuter_source hc hb hb4 _).2 (hx a ha), he⟩)
  refine ⟨L, hL, hLJ, fun ξ τ => ?_⟩
  have h1 := hQ ξ τ
  rw [splitDeriv_neckOuter X (by linarith [Real.sqrt_nonneg b])] at h1
  exact h1

/-- Every point of the torus off the disc at the puncture is inside every circle of the neck. -/
theorem map_newMap_mem_neckInner (hc : IsShrunkCoordinate c N.coord l) {e : AngleTorus}
    (he : e ∉ (torusCoordinates.coord 0).source) (ρ : ℝ) :
    e ∈ (newMap c).source ∧ X.map (newMap c e) ∈ neckInner N.coord X.map.toHomeomorph ρ := by
  have h : e ∈ (newMap c).source := by
    rw [newMap_source c hc.target]
    exact notMem_small_disc torusCoordinates he
  exact ⟨h, mem_image_of_mem _ (Or.inl ((newMap c).map_source h))⟩

/-- Where a short neck is the complex structure and the point inside is in `U`, so is `J`. -/
theorem IsShortNeck.eq_I_of_eq_I (h : IsShortNeck N hc A J U K b P X A' Q) (hb : 4 * l ≤ √b / 2)
    (hb4 : 2 * √b < 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : SymmetricProductSpace D.Surface D.d}
    (hx : ∀ a ∈ points x, ¬ (a ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 a‖ ≤ 2 * √b))
    {e : AngleTorus} (he : e ∈ U) (heT : e ∉ (torusCoordinates.coord 0).source)
    (hQ : ∀ v : Fin (D.d + 1) → ℂ, Q s (glueTuple X (x, X.map (newMap c e))) v = Complex.I • v)
    (v : Fin D.d → ℂ) : J s x v = Complex.I • v := by
  have hb0 := Real.sqrt_nonneg b
  obtain ⟨L, -, hLJ, hL⟩ := h.exists_split (by linarith) hb4 hs hx
    (map_newMap_mem_neckInner hc heT _).2
  rw [← hLJ ⟨_, ⟨e, he, rfl⟩, rfl⟩]
  have h1 := (hL v 0).symm.trans (hQ _)
  rw [← glueDeriv_smul_I (N := N) hc h.toIsNeckMarking (by linarith) hb4
    ⟨hx, (map_newMap_mem_neckInner hc heT _).2⟩] at h1
  exact congrArg Prod.fst ((bijective_glueDeriv (N := N) hc h.toIsNeckMarking (by linarith) hb4
    ⟨hx, (map_newMap_mem_neckInner hc heT _).2⟩).1 h1)

/-- A short neck shows that `J` is the complex structure on the tuples outside the circle of its
middle with a point in the unit disc. -/
theorem IsShortNeck.eq_I_of_mem_discTuples (h : IsShortNeck N hc A J U K b P X A' Q)
    (hU : AngleTorus.mk 1 1 ∈ U) (hb : 4 * l ≤ √b / 2) (hb1 : b < 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {x : SymmetricProductSpace D.Surface D.d}
    (hx : ∀ a ∈ points x, ¬ (a ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 a‖ ≤ 2 * √b))
    (hxD : x ∈ N.discTuples) (v : Fin D.d → ℂ) : J s x v = Complex.I • v := by
  have hl0 := hc.pos
  have hb0 : 0 < √b := by linarith
  have hbs := Real.sq_sqrt (Real.sqrt_pos.1 hb0).le
  have hb1' : √b < 1 := by rwa [Real.sqrt_lt' one_pos, one_pow]
  obtain ⟨a, ha, has, ha1⟩ := hxD
  have ha2 := not_le.1 fun h' => hx a ha ⟨has, h'⟩
  refine h.eq_I_of_eq_I hb (by linarith) hs hx hU (mk_notMem_torusCoord_source 1).1
    (h.eq_I s hs _ ⟨X.map (oldMap c a), ?_, mem_image_of_mem _ ((oldMap_mem_neckBand_iff
      (hc.mem_oldMap_source fun h' => by linarith [h'.2])).2
        ⟨has, by nlinarith, mem_ball_zero_iff.1 ha1⟩)⟩) v
  rw [points_glueTuple]
  exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem (X.map ∘ oldMap c) ha)

/-- A path that is `J` outside the circle `‖ζ‖ = 1 / 2` and the complex structure where a point is
in the unit disc gives plain paths for the data of a short neck, and is `J` outside the circle of
its middle. -/
theorem IsShortNeck.isPlainBase (h : IsShortNeck N hc A J U K b P X A' Q)
    (hU : AngleTorus.mk 1 1 ∈ U) (hlb : l ≤ b) (hb : 64 * b ≤ 1) (hχ : IsCrossingCutoff U χ)
    {J' : D.target.Path D.d} (hJ' : A.IsPath J')
    (hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ N.discTuples, ∀ v : Fin D.d → ℂ, J' s x v = Complex.I • v)
    (hJJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      (∀ a ∈ points x, ¬ (a ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 a‖ ≤ 1 / 2)) →
        J' s x = J s x) :
    IsPlainBase N hc A A' χ J' ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace D.Surface D.d,
      (∀ a ∈ points x, ¬ (a ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 a‖ ≤ 2 * √b)) →
        J' s x = J s x := by
  have hl0 := hc.pos
  have hb0 : 0 < √b := Real.sqrt_pos.2 (hl0.trans_le hlb)
  have hbs := Real.sq_sqrt (hl0.trans_le hlb).le
  have hb8 : √b ≤ 1 / 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hl4 : 4 * l ≤ √b / 2 := by nlinarith
  refine ⟨⟨hJ', hJI, fun s hs x hx e he hA v => ?_⟩, fun s hs x hx => ?_⟩
  · rw [hJJ s hs x hx]
    refine h.eq_I_of_eq_I hl4 (by linarith) hs (fun a ha h' => hx a ha ⟨h'.1, by linarith [h'.2]⟩)
      (hχ.mem_of_ne_zero e he).1 (hχ.mem_of_ne_zero e he).2 (fun v => h.isPath.2.1 s hs _ ?_ v) v
    exact (nearDiagonal_markedData (D := N.model hc) X A').ge ⟨_, hA, map_gluePoint X x _⟩
  · by_cases hxD : x ∈ N.discTuples
    · exact ContinuousLinearMap.ext fun v => (hJI s hs x hxD v).trans
        (h.eq_I_of_mem_discTuples hU hl4 (by linarith) hs hx hxD v).symm
    · exact hJJ s hs x fun a ha h' => hxD ⟨a, ha, h'.1, mem_ball_zero_iff.2 (by linarith [h'.2])⟩

section Plain

variable {J' : D.target.Path D.d} (hJ' : IsPlainBase N hc A A' χ J') (hY : IsNeckMarking c P Y)
  (hχ : IsCrossingCutoff U χ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
include hJ' hY hχ hs

/-- Plain paths are the complex structure where a point is in a band of the neck. -/
theorem IsPlainBase.plainPath_eq_I (hl : 16 * l ≤ 1)
    {y : SymmetricProductSpace Y.Carrier (D.d + 1)}
    (hy : ∃ a ∈ points y, a ∈ Y.map '' neckBand c N.coord b 1) (v : Fin (D.d + 1) → ℂ) :
    N.plainPath χ J' Y s y v = Complex.I • v := by
  obtain ⟨a, ha, hab⟩ := hy
  refine N.plainPath_apply_of_forall hc hY (by linarith [hc.pos]) (fun x e he hx hxy h0 w => ?_) v
  rw [← hxy, points_glueTuple, Multiset.mem_cons] at ha
  obtain ⟨_, ⟨a', ⟨ha', hac, hab⟩, rfl⟩, rfl⟩ := hab
  rcases ha with ha | ha
  · exact absurd ⟨e, rfl, (Y.map.injective ha).symm⟩ (oldMap_notMem_newMap_image c ha' (T := {e})
      (disjoint_singleton_right.2 (hχ.mem_of_ne_zero e h0).2) hc.target)
  · obtain ⟨a'', ha'', haa⟩ := Multiset.mem_map.1 ha
    have h1 : a'' ∈ (oldMap c).source :=
      hc.mem_oldMap_source fun h => hx.1 a'' ha'' ⟨h.1, by linarith [h.2]⟩
    obtain rfl := (oldMap c).injOn h1 ha' (Y.map.injective haa)
    exact hJ'.eq_I s hs x ⟨a'', ha'', hac, mem_ball_zero_iff.2 hab.2⟩ w

/-- **Plain paths are products**, of a path that is the given one where the cut-off is one and where
the given one is the complex structure. -/
theorem IsPlainBase.exists_split (hlb : l ≤ b) (hb : 64 * b ≤ 1)
    {p : SymmetricProductSpace D.Surface D.d × Y.Carrier}
    (hp : p ∈ (splitChart (d := D.d) (neckOuter N.coord Y.map.toHomeomorph (2 * √b))
      (isOpen_neckInner Y.map.toHomeomorph (√b / 2)) (disjoint_neckOuter_neckInner
        Y.map.toHomeomorph (by linarith [Real.sqrt_nonneg b]))).source) :
    ∃ L : D.target.Path D.d, A.IsPath L ∧
      (p.2 ∈ Y.map '' (newMap c '' {e | χ e = 1}) ∨
        (∀ v : Fin D.d → ℂ, J' s p.1 v = Complex.I • v) → L s p.1 = J' s p.1) ∧
      ∀ (ξ : Fin D.d → ℂ) (τ : ℂ), N.plainPath χ J' Y s (appendPoint (SymmetricProductSpace.map
            (neckOuter N.coord Y.map.toHomeomorph (2 * √b)) p.1, p.2))
          (splitDeriv (neckOuter N.coord Y.map.toHomeomorph (2 * √b))
            (isOpen_neckInner Y.map.toHomeomorph (√b / 2))
            (disjoint_neckOuter_neckInner Y.map.toHomeomorph (by linarith [Real.sqrt_nonneg b]))
            p (ξ, τ)) =
        splitDeriv (neckOuter N.coord Y.map.toHomeomorph (2 * √b))
          (isOpen_neckInner Y.map.toHomeomorph (√b / 2))
          (disjoint_neckOuter_neckInner Y.map.toHomeomorph (by linarith [Real.sqrt_nonneg b]))
          p (L s p.1 ξ, Complex.I * τ) := by
  have hl0 := hc.pos
  have hb0 : 0 < √b := Real.sqrt_pos.2 (hl0.trans_le hlb)
  have hbs := Real.sq_sqrt (hl0.trans_le hlb).le
  have hb8 : √b ≤ 1 / 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hl4 : 4 * l ≤ 2 * √b := by nlinarith
  have h01 : ∀ z, torusFunction c χ z ∈ Icc (0 : ℝ) 1 := fun z => by
    rw [torusFunction]
    split_ifs
    exacts [hχ.mem_Icc _, ⟨le_rfl, zero_le_one⟩]
  obtain ⟨hp1, hp2⟩ := (mem_splitChart_source _ _ _).1 hp
  have hp1' := fun a ha => (mem_neckOuter_source hc hl4 (by linarith) _).1 (hp1 a ha)
  refine ⟨scaledPath (fun _ _ => torusFunction c χ (Y.map.symm p.2)) J',
    isNearlySymmetricPathFor_scaledPath A.diagonal_subset A.isInvariantI_metric hJ'.isPath
      contMDiffOn_const fun _ _ _ => h01 _, ?_, fun ξ τ => ?_⟩
  · show _ → scaleToI _ (modelMap (J' s p.1)) = _
    rintro (⟨_, ⟨e, he, rfl⟩, hpe⟩ | hI)
    · have he' : e ∈ (newMap c).source := (map_newMap_mem_neckInner (X := Y) hc
        (hχ.mem_of_ne_zero e (by rw [he]; exact one_ne_zero)).2 0).1
      have h1 : torusFunction c χ (Y.map.symm p.2) = 1 := by
        rw [← hpe, Y.map.symm_apply_apply, torusFunction, if_pos ((newMap c).map_source he'),
          (newMap c).left_inv he', he]
      rw [h1]
      exact scaleToI_one (ContinuousLinearMap.ext fun v => hJ'.isPath.1.1 s hs p.1 v)
        (isUnit_scaling A.diagonal_subset A.isInvariantI_metric hJ'.isPath hs
          ⟨zero_le_one, le_rfl⟩ p.1).1
    · have h1 : modelMap (J' s p.1) = mulI (Fin D.d → ℂ) := ContinuousLinearMap.ext hI
      rw [h1, scaleToI_mulI]
      exact h1.symm
  · have h2 := N.plainPath_apply (χ := χ) hc hY (hJ'.eq_I s hs) hl4 (by linarith)
      (p := p) ⟨hp1', image_mono (innerSide_mono (by linarith)) hp2⟩ ξ τ
    rw [splitDeriv_neckOuter Y (by linarith)]
    exact h2

end Plain

/-- **Plain paths are short necks.** -/
theorem IsPlainBase.isShortNeck_plainPath {J' : D.target.Path D.d}
    (hJ' : IsPlainBase N hc A A' χ J') (hY : IsNeckMarking c P Y) (hA' : IsNeckData N hc A K A')
    (hlb : l ≤ b) (hb : 64 * b ≤ 1) (hχ : IsCrossingCutoff U χ)
    (hJJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace D.Surface D.d,
      (∀ a ∈ points x, ¬ (a ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 a‖ ≤ 2 * √b)) →
        J' s x = J s x) :
    IsShortNeck N hc A J {e | χ e = 1} K b P Y A' (N.plainPath χ J' Y) := by
  have hl0 := hc.pos
  have hbs := Real.sq_sqrt (hl0.trans_le hlb).le
  have hb8 : √b ≤ 1 / 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  refine ⟨hY, hA', hJ'.isPath_plainPath hY hA' (by linarith) hχ,
    fun s hs y => hJ'.plainPath_eq_I hY hχ hs (by linarith), fun s hs p hp => ?_⟩
  obtain ⟨L, hL, hLJ, hQ⟩ := hJ'.exists_split hY hχ hs hlb hb hp
  refine ⟨L, hL, fun h => (hLJ (.inl h)).trans (hJJ s hs p.1 fun a ha => ?_), hQ⟩
  exact (mem_neckOuter_source hc (by nlinarith [Real.sqrt_nonneg b]) (by linarith) _).1
    (((mem_splitChart_source _ _ _).1 hp).1 a ha)

end FurtherProofs.FloerNaturality

end
