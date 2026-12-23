/-
Short necks over one marked surface are joined to plain necks.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.JoinedNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MovingNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainData
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ShrunkNecks

/-!
# Short necks over one surface and plain necks

Over one marked surface, a sufficiently short neck is joined to the plain neck at the same place,
through data all of whose discs have positive index.

## Main results

* `FurtherProofs.FloerNaturality.IsShortNeck.of_le`: short necks for larger numbers.
* `FurtherProofs.FloerNaturality.exists_forall_isPositivePath`: the discs on short necks have
  positive index.
* `FurtherProofs.FloerNaturality.exists_forall_isJoined_plainPath`: short necks are joined to
  plain necks.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab SymmetricProductSpace
open FloerAnalysis.SymFamily FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Wider

variable {D : PointedDiagram} {N : NeckPlace D} {c : BoundaryCoordinates D.Surface 1} {l b b' : ℝ}
  {hc : IsShrunkCoordinate c N.coord l} {A : AnalyticData D} {J : D.target.Path D.d}
  {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {X : MarkedSurface (ModelSurface c)} {K : ℝ≥0}
  {A' : AnalyticData (N.model hc)} {U : Set AngleTorus}
  {Q : (markedDiagram (N.model hc) X).target.Path (D.d + 1)}

/-- **A short neck** is one for larger numbers. -/
theorem IsShortNeck.of_le (h : IsShortNeck N hc A J U K b P X A' Q) (hbb : b ≤ b')
    (hl : 4 * l ≤ 2 * √b) (hb' : 64 * b' ≤ 1) (hU : Disjoint (torusCoordinates.coord 0).source U) :
    IsShortNeck N hc A J U K b' P X A' Q := by
  have hb0 : 0 < √b := by linarith [hc.pos]
  have hbs := Real.sq_sqrt (Real.sqrt_pos.1 hb0).le
  have hb8 : √b' ≤ 1 / 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hbb' := Real.sqrt_le_sqrt hbb
  refine ⟨h.toIsNeckMarking, h.toIsNeckData, h.isPath, fun s hs y ⟨a, ha, hab⟩ => ?_,
    fun s hs p hp => ?_⟩
  · obtain ⟨_, ⟨x, ⟨hx, hxc, hxb⟩, rfl⟩, rfl⟩ := hab
    exact h.eq_I s hs y ⟨_, ha, mem_image_of_mem _ ⟨x, ⟨hx, hxc, hbb.trans_lt hxb.1, hxb.2⟩, rfl⟩⟩
  · obtain ⟨hp1, q, hq, hqp⟩ := (mem_splitChart_source _ _ _).1 hp
    have hx := fun a ha => (mem_neckOuter_source hc (by linarith) (by linarith) _).1 (hp1 a ha)
    rw [splitDeriv_neckOuter X (by linarith)]
    by_cases hqb : q ∈ innerSide c N.coord (√b / 2)
    · exact h.exists_split hl (by linarith) hs
        (fun a ha h' => hx a ha ⟨h'.1, by linarith [h'.2]⟩) ⟨q, hqb, hqp⟩
    obtain hq' | ⟨x, ⟨hxs, hxc, hxb⟩, rfl⟩ := id hq
    · exact (hqb (Or.inl hq')).elim
    have hxb' : √b / 2 ≤ ‖N.coord.coord 0 x‖ := not_lt.1 fun h' =>
      hqb (Or.inr ⟨x, ⟨hxs, hxc, mem_ball_zero_iff.2 h'⟩, rfl⟩)
    rw [mem_preimage, mem_ball_zero_iff] at hxb
    refine ⟨complexStructurePath _, A.isPath_complexStructurePath, fun ⟨_, he, he'⟩ =>
      (oldMap_notMem_newMap_image c hxs hU hc.target
        (X.map.injective (he'.trans hqp.symm) ▸ he)).elim, fun ξ τ => ?_⟩
    refine (h.eq_I s hs _ ⟨p.2, ?_, hqp ▸ mem_image_of_mem _
      ⟨x, ⟨hxs, hxc, by nlinarith, by linarith⟩, rfl⟩⟩ _).trans
        (glueDeriv_smul_I hc h.toIsNeckMarking (by linarith) (by linarith)
          ⟨hx, image_mono (innerSide_mono (by linarith)) ⟨_, hq, hqp⟩⟩ ξ τ).symm
    exact (points_glueTuple X p).symm ▸ Multiset.mem_cons_self _ _

end Wider

variable {D : PointedDiagram} {N : NeckPlace D} {A : AnalyticData D} {S : Set D.Generator}
  {c : BoundaryCoordinates D.Surface 1} (hc : IsShrunkCoordinate c N.coord (1 / 2))
  {U : Set AngleTorus} {χ : AngleTorus → ℝ}

/-- The generators of a path whose discs have positive index are closed under classes. -/
theorem mem_of_isPositivePath_marked {Z : MarkedSurface D.Surface}
    {J : (markedDiagram D Z).target.Path D.d}
    (h : IsPositivePath (D := markedDiagram D Z) (markedGenerator D Z '' S) J) : ∀ x ∈ S,
    ∀ y : D.Generator, Nonempty (Degeneration.Cls D.lower D.upper x y) → y ∈ S := by
  rintro x hx y ⟨φ⟩
  obtain ⟨y', hy', he⟩ := h.mem _ (mem_image_of_mem _ hx) (markedGenerator D Z y)
    ⟨D.pushClass Z.map Z.isOrientationPreservingOn x.1 y.1 φ⟩
  exact (markedGenerator D Z).injective he ▸ hy'

/-- A path of the data is a constant curve. -/
theorem isContinuousCurve_const {Z : MarkedSurface D.Surface}
    {J : (markedDiagram D Z).target.Path D.d} (hJ : (markedData Z A).IsPath J) :
    IsContinuousCurve A.nearDiagonal (fun _ => Z) fun _ => J := by
  have hm : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin D.d → ℂ).tangent)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin D.d → ℂ).tangent) ∞
      fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d) =>
        (a.1.2, a.2) :=
    (contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact isContinuousCurve_of_contMDiffOn A.isOpen_nearDiagonal A.diagonal_subset Z
    (fun _ s hs x hx => hJ.2.1 s hs x ((nearDiagonal_markedData Z A).ge hx))
    (hJ.1.2.comp hm.contMDiffOn fun a ha => ⟨ha.1.2, mem_univ _⟩)

/-- The complex structure of the torus is one of its structures. -/
theorem isTorusStructure_torusComplexStructure : IsTorusStructure torusComplexStructure where
  isAlmostComplexPath := ComplexStructurePath.isAlmostComplexPath_smul_I
  pos _ u hu := by
    have h : (starRingEnd ℂ) u * (Complex.I * u) = Complex.I * (Complex.normSq u : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    refine (Complex.normSq_pos.2 hu).trans_eq (Eq.symm ((congrArg Complex.im h).trans ?_))
    simp
  eq_I _ _ _ := rfl

section Ends

variable (hA : N.IsQuiet A) {Z : MarkedSurface D.Surface} (hZ : N.IsKeptBy Z)
  {J : (markedDiagram D Z).target.Path D.d} (hJ : (markedData Z A).IsPath J)
  (hpos : IsPositivePath (D := markedDiagram D Z) (markedGenerator D Z '' S) J) (hk : D.k = 1)
  {B : ℕ} (hB : HasLowDomainBound D S B)

include hA hZ hJ hpos hk hB

/-- **Short necks over one marked surface** have discs of positive index. -/
theorem exists_forall_isPositivePath {κ : Type*} [TopologicalSpace κ] [CompactSpace κ]
    [SeqCompactSpace κ] {P : κ → EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} (hP : Continuous P)
    (hP' : ∀ i, IsTorusStructure (P i)) (hU : U ∈ 𝓝 (AngleTorus.mk 1 1)) (K : ℝ≥0) :
    ∃ δ > 0, ∀ N' : NeckPlace (markedDiagram D Z), IsMatched N.coord N'.coord Z.map →
      ∀ b ∈ Ioo 0 δ, ∀ l ≤ b, ∀ (k : BoundaryCoordinates Z.Carrier 1)
        (hk : IsShrunkCoordinate k N'.coord l) (i : κ) (X : MarkedSurface (ModelSurface k))
        (A' : AnalyticData (N'.model hk))
        (Q : (markedDiagram (N'.model hk) X).target.Path (D.d + 1)),
        IsShortNeck N' hk (markedData Z A) J U K b (P i) X A' Q →
          IsPositivePath (D := markedDiagram (N'.model hk) X) (markedGenerator (N'.model hk) X ''
            N'.generators hk (markedGenerator D Z '' S)) Q := by
  obtain ⟨N₀, hN₀⟩ := hZ.exists_isMatched
  obtain ⟨δ, hδ, H⟩ := eventually_isPositivePath_of_isShortNeck (c := fun _ => Z) K hP hP'
    (isContinuousCurve_const hJ) (fun _ => hJ) hpos hA hN₀ hk hB hU
  exact ⟨δ, hδ, H.self_of_nhds⟩

/-- **A short neck over a marked surface** is joined to plain necks. -/
theorem exists_forall_isJoined_plainPath (hχ : IsCrossingCutoff univ χ)
    (hU : U ∈ 𝓝 (AngleTorus.mk 1 1)) (C : ℝ≥0) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} (hP : IsTorusStructure P) :
    ∃ δ > 0, ∀ b ∈ Ioo 0 δ, ∀ (X : MarkedSurface (N.model hc).Surface) Q,
      IsNeckOver N hc A J U C r P b X Q → ∃ M : PlaceOver N Z, Real.exp (-M.length) / 2 ≤ b ∧
        ∀ {A₁ B : AnalyticData (N.model hc)} (h₁ : (markedData X A₁).IsPath Q)
          (hB : (markedData (D := N.model hc) (M.surface hc) B).IsPath (M.plainPath χ J)), ∃ hp hp',
          PositiveDatum.IsJoined (D := N.model hc) (S := N.generators hc S) ⟨X, A₁, Q, h₁, hp⟩
            ⟨M.surface hc, B, M.plainPath χ J, hB, hp'⟩ := by
  obtain ⟨χ', hχ'⟩ := exists_isCrossingCutoff (inter_mem hU hχ.eventually_eq_one)
  obtain ⟨c₀, hc₀, -⟩ := exists_isShrunkCoordinate N.coord N.target hr.1 hr.2
  let N₀ : NeckPlace D := ⟨c₀, hc₀.target, disjoint_source_of_shrunk hc₀ N.disjoint⟩
  have hs : ∀ a ∈ (c₀.coord 0).source, a ∈ (N.coord.coord 0).source := fun a ha =>
    ((hc₀.mem_source a).1 ha).1
  obtain ⟨δ, hδ, H⟩ := exists_forall_isPositivePath (N := N₀)
    (fun x ⟨a, ha, has⟩ => hA x ⟨a, ha, hs a has⟩) (fun x hx => hZ x (hs x hx)) hJ hpos hk hB
    (P := fun s : Icc (0 : ℝ) 1 => scaledStructure P s)
    ((continuous_scaledStructure hP).comp continuous_subtype_val)
    (fun s => isTorusStructure_scaledStructure hP s) hχ'.eventually_eq_one C
  obtain ⟨C', hC'⟩ := hA.exists_isNeckData_marked
  obtain ⟨δ', hδ', H'⟩ := exists_forall_isPositivePath hA hZ hJ hpos hk hB
    (P := fun _ : Unit => torusComplexStructure) continuous_const
    (fun _ => isTorusStructure_torusComplexStructure) hχ'.eventually_eq_one C'
  have hr0 := hr.1
  refine ⟨min δ' (min (r * δ) (r ^ 2 / 64)), by positivity, fun b hb X Q h => ?_⟩
  obtain ⟨hb₁, hb₂, hb₃⟩ := by simpa only [lt_min_iff] using hb.2
  have hb0 := hb.1
  cases h with
  | mk N' hN t ht hbt hc' N₁ hr' hc₁ X A' Q h =>
  rename_i c' l
  refine ⟨⟨N', hN, t, ht, c', hc'⟩, hbt, fun {A₁ B} h₁ hB => ?_⟩
  have hl0 := hc₁.pos
  have el := eq_of_isShrunkCoordinate hc' (isShrunkCoordinate_trans hr' hc₁)
  have hlb : l ≤ b / r := (le_div_iff₀' hr0).2 (el ▸ hbt)
  have hb64 : 64 * (b / r) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hr0]
    nlinarith [hr.2]
  have hl2 : 2 * l ≤ √b := Real.le_sqrt_of_sq_le (by
    have h1 : (r * l) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) (el ▸ hbt) 2
    have h2 : r ^ 2 * (2 * l) ^ 2 ≤ r ^ 2 * b := by nlinarith
    exact le_of_mul_le_mul_left h2 (by positivity))
  have hχ₀ : IsCrossingCutoff {e | χ' e ≠ 0} χ' := ⟨hχ'.contMDiff, hχ'.mem_Icc,
    fun e he => ⟨he, (hχ'.mem_of_ne_zero e he).2⟩, hχ'.eventually_eq_one⟩
  have hone : AngleTorus.mk 1 1 ∈ {e | χ' e ≠ 0} :=
    hχ'.eventually_eq_one.self_of_nhds.trans_ne one_ne_zero
  have hneck := (h.mono fun e he => (hχ'.mem_of_ne_zero e he).1.1).of_le
    ((le_div_iff₀' hr0).2 (mul_le_of_le_one_left hb0.le hr.2)) (by linarith) hb64
    (disjoint_right.2 fun e he => (hχ'.mem_of_ne_zero e he).2)
  have hI := fun (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) x (hx : x ∈ N'.discTuples) (v : Fin D.d → ℂ) =>
    hJ.2.1 s hs x (hA.marked hN x (hx.imp fun _ ha => ⟨ha.1, ha.2.1⟩)) v
  obtain ⟨h₀, h₂, h₃, hj⟩ := hneck.exists_isJoined_plainPath hP hone hlb hb64 hχ₀ hJ
    (fun s hs x hx v => hJ.2.1 s hs x (hA.marked hN x
      (hx.imp fun _ ha => ⟨ha.1, (norm_coord_of_shrunk hr' ha.2.1).1⟩)) v) (fun _ _ _ _ => rfl)
    fun s Y Q h => H N₁ (hN.shrunk hc₀ hr') (b / r) ⟨by positivity, (div_lt_iff₀' hr0).2 hb₂⟩ l hlb
      c' hc₁ (projIcc 0 1 zero_le_one s) Y A' Q (by rwa [scaledStructure_projIcc])
  have hb1 : 64 * b ≤ 1 := by nlinarith [hr.2]
  obtain ⟨B', hB', hB''⟩ := hC' Z N' hN _ c' hc' (by linarith)
  have hrefl := isNeckMarking_refl (D := markedDiagram D Z) c'
  have hs₁ := (((hA.marked hN).isPlainBase hB' hχ' hJ).isShortNeck_plainPath hrefl hB'' hbt hb1 hχ'
    fun _ _ _ _ => rfl).congr (eqOn_plainPath_of_shrunk hr' hc' hc₁ (by linarith) hrefl hI).symm
  have hs₂ := (((hA.marked hN).isPlainBase hB' hχ hJ).isShortNeck_plainPath hrefl hB'' hbt hb1 hχ
    fun _ _ _ _ => rfl).mono fun e (he : χ' e = 1) =>
      (hχ'.mem_of_ne_zero e (he.trans_ne one_ne_zero)).1.2
  have hpos' := H' N' hN b ⟨hb0, hb₁⟩ _ hbt c' hc' () (.refl (ModelSurface c')) B'
  exact ⟨_, _, PlaceOver.isJoined ⟨N', hN, t, ht, c', hc'⟩ hc (mem_of_isPositivePath_marked hpos)
    ((hj.tail (.data _ A' B' _ h₂ hs₁.isPath h₃)).tail (PositiveDatum.isStep_of_blendPath
      (D := N'.model hc') hs₁.isPath hs₂.isPath (fun t => hpos' _ (hs₁.blendPath hs₂ hbt hb1 t))
        (hpos' _ hs₁) (hpos' _ hs₂))) h₁ hB⟩

end Ends

end FurtherProofs.FloerNaturality

end
