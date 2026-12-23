/-
A radial row of balls inside a shell.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Basic
import Canon.Lemmas.FurtherTheory.TreeChart.CapCongr
import Canon.Lemmas.FurtherTheory.TreeChart.StraightNormal
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Surfaces
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.Twist.Shells.Collar
import Canon.Lemmas.Lasagna.Twist.Shells.Motion
import Canon.Lemmas.Lasagna.UnitBall.Split

/-!
# Rows of balls in shells

A lasagna diagram whose balls lie inside a centred sphere that its surface crosses along a link is
the diagram inside this sphere put into the shell outside it.  If the surface is a cobordism in the
shell, continued by segments to the balls, then the diagram inside is a radial row.

## Main results

* `FurtherTheory.TreeChart.exists_cutCentred`: a diagram cut along a centred sphere.
* `FurtherTheory.TreeChart.exists_rowInShell`: a radial row in a shell.
-/

open Set Function Filter Metric Knot GlFoam FoamCat Lasagna
open scoped ContDiff Topology Manifold DirectSum

noncomputable section

namespace FurtherTheory.TreeChart

variable {N : ℕ} {k : Type} [CommRing k]

/-- **A diagram cut along a centred sphere** with all balls inside. -/
theorem exists_cutCentred (A : Theory.{0} k N) {ι : Type} [Fintype ι] [LinearOrder ι]
    {L : ι → SphereLink} {T M : SphereLink} (D : Lasagna.Diagram L T) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hball : ∀ i, (D.ball i).image ⊆ ball 0 ρ)
    (hM : D.surface.Crosses (Ball.affine 0 ρ hρ) M) :
    ∃ (D₁ : Lasagna.Diagram L M) (E : Lasagna.Diagram (fun _ : Unit => M) T),
      (∀ i, ∀ p ∈ closedBall (0 : R4) 1, (D.ball i).toFun p = ρ • (D₁.ball i).toFun p) ∧
      (∀ x, x ∈ D₁.surface.carrier ↔ ‖x‖ ≤ 1 ∧ ρ • x ∈ D.surface.carrier) ∧
      (∀ x u v : R4, ‖x‖ ≤ 1 → ((⟨ρ • x, ρ • u⟩, ⟨ρ • x, ρ • v⟩) :
          TangentBundle (𝓡 4) R4 × TangentBundle (𝓡 4) R4) ∈ D.surface.frames →
        ((⟨x, u⟩, ⟨x, v⟩) : TangentBundle (𝓡 4) R4 × TangentBundle (𝓡 4) R4) ∈ D₁.surface.frames) ∧
      (∀ x v : R4, ‖x‖ ≤ 1 → (⟨ρ • x, ρ • v⟩ : TangentBundle (𝓡 4) R4) ∈ D.surface.normal →
        (⟨x, v⟩ : TangentBundle (𝓡 4) R4) ∈ D₁.surface.normal) ∧
      (∀ p, (E.ball ()).toFun p = ρ • p) ∧
      E.surface.carrier = D.surface.carrier \ ball 0 ρ ∧ E.surface.frames ⊆ D.surface.frames ∧
      ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        DirectSum.of (fun p => A.space T p) _
            (A.evaluate E (fun _ => D₁.surface.degree N d) fun _ => A.evaluate D₁ d v) =
          DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  set b : Ball (Manifold.Orientation.euclidean 4) := Ball.affine 0 ρ hρ with hb
  have hbf : b.toFun = fun p => ρ • p := funext fun p => by simp [hb, Ball.affine]
  have himg : b.toFun '' ball 0 1 = ball 0 ρ := by
    rw [hbf, image_smul, smul_unitBall_of_pos hρ]
  have himg' : b.image = closedBall 0 ρ := by
    rw [Ball.image, hbf, image_smul, smul_unitClosedBall_of_nonneg hρ.le]
  have hin : ∀ x : R4, ρ • x ∈ b.image ↔ ‖x‖ ≤ 1 := fun x => by
    rw [himg', mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le,
      mul_le_iff_le_one_right hρ]
  have hinj : Injective fun p : R4 => ρ • p := smul_right_injective R4 hρ.ne'
  have htan : ∀ (w : TangentBundle (𝓡 4) R4) (x v : R4),
      tangentMap (𝓡 4) (𝓡 4) b.toFun w = ⟨ρ • x, ρ • v⟩ → w = ⟨x, v⟩ := by
    rintro ⟨y, w⟩ x v h
    rw [hbf, tangentMap_smul_apply] at h
    obtain rfl : y = x := hinj (congrArg Bundle.TotalSpace.proj h)
    exact Bundle.TotalSpace.ext rfl
      (heq_of_eq (hinj (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2)))
  obtain ⟨D', hb', hS'⟩ := D.exists_relabel (Equiv.sumEmpty ι Empty)
    (L' := Sum.elim L fun e : Empty => e.elim) fun i => match i with
      | .inl _ => rfl
      | .inr e => e.elim
  obtain ⟨D₁, D₂, hins, hn, -, hc₂, hf₂, -, hc₁, hf₁, hn₁⟩ := D'.exists_insertion_of_crosses b M
    (by rw [himg']; exact closedBall_subset_ball hρ1)
    (fun i => by rw [himg, hb']; exact hball i) (fun e => e.elim) (hS' ▸ hM)
  rw [hS'] at hc₂ hf₂ hc₁ hf₁ hn₁
  let r : Unit ≃ Option Empty := Equiv.ofUnique _ _
  let E : Lasagna.Diagram (fun _ : Unit => M) T := D₂.reindex r
  refine ⟨D₁, E, fun i p hp => ?_, fun x => ?_, fun x u v hx h => ?_, fun x v hx h => ?_,
    fun p => ?_, ?_, ?_, fun d v => ?_⟩
  · have h := hins.1 i p hp
    rw [hb', hn, hbf] at h
    exact h
  · rw [← hin, ← hinj.mem_set_image (s := D₁.surface.carrier)]
    have h : ρ • x ∈ b.toFun '' D₁.surface.carrier ↔ _ := Set.ext_iff.1 hc₁ (ρ • x)
    rw [hbf] at h
    exact h.trans and_comm
  · obtain ⟨q, hq, e⟩ := hf₁.superset ⟨h, (hin x).2 hx⟩
    obtain rfl : q = (⟨x, u⟩, ⟨x, v⟩) :=
      Prod.ext (htan _ _ _ (congrArg Prod.fst e)) (htan _ _ _ (congrArg Prod.snd e))
    exact hq
  · obtain ⟨q, hq, e⟩ := hn₁.superset ⟨h, (hin x).2 hx⟩
    obtain rfl := htan _ _ _ e
    exact hq
  · show (D₂.ball none).toFun p = _
    rw [hn, hbf]
  · exact hc₂.trans (by rw [himg])
  · exact fun q hq => (hf₂.subset hq).1
  · let _ := sumOrder ι Empty
    let _ := optionOrder Empty
    have h1 := A.evaluate_comp' D₁ D₂ D' hins d (fun e : Empty => e.elim) v fun e => e.elim
    have h2 := A.of_evaluate_reindex D₂ r (Subsingleton.strictMono _)
      (fun i : Option Empty => i.elim (D₁.surface.degree N d) fun e : Empty => e.elim)
      (fun i => match i with
        | none => A.evaluate D₁ d v
        | some e => e.elim)
    refine h2.trans (Eq.trans ?_ (h1.symm.trans ?_))
    · congr 2
      funext i
      match i with
      | none => rfl
      | some e => exact e.elim
    set e := Equiv.sumEmpty ι Empty
    have he : ∀ i j, (sumOrder ι Empty).lt i j → e i < e j := by
      rintro (i | i) (j | j) h
      · exact Sum.lex_inl_inl.1 h
      · exact j.elim
      · exact i.elim
      · exact i.elim
    refine Eq.symm ((A.of_evaluate_eq_of_isCarriedTo D' D (f := Diffeomorph.refl _ _ ∞) (e := e)
      (g := fun _ => Diffeomorph.refl _ _ ∞)
      ⟨by simp [hS', Diffeomorph.coe_refl],
        by simp [hS', tangentMap_id, Prod.map, Diffeomorph.coe_refl],
        by simp [hS', tangentMap_id, Diffeomorph.coe_refl],
        fun i => by simp [hb', e, Diffeomorph.coe_refl],
        fun i p => by simp [hb', e, Diffeomorph.coe_refl],
        fun _ => Manifold.Orientation.preserves_diffeomorph_refl _,
        fun i => match i with
          | .inl i => (L i).isMappedTo_refl
          | .inr i => i.elim⟩
      (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp [Diffeomorph.coe_refl])
      (fun p _ => rfl) (d := Sum.elim d fun e : Empty => e.elim) (v := fun i => match i with
          | .inl i => v i
          | .inr i => i.elim) fun i => match i with
          | .inl i => congrArg _ (A.transport_refl' _ _ _ _ _).symm
          | .inr i => i.elim).trans ?_)
    rw [koszulSign_of_strictMono (e := e) (fun _ _ h => he _ _ h), Units.val_one, one_smul]
    congr 2
    funext i
    match i with
    | .inl i => rfl
    | .inr i => exact i.elim

/-- Pairs of vectors at one point, rewritten. -/
theorem congr_frames {F : Set (TangentBundle (𝓡 4) R4 × TangentBundle (𝓡 4) R4)}
    {x x' u u' w w' : R4} (hx : x = x') (hu : u = u') (hw : w = w')
    (h : ((⟨x, u⟩, ⟨x, w⟩) : TangentBundle (𝓡 4) R4 × TangentBundle (𝓡 4) R4) ∈ F) :
    ((⟨x', u'⟩, ⟨x', w'⟩) : TangentBundle (𝓡 4) R4 × TangentBundle (𝓡 4) R4) ∈ F := by
  subst hx hu hw
  exact h

/-- The two vectors of a positive basis may be scaled by factors of one sign. -/
theorem smul_smul_mem_frames {S : Surface (𝓡 4) R4} {x u w : R4}
    (h : ((⟨x, u⟩, ⟨x, w⟩) : TangentBundle (𝓡 4) R4 × TangentBundle (𝓡 4) R4) ∈ S.frames) {α δ : ℝ}
    (hαδ : 0 < α * δ) :
    ((⟨x, α • u⟩, ⟨x, δ • w⟩) : TangentBundle (𝓡 4) R4 × TangentBundle (𝓡 4) R4) ∈ S.frames := by
  have e1 : α • u + (0 : ℝ) • w = α • u := by rw [zero_smul, add_zero]
  have e2 : (0 : ℝ) • u + δ • w = δ • w := by rw [zero_smul, zero_add]
  exact congr_frames rfl e1 e2 (S.mem_frames_of_combination h (by simpa using hαδ))

/-- **A radial row in a shell.**  A diagram whose surface is a cobordism in the shell outside the
half ball, continued by the segments from its balls to this half ball, is the row of these balls
put into the shell. -/
theorem exists_rowInShell (A : Theory.{0} k N) {n : ℕ} {L : Fin n → SphereLink}
    {T M : SphereLink} (D : Lasagna.Diagram L T) {K : Fin n → Set Space} {a : ℝ}
    (ha : 1 / 4 < a) (ha' : a < 1 / 2) (hKc : ∀ i, IsCompact (K i)) (hKv : ∀ i, Convex ℝ (K i))
    (hKn : ∀ i, (K i).Nonempty) (hKL : ∀ i, ∀ p ∈ (L i).carrier, ∃ x ∈ K i, stereoInv x = p)
    (hcap : ∀ i, ∀ᶠ x in 𝓝ˢ (K i),
      (D.ball i).sphereMap (stereoInv x) = a • (stereoInv x : EuclideanSpace ℝ (Fin 4)))
    (hball : ∀ i, (D.ball i).image ⊆ ball 0 (1 / 2)) {m m' : ℕ} {M₀ : Link (𝓡 3) Space m}
    {M₁ : Link (𝓡 3) Space m'} (hM₀ : IsVerticalLink M M₀)
    (hM : M.tangents = ⋃ i, (L i).tangents) (hM' : M.framing = ⋃ i, (L i).framing)
    {S : LinkCobordism M₀ M₁}
    (hD : D.surface.carrier = radialPoint '' S.surface ∪
      {y | ∃ i, ∃ p ∈ (L i).carrier, ∃ t ∈ Icc a (1 / 2),
        y = t • (p : EuclideanSpace ℝ (Fin 4))})
    (hS : OrientsShell D.surface.frames S) :
    ∃ (D₁ : Lasagna.Diagram L M) (E : Lasagna.Diagram (fun _ : Unit => M) T),
      IsRadialRow D₁ K (fun _ => 2 * a) ∧ IsOrientedShellOver E S ∧
      ∀ (d : Fin n → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        DirectSum.of (fun p => A.space T p) _
            (A.evaluate E (fun _ => _) fun _ => A.evaluate D₁ d v) =
          DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  have ha0 : 0 < a := by linarith
  have hMc : M.carrier = ⋃ i, (L i).carrier := by
    simp only [OrientedFramedLink.carrier, hM, image_iUnion]
  have hMl : M.carrier = stereoInv '' M₀.carrier :=
    KhovanovStudies.LasagnaOne.carrier_eq_image hM₀
  have hn1 : ∀ p : sphere (0 : R4) 1, ‖(p : R4)‖ = 1 := norm_eq_of_mem_sphere
  have hnt : ∀ (p : sphere (0 : R4) 1) (t : ℝ), 0 ≤ t → ‖t • (p : R4)‖ = t := fun p t ht => by
    rw [norm_smul, hn1, mul_one, Real.norm_of_nonneg ht]
  -- the surface is a cone up to a radius beyond `1 / 2`
  obtain ⟨ε, hε, hbot⟩ := S.bottom'
  obtain ⟨b, hb, hbε, hb1⟩ : ∃ b : ℝ, 1 / 2 < b ∧ 2 * b - 1 < ε ∧ b < 1 :=
    ⟨1 / 2 + min ε 1 / 4, by linarith [lt_min hε one_pos],
      by linarith [min_le_left ε 1, lt_min hε one_pos],
      by linarith [min_le_right ε 1]⟩
  have hsph : ∀ i, ∀ p ∈ (L i).carrier, (D.ball i).sphereMap p = a • (p : R4) := by
    intro i p hp
    obtain ⟨x, hx, rfl⟩ := hKL i p hp
    exact (hcap i).self_of_nhdsSet x hx
  have hcone : D.surface.carrier ∩ closedBall 0 b =
      {x | ∃ p ∈ M.carrier, ∃ t ∈ Icc a b, x = t • (p : R4)} := by
    rw [hD]
    ext x
    constructor
    · rintro ⟨⟨⟨y, s⟩, ⟨hy, hs, -⟩, rfl⟩ | ⟨i, p, hp, t, ht, rfl⟩, hx⟩
      · rw [mem_closedBall_zero_iff, norm_radialPoint (by linarith)] at hx
        have hyM := ((hbot s (by linarith)).1 y).1 hy
        exact ⟨stereoInv y, hMl ▸ mem_image_of_mem _ hyM, _, ⟨by linarith, hx⟩, rfl⟩
      · exact ⟨p, hMc ▸ mem_iUnion.2 ⟨i, hp⟩, t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩
    · rintro ⟨p, hp, t, ht, rfl⟩
      refine ⟨?_, by rw [mem_closedBall_zero_iff, hnt _ _ (ha0.le.trans ht.1)]; exact ht.2⟩
      rcases le_or_gt t (1 / 2) with h | h
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hMc ▸ hp)
        exact Or.inr ⟨i, p, hi, t, ⟨ht.1, h⟩, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := hMl ▸ hp
        refine Or.inl ⟨(y, 2 * t - 1), ⟨((hbot _ (by linarith [ht.2])).1 y).2 hy, ?_, ?_⟩, ?_⟩
        · show 0 ≤ 2 * t - 1
          linarith
        · show 2 * t - 1 ≤ 1
          linarith [ht.2]
        · simp [radialPoint]
  have hbd : D.surface.boundary ∩ closedBall 0 b = {x | ∃ p ∈ M.carrier, x = a • (p : R4)} := by
    rw [D.boundary_eq']
    ext x
    constructor
    · rintro ⟨⟨p, -, rfl⟩ | hx, hxb⟩
      · have : ‖(p : R4)‖ ≤ b := mem_closedBall_zero_iff.1 hxb
        rw [hn1] at this
        linarith
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
        exact ⟨p, hMc ▸ mem_iUnion.2 ⟨i, hp⟩, hsph i p hp⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hMc ▸ hp)
      exact ⟨Or.inr (mem_iUnion.2 ⟨i, p, hi, hsph i p hi⟩), by
        rw [mem_closedBall_zero_iff, hnt _ _ ha0.le]
        linarith⟩
  obtain ⟨D', hDb, hDc, -, hDf, hDn, hv⟩ := exists_straightNormal A D ha0 ha' hb hcone hbd
  -- it crosses the sphere of radius `a`, so also that of radius `1 / 2`
  have hcr : D.surface.Crosses (Ball.affine 0 a ha0) M := by
    have haff : ∀ p : sphere (0 : R4) 1, (Ball.affine 0 a ha0).sphereMap p = a • (p : R4) :=
      fun p => by simp [Ball.sphereMap, Ball.affine]
    have hc : ∀ i, ∀ p ∈ (L i).carrier,
        (Ball.affine 0 a ha0).sphereMap =ᶠ[𝓝 p] (D.ball i).sphereMap := by
      intro i p hp
      obtain ⟨x, hx, rfl⟩ := hKL i p hp
      have h := eventually_nhdsSet_iff_forall.1 (hcap i) x hx
      filter_upwards [isOpenMap_stereoInv.image_mem_nhds h]
      rintro _ ⟨y, hy, rfl⟩
      exact (haff _).trans hy.symm
    have hX := fun i => crossing_of_eventually (D.crosses' i) (hc i)
    refine ⟨Subset.antisymm ?_ ?_, fun v hv => ?_, ?_⟩
    · rintro _ ⟨hx, p, rfl⟩
      have hxb : (Ball.affine 0 a ha0).sphereMap p ∈ closedBall (0 : R4) b := by
        rw [haff, mem_closedBall_zero_iff, hnt _ _ ha0.le]
        linarith
      obtain ⟨q, hq, t, ht, e⟩ := hcone.subset ⟨hx, hxb⟩
      rw [haff] at e
      have e1 := congrArg norm e
      rw [hnt _ _ ha0.le, hnt _ _ (ha0.le.trans ht.1)] at e1
      subst e1
      rw [← Subtype.ext (smul_right_injective R4 ha0.ne' e)] at hq
      exact mem_image_of_mem _ hq
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨?_, mem_range_self p⟩
      rw [haff]
      exact (hcone.superset ⟨p, hp, a, ⟨le_rfl, by linarith⟩, rfl⟩).1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hM ▸ hv)
      exact (hX i).1 v hi
    · rw [hM', image_iUnion]
      exact iUnion_subset fun i => (hX i).2
  obtain ⟨hfr, hno⟩ := hcr.exists_centred ha0 fun p _ => by simp [Ball.affine]
  have hsub : ∀ p ∈ M.carrier, ∀ t ∈ Icc a (1 / 2), t • (p : R4) ∈ D.surface.carrier :=
    fun p hp t ht => (hcone.superset ⟨p, hp, t, ⟨ht.1, ht.2.trans hb.le⟩, rfl⟩).1
  have hfrt : ∀ v ∈ M.tangents, ∀ t ∈ Icc a (1 / 2),
      ((⟨t • (v.proj : R4), (v.proj : R4)⟩ : TangentBundle (𝓡 4) R4),
        (⟨t • (v.proj : R4), t • sphereVec v⟩ : TangentBundle (𝓡 4) R4)) ∈ D.surface.frames := by
    intro v hv
    obtain ⟨B, hB, hf⟩ := hfr v hv
    exact D.surface.cone_mem_frames ha0 ha' hsub hv ⟨le_rfl, ha'.le⟩ hB hf
  have hnot : ∀ v ∈ M.framing, ∀ t ∈ Icc a (1 / 2),
      (⟨t • (v.proj : R4), t • sphereVec v⟩ : TangentBundle (𝓡 4) R4) ∈ D'.surface.normal := by
    intro v hv t ht
    have h := hDn v.proj (M.proj_mem_carrier_of_mem_framing hv) _ (hno v hv) t ht
    rwa [smul_smul, div_mul_cancel₀ _ ha0.ne'] at h
  rw [← hDc] at hcone hD
  rw [← hDf] at hS hfrt
  have hhalf : (1 / 2 : ℝ) ∈ Icc a (1 / 2) := ⟨ha'.le, le_rfl⟩
  have hmem : ∀ (p : sphere (0 : R4) 1) (t : ℝ), 0 ≤ t → t ≤ b → t • (p : R4) ∈ D'.surface.carrier →
      p ∈ M.carrier ∧ a ≤ t := by
    intro p t h0 hb h
    obtain ⟨q, hq, s, hs, e⟩ := hcone.subset
      ⟨h, by rw [mem_closedBall_zero_iff, hnt _ _ h0]; exact hb⟩
    have e1 := congrArg norm e
    rw [hnt _ _ h0, hnt _ _ (ha0.le.trans hs.1)] at e1
    subst e1
    rw [Subtype.ext (smul_right_injective R4 (ha0.trans_le hs.1).ne' e)]
    exact ⟨hq, hs.1⟩
  obtain ⟨D₁, E, h1b, h1c, h1f, h1n, hEb, hEc, hEf, hE⟩ := exists_cutCentred A D'
    (ρ := 1 / 2) (M := M) (by norm_num) (by norm_num) (fun i => hDb ▸ hball i)
    (Surface.crosses_centred (by norm_num)
      (fun p => ⟨fun hp => (hmem p _ (by norm_num) hb.le hp).1, fun hp =>
        (hcone.superset ⟨p, hp, 1 / 2, ⟨ha'.le, hb.le⟩, rfl⟩).1⟩)
      (fun v hv => hfrt v hv _ hhalf) fun v hv => hnot v hv _ hhalf)
  refine ⟨D₁, E, ⟨hKc, hKv, hKn, hKL, fun _ => by linarith, fun _ => by linarith, fun i => ?_, ?_,
    fun i v hv t ht => ?_, fun i v hv t ht => ?_⟩, ⟨⟨fun p _ => hEb p, ?_⟩, ?_⟩, fun d v => ?_⟩
  · filter_upwards [hcap i] with x hx
    have h := h1b i _ (sphere_subset_closedBall (stereoInv x).2)
    rw [hDb] at h
    have h' := congrArg (fun y : R4 => (2 : ℝ) • y) (hx.symm.trans h)
    simp only [smul_smul] at h'
    norm_num at h'
    exact h'.symm
  · ext x
    rw [h1c]
    constructor
    · rintro ⟨hx, hx'⟩
      have hn : ‖(1 / 2 : ℝ) • x‖ ≤ 1 / 2 := by
        rw [norm_smul]
        norm_num
        linarith
      obtain ⟨p, hp, t, ht, e⟩ := hcone.subset ⟨hx', mem_closedBall_zero_iff.2 (hn.trans hb.le)⟩
      rw [e, hnt _ _ (ha0.le.trans ht.1)] at hn
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hMc ▸ hp)
      refine ⟨i, p, hi, 2 * t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
      rw [mul_smul, ← e, smul_smul]
      norm_num
    · rintro ⟨i, p, hp, t, ht, rfl⟩
      refine ⟨by rw [hnt _ _ (by linarith [ht.1])]; exact ht.2, ?_⟩
      rw [smul_smul]
      exact (hcone.superset ⟨p, hMc ▸ mem_iUnion.2 ⟨i, hp⟩, 1 / 2 * t,
        ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩).1
  · have ht0 : 0 < t := by linarith [ht.1]
    have h := smul_smul_mem_frames (hfrt v (hM ▸ mem_iUnion.2 ⟨i, hv⟩) (1 / 2 * t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩) (α := 1 / 2) (δ := t⁻¹) (by positivity)
    refine h1f _ _ _ (by rw [hnt _ _ ht0.le]; exact ht.2)
      (congr_frames (mul_smul _ _ _) rfl ?_ h)
    rw [smul_smul]
    congr 1
    field_simp
  · have ht0 : 0 < t := by linarith [ht.1]
    have h := hnot v (hM' ▸ mem_iUnion.2 ⟨i, hv⟩) (1 / 2 * t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [mul_smul, mul_smul] at h
    exact h1n _ _ (by rw [hnt _ _ ht0.le]; exact ht.2) h
  · rw [hEc, hD]
    ext x
    constructor
    · rintro ⟨hx | ⟨i, p, hp, t, ht, rfl⟩, hxb⟩
      · exact hx
      · rw [mem_ball_zero_iff, hnt _ _ (ha0.le.trans ht.1), not_lt] at hxb
        obtain rfl := ht.2.antisymm hxb
        obtain ⟨y, hy, e⟩ := hMl ▸ (hMc ▸ mem_iUnion.2 ⟨i, hp⟩ : p ∈ M.carrier)
        exact ⟨(y, 0), ⟨((hbot 0 hε).1 y).2 hy, le_rfl, zero_le_one⟩, by simp [radialPoint, e]⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨Or.inl (mem_image_of_mem _ hq), ?_⟩
      rw [mem_ball_zero_iff, norm_radialPoint (by linarith [hq.2.1])]
      linarith [hq.2.1]
  · exact fun q hq u v h => hS q hq u v (hEf h)
  · exact (hE d v).trans (hv d v)

end FurtherTheory.TreeChart

end
