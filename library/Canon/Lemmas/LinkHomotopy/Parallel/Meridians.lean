/-
The bottom meridians generate the group of a smooth string link modulo commutators.
-/
import Canon.Lemmas.GroupTheory.LowerCentralGeneration
import Canon.Lemmas.LinkHomotopy.Parallel.StrandChart
import Canon.Lemmas.LinkHomotopy.Plane.Motion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Bottom meridians generate modulo commutators

An abelian invariant of loops in the complement of a smooth string link that dies on the loops of
the bottom face dies on small circles about each strand, by walking along the strand, so it dies
on all loops.  So modulo every term of the lower central series each element is a word in the
bottom meridians.

## Main results

* `LinkHomotopy.isLocallyJoined_complement`, `LinkHomotopy.isPathConnected_puncturedDisc`.
* `LinkHomotopy.eq_one_of_face`: invariants that die on the bottom face die.
* `LinkHomotopy.exists_inv_mul_mem_lowerCentralSeries_complement`: words in the meridians.
-/

open Set Metric Filter
open scoped Topology unitInterval
open DiscStringLink (cylinder complement IsSmoothStringLink puncturedDisc IsArcSystem IsMeridianHom)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin n → ℂ} {L : Fin n → ℝ → ℂ × ℝ}

/-- The closed cylinder is compact. -/
theorem isCompact_cylinder : IsCompact cylinder :=
  (isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc

/-- A punctured disc is path connected. -/
theorem isPathConnected_puncturedDisc (hp : ∀ i, ‖p i‖ < 1) :
    IsPathConnected (puncturedDisc p) := by
  have h := (finite_range p).countable.isPathConnected_compl_of_one_lt_rank (E := ℂ) (by
    rw [Complex.rank_real_complex]; norm_num)
  let r : ℂ → ℂ := fun z => ((max 1 ‖z‖)⁻¹ : ℝ) • z
  have hpos : ∀ z : ℂ, 0 < max 1 ‖z‖ := fun z => lt_max_of_lt_left one_pos
  have hr : Continuous r :=
    ((continuous_const.max continuous_norm).inv₀ fun z => (hpos z).ne').smul continuous_id
  have himage : r '' (range p)ᶜ = puncturedDisc p := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases le_total ‖w‖ 1 with h1 | h1
      · simp only [r, max_eq_left h1, inv_one, one_smul]
        exact ⟨mem_closedBall_zero_iff.2 h1, hw⟩
      · have hn : ‖r w‖ = 1 := by
          simp only [r, max_eq_right h1, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ (by linarith)
        exact ⟨mem_closedBall_zero_iff.2 hn.le, fun ⟨j, hj⟩ => (hp j).ne (hj ▸ hn)⟩
    · intro hz
      exact ⟨z, hz.2, by simp [r, max_eq_left (mem_closedBall_zero_iff.1 hz.1)]⟩
  exact himage ▸ h.image hr

/-- The strands of a smooth string link lie in the cylinder. -/
theorem strand_mem_cylinder (hL : IsSmoothStringLink p L) (hp : ∀ i, ‖p i‖ < 1) (i : Fin n)
    (s : I) : L i s ∈ cylinder := by
  rcases eq_or_ne s 0 with rfl | h0
  · rw [show ((0 : I) : ℝ) = 0 from rfl, (hL.2.2.1 i).1]
    exact ⟨mem_closedBall_zero_iff.2 (hp i).le, left_mem_Icc.2 zero_le_one⟩
  rcases eq_or_ne s 1 with rfl | h1
  · rw [show ((1 : I) : ℝ) = 1 from rfl, (hL.2.2.1 i).2]
    exact ⟨mem_closedBall_zero_iff.2 (hp i).le, right_mem_Icc.2 zero_le_one⟩
  exact innerCylinder_subset (hL.2.2.2.1 i s
    ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩)

/-- The complement of a smooth string link is relatively open in the cylinder. -/
theorem exists_ball_inter_subset_complement (hL : IsSmoothStringLink p L) {x : ℂ × ℝ}
    (hx : x ∈ complement L) : ∃ ρ > 0, ball x ρ ∩ cylinder ⊆ complement L := by
  have h : IsCompact (⋃ i, L i '' Icc 0 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (hL.1 i).continuousOn
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 h.isClosed.isOpen_compl x hx.2
  exact ⟨ρ, hρ, fun y hy => ⟨hy.2, hsub hy.1⟩⟩

/-- A point of the cylinder off the complement is a point of a strand. -/
theorem exists_eq_strand {x : ℂ × ℝ} (hx : x ∈ cylinder) (hxC : x ∉ complement L) :
    ∃ i, ∃ s : I, L i s = x := by
  obtain ⟨i, s, hs, e⟩ := mem_iUnion.1 (not_not.1 fun h => hxC ⟨hx, h⟩)
  exact ⟨i, ⟨s, hs⟩, e⟩

/-- The complement of a smooth string link is dense and locally joined in the cylinder. -/
theorem isLocallyJoined_complement (hL : IsSmoothStringLink p L) (hp : ∀ i, ‖p i‖ < 1) :
    IsLocallyJoined cylinder (complement L) := by
  refine ⟨sdiff_subset, fun x hx ε hε => ?_, fun x hx ε hε => ?_⟩
  · by_cases hxC : x ∈ complement L
    · exact ⟨x, hxC, by rwa [dist_self]⟩
    obtain ⟨i, s, rfl⟩ := exists_eq_strand hx hxC
    obtain ⟨K, hKε, -, ⟨τ, r, h⟩, -⟩ := exists_strandChart hL hp i s hε
    exact ⟨_, (K.polarMap_mem ⟨_, h⟩).2, hKε (K.polarMap_mem ⟨_, h⟩).1⟩
  · by_cases hxC : x ∈ complement L
    · obtain ⟨ρ, hρ, hsub⟩ := exists_ball_inter_subset_complement hL hxC
      refine ⟨min ρ ε, lt_min hρ hε, fun y hy z hz hyd hzd => ⟨Path.segment y z, fun t => ?_⟩⟩
      have hmem := Path.segment_mem_of_convex ((convex_ball x (min ρ ε)).inter convex_cylinder)
        ⟨hyd, hy.1⟩ ⟨hzd, hz.1⟩ t
      exact ⟨hsub ⟨ball_subset_ball (min_le_left _ _) hmem.1, hmem.2⟩,
        (mem_ball.1 hmem.1).trans_le (min_le_right _ _)⟩
    obtain ⟨i, s, rfl⟩ := exists_eq_strand hx hxC
    obtain ⟨K, hKε, hK, -, -⟩ := exists_strandChart hL hp i s hε
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hK
    refine ⟨η, hη, fun y hy z hz hyd hzd => ?_⟩
    obtain ⟨q, hq⟩ := K.exists_path ⟨hsub ⟨hyd, hy.1⟩, hy⟩ ⟨hsub ⟨hzd, hz.1⟩, hz⟩
    exact ⟨q, fun t => ⟨(hq t).2, hKε (hq t).1⟩⟩

variable {A : Type*} [CommGroup A]

/-- **An abelian invariant that dies on the bottom face dies.** -/
theorem eq_one_of_face (hL : IsSmoothStringLink p L) (hp : ∀ i, ‖p i‖ < 1)
    {Φ : ∀ a b : ℂ × ℝ, Path a b → A} (hΦ : VanKampen.IsCocycleOn (complement L) Φ)
    (hface : ∀ y (l : Path y y), (∀ t, l t ∈ complement L ∧ (l t).2 = 0) → Φ _ _ l = 1)
    {y : ℂ × ℝ} (γ : Path y y) (hγ : ∀ t, γ t ∈ complement L) : Φ _ _ γ = 1 := by
  have hJ := isLocallyJoined_complement hL hp
  let P : Fin n → I → Prop := fun i s => ∃ U ∈ 𝓝[cylinder] (L i s),
    ∀ y (l : Path y y), (∀ t, l t ∈ U ∩ complement L) → Φ _ _ l = 1
  have hchart : ∀ (K : PolarChart (complement L)) τ r (h : (τ, r, (0 : ℝ)) ∈ K.dom),
      Φ _ _ (K.circle h) = 1 → ∀ y (l : Path y y), (∀ t, l t ∈ K.W ∩ complement L) →
        Φ _ _ l = 1 := fun K τ r h hc y l hl => K.eq_one hΦ h hc l hl
  have hall : ∀ i s, P i s := by
    intro i
    have hcont : ∀ s : I, Tendsto (fun s' : I => L i s') (𝓝 s) (𝓝[cylinder] (L i s)) := fun s =>
      tendsto_nhdsWithin_iff.2
        ⟨((hL.1 i).continuousOn.comp_continuous continuous_subtype_val fun s => s.2).continuousAt,
          Eventually.of_forall (strand_mem_cylinder hL hp i)⟩
    have hopen : IsOpen {s | P i s} := isOpen_iff_mem_nhds.2 fun s ⟨U, hU, hdie⟩ =>
      ((hcont s).eventually (eventually_eventually_nhdsWithin.2 hU)).mono
        fun s' hs' => ⟨U, hs', hdie⟩
    have hclosed : IsClosed {s | P i s} := isClosed_iff_frequently.2 fun s hs => by
      obtain ⟨K, -, hK, -, -, hev⟩ := exists_strandChart hL hp i s one_pos
      by_contra hn
      have hfreq : ∃ᶠ s' in 𝓝[≠] s, P i s' := by
        rw [frequently_nhdsWithin_iff]
        exact hs.mono fun s' hs' => ⟨hs', fun e => hn (e ▸ hs')⟩
      obtain ⟨s', ⟨U, hU, hdie⟩, hcirc⟩ := (hfreq.and_eventually hev).exists
      obtain ⟨τ, r, h, hc⟩ := hcirc U hU
      exact hn ⟨K.W, hK, hchart K τ r h (hdie _ _ fun t =>
        ⟨hc t, ((K.polarMap_mem _)).2⟩)⟩
    have h0 : P i 0 := by
      obtain ⟨K, -, hK, -, h0, -⟩ := exists_strandChart hL hp i 0 one_pos
      obtain ⟨τ, r, h, hc⟩ := h0 rfl
      exact ⟨K.W, hK, hchart K τ r h (hface _ _ fun t => ⟨(K.polarMap_mem _).2, hc t⟩)⟩
    intro s
    exact eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩) s
  refine hJ.eq_one isCompact_cylinder convex_cylinder hΦ (fun x hx => ?_) γ hγ
  by_cases hxC : x ∈ complement L
  · obtain ⟨ρ, hρ, hsub⟩ := exists_ball_inter_subset_complement hL hxC
    refine ⟨ρ, hρ, fun z l hl => ?_⟩
    have hl' : ∀ t, l t ∈ ball x ρ ∩ cylinder := fun t => ⟨(hl t).2, (hl t).1.1⟩
    obtain ⟨h1, h2, h3⟩ := Path.HomotopicIn.of_convex ((convex_ball x ρ).inter convex_cylinder)
      hsub hl' (q := Path.refl z) (fun _ => by simpa using hl' 0)
    exact (hΦ.2 l _ h1 h2 h3).trans (hΦ.refl (h2 0))
  obtain ⟨i, s, rfl⟩ := exists_eq_strand hx hxC
  obtain ⟨U, hU, hdie⟩ := hall i s
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hU
  exact ⟨ρ, hρ, fun z l hl => hdie z l fun t => ⟨hsub ⟨(hl t).2, (hl t).1.1⟩, (hl t).1⟩⟩

/-- A homomorphism on the fundamental group of a path connected subset extends to a cocycle on its
paths. -/
theorem exists_cocycle_of_hom {A : Type*} [Group A] {C : Set (ℂ × ℝ)} (bs : C)
    (hC : ∀ x ∈ C, ∃ q : Path (bs : ℂ × ℝ) x, ∀ t, q t ∈ C)
    (φ : (FundamentalGroup C bs)ᵐᵒᵖ →* A) :
    ∃ Φ : ∀ a b : ℂ × ℝ, Path a b → A, VanKampen.IsCocycleOn C Φ ∧
      ∀ (l : Path (bs : ℂ × ℝ) bs) (hl : ∀ t, l t ∈ C),
        Φ _ _ l = φ (MulOpposite.op (VanKampen.loopClass bs.2 l hl)) := by
  classical
  choose η₁ hη₁ using hC
  let η : ∀ x, Path (bs : ℂ × ℝ) x := fun x =>
    if h : x = bs then (Path.refl (bs : ℂ × ℝ)).cast rfl h
    else if h' : x ∈ C then η₁ x h' else Path.segment _ x
  have hη : ∀ x ∈ C, ∀ t, η x t ∈ C := fun x hx t => by
    simp only [η]
    split_ifs with h
    · exact bs.2
    · exact hη₁ x hx t
  have hηbs : η bs = Path.refl (bs : ℂ × ℝ) := by simp [η]
  let Φ : ∀ a b : ℂ × ℝ, Path a b → A := fun a b q =>
    if h : ∀ t, q t ∈ C then
      φ (MulOpposite.op (VanKampen.loopClass bs.2 (VanKampen.conjLoop η q)
        (VanKampen.conjLoop_mem hη h)))
    else 1
  have hval : ∀ {a b} (q : Path a b) (h : ∀ t, q t ∈ C), Φ a b q =
      φ (MulOpposite.op (VanKampen.loopClass bs.2 (VanKampen.conjLoop η q)
        (VanKampen.conjLoop_mem hη h))) := fun q h => dif_pos h
  refine ⟨Φ, ⟨fun q q' hq hq' => ?_, fun q q' hq hq' h => ?_⟩, fun l hl => ?_⟩
  · rw [hval _ (Path.trans_mem hq hq'), hval q hq, hval q' hq', ← map_mul, ← MulOpposite.op_mul,
      VanKampen.loopClass_conjLoop_trans bs.2 hη hq hq']
  · rw [hval q hq, hval q' hq', VanKampen.loopClass_conjLoop_congr bs.2 hη hq hq' h]
  · rw [hval l hl]
    refine congrArg (fun x => φ (MulOpposite.op x)) (congrArg FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.eq.2 ?_))
    exact Path.Homotopic.of_forall_eq
      (p' := (Path.refl bs).trans ((l.subtypeMk hl).trans (Path.refl bs).symm))
      (q' := l.subtypeMk hl)
      (fun t => Subtype.ext (by
        show ((η bs).trans (l.trans (η bs).symm)) t = _
        rw [hηbs]
        simp only [Path.trans_apply]
        split_ifs <;> rfl))
      (fun t => rfl) (Path.Homotopic.refl_conj _)

/-- **Modulo every term of the lower central series, each element of the group of a smooth string
link is a word in the bottom meridians.** -/
theorem exists_inv_mul_mem_lowerCentralSeries_complement (hL : IsSmoothStringLink p L)
    {b : puncturedDisc p} {a : Fin n → C(I, ℂ)} (ha : IsArcSystem p b a)
    {e : FreeGroup (Fin n) →* (FundamentalGroup (puncturedDisc p) b)ᵐᵒᵖ} (he : IsMeridianHom a e)
    (ι : C(puncturedDisc p, complement L)) (hι : ∀ z, (ι z : ℂ × ℝ) = ((z : ℂ), 0)) (q : ℕ)
    (g : (FundamentalGroup (complement L) (ι b))ᵐᵒᵖ) :
    ∃ w, ((FundamentalGroup.map ι b).op (e w))⁻¹ * g ∈
      (⊤ : Subgroup (FundamentalGroup (complement L) (ι b))ᵐᵒᵖ).lowerCentralSeries q := by
  have hp : ∀ i, ‖p i‖ < 1 := fun i => (ha.2.1 i).2 ▸ ha.2.2.2.1 i 1 one_ne_zero
  set f := ((FundamentalGroup.map ι b).op).comp e with hf
  suffices h : f.range ⊔ commutator _ = ⊤ from
    Subgroup.exists_inv_mul_mem_lowerCentralSeries f h q g
  set G := (FundamentalGroup (complement L) (ι b))ᵐᵒᵖ
  let φ : G →* Abelianization G ⧸ f.range.map Abelianization.of :=
    (QuotientGroup.mk' _).comp Abelianization.of
  suffices h : ∀ g, φ g = 1 by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ (f.range.map Abelianization.of).comap Abelianization.of :=
      (QuotientGroup.eq_one_iff (Abelianization.of x)).1 (h x)
    rwa [Subgroup.comap_map_eq, Abelianization.ker_of] at hx
  have hJ := isLocallyJoined_complement hL hp
  obtain ⟨Φ, hΦ, hΦl⟩ := exists_cocycle_of_hom (ι b)
    (fun x hx => hJ.exists_path isCompact_cylinder convex_cylinder (ι b).2 hx) φ
  intro x
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
    (FundamentalGroup.toPath (MulOpposite.unop x))
  let l : Path (ι b : ℂ × ℝ) (ι b) := γ.map continuous_subtype_val
  have hl : ∀ t, l t ∈ complement L := fun t => (γ t).2
  have hx : x = MulOpposite.op (VanKampen.loopClass (ι b).2 l hl) := by
    rw [← MulOpposite.op_unop x]
    refine congrArg MulOpposite.op (hγ.symm.trans ?_)
    exact congrArg (Path.Homotopic.Quotient.mk) (Path.ext (funext fun t => rfl))
  rw [hx, ← hΦl l hl]
  refine eq_one_of_face hL hp hΦ (fun y m hm => ?_) l hl
  -- loops of the bottom face come from the punctured disc
  have hdisc : ∀ {x : ℂ × ℝ}, x ∈ complement L → x.2 = 0 → x.1 ∈ puncturedDisc p := by
    refine fun {x} hx h0 => ⟨hx.1.1, fun ⟨j, hj⟩ => hx.2 (mem_iUnion.2 ⟨j, 0,
      left_mem_Icc.2 zero_le_one, ?_⟩)⟩
    rw [(hL.2.2.1 j).1, hj, ← h0]
  have hy : y ∈ complement L ∧ y.2 = 0 := by simpa using hm 0
  obtain ⟨qd, hqd⟩ := (isPathConnected_puncturedDisc hp).joinedIn b b.2 y.1 (hdisc hy.1 hy.2)
  let qs : Path b ⟨y.1, hdisc hy.1 hy.2⟩ :=
    { toFun := fun t => ⟨qd t, hqd t⟩
      continuous_toFun := qd.continuous.subtype_mk _
      source' := Subtype.ext qd.source
      target' := Subtype.ext qd.target }
  let md : Path (⟨y.1, hdisc hy.1 hy.2⟩ : puncturedDisc p) ⟨y.1, hdisc hy.1 hy.2⟩ :=
    { toFun := fun t => ⟨(m t).1, hdisc (hm t).1 (hm t).2⟩
      continuous_toFun := (continuous_fst.comp m.continuous).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let Q : Path (ι b : ℂ × ℝ) y :=
    (qs.map (continuous_subtype_val.comp ι.continuous)).cast rfl
      (show y = (ι ⟨y.1, hdisc hy.1 hy.2⟩ : ℂ × ℝ) by rw [hι]; exact Prod.ext rfl hy.2)
  have hQ : ∀ t, Q t ∈ complement L := fun t => (ι (qs t)).2
  obtain ⟨w, hw⟩ := (Plane.bijective_of_isMeridianHom ha he).2
    (MulOpposite.op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((qs.trans md).trans qs.symm))))
  let Lp : Path (ι b : ℂ × ℝ) (ι b) := (Q.trans m).trans Q.symm
  have hLp : ∀ t, Lp t ∈ complement L :=
    Path.trans_mem (Path.trans_mem hQ fun t => (hm t).1) (Path.symm_mem hQ)
  have hval : Φ _ _ Lp = 1 := by
    rw [hΦl Lp hLp]
    have e1 : MulOpposite.op (VanKampen.loopClass (ι b).2 Lp hLp) = f w := by
      rw [hf, MonoidHom.comp_apply, hw]
      refine congrArg MulOpposite.op (congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun t => Subtype.ext ?_)))
      show Lp t = (ι (((qs.trans md).trans qs.symm) t) : ℂ × ℝ)
      have hmi : ∀ t, m t = (ι (md t) : ℂ × ℝ) := fun t => by
        rw [hι]; exact Prod.ext rfl (hm t).2
      simp only [Lp, Path.trans_apply]
      split_ifs <;> first | rfl | exact hmi _
    rw [e1]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_map_of_mem _ ⟨w, rfl⟩)
  rw [hΦ.1 (Q.trans m) Q.symm (Path.trans_mem hQ fun t => (hm t).1) (Path.symm_mem hQ),
    hΦ.1 Q m hQ fun t => (hm t).1, IsLocallyJoined.cocycle_symm hΦ hQ, mul_comm (Φ _ _ Q),
    mul_inv_cancel_right] at hval
  exact hval

end LinkHomotopy

end
