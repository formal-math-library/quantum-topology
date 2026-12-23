/-
Sums over the lifts of a curve to a chart as frames of a tangent line.
-/
import Canon.Lemmas.GromovWitten.RelativeTangent.GenericPoint
import Canon.Lemmas.GromovWitten.RelativeTangent.TestValue
import Canon.Lemmas.GromovWitten.RelativeTangent.VerticalDisc

/-!
# Frames from lifts to a chart

A lift of the stabilised curve to a chart of curves gives a disc round a mark, hence a frame of the
tangent line at a point near the mark.  The sum of these frames over all lifts, with the values of
the lifts at a test point as weights, is continuous for converging curves.  At the centre of the
chart it is a frame at the mark when only automorphisms which are the identity near the mark fix the
test point.

## Main definitions

* `GromovWitten.liftFrame`: the sum.

## Main results

* `GromovWitten.tendsto_liftFrame`: the sum is continuous.
* `GromovWitten.exists_liftFrame_ne_zero`: the sum at the centre.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli StableMappingClass.Recon
  RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.IsStabilisationMap

open GromovWitten

variable {g n : ℕ} {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n}
  {i₀ : C.carrier → C'.carrier} {i : Fin n}

/-- Special points of the stabilised curve are special points of the curve. -/
theorem apply_mem_special
    (H : IsStabilisationMap C' C i₀) {x : C.carrier} (hx : x ∈ C.branchSet ∪ range C.mark) :
    i₀ x ∈ C'.branchSet ∪ range C'.mark := by
  obtain ⟨-, -, ⟨-, hn, hm⟩ | ⟨P, -, -, -, -, hn, hm⟩⟩ := H
  · rcases hx with hx | ⟨l, rfl⟩
    · exact .inl (branchSet_eq_image hn ▸ mem_image_of_mem i₀ hx)
    · exact .inr ⟨_, hm l⟩
  · rcases hx with hx | ⟨l, rfl⟩
    · obtain ⟨z, hz, hxz⟩ := mem_branchSet_iff.1 hx
      have hx' : i₀ x ∈ Sym2.map i₀ z := Sym2.mem_map.2 ⟨x, hxz, rfl⟩
      refine .inl ?_
      obtain h | ⟨a, b, p, q, -, -, -, -, -, ha, hb, h⟩ := hn.subset ⟨z, hz, rfl⟩
      · exact mem_branchSet_iff.2 ⟨_, h.1, hx'⟩
      · rw [h, Sym2.mem_iff] at hx'
        rcases hx' with hx' | hx'
        · exact mem_branchSet_iff.2 ⟨_, ha, hx' ▸ Sym2.mem_mk_left _ _⟩
        · exact mem_branchSet_iff.2 ⟨_, hb, hx' ▸ Sym2.mem_mk_left _ _⟩
    · obtain h | ⟨-, p, -, h⟩ := hm l
      · exact .inr ⟨_, h.2.symm⟩
      · exact .inl (mem_branchSet_iff.2 ⟨_, h, Sym2.mem_mk_left _ _⟩)

/-- A point which becomes the last marked point is its place. -/
theorem eq_of_apply_eq_last
    (h₀ : IsStabilisationMap C' C i₀) {y₀ v : C.carrier} (hy₀ : i₀ y₀ = verticalPoint C')
    (hv : i₀ v = C'.mark (Fin.last n)) : v = y₀ := by
  refine h₀.2.1.injective (hv.trans ?_)
  rw [hy₀, verticalPoint_eq_mark fun p hp => (h₀.exists_of_isTailPoint hp).1 ⟨v, hv⟩]

/-- The place of the last marked point is a point of the stabilised curve when there is another mark
on its component. -/
theorem exists_apply_eq_verticalPoint
    (H : IsStabilisationMap C' C i₀)
    (hi : C'.mark i.castSucc ∈ connectedComponent (C'.mark (Fin.last n))) :
    ∃ y, i₀ y = verticalPoint C' ∧ (y ∉ C.branchSet ∪ range C.mark ∨ y = C.mark i) := by
  by_cases hl : C'.mark (Fin.last n) ∈ range i₀
  · obtain ⟨y, hy⟩ := hl
    exact ⟨y, hy.trans (verticalPoint_eq_mark fun p hp =>
      (H.exists_of_isTailPoint hp).1 ⟨y, hy⟩).symm, .inl (notMem_special_of_apply_eq_last H hy)⟩
  · exact ⟨_, (H.isTailPoint hi hl).verticalPoint_eq.symm, .inr rfl⟩

end StableMappingClass.Moduli.IsStabilisationMap

namespace GromovWitten

variable {g n d : ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} {K : CurveChart c}
  {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n}

/-- The sum over the lifts of the curve to a chart of the frames given by their discs at the point
`y`, with the values of `b` at the point `u` as weights. -/
def liftFrame (K : CurveChart c) (b : K.centre.carrier → ℂ) (i : Fin n)
    (j : C.carrier → C'.carrier) (y u : C.carrier) : ℂ :=
  ∑ᶠ r : ChartLift K C, r.testValue b u / curveDeriv (j ∘ r.discAt i y) 0 1

variable {D' : ℕ → StableNodalCurve g (n + 1)} {D : ℕ → StableNodalCurve g n}
  {i₀ : C.carrier → C'.carrier} {j : ∀ k, (D k).carrier → (D' k).carrier}
  {h : ∀ k, C'.carrier → (D' k).carrier} {i : Fin n}

/-- **The sums over the lifts of converging curves** converge on the velocities of converging discs
at the places of the last marked points. -/
theorem tendsto_liftFrame (hg : 2 < 2 * g + n) (h₀ : IsStabilisationMap C' C i₀)
    (H : IsNearLimit C' D' h) (hj : ∀ k, IsStabilisationMap (D' k) (D k) (j k))
    {y₀ u₀ : C.carrier} (hy₀ : i₀ y₀ = verticalPoint C')
    (hi : y₀ ∉ C.branchSet ∪ range C.mark ∨ y₀ = C.mark i)
    (hu₀ : i₀ u₀ ∉ C'.branchSet ∪ range C'.mark) {y u : ∀ k, (D k).carrier}
    (hy : ∀ k, j k (y k) = verticalPoint (D' k)) (hu : ∀ᶠ k in atTop, j k (u k) = h k (i₀ u₀))
    (hK : Nonempty (ChartLift K C)) (hd : ∀ s : ChartLift K C, s.InDisc i y₀)
    {b : K.centre.carrier → ℂ} (hb : Continuous b) (hbs : tsupport b ⊆ K.discs.testSet (3 / 2))
    {ρ : ℝ} {P Q} (HP : IsDiscLimit h ρ P Q)
    (hP : ∀ᶠ k in atTop, P k 0 = verticalPoint (D' k)) (hQ : Q 0 = verticalPoint C') :
    Tendsto (fun k => liftFrame K b i (j k) (y k) (u k) * curveDeriv (P k) 0 1) atTop
      (𝓝 (liftFrame K b i i₀ y₀ u₀ * curveDeriv Q 0 1)) := by
  refine tendsto_of_strictMono fun φ hφ => ?_
  obtain ⟨ψ, hψ, f, hf, hfol, hpt⟩ := exists_follows hg h₀ (H.comp hφ) (fun k => hj (φ k)) hy₀ hi
    fun k => hy (φ k)
  refine ⟨ψ, hψ, ?_⟩
  simp only [liftFrame, finsum_mul]
  refine tendsto_finsum_chartLift hf hK fun χ hχ r s G hr => ?_
  have hτ : StrictMono fun k => φ (ψ (χ k)) := hφ.comp (hψ.comp hχ)
  -- the values at the test point
  have hval := hr.tendsto_testValue hb hbs (u := fun k => u (φ (ψ (χ k))))
    (fun hm => hu₀ (h₀.apply_mem_special hm)) fun V hV => by
      obtain ⟨N, hN, hev⟩ := (hfol.comp hχ).mapsTo u₀ hu₀ V hV
      filter_upwards [hev, hτ.tendsto_atTop.eventually hu] with k hk hk'
      have := hk (mem_of_mem_nhds hN)
      rw [← hk'] at this
      exact (hj _).2.1.injective.mem_set_image.1 this
  -- the velocities
  obtain ⟨r₀, hr₀⟩ := hr.exists_isDiscLimit (hf.comp hχ) (hpt.comp hχ) (hd s)
  have hdisc := (hfol.comp hχ).isDiscLimit hg h₀ (fun k => hj _) hr₀ fun z hz hzr hzl => hz <|
    (disc_spec hr₀.isDisc_limit.isOpenEmbedding).2.1 (mem_ball_zero_iff.2 hzr)
      (mem_ball_self hr₀.pos) ((h₀.eq_of_apply_eq_last hy₀ hzl).trans (hd s).discAt_zero.symm)
  have hdiv := (HP.comp hτ).tendsto_div (H.comp hτ) hdisc
    (((hτ.tendsto_atTop.eventually hP).and
      (hr.tendsto_coord (hf.comp hχ) (hpt.comp hχ) (hd s)).1).mono fun k hk => by
        rw [hk.1, comp_apply, hk.2.discAt_zero, hy])
    (by rw [hQ, comp_apply, (hd s).discAt_zero, hy₀])
  simpa only [mul_div_left_comm, mul_comm, div_eq_mul_inv, mul_assoc, mul_left_comm] using
    hval.mul hdiv

/-- The lifts of the curve at the centre of a chart lie over the centre. -/
theorem ChartLift.point_eq_zero (h0 : c.toFun 0 = .mk C) (r : ChartLift K C) : r.point = 0 := by
  obtain ⟨γ, hγ⟩ := (c.eq_iff _ c.zero_mem _ r.mem_source).1 (h0.trans
    ((mk_eq_mk_iff.2 ⟨_, r.isNodalIso⟩).trans (K.apply_eq _ r.mem_source).symm))
  rw [← hγ, map_zero]

/-- **The lifts of the curve at the centre** are the isomorphisms to it. -/
theorem exists_forall_chartLift (h0 : c.toFun 0 = .mk C) (i : Fin n) :
    ∃ E : ℂ → K.centre.carrier, (∀ r : ChartLift K C, ∃ δ, IsNodalIso C K.centre δ ∧
      (∀ b, tsupport b ⊆ K.discs.testSet (3 / 2) → ∀ u, r.testValue b u = b (δ.toEquiv u)) ∧
        ∀ z, r.discAt i (C.mark i) z = δ.toEquiv.symm (E z)) ∧
      ∀ e, IsNodalIso C K.centre e → ∃ r : ChartLift K C, ∀ b,
        tsupport b ⊆ K.discs.testSet (3 / 2) → ∀ u, r.testValue b u = b (e.toEquiv u) := by
  obtain ⟨e₀, he₀, hcore⟩ := exists_iso_corePoint K.discs K.normalises
  have key : ∀ a, a = 0 → ∃ e, IsNodalIso K.centre (K.discs.curveFamily K.normalises a) e ∧
      (∀ x ∈ K.discs.testSet (3 / 2), e.toEquiv x =
        K.discs.corePoint (K.discs.familyParam a) (K.discs.norm_familyParam_lt a) x) ∧
      ∀ z, e.toEquiv.symm (familyPatch K.discs K.normalises i a z) =
        e₀.toEquiv.symm (familyPatch K.discs K.normalises i 0 z) := by
    rintro _ rfl
    exact ⟨e₀, he₀, hcore, fun _ => rfl⟩
  have hval : ∀ (r : ChartLift K C) (e : Biholomorph K.centre.carrier (K.curve r.point).carrier),
      (∀ x ∈ K.discs.testSet (3 / 2), e.toEquiv x = K.discs.corePoint
        (K.discs.familyParam (K.param r.point)) (K.discs.norm_familyParam_lt _) x) → ∀ b,
      tsupport b ⊆ K.discs.testSet (3 / 2) → ∀ u,
        r.testValue b u = b (e.toEquiv.symm (r.iso.toEquiv u)) := by
    intro r e he b hb u
    by_cases hx : e.toEquiv.symm (r.iso.toEquiv u) ∈ K.discs.testSet (3 / 2)
    · exact r.testValue_eq b hx (by rw [← he _ hx, Equiv.apply_symm_apply])
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hb h)]
      refine r.testValue_eq_zero b fun y hy _ h => hx ?_
      rwa [← h, ← he y hy, Equiv.symm_apply_apply]
  refine ⟨fun z => e₀.toEquiv.symm (familyPatch K.discs K.normalises i 0 z), fun r => ?_,
    fun e he => ?_⟩
  · obtain ⟨e, he, hcore, hE⟩ := key (K.param r.point) (by rw [r.point_eq_zero h0, K.param_zero])
    refine ⟨biholTrans r.iso (biholSymm e), r.isNodalIso.trans he.symm, fun b hb u =>
      hval r e hcore b hb u, fun z => ?_⟩
    change _ = r.iso.toEquiv.symm (e.toEquiv (e₀.toEquiv.symm (familyPatch _ _ i 0 z)))
    rw [ChartLift.discAt, r.coord_mark, zero_add, ← hE, e.toEquiv.apply_symm_apply]
  · obtain ⟨e', he', hcore, -⟩ := key (K.param 0) K.param_zero
    let r : ChartLift K C := ⟨0, c.zero_mem, biholTrans e e', he.trans he'⟩
    exact ⟨r, fun b hb u => (hval r e' hcore b hb u).trans
      (congrArg b (e'.toEquiv.symm_apply_apply _))⟩

/-- **Weights at a generic test point** with which the sum over the lifts of the curve at the centre
is a frame at the mark. -/
theorem exists_liftFrame_ne_zero (h0 : c.toFun 0 = .mk C) (h₀ : IsStabilisationMap C' C i₀)
    {e : Biholomorph C.carrier K.centre.carrier} (he : IsNodalIso C K.centre e) {u : C.carrier}
    (hu : e.toEquiv u ∈ K.discs.testSet (3 / 2)) (hfix : ∀ γ, IsNodalIso C C γ → γ.toEquiv u = u →
      ∀ᶠ y in 𝓝 (C.mark i), γ.toEquiv y = y) :
    ∃ b, Continuous b ∧ tsupport b ⊆ K.discs.testSet (3 / 2) ∧
      liftFrame K b i i₀ (C.mark i) u ≠ 0 := by
  classical
  obtain ⟨E, hE, hiso⟩ := exists_forall_chartLift (K := K) h0 i
  choose δ hδ hval hE using hE
  have := K.centre.compactSpace
  set T := range (fun r => (δ r).toEquiv u) \ {e.toEquiv u}
  obtain ⟨f, hfs, hf1, -⟩ := exists_tsupport_one_of_isOpen_isClosed
    ((K.discs.isOpen_testSet (by norm_num)).inter
      (((finite_range _).sdiff).isClosed (s := T)).isOpen_compl) isClosed_closure.isCompact
    (isClosed_singleton (x := e.toEquiv u)) (singleton_subset_iff.2 ⟨hu, fun h => h.2 rfl⟩)
  have hb : tsupport (fun x => (f x : ℂ)) ⊆ tsupport f :=
    closure_mono fun x hx h => hx (by simp [h])
  have hbs := hb.trans (hfs.trans inter_subset_left)
  have hbf : ∀ r, (f ((δ r).toEquiv u) : ℂ) = if (δ r).toEquiv u = e.toEquiv u then 1 else 0 := by
    intro r
    split_ifs with h
    · rw [h, hf1 rfl]
      simp
    · rw [image_eq_zero_of_notMem_tsupport fun hm => (hfs hm).2 ⟨⟨r, rfl⟩, h⟩]
      simp
  obtain ⟨r₀, hr₀⟩ := hiso e he
  replace hr₀ : (δ r₀).toEquiv u = e.toEquiv u := by
    by_contra hn
    have h1 := (hval r₀ _ hbs u).symm.trans (hr₀ _ hbs u)
    rw [hbf, if_neg hn, hf1 rfl] at h1
    simp at h1
  -- the velocities
  have hvel : ∀ r, (δ r).toEquiv u = e.toEquiv u → curveDeriv (i₀ ∘ r.discAt i (C.mark i)) 0 1 =
      curveDeriv (fun z => i₀ (e.toEquiv.symm (E z))) 0 1 := by
    intro r hr
    have h1 := hfix (biholTrans (δ r) (biholSymm e)) ((hδ r).trans he.symm) (by
      change e.toEquiv.symm ((δ r).toEquiv u) = u
      rw [hr, Equiv.symm_apply_apply])
    have hdisc := r.inDisc_mark (i := i)
    have h2 := ((hdisc.isDisc le_rfl).mdifferentiableAt 0 (by norm_num)).continuousAt
    rw [ContinuousAt, hdisc.discAt_zero] at h2
    have h3 : i₀ ∘ r.discAt i (C.mark i) =ᶠ[𝓝 0] fun z => i₀ (e.toEquiv.symm (E z)) := by
      filter_upwards [h2.eventually h1] with z hz
      refine congrArg i₀ (hz.symm.trans ?_)
      change e.toEquiv.symm ((δ r).toEquiv _) = _
      rw [hE, Equiv.apply_symm_apply]
    rw [curveDeriv, h3.mfderiv_eq]
    rfl
  refine ⟨fun x => f x, by fun_prop, hbs, ?_⟩
  have := Fintype.ofFinite (ChartLift K C)
  have hsum : ∀ r : ChartLift K C,
      r.testValue (fun x => f x) u / curveDeriv (i₀ ∘ r.discAt i (C.mark i)) 0 1 =
        (if (δ r).toEquiv u = e.toEquiv u then 1 else 0) /
          curveDeriv (fun z => i₀ (e.toEquiv.symm (E z))) 0 1 := fun r => by
    rw [hval _ _ hbs, hbf]
    split_ifs with h
    · rw [hvel r h]
    · simp
  rw [liftFrame, finsum_congr hsum, finsum_eq_sum_of_fintype, ← Finset.sum_div, Finset.sum_boole]
  refine div_ne_zero (Nat.cast_ne_zero.2
    (Finset.card_ne_zero_of_mem (a := r₀) (by simpa using hr₀))) ?_
  rw [← hvel r₀ hr₀]
  exact IsDisc.curveDeriv_ne_zero ((r₀.inDisc_mark.isDisc le_rfl).comp h₀.1 h₀.2.1) (by norm_num)

end GromovWitten
