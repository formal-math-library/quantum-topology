/-
The normal operator of immersed holomorphic curves has exactly one coherent orientation.
-/
import Canon.Lemmas.FloerApplications.Taubes.Components.Glue
import Canon.Lemmas.FloerApplications.Taubes.Signs.CurrentSigns
import Canon.Lemmas.InstantonFloer.SobolevSections.Orientations

/-!
# The coherent orientation

A coherent orientation is given by choices: labels of the ends, an order of the ends at one orbit
and a complex framing.  All of them give one orientation of the normal operator.

## Main results

* `FarFloer.Taubes.exists_hasSignOnTranslation`: framings with one equation orient translation.
* `FarFloer.Taubes.exists_carriesWithSign_of_relSign`: framings that give one orientation are
  carried with one sign, whatever the choices.
* `FarFloer.Taubes.IsCoherentOrientation.of_relSign`: other framings of the same orientation.
* `FarFloer.Taubes.isCoherentOrientation_negRow_iff`: exactly one of two opposite framings.
* `FarFloer.Taubes.exists_isCoherentOrientation`: there is a framing of the coherent orientation.
* `FarFloer.Taubes.IsCoherentOrientation.exchange`: the order of the orbits.
-/

universe u

open EmbeddedContact Filter Manifold3 Set Topology
open SingularInstanton (Border relSign relSign_comm relSign_self relSign_negRow_left isUnit_relSign
  isFraming_of_relSign_ne_zero)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Borders read along the identity of the curves. -/
private theorem isReading_refl {ι : Type*} {u : ι → Parametrisation M}
    (hr : ∀ k, IsReparametrisation (u k) (u k) (.refl _))
    (b : Border (SectionAlong u) (FormAlong u)) :
    IsReading (sectionEquiv fun k => .refl (u k).Domain).toLinearMap (formEquiv hr).toLinearMap b
      b := by
  have h (f : FormAlong u) : formEquiv hr f = f := funext fun k => funext fun z =>
    (congrArg ((f k z).comp ·) (mfderiv_id (I := 𝓘(ℝ, ℂ)) (x := z))).trans
      (ContinuousLinearMap.comp_id _)
  exact ⟨b.Q, congrArg (fun ψ => (⟨b.m, b.n, ψ, b.Q, b.M⟩ : Border _ _))
    (funext fun j => (h (b.ψ j)).symm), fun _ => rfl⟩

variable [CompactSpace M] [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J)
include hα hn hJ

/-- A framing of the normal operator gives the orientation of itself. -/
private theorem relSign_normalOperator_self {ι : Type*} {u : ι → Parametrisation M}
    (hu : ∀ k, (u k).IsCurve α J)
    (hi : ∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z))
    {b : Border (SectionAlong u) (FormAlong u)}
    (hb : b.IsFraming (normalOperator α J u 0) (normalSections α J u) (normalTargets α J u)
      (normalForms u)) : relSign (normalOperator α J u 0) (normalSections α J u)
        (normalTargets α J u) (normalForms u) b b = 1 := by
  obtain ⟨⟨E, hE, hl⟩, F, hF⟩ := isLinearOn_normalOperator hα hn hJ hu hi 0
  exact relSign_self hb (hE ▸ E.zero_mem) (hF ▸ F.zero_mem) hl.map_zero

/-- **A framing with one equation has a sign on translation**, if translation moves the curves. -/
theorem exists_hasSignOnTranslation {ι : Type*} {u : ι → Parametrisation M}
    (hu : ∀ k, (u k).IsCurve α J)
    (hi : ∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z))
    {b : Border (SectionAlong u) (FormAlong u)}
    (hb : b.IsFraming (normalOperator α J u 0) (normalSections α J u) (normalTargets α J u)
      (normalForms u)) (hm : b.m = 0) (h1 : b.n = 1) (h0 : translationField α J u ≠ 0) :
    ∃ σ : ℤ, IsUnit σ ∧ HasSignOnTranslation α J u b σ := by
  obtain ⟨h2, h3⟩ := translationField_mem_normalSections hα hn hJ hu hi
  obtain ⟨⟨E, hE, hl⟩, F, hF⟩ := isLinearOn_normalOperator hα hn hJ hu hi 0
  obtain ⟨m, n, ψ, Q, N⟩ := b
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 1 := ⟨hm, h1⟩
  have hne : Q (translationField α J u) 0 ≠ 0 := fun h => by
    rw [← hE, ← hF] at hb
    rw [← hE] at h2
    have h4 : Q 0 = 0 := hb.Q_zero E.zero_mem
    have h5 : normalOperator α J u 0 0 = 0 := hl.map_zero
    refine h0 (congrArg Prod.fst ((hb.2.2.2.2 0 F.zero_mem 0).unique (y₁ := (_, 0)) (y₂ := (0, 0))
      ⟨h2, Prod.ext ?_ (funext fun i => ?_)⟩ ⟨E.zero_mem, Prod.ext ?_ (funext fun i => ?_)⟩))
    · exact (add_zero _).trans h3
    · obtain rfl := Subsingleton.elim i 0
      exact (congrArg (Q _ 0 + ·) (congrFun N.mulVec_zero 0)).trans ((add_zero _).trans h)
    · exact (add_zero _).trans h5
    · exact congrFun ((congrArg (Q 0 + ·) N.mulVec_zero).trans ((add_zero _).trans h4)) i
  rcases hne.lt_or_gt with h | h
  · exact ⟨-1, isUnit_one.neg, fun (i : Fin 1) => by
      rw [Subsingleton.elim i 0, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact neg_pos.2 h⟩
  · exact ⟨1, isUnit_one, fun (i : Fin 1) => by
      rw [Subsingleton.elim i 0, Int.cast_one, one_mul]
      exact h⟩

variable {d : OrientationData α J} {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}
  (hp : IsAdmissibleOrbitSet α p) (hm : IsAdmissibleOrbitSet α m)
  {u : ↥𝒞.support → Parametrisation M} (hu : Parametrises α J p m 𝒞 u)
  (hi : ∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z))
  {b b' : Border (SectionAlong u) (FormAlong u)}
include hp hm hu hi

/-- **Framings that give one orientation** of the normal operator are carried with one sign,
whatever the labels, the order of the ends at one orbit and the complex framing. -/
theorem exists_carriesWithSign_of_relSign {lab lab' : EndLabels u}
    {neg pos neg' pos' : List (Σ k, (u k).Domain)} (h : lab.IsOrderedLabelling d neg pos)
    (h' : lab'.IsOrderedLabelling d neg' pos')
    (hb : relSign (normalOperator α J u 0) (normalSections α J u) (normalTargets α J u)
      (normalForms u) b b' = 1) (hbm : Even b.m) (hbm' : Even b'.m)
    {c c' : Border (SectionAlong u) (FormAlong u)} (hc : IsComplexNormalFraming α J u c)
    (hc' : IsComplexNormalFraming α J u c') : ∃ a : ℤ, IsUnit a ∧
      lab.CarriesWithSign d neg pos b c a ∧ lab'.CarriesWithSign d neg' pos' b' c' a := by
  obtain ⟨hbf, hbf', -⟩ := isFraming_of_relSign_ne_zero (hb.trans_ne one_ne_zero)
  let e := (Finite.equivFin ↥𝒞.support).symm
  obtain ⟨S⟩ := nonempty_sectionModel hα hn hJ hu.isCurve hi h.1 e
  have hr (k) : IsReparametrisation (u k) (u k) (.refl _) :=
    ⟨contMDiff_id, contMDiff_id, fun _ => Iff.rfl, fun _ _ => rfl⟩
  obtain ⟨β, hβ, hβ'⟩ := S.isIdentification.exists_isReading hbf.1
  obtain ⟨γ, hγ, hγ'⟩ := S.isIdentification.exists_isReading hc.isFraming_and_even.1.1
  have h0 {b' : Border (SectionAlong u) (FormAlong u)}
      (hb : relSign (normalOperator α J u 0) (normalSections α J u) (normalTargets α J u)
        (normalForms u) b b' = 1) (hbm' : Even b'.m) :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.FramesLike hr δ 0 β b' :=
    S.eventually_framesLike hα hJ hβ hβ' hr hb hbm' (isReading_refl hr b')
      (isFraming_of_relSign_ne_zero (hb.trans_ne one_ne_zero)).2.1.2.1
  have h1 {c' : Border (SectionAlong u) (FormAlong u)} (hc' : IsComplexNormalFraming α J u c') :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.FramesLike hr δ 1 γ c' :=
    S.eventually_framesLike hα hJ hγ hγ' hr (hc.relSign_eq_one hα hn hJ hu.isCurve hi hc')
      hc'.isFraming_and_even.2 (isReading_refl hr c') hc'.isFraming_and_even.1.2.1
  have hβ₀ := S.eventually_isBaseFraming hα hJ hβ hβ' hbf hbm
  have hγ₀ := S.eventually_isBaseFraming hα hJ hγ hγ' hc.isFraming_and_even.1
    hc.isFraming_and_even.2
  obtain ⟨δ, ⟨hA, hβδ, hγδ, k1, k2, k3, k4⟩, hδ⟩ :=
    ((S.isSurfacePotential.eventually_nondegenerate.and (hβ₀.and (hγ₀.and
      ((h0 (relSign_normalOperator_self hα hn hJ hu.isCurve hi hbf) hbm).and
        ((h1 hc).and ((h0 hb hbm').and (h1 hc'))))))).and self_mem_nhdsWithin).exists
  have hC (k) : CompactSpace (u k).Domain := (hu.isCurve k).1
  have hT (k) : T2Space (u k).Domain := (hu.isCurve k).2.1
  have : CompactSpace (sumCurve e u).Domain :=
    inferInstanceAs (CompactSpace (Σ k, (u (e k)).Domain))
  have : T2Space (sumCurve e u).Domain := inferInstanceAs (T2Space (Σ k, (u (e k)).Domain))
  have := isManifold_sumCurve (e := e) fun k => (hu.isCurve k).2.2.2.1
  obtain ⟨a, ha, key⟩ := S.exists_transportSign hα hn hJ hu.isCurve h.1
    (h.1.isEndCover hp hm hu).1 hδ hA h.2.1 h.2.2 hβδ hγδ
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have glue {lab' : EndLabels u} {neg' pos' : List (Σ k, (u k).Domain)}
      (h' : lab'.IsOrderedLabelling d neg' pos') {b' c' : Border (SectionAlong u) (FormAlong u)}
      (hb' : S.FramesLike hr δ 0 β b') (hc' : S.FramesLike hr δ 1 γ c') :
      lab'.CarriesWithSign d neg' pos' b' c' a := by
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (key hu.isCurve hr h'.1 hb' hc')
    have hl (k) (q) (hq : q ∈ (u k).punctures) :
        lab'.sign k q = lab.sign k q ∧ lab'.orbit k q = lab.orbit k q := by
      obtain ⟨h1, h2, -⟩ := h.1.exists_tendsto hα hr h'.1 hq
      exact ⟨h1, h2⟩
    obtain ⟨h1, h2⟩ := h'.1.isEndCover hp hm hu
    exact ⟨T₀, fun T hT => (h.2.1.map hr hl).transportSign hα hn hJ hu.isCurve h'.1 h1 hi h2 h'.2.1
      (h.2.2.map hr hl) h'.2.2 ha0 (hT₀ T hT)⟩
  exact ⟨a, .of_mul_eq_one a ha, glue h k1 k2, glue h' k3 k4⟩

/-- **Framings of the coherent orientation**: with one framing every other one that gives the same
orientation. -/
theorem IsCoherentOrientation.of_relSign (h : IsCoherentOrientation d u b) (hbm' : Even b'.m)
    (hb : relSign (normalOperator α J u 0) (normalSections α J u) (normalTargets α J u)
      (normalForms u) b b' = 1) : IsCoherentOrientation d u b' := by
  obtain ⟨h1, -, hbm, -, lab, neg, pos, c, h2, hc, hg⟩ := isCoherentOrientation_iff.1 h
  obtain ⟨a, -, h3, h4⟩ := exists_carriesWithSign_of_relSign hα hn hJ hp hm hu hi h2 h2 hb hbm
    hbm' hc hc
  exact isCoherentOrientation_iff.2 ⟨h1, hi, hbm', (isFraming_of_relSign_ne_zero
    (hb.trans_ne one_ne_zero)).2.1, lab, neg, pos, c, h2, hc, hg.eq_sign h3 ▸ h4⟩

/-- **One orientation**: of a framing of the normal operator and the framing with one equation
reversed exactly one gives the coherent orientation. -/
theorem isCoherentOrientation_negRow_iff (hb : b.IsFraming (normalOperator α J u 0)
      (normalSections α J u) (normalTargets α J u) (normalForms u)) (hbm : Even b.m) (i : Fin b.n) :
    IsCoherentOrientation d u (b.negRow i) ↔ ¬IsCoherentOrientation d u b := by
  obtain ⟨lab, neg, pos, h⟩ := exists_isOrderedLabelling hα d hu.isCurve
  obtain ⟨c, hc⟩ := exists_isComplexNormalFraming hα hn hJ hu.isCurve hi
  have h1 := relSign_normalOperator_self hα hn hJ hu.isCurve hi hb
  have key {lab' : EndLabels u} {neg' pos'} (h' : lab'.IsOrderedLabelling d neg' pos') {c'}
      (hc' : IsComplexNormalFraming α J u c') :=
    exists_carriesWithSign_of_relSign hα hn hJ hp hm hu hi h h' h1 hbm hbm hc hc'
  obtain ⟨a, ha, hg, -⟩ := key h hc
  have h2 : IsCoherentOrientation d u b → a = 1 := fun h3 => by
    obtain ⟨-, -, -, -, lab', neg', pos', c', h', hc', hg'⟩ := isCoherentOrientation_iff.1 h3
    obtain ⟨a', -, h4, h5⟩ := key h' hc'
    exact (hg.eq_sign h4).trans (h5.eq_sign hg')
  have h3 : IsCoherentOrientation d u (b.negRow i) → a = -1 := fun h3 => by
    obtain ⟨-, -, -, -, lab', neg', pos', c', h', hc', hg'⟩ := isCoherentOrientation_iff.1 h3
    obtain ⟨a', -, h4, h5⟩ := key h' hc'
    have h6 := hg'.negRow i
    rw [Border.negRow_negRow] at h6
    exact (hg.eq_sign h4).trans (h5.eq_sign h6)
  refine ⟨fun h4 h5 => absurd ((h2 h5).symm.trans (h3 h4)) (by decide), fun h4 => ?_⟩
  have ha' : a = -1 := (Int.isUnit_iff.1 ha).resolve_left fun h5 => h4 <|
    isCoherentOrientation_iff.2 ⟨hu.isCurve, hi, hbm, hb, lab, neg, pos, c, h, hc, h5 ▸ hg⟩
  have h5 := hg.negRow i
  rw [ha', neg_neg] at h5
  exact isCoherentOrientation_iff.2 ⟨hu.isCurve, hi, hbm,
    hb.negRow (fun _ => neg_mem_normalForms) i, lab, neg, pos, c, h, hc, h5⟩

/-- **The framings of the coherent orientation** are those that give the orientation of one. -/
theorem IsCoherentOrientation.iff_relSign_eq_one (h : IsCoherentOrientation d u b)
    (hb' : b'.IsFraming (normalOperator α J u 0) (normalSections α J u) (normalTargets α J u)
      (normalForms u)) (hbm' : Even b'.m) (hn' : 0 < b'.n) :
    IsCoherentOrientation d u b' ↔ relSign (normalOperator α J u 0) (normalSections α J u)
      (normalTargets α J u) (normalForms u) b b' = 1 := by
  refine ⟨fun h' => ?_, h.of_relSign hα hn hJ hp hm hu hi hbm'⟩
  obtain ⟨⟨E, hE, hl⟩, F, hF⟩ := isLinearOn_normalOperator hα hn hJ hu.isCurve hi 0
  have hb := (isCoherentOrientation_iff.1 h).2.2.2.1
  by_contra h1
  have h2 := h.of_relSign hα hn hJ hp hm hu hi (b' := b'.negRow ⟨0, hn'⟩) hbm' (by
    rw [← hE, ← hF] at h1 hb hb' ⊢
    rw [relSign_comm hl, relSign_negRow_left (fun _ => neg_mem_normalForms) F.zero_mem
      (fun a ha b hb => F.sub_mem ha hb), relSign_comm hl]
    exact neg_eq_iff_eq_neg.2 ((Int.isUnit_iff.1 (isUnit_relSign hl hb hb')).resolve_left h1))
  exact (isCoherentOrientation_negRow_iff hα hn hJ hp hm hu hi hb' hbm' _).1 h2 h'

/-- **Every family of immersed curves has a coherent orientation.** -/
theorem exists_isCoherentOrientation (h𝒞 : 𝒞 ≠ 0) : ∃ b, IsCoherentOrientation d u b := by
  obtain ⟨f, hf⟩ := exists_isFraming_normalOperator hα hn hJ hu.isCurve hi (b := 0)
    (fun k => contMDiffOn_const) fun k p _ => ⟨0, .of_forall fun _ => rfl⟩
  have h0 : (fun _ => 0 : SectionAlong u → ℝ) ∈ normalForms u := by
    obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.2 h𝒞
    obtain ⟨z, hz, -⟩ := (hu.isCurve ⟨k, hk⟩).2.2.2.2.2.2.2
    exact ⟨⟨k, hk⟩, z, hz, 0, rfl⟩
  obtain ⟨⟨E, hE, hl⟩, F, hF⟩ := isLinearOn_normalOperator hα hn hJ hu.isCurve hi 0
  have key {g : Border (SectionAlong u) (FormAlong u)} (hg : g.IsFraming (normalOperator α J u 0)
      (normalSections α J u) (normalTargets α J u) (normalForms u)) (hgm : Even g.m)
      (hn' : 0 < g.n) : ∃ b, IsCoherentOrientation d u b := by
    by_cases h : IsCoherentOrientation d u g
    · exact ⟨g, h⟩
    · exact ⟨_, (isCoherentOrientation_negRow_iff hα hn hJ hp hm hu hi hg hgm ⟨0, hn'⟩).2 h⟩
  rw [← hE, ← hF] at hf key
  rcases Nat.even_or_odd f.m with h | h
  · exact key ((hf.stabilise h0).stabilise h0) (h.add even_two) (Nat.succ_pos _)
  · exact key (hf.stabilise h0) h.add_one (Nat.succ_pos _)

/-- **The order of the orbits**: the coherent orientation is reversed when two neighbouring negative
ends change places whose framings have odd numbers of equations. -/
theorem IsCoherentOrientation.exchange {d' : OrientationData α J}
    (hd : d'.start = d.start ∧ d'.period = d.period ∧ d'.frame = d.frame ∧ d'.framing = d.framing)
    {lab : EndLabels u} (hl : lab.IsLabelling d) {L L' pos : List (Σ k, (u k).Domain)}
    {x y : Σ k, (u k).Domain} (hneg : lab.IsListing d (-1) (L ++ x :: y :: L'))
    (hneg' : lab.IsListing d' (-1) (L ++ y :: x :: L')) (hpos : lab.IsListing d 1 pos)
    (hpos' : lab.IsListing d' 1 pos)
    (hx : Odd (d.framing (lab.orbit x.1 x.2) (lab.cover x.1 x.2)).n)
    (hy : Odd (d.framing (lab.orbit y.1 y.2) (lab.cover y.1 y.2)).n)
    (h : IsCoherentOrientation d u b) (i : Fin b.n) : IsCoherentOrientation d' u (b.negRow i) := by
  obtain ⟨h1, -, hbm, hb, lab₀, neg₀, pos₀, c, h0, hc, hg⟩ := isCoherentOrientation_iff.1 h
  obtain ⟨a, -, h2, h3⟩ := exists_carriesWithSign_of_relSign hα hn hJ hp hm hu hi h0
    ⟨hl, hneg, hpos⟩ (relSign_normalOperator_self hα hn hJ hu.isCurve hi hb) hbm hbm hc hc
  obtain rfl := hg.eq_sign h2
  have hx' : Even (d.framing (lab.orbit x.1 x.2) (lab.cover x.1 x.2)).m := by
    have hx' := ((hneg.2.1 x).1 (by simp)).1
    obtain ⟨φ, hφ, -⟩ := id hn
    obtain ⟨γ, -, -, hγ⟩ := d.isReebOrbit _ (hl _ _ hx').1.mem_reebOrbits
    exact (d.isFraming _ (hl _ _ hx').1.mem_reebOrbits _ ((hl.isEndCover hp hm hu).1 _ _ hx') φ hφ _
      hγ).2.1
  have h4 : lab.CarriesWithSign d (L ++ y :: x :: L') pos b c (-1) := by
    rw [← ((hx'.mul_left _).add_odd (hy.mul hx)).neg_one_pow, ← mul_one ((-1) ^ _)]
    exact carriesWithSign_exchange_neg h3 one_ne_zero
  have h5 (e : Σ k, (u k).Domain) (T : ℝ) : lab.endBorder d' e T = lab.endBorder d e T := by
    have h6 : lab.carryTarget d' e T = lab.carryTarget d e T := by
      funext f
      simp only [EndLabels.carryTarget, hd.2.2.1]
    have h7 : lab.readSection d' e T = lab.readSection d e T := by
      funext η s t
      simp only [EndLabels.readSection, hd.2.2.1]
    simp only [EndLabels.endBorder, h6, h7]
    exact congrArg (fun f : Border CylinderField CylinderField => (⟨f.m, f.n,
      fun j => lab.carryTarget d e T (f.ψ j), fun η => f.Q (lab.readSection d e T η), f.M⟩ :
        Border (SectionAlong u) (FormAlong u))) (congrFun₂ hd.2.2.2 _ _)
  have h6 : lab.CarriesWithSign d' (L ++ y :: x :: L') pos b c (-1) := by
    obtain ⟨T₀, hT₀⟩ := h4
    exact ⟨T₀, fun T hT => by simpa only [EndLabels.withEnds, h5] using hT₀ T hT⟩
  exact isCoherentOrientation_iff.2 ⟨h1, hi, hbm, hb.negRow (fun _ => neg_mem_normalForms) i, lab,
    _, pos, c, ⟨fun k z hz => by rw [hd.1, hd.2.1]; exact hl k z hz, hneg', hpos'⟩, hc,
    neg_neg (1 : ℤ) ▸ h6.negRow i⟩

end FarFloer.Taubes
