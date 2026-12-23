import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.CartesianCharts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.NextLevel

/-!
# Presheaves on the charts of a closed substack

The charts of a quotient stack restrict to charts of a closed substack. A presheaf of modules on the
charts of the substack can come étale locally from étale charts. Then its direct image does, too,
and over the closed part of a chart `p` it comes from the closed parts of the étale schemes over
`p`.

## Main results

* `FurtherNotions.WebsterWilliamson.isGeneratedAlong_closedChart`
* `FurtherNotions.WebsterWilliamson.isGeneratedBy_closedChart`
-/

open CategoryTheory Limits Opposite WebsterWilliamson QuotientStack QuotientStack.Chart
open StatementNotions.EtaleCohomology

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- A map between charts over `p` that are étale on functions is étale on functions. -/
theorem etale_algHom_of_comp {q r p : Chart S F} {h : q ⟶ r} {g : r ⟶ p}
    (hg : g.algHom.toRingHom.Etale) (hgh : (h ≫ g).algHom.toRingHom.Etale) :
    h.algHom.toRingHom.Etale := by
  let : Algebra p.ring r.ring := g.algHom.toRingHom.toAlgebra
  let : Algebra r.ring q.ring := h.algHom.toRingHom.toAlgebra
  let : Algebra p.ring q.ring := (h ≫ g).algHom.toRingHom.toAlgebra
  have : IsScalarTower p.ring r.ring q.ring := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.Etale p.ring r.ring := hg
  have : Algebra.Etale p.ring q.ring := hgh
  exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_restrictScalars p.ring r.ring q.ring)

theorem comp_eq_of_comp_eq {C : Type*} [Category* C] {q q' r r' p p' : C} {a : q' ⟶ q} {f : q ⟶ p}
    {g : q' ⟶ p'} {b : p' ⟶ p} {a' : r ⟶ q'} {g' : r ⟶ r'} {h : r' ⟶ p'} {c : r' ⟶ p}
    (w : a ≫ f = g ≫ b) (w' : a' ≫ g = g' ≫ h) (hc : h ≫ b = c) : g' ≫ c = (a' ≫ a) ≫ f := by
  rw [Category.assoc, w, reassoc_of% w', hc]

section Levels

variable {P : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R} {q p : Chart S F} {f : q ⟶ p}

/-- An étale chart over a chart is isomorphic to one with an étale map, if it has the same level. -/
theorem exists_iso_isEtale_comp (f : q ⟶ p) (hf : f.algHom.toRingHom.Etale)
    (h : p.level ≤ q.level) : ∃ (r : Chart S F) (e : r ≅ q), IsEtale (e.hom ≫ f) := by
  obtain ⟨Z, e, he⟩ := exists_etaleChart_iso f hf
  exact ⟨_, e, he ▸ ⟨rfl, le_antisymm Z.2.2 (h.trans e.inv.level_le), etale_etaleChartMap Z⟩⟩

theorem IsGeneratedAlong.exists_map_eq_of_level_le (hP : IsGeneratedAlong P f)
    (h : p.level ≤ q.level) (T : PrimeSpectrum q.ring) (t : P.obj (op q)) :
    ∃ (q' p' : Chart S F) (a : q' ⟶ q) (b : p' ⟶ p) (g : q' ⟶ p') (s : P.obj (op p')), IsEtale a ∧
      IsEtale b ∧ T ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) ∧ a ≫ f = g ≫ b ∧
        P.map g.op s = P.map a.op t := by
  obtain ⟨q', p', a, b, g, s, ha, hb, hT, w, hs⟩ := hP.exists_map_eq T t
  obtain ⟨r, e, he⟩ := exists_iso_isEtale_comp b hb
    (h.trans (ha.level_eq.symm.trans_le g.level_le))
  refine ⟨q', r, a, e.hom ≫ b, g ≫ e.inv, P.map e.hom.op s, ha, he, hT, by simp [w], ?_⟩
  exact (map_map_op P (by simp) s).trans hs

theorem IsGeneratedAlong.exists_map_eq_zero_of_level_le (hP : IsGeneratedAlong P f)
    (h : p.level ≤ q.level) (T : PrimeSpectrum q.ring) (s : P.obj (op p)) (hs : P.map f.op s = 0) :
    ∃ (q' p' : Chart S F) (a : q' ⟶ q) (b : p' ⟶ p) (g : q' ⟶ p'), IsEtale a ∧
      IsEtale b ∧ T ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) ∧ a ≫ f = g ≫ b ∧
        P.map b.op s = 0 := by
  obtain ⟨q', p', a, b, g, ha, hb, hT, w, hs⟩ := hP.exists_map_eq_zero T s hs
  obtain ⟨r, e, he⟩ := exists_iso_isEtale_comp b hb
    (h.trans (ha.level_eq.symm.trans_le g.level_le))
  refine ⟨q', r, a, e.hom ≫ b, g ≫ e.inv, ha, he, hT, by simp [w], ?_⟩
  exact (map_map_op P rfl s).symm.trans ((congrArg (P.map e.hom.op) hs).trans (map_zero _))

variable (P f) in
/-- A map of charts is one that keeps the level, up to a change of the level of its target. -/
theorem isGeneratedAlong_of_level (h : ∀ f' : q ⟶ p.atLevel q.level, IsGeneratedAlong P f') :
    IsGeneratedAlong P f := by
  let f' : q ⟶ p.atLevel q.level := levelMap f (le_refl q.level)
  let c : p.atLevel q.level ⟶ p := levelMap (𝟙 p) f.level_le
  have hc : c.algHom.toRingHom.Etale := .of_bijective
    ((congrArg (fun a : p.ring →ₐ[k] p.ring ↦ Function.Bijective a)
      (algHom_levelMap (𝟙 p) f.level_le)).mpr Function.bijective_id)
  have hf : f' ≫ c = f := by
    refine (levelMap_comp f (𝟙 p) (le_refl q.level) f.level_le).trans ?_
    rw [Category.comp_id]
    exact levelMap_self f
  have hbc {r : Chart S F} {b : r ⟶ p.atLevel q.level} (hb : b.algHom.toRingHom.Etale) :
      (b ≫ c).algHom.toRingHom.Etale := RingHom.Etale.stableUnderComposition _ _ hc hb
  refine ⟨fun T t ↦ ?_, fun T s hs ↦ ?_⟩
  · obtain ⟨q', p', a, b, g, s, ha, hb, hT, w, hs⟩ := (h f').exists_map_eq T t
    exact ⟨q', p', a, b ≫ c, g, s, ha, hbc hb, hT, by rw [← hf, reassoc_of% w], hs⟩
  · obtain ⟨q', p', a, b, g, ha, hb, hT, w, hs⟩ := (h f').exists_map_eq_zero T (P.map c.op s)
      ((map_map_op P hf s).trans hs)
    exact ⟨q', p', a, b ≫ c, g, ha, hbc hb, hT, by rw [← hf, reassoc_of% w],
      (map_map_op P rfl s).symm.trans hs⟩

/-- Points of charts over the same point of a chart come from a point of a chart, if one of the maps
is étale on functions. -/
theorem exists_comp_eq_of_etale {r : Chart S F} {h : r ⟶ p} (hh : h.algHom.toRingHom.Etale)
    (hl : p.level ≤ r.level) (T : PrimeSpectrum q.ring) (Q : PrimeSpectrum r.ring)
    (hQ : Q.comap h.algHom.toRingHom = T.comap f.algHom.toRingHom) :
    ∃ (s : Chart S F) (a : s ⟶ q) (g : s ⟶ r), IsEtale a ∧ a ≫ f = g ≫ h ∧
      T ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) := by
  obtain ⟨r', e, he⟩ := exists_iso_isEtale_comp h hh hl
  obtain ⟨s, a, g, U, ha, w, hU, -⟩ := he.exists_pullback (f := f) T
    (Q.comap e.inv.algHom.toRingHom) (by
      rw [comap_comp, e.inv_hom_id_assoc, hQ])
  exact ⟨s, a, g ≫ e.hom, ha, by rw [w, Category.assoc], U, hU⟩

end Levels

variable {E : Equations S}

/-- Charts that are étale over the closed part of a chart `p` are closed parts of étale schemes over
`p`, near each of their points. -/
theorem exists_etaleChart_closedChart {p : Chart S F} {r : Chart E.closedStack F}
    {g : r ⟶ (E.closedChart F).obj p} (hg : g.algHom.toRingHom.Etale) (Q : PrimeSpectrum r.ring) :
    ∃ (Z : EtaleSchemes p.ring p.level) (h : (E.closedChart F).obj (etaleChart p Z) ⟶ r),
      h.algHom.toRingHom.Etale ∧ (etaleChart p Z).level = r.level ∧
        h ≫ g = (E.closedChart F).map (etaleChartMap p Z) ∧
          Q ∈ Set.range (PrimeSpectrum.comap h.algHom.toRingHom) := by
  let I := E.ideal p.point
  let g' : p.ring ⧸ I →ₐ[k] r.ring := g.algHom
  let : Algebra (p.ring ⧸ I) r.ring := g'.toRingHom.toAlgebra
  have : Algebra.Etale (p.ring ⧸ I) r.ring := hg
  let : Algebra p.ring r.ring := Algebra.compHom r.ring (Ideal.Quotient.mk I)
  have : IsScalarTower p.ring (p.ring ⧸ I) r.ring := .of_algebraMap_eq' rfl
  obtain ⟨B, _, _, _, ψ, Q', hQ⟩ := exists_etale_mem_range I Q
  let Z : EtaleSchemes p.ring p.level := .of B ⟨r.level, g.level_le⟩
  let f := etaleChartMap p Z
  let J : Ideal B := (E.ideal (etaleChart p Z).point : Ideal (etaleChart p Z).ring)
  have hJ : I.map (algebraMap p.ring B) = J := E.map_ideal_point f
  let e : B ⧸ I.map (algebraMap p.ring B) ≃+* B ⧸ J := Ideal.quotEquivOfEq hJ
  let c : r.ring →+* ((E.closedChart F).obj (etaleChart p Z)).ring := e.toRingHom.comp ψ.toRingHom
  have hc (a : p.ring ⧸ I) : c (g.algHom a) = ((E.closedChart F).map f).algHom a := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact congrArg e (ψ.commutes a)
  let h : (E.closedChart F).obj (etaleChart p Z) ⟶ r :=
    liftMap g ((E.closedChart F).map f) c hc le_rfl
  have hh : h ≫ g = (E.closedChart F).map f := liftMap_comp ..
  refine ⟨Z, h, ?_, rfl, hh, Q'.comap e.symm.toRingHom, ?_⟩
  · exact etale_algHom_of_comp hg
      (hh ▸ etale_quotientMap (etale_etaleChartMap Z) (E.map_ideal_point f))
  · rw [← hQ]
    refine PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)
    change e.symm (e (ψ a)) ∈ Q'.asIdeal ↔ ψ a ∈ Q'.asIdeal
    rw [e.symm_apply_apply]

theorem exists_isEtale_closedChart_mem_range {p : Chart S F} {r : Chart E.closedStack F}
    {g : r ⟶ (E.closedChart F).obj p} (hg : IsEtale g) (Q : PrimeSpectrum r.ring) :
    ∃ (q : Chart S F) (f : q ⟶ p) (h : (E.closedChart F).obj q ⟶ r), IsEtale f ∧ IsEtale h ∧
      h ≫ g = (E.closedChart F).map f ∧ Q ∈ Set.range (PrimeSpectrum.comap h.algHom.toRingHom) := by
  obtain ⟨Z, h, -, hl, hh, hQ⟩ := exists_etaleChart_closedChart hg.etale Q
  have hf : IsEtale (etaleChartMap p Z) := ⟨rfl, hl.trans hg.level_eq, etale_etaleChartMap Z⟩
  exact ⟨_, _, h, hf, hg.of_comp (hh ▸ (E.isEtaleFunctor_closedChart F).isEtale hf), hh, hQ⟩

/-- A point of a chart outside the closed part has an étale neighbourhood with empty closed part. -/
theorem exists_isEtale_subsingleton {p : Chart S F} {T : PrimeSpectrum p.ring}
    (hT : ¬E.ideal p.point ≤ T.asIdeal) : ∃ (q : Chart S F) (f : q ⟶ p), IsEtale f ∧
      T ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        Subsingleton ((E.closedChart F).obj q).ring := by
  obtain ⟨c, hc, hcT⟩ := SetLike.not_le_iff_exists.1 hT
  have hu : IsUnit ((p.ofEtaleMap (Localization.Away c)).algHom c) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c
  exact ⟨_, p.ofEtaleMap (Localization.Away c), p.isEtale_ofEtaleMap _,
    (PrimeSpectrum.localization_away_comap_range (Localization.Away c) c).ge hcT,
    Ideal.Quotient.subsingleton_iff.2 (Ideal.eq_top_of_isUnit_mem _
      ((E.map_ideal_point (p.ofEtaleMap (Localization.Away c))).le (Ideal.mem_map_of_mem _ hc))
      hu)⟩

/-- The points of the closed part of a chart, after a map. -/
theorem comap_closedChart_map {q p : Chart S F} (f : q ⟶ p)
    (T : PrimeSpectrum ((E.closedChart F).obj q).ring) :
    (T.comap ((E.closedChart F).map f).algHom.toRingHom).comap
        (Ideal.Quotient.mk (E.ideal p.point)) =
      (T.comap (Ideal.Quotient.mk (E.ideal q.point))).comap f.algHom.toRingHom :=
  rfl

theorem comap_eq_of_closedChart {q q' p : Chart S F} {f : q ⟶ p} {f' : q' ⟶ p}
    {T : PrimeSpectrum ((E.closedChart F).obj q).ring}
    {T' : PrimeSpectrum ((E.closedChart F).obj q').ring}
    (h : T.comap ((E.closedChart F).map f).algHom.toRingHom =
      T'.comap ((E.closedChart F).map f').algHom.toRingHom) :
    (T.comap (Ideal.Quotient.mk (E.ideal q.point))).comap f.algHom.toRingHom =
      (T'.comap (Ideal.Quotient.mk (E.ideal q'.point))).comap f'.algHom.toRingHom :=
  congrArg (fun T : PrimeSpectrum ((E.closedChart F).obj p).ring ↦
    PrimeSpectrum.comap (Ideal.Quotient.mk (E.ideal p.point)) T) h

variable {P : (Chart E.closedStack F)ᵒᵖ ⥤ ModuleCat.{0} R}
  (hP : ∀ ⦃q p : Chart E.closedStack F⦄ (f : q ⟶ p), IsGeneratedAlong P f)
  (h₀ : ∀ r : Chart E.closedStack F, Subsingleton r.ring → Subsingleton (P.obj (op r)))

include hP h₀

/-- The direct image of a presheaf on the charts of a closed substack comes étale locally from étale
charts, if the presheaf does. -/
theorem isGeneratedAlong_closedChart {q p : Chart S F} (f : q ⟶ p) :
    IsGeneratedAlong ((E.closedChart F).op ⋙ P) f := by
  have hv := E.isEtaleFunctor_closedChart F
  refine isGeneratedAlong_of_level _ f fun f ↦ ⟨fun T t ↦ ?_, fun T s hs ↦ ?_⟩
  · by_cases hT : E.ideal q.point ≤ T.asIdeal
    · obtain ⟨T, rfl⟩ := exists_comap_quotientMk_eq hT
      obtain ⟨q₁, p₁, a, b, g, s, ha, hb, ⟨T₁, rfl⟩, w, hs⟩ :=
        (hP ((E.closedChart F).map f)).exists_map_eq_of_level_le (le_refl q.level) T t
      obtain ⟨p₂, b₂, h, hb₂, hh, hw, Q, hQ⟩ := exists_isEtale_closedChart_mem_range hb
        (T₁.comap g.algHom.toRingHom)
      obtain ⟨r, b', f', hb', H⟩ := hb₂.exists_isBaseChange f
      obtain ⟨u, h', g', U, hh', w', rfl, -⟩ := hh.exists_pullback (f := g) T₁ Q hQ.symm
      obtain ⟨c, ⟨hc₁, hc₂⟩, -⟩ := (hv.isBaseChange H).existsUnique (hv.isEtale hb')
        (hv.isEtale hb₂) (h' ≫ a) g' (by
          rw [Category.assoc, w, reassoc_of% w', hw])
      obtain ⟨r₂, d, e, hd, he, hde, V, rfl⟩ := exists_isEtale_closedChart_mem_range
        ((hv.isEtale hb').of_comp (hc₁ ▸ hh'.comp ha)) U
      have h₁ : (E.closedChart F).map (d ≫ b') = (e ≫ h') ≫ a := by
        rw [Functor.map_comp, ← hde, Category.assoc, hc₁, Category.assoc]
      have h₂ : (E.closedChart F).map (d ≫ f') ≫ h = (e ≫ h') ≫ g := by
        rw [Functor.map_comp, ← hde, Category.assoc, Category.assoc, reassoc_of% hc₂,
          Category.assoc, w']
      refine ⟨r₂, p₂, d ≫ b', b₂, d ≫ f', P.map h.op s, hd.comp hb', hb₂.etale,
        ⟨V.comap (Ideal.Quotient.mk _), ?_⟩, by rw [Category.assoc, H.1, Category.assoc], ?_⟩
      · refine (comap_closedChart_map (d ≫ b') V).symm.trans ?_
        rw [h₁]
        rfl
      · exact (map_map_op P h₂ s).trans ((map_map_op P rfl s).symm.trans
          ((congrArg (P.map (e ≫ h').op) hs).trans (map_map_op P h₁.symm t)))
    · obtain ⟨r, b, hb, hT, h⟩ := exists_isEtale_subsingleton hT
      exact ⟨r, _, b, 𝟙 _, b ≫ f, 0, hb, IsEtale.id.etale, hT, (Category.comp_id _).symm,
        (h₀ _ h).elim _ _⟩
  · by_cases hT : E.ideal q.point ≤ T.asIdeal
    · obtain ⟨T, rfl⟩ := exists_comap_quotientMk_eq hT
      obtain ⟨q₁, p₁, a, b, g, ha, hb, ⟨T₁, rfl⟩, w, hs⟩ :=
        (hP ((E.closedChart F).map f)).exists_map_eq_zero_of_level_le (le_refl q.level) T s hs
      obtain ⟨p₂, b₂, h, hb₂, hh, hw, Q, hQ⟩ := exists_isEtale_closedChart_mem_range hb
        (T₁.comap g.algHom.toRingHom)
      obtain ⟨r, b', f', U, hb', e, hU, -⟩ := hb₂.exists_pullback (f := f) _
        (Q.comap (Ideal.Quotient.mk _)) (by
          refine comap_eq_of_closedChart ((comap_comp a _ T₁).trans ?_)
          rw [w, ← hw, ← comap_comp, ← comap_comp, hQ])
      exact ⟨r, p₂, b', b₂, f', hb', hb₂.etale, ⟨U, hU⟩, e, (map_map_op P hw s).symm.trans
        ((congrArg (P.map h.op) hs).trans (map_zero _))⟩
    · obtain ⟨p₂, b₂, hb₂, ⟨Q, hQ⟩, h⟩ := exists_isEtale_subsingleton (E := E)
        (T := T.comap f.algHom.toRingHom) fun h ↦ hT
          ((E.map_ideal_point f).symm.le.trans (Ideal.map_le_iff_le_comap.2 h))
      obtain ⟨r, b', f', U, hb', e, hU, -⟩ := hb₂.exists_pullback (f := f) _ Q hQ.symm
      exact ⟨r, p₂, b', b₂, f', hb', hb₂.etale, ⟨U, hU⟩, e, (h₀ _ h).elim _ _⟩

omit h₀ in
/-- A presheaf on the charts of a closed substack comes étale locally from the closed parts of étale
schemes over a chart. -/
theorem isGeneratedBy_closedChart (W : Chart S F) :
    IsGeneratedBy ((etaleTopology E.closedStack F).over ((E.closedChart F).obj W))
      (smallCharts W ⋙ Over.post (X := W) (E.closedChart F))
        ((Over.forget ((E.closedChart F).obj W)).op ⋙ P) := by
  refine isGeneratedBy_of_mem (fun Y m ↦ mem_over_etaleTopology fun T ↦ ?_)
    fun Y Z a w hw ↦ mem_over_etaleTopology fun T ↦ ?_
  · obtain ⟨q', p', a, b, g, s, ha, hb, ⟨T, rfl⟩, w, hs⟩ := (hP Y.hom).exists_map_eq T m
    obtain ⟨Z, h, hh, hl, hhb, Q, hQ⟩ := exists_etaleChart_closedChart hb
      (T.comap g.algHom.toRingHom)
    obtain ⟨r, a', g', ha', w', T', rfl⟩ := exists_comp_eq_of_etale hh hl.ge T Q hQ
    refine ⟨r, a' ≫ a, ⟨Z, Over.homMk g' ?_, P.map h.op s, ?_⟩, ha'.comp ha, T', rfl⟩
    · exact comp_eq_of_comp_eq w w' hhb
    · exact (map_map_op P w'.symm s).trans ((map_map_op P rfl s).symm.trans
        ((congrArg (P.map a'.op) hs).trans (map_map_op P rfl m)))
  · let α : Y.left ⟶ (E.closedChart F).obj (etaleChart W Z) := a.left
    have hα : α ≫ (E.closedChart F).map (etaleChartMap W Z) = Y.hom := Over.w a
    obtain ⟨q', p', c, b, g, hc, hb, ⟨T, rfl⟩, h₁, h₂⟩ := (hP α).exists_map_eq_zero T w hw
    obtain ⟨Z₁, h, hh, hl, hhb, Q, hQ⟩ := exists_etaleChart_closedChart hb
      (T.comap g.algHom.toRingHom)
    obtain ⟨r, a', g', ha', w', T', rfl⟩ := exists_comp_eq_of_etale hh hl.ge T Q hQ
    obtain ⟨Z', e, he⟩ := exists_etaleChart_iso (etaleChartMap (etaleChart W Z) Z₁ ≫
      etaleChartMap W Z) (RingHom.Etale.stableUnderComposition _ _ (etale_etaleChartMap Z)
        (etale_etaleChartMap Z₁))
    let β' : etaleChart W Z' ⟶ etaleChart W Z := e.hom ≫ etaleChartMap (etaleChart W Z) Z₁
    obtain ⟨β, hβ⟩ := (smallCharts W).map_surjective (X := Z') (Y := Z)
      (Over.homMk β' ((Category.assoc _ _ _).trans he))
    have h₄ : (g' ≫ (E.closedChart F).map e.inv) ≫ (E.closedChart F).map β' = (a' ≫ c) ≫ α := by
      rw [← comp_eq_of_comp_eq h₁ w' hhb, Category.assoc, ← Functor.map_comp, e.inv_hom_id_assoc]
    have h₅ : (E.closedChart F).map β' = ((E.closedChart F).map e.hom ≫ h) ≫ b := by
      rw [Functor.map_comp, Category.assoc, hhb]
    have h₆ : (E.closedChart F).map β' ≫ (E.closedChart F).map (etaleChartMap W Z) =
        (E.closedChart F).map (etaleChartMap W Z') := by
      rw [← Functor.map_comp, Category.assoc, he]
    have h₇ : (g' ≫ (E.closedChart F).map e.inv) ≫ (E.closedChart F).map (etaleChartMap W Z') =
        (a' ≫ c) ≫ Y.hom := by
      rw [← h₆, ← Category.assoc, h₄, Category.assoc, hα]
    exact ⟨r, a' ≫ c, ⟨Z', β, Over.homMk (g' ≫ (E.closedChart F).map e.inv) h₇,
      Over.OverMorphism.ext ((congrArg (fun f : Over.mk (etaleChartMap W Z') ⟶
        Over.mk (etaleChartMap W Z) ↦ (g' ≫ (E.closedChart F).map e.inv) ≫
          (E.closedChart F).map f.left) hβ).trans h₄),
      (congrArg (fun f : Over.mk (etaleChartMap W Z') ⟶ Over.mk (etaleChartMap W Z) ↦
        P.map ((E.closedChart F).map f.left).op w) hβ).trans ((map_map_op P h₅.symm w).symm.trans
          ((congrArg (P.map ((E.closedChart F).map e.hom ≫ h).op) h₂).trans (map_zero _)))⟩,
      ha'.comp hc, T', rfl⟩

end FurtherNotions.WebsterWilliamson
