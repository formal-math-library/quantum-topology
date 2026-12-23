/-
The orbifold of stable maps of genus zero.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.QuotientOrbifold
import Canon.Lemmas.GromovWitten.VirtualClass.Examples.GenericFibre
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.FibreChart
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.RationalFamily
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.Stabilizer

/-!
# The orbifold of stable maps of genus zero

A stable map of genus zero and degree `d` to the sphere, with its fibres over three points that are
no branch points as marks, is a stable curve with `3 d` marks.  The classes of these curves are an
orbifold without automorphisms of dimension `2 d - 2`, and the renumberings of the fibres act on it.
The quotient is an open part of the space of stable maps, and such parts cover the space.  So it is
a complex orbifold of dimension `2 d - 2`, and the weight of a stable map is the order of its group
of automorphisms.  Near a map with different branch points these are holomorphic coordinates.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.Moduli.HasBranchCoordinates`: the branch points as coordinates.

## Main results

* `GromovWitten.FixedMaps.StableMap.isOrbifoldAtlas_fibreClasses`: the marked domains.
* `GromovWitten.FixedMaps.StableMap.Moduli.exists_isOrbifoldAtlas`: the stable maps.
-/

open Function Set Filter Topology Metric MulAction StableMappingClass.Moduli
open StableMappingClass.Recon

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {d r : ℕ} {q q' : Fin 3 → OnePoint ℂ} {f : StableMap 0 0 d}
  {C : StableNodalCurve 0 (0 + 3 * d)} {c : OrbifoldChart r (fibreClasses 0 0 d q)}
  {c' : OrbifoldChart r (fibreClasses 0 0 d q')}

/-- Every open set has a point at which finitely many independent linear forms do not vanish. -/
theorem exists_mem_forall_ne_zero {k : ℕ} {l : Fin k → (Fin r → ℂ) →L[ℂ] ℂ}
    (hl : Surjective fun v i => l i v) {U : Set (Fin r → ℂ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ v ∈ U, ∀ i, l i v ≠ 0 := by
  have hopen : IsOpenMap fun v i => l i v :=
    (ContinuousLinearMap.pi l).isOpenMap hl
  have hdense : Dense (univ.pi fun _ : Fin k => ({0}ᶜ : Set ℂ)) :=
    dense_pi univ fun _ _ => dense_compl_singleton 0
  obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := hdense.inter_open_nonempty _ (hopen U hU) (hne.image _)
  exact ⟨v, hv, fun i => h i trivial⟩

/-- **Transition maps** between charts for two triples of points, near a map with smooth domain. -/
theorem IsFibreChart.exists_transition_fibres (hd : 0 < d) (hr : r + 2 = 2 * d) (hq : Injective q)
    (hq' : Injective q') (hc : IsFibreChart c) (hc' : IsFibreChart c') {v v' : Fin r → ℂ}
    (hv : v ∈ c.source) (hn : ∀ C, .mk C = (c.toFun v).1 → C.nodes = 0) (hv' : v' ∈ c'.source)
    (h : ofFibreClass q (c.toFun v) = ofFibreClass q' (c'.toFun v')) :
    ∃ V ∈ 𝓝 v, ∃ φ : (Fin r → ℂ) → Fin r → ℂ, DifferentiableOn ℂ φ V ∧ φ v = v' ∧
      MapsTo φ V c'.source ∧
        ∀ u ∈ V, ofFibreClass q' (c'.toFun (φ u)) = ofFibreClass q (c.toFun u) := by
  obtain ⟨f, C, hC, hCv⟩ := (c.toFun v).2
  obtain ⟨f', C', hC', hCv'⟩ := (c'.toFun v').2
  rw [ofFibreClass_eq hq hd hC hCv, ofFibreClass_eq hq' hd hC' hCv'] at h
  obtain ⟨B, B', g, hB, hB', hg, hB0, hB0', hinj, -⟩ := hC.exists_isBallFamily hd hr
    (hC.nodes_eq.trans (hn C hCv)) hq (hC'.of_toModuli_eq h.symm)
  obtain ⟨V, hV, φ, hφ, hφv, hφs, hφB⟩ := hc.exists_transition hc' hB hB'
    (fun b => ⟨_, _, (hg b).1, rfl⟩) (fun b => ⟨_, _, (hg b).2, rfl⟩) (fun b b' hbb => by
      obtain ⟨D, hD⟩ := (hg b).1.exists_keepsMarks_castLE hd hq
      exact hinj b b' D hD (hD.of_mk_eq_left hbb))
    hv (hCv.symm.trans hB0.symm) hv' (hCv'.symm.trans hB0'.symm)
  refine ⟨V, hV, φ, hφ, hφv, hφs, fun u hu => ?_⟩
  obtain ⟨b, hb, hb'⟩ := hφB u hu
  rw [ofFibreClass_eq hq hd (hg b).1 hb.symm, ofFibreClass_eq hq' hd (hg b).2 hb'.symm]

/-- **Renumberings lift** to the charts near a map with smooth domain. -/
theorem IsFibreChart.exists_transition_smul (hd : 0 < d) (hr : r + 2 = 2 * d) (hq : Injective q)
    {c' : OrbifoldChart r (fibreClasses 0 0 d q)} (hc : IsFibreChart c) (hc' : IsFibreChart c')
    (σ : renumberings 0 d) {v v' : Fin r → ℂ} (hv : v ∈ c.source)
    (hn : ∀ C, .mk C = (c.toFun v).1 → C.nodes = 0) (hv' : v' ∈ c'.source)
    (h : σ • c.toFun v = c'.toFun v') :
    ∃ V ∈ 𝓝 v, ∃ φ : (Fin r → ℂ) → Fin r → ℂ, DifferentiableOn ℂ φ V ∧ φ v = v' ∧
      MapsTo φ V c'.source ∧ ∀ u ∈ V, c'.toFun (φ u) = σ • c.toFun u := by
  obtain ⟨f, C, hC, hCv⟩ := (c.toFun v).2
  obtain ⟨B, _, g, hB, -, hg, hB0, -, hinj, -⟩ := hC.exists_isBallFamily hd hr
    (hC.nodes_eq.trans (hn C hCv)) hq hC
  obtain ⟨B', hB', hBB'⟩ := exists_isBallFamily_relabelled σ.1 hB
  let x (b) : fibreClasses 0 0 d q := ⟨.mk (B b), _, _, (hg b).1, rfl⟩
  have hB'' (b) : .mk (B' b) = (σ • x b).1 := hBB' b
  obtain ⟨V, hV, φ, hφ, hφv, hφs, hφB⟩ := hc.exists_transition hc' hB hB'
    (fun b => ⟨_, _, (hg b).1, rfl⟩) (fun b => by rw [hB'']; exact Subtype.prop _)
    (fun b b' hbb => by
      obtain ⟨D, hD⟩ := (hg b).1.exists_keepsMarks_castLE hd hq
      exact hinj b b' D hD (hD.of_mk_eq_left hbb)) hv (hCv.symm.trans hB0.symm) hv' (by
        rw [← h, hB'']
        exact congrArg (fun x : fibreClasses 0 0 d q => (σ • x).1)
          (Subtype.ext (a2 := x _) (hCv.symm.trans hB0.symm)))
  refine ⟨V, hV, φ, hφ, hφv, hφs, fun u hu => ?_⟩
  obtain ⟨b, hb, hb'⟩ := hφB u hu
  refine Subtype.ext (hb'.trans ((hB'' b).trans ?_))
  exact congrArg (fun x : fibreClasses 0 0 d q => (σ • x).1) (Subtype.ext (a1 := x b) hb.symm)

/-- The smooth points of a chart are dense. -/
theorem IsFibreChart.exists_mem_nodes_eq_zero (hc : IsFibreChart c) {U : Set (Fin r → ℂ)}
    (hU : U ⊆ c.source) (hUo : IsOpen U) (hne : U.Nonempty) :
    ∃ v ∈ U, ∀ C, .mk C = (c.toFun v).1 → C.nodes = 0 := by
  obtain ⟨k, l, hl, h⟩ := hc.exists_hyperplanes
  obtain ⟨v, hv, hlv⟩ := exists_mem_forall_ne_zero hl hUo hne
  exact ⟨v, hv, h v (hU hv) hlv⟩

/-- The weight of a chart without automorphisms. -/
theorem IsFibreChart.stabilizerCard (hc : IsFibreChart c) (v : Fin r → ℂ) :
    c.stabilizerCard v = 1 := by
  have := hc.subsingleton
  have h1 : c.act 1 v = v := by
    rw [map_one]
    rfl
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨⟨1, h1⟩⟩⟩

/-- **The classes of marked domains are an orbifold** without automorphisms. -/
theorem isOrbifoldAtlas_fibreClasses (hd : 0 < d) (hr : r + 2 = 2 * d) (hq : Injective q)
    {chart : fibreClasses 0 0 d q → OrbifoldChart r (fibreClasses 0 0 d q)}
    (h : ∀ y, IsFibreChart (chart y) ∧ (chart y).toFun 0 = y) :
    IsOrbifoldAtlas (fun _ => 1) chart where
  apply_zero y := (h y).2
  weight_eq y v _ := ((h y).1.stabilizerCard v).symm
  compatible y y' U hU hUo hne hmaps := by
    have := (h y).1.subsingleton
    obtain ⟨v, hv, hn⟩ := (h y).1.exists_mem_nodes_eq_zero hU hUo hne
    obtain ⟨v', hv', hvv'⟩ := hmaps hv
    obtain ⟨V, hV, φ, hφ, -, hφs, hφe⟩ := (h y).1.exists_transition_smul hd hr hq (h y').1 1 (hU hv)
      hn hv' (by rw [one_smul, hvv'])
    obtain ⟨W, hW, hWo, hvW⟩ := _root_.mem_nhds_iff.1 (inter_mem hV (hUo.mem_nhds hv))
    refine ⟨W, fun u hu => (hW hu).2, hWo, ⟨v, hvW⟩, φ, hφ.mono fun u hu => (hW hu).1,
      fun u hu u' hu' huu => (chart y).injOn_toFun (hU (hW hu).2) (hU (hW hu').2) ?_,
      fun u hu => hφs (hW hu).1, fun u hu => ?_⟩
    · have h1 := hφe u (hW hu).1
      have h2 := hφe u' (hW hu').1
      rw [one_smul] at h1 h2
      rw [← h1, ← h2, huu]
    · exact (hφe u (hW hu).1).trans (one_smul _ _)

/-- **Renumberings lift to the charts**, at curves with nodes too. -/
theorem IsFibreChart.exists_isLift (hd : 0 < d) (hr : r + 2 = 2 * d) (hq : Injective q)
    {c' : OrbifoldChart r (fibreClasses 0 0 d q)} (hc : IsFibreChart c) (hc' : IsFibreChart c')
    (σ : renumberings 0 d) (h0 : σ • c.toFun 0 = c'.toFun 0) : ∃ φ, c.IsLift c' (σ • ·) φ := by
  have := hc.subsingleton
  obtain ⟨k, l, hl, hn⟩ := hc.exists_hyperplanes
  suffices h : ∃ U ∈ 𝓝 0, ∃ φ, c'.IsLiftOn (fun v => σ • c.toFun v) U φ ∧ φ 0 = 0 by
    obtain ⟨U, hU, φ, hφ, hφ0⟩ := h
    exact ⟨φ, hφ0, (eventually_mem_nhds_iff.2 hU).mono fun _ =>
      hφ.differentiableOn.differentiableAt, mem_of_superset hU hφ.eqOn⟩
  refine OrbifoldChart.exists_isLiftOn_center (c := c.mapHomeomorph (Homeomorph.smul σ)) (c' := c')
    h0 (fun v _ w _ _ => (hc.stabilizerCard v).trans (hc'.stabilizerCard w).symm) hl
    (fun γ i => ⟨i, fun v hv => ?_⟩) ?_
  · have h1 : c.act γ v = v := by
      rw [Subsingleton.elim (α := c.G) γ 1, map_one]
      rfl
    exact (congrArg (l i) h1).trans hv
  · have hev : ∀ᶠ v in 𝓝 0, v ∈ c.source ∩ (fun v => σ • c.toFun v) ⁻¹' c'.target :=
      ((c.continuousOn.const_smul σ).isOpen_inter_preimage c.isOpen_source
        c'.isOpen_target).mem_nhds ⟨c.zero_mem, by
          change σ • c.toFun 0 ∈ c'.target
          rw [h0]
          exact c'.center_mem_target⟩
    filter_upwards [hev] with v ⟨hv, w, hw, hwv⟩ hlv
    obtain ⟨V, hV, φ, hφ, -, hφs, hφe⟩ := hc.exists_transition_smul hd hr hq hc' σ hv (hn v hv hlv)
      hw hwv.symm
    exact ⟨V, hV, φ, hφ, hφs, hφe⟩

/-- **The chart of the space of stable maps** at the map of a marked domain. -/
theorem exists_stableMapChart (hd : 0 < d) (hr : r + 2 = 2 * d) (hq : Injective q)
    {chart : fibreClasses 0 0 d q → OrbifoldChart r (fibreClasses 0 0 d q)}
    (h : ∀ y, IsFibreChart (chart y) ∧ (chart y).toFun 0 = y) (y : fibreClasses 0 0 d q) :
    ∃ (c : OrbifoldChart r (fibreClasses 0 0 d q)) (c' : OrbifoldChart r (Moduli 0 0 d)),
      (∀ x, c.IsCompatible (chart x)) ∧ c'.toFun 0 = ofFibreClass q y ∧ c'.source = c.source ∧
        c'.toFun = ofFibreClass q ∘ c.toFun ∧ (∃ ψ, c.IsLift (chart y) id ψ) ∧
          InjOn c.toFun c.source ∧
            ∀ v ∈ c'.source, Moduli.cardAut (c'.toFun v) = c'.stabilizerCard v := by
  have := t2Space 0 (0 + 3 * d)
  have := t2Space_stableMaps (g := 0) (n := 0) hd
  have hq' (x x' : fibreClasses 0 0 d q) :
      ofFibreClass q x = ofFibreClass q x' ↔ ∃ σ : renumberings 0 d, σ • x = x' :=
    (ofFibreClass_eq_iff hq hd).trans ⟨fun ⟨σ, hσ, h⟩ => ⟨⟨σ, hσ⟩⁻¹, Subtype.ext h⟩,
      fun ⟨σ, h⟩ => ⟨σ⁻¹.1, σ⁻¹.2, congrArg Subtype.val h⟩⟩
  -- near the point only its stabiliser acts
  have hN : ∀ᶠ p in 𝓝 (y, y), ∀ σ : renumberings 0 d, σ • p.1 = p.2 → σ ∈ stabilizer _ y := by
    refine eventually_all.2 fun σ => ?_
    by_cases hσ : σ ∈ stabilizer _ y
    · exact .of_forall fun _ _ => hσ
    · have ho : IsOpen {p : fibreClasses 0 0 d q × fibreClasses 0 0 d q | σ • p.1 ≠ p.2} :=
        isOpen_ne_fun (continuous_fst.const_smul σ) continuous_snd
      exact (ho.eventually_mem (x := (y, y)) hσ).mono fun p hp hp' => absurd hp' hp
  obtain ⟨N, hN, N', hN', hNN⟩ := mem_nhds_prod_iff.1 hN
  have hs {x x'} (hx : x ∈ N ∩ N') (hx' : x' ∈ N ∩ N') {σ : renumberings 0 d} (hσ : σ • x = x') :
      σ ∈ stabilizer _ y := hNN (mk_mem_prod hx.1 hx'.2) σ hσ
  obtain ⟨c, c', ⟨ψ, hψ⟩, hcs, hcN, hcq, hcard, hc⟩ := (chart y).exists_quotientChart
    (T := stabilizer (renumberings 0 d) y) (fun σ => (h y).1.exists_isLift hd hr hq (h y).1 σ.1 (by
      rw [(h y).2]
      exact σ.2)) (continuous_ofFibreClass hq hd) (isOpenMap_ofFibreClass hq hd) (N := N ∩ N')
    (by rw [(h y).2]; exact inter_mem hN hN') fun x hx x' hx' => (hq' x x').trans
      ⟨fun ⟨σ, hσ⟩ => ⟨⟨σ, hs hx hx' hσ⟩, hσ⟩, fun ⟨σ, hσ⟩ => ⟨σ.1, hσ⟩⟩
  have hc1 := hc ((isOrbifoldAtlas_fibreClasses hd hr hq h).isChartOf y)
  have hG : Subsingleton c.G := by
    have h1 : Nat.card {γ : c.G // c.act γ 0 = 0} = 1 := (hc1.weight_eq 0 c.zero_mem).symm
    have := (Nat.card_eq_one_iff_unique.1 h1).1
    exact ⟨fun γ γ' => congrArg Subtype.val (Subsingleton.elim (⟨γ, map_zero _⟩ :
      {γ : c.G // c.act γ 0 = 0}) ⟨γ', map_zero _⟩)⟩
  refine ⟨c, c', hc1.compatible, ?_, hcs, hcq, ⟨ψ, hψ⟩, c.injOn_toFun, fun v hv => ?_⟩
  · rw [hcq, comp_apply, ← (h y).2]
    refine congrArg (ofFibreClass q) ?_
    exact hψ.apply_eq.self_of_nhds.symm.trans (congrArg _ hψ.map_zero)
  · rw [hcs] at hv
    rw [hcard v hv, ← hc1.weight_eq v hv, mul_one, hcq, comp_apply]
    obtain ⟨f, C, hC, hCv⟩ := (c.toFun v).2
    rw [ofFibreClass_eq hq hd hC hCv, ← hC.card_stabilizer hd hq]
    have h1 : (⟨.mk C, f, C, hC, rfl⟩ : fibreClasses 0 0 d q) = c.toFun v := Subtype.ext hCv
    rw [h1]
    exact Nat.card_congr
      { toFun := fun σ => ⟨⟨σ.1, hs (hcN hv) (hcN hv) σ.2⟩, σ.2⟩
        invFun := fun σ => ⟨σ.1.1, σ.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-- **Charts for two triples of points are compatible.** -/
theorem isCompatible_of_fibreClasses (hd : 0 < d) (hr : r + 2 = 2 * d) (hq : Injective q)
    (hq' : Injective q') {chart : fibreClasses 0 0 d q → OrbifoldChart r (fibreClasses 0 0 d q)}
    (h : ∀ y, IsFibreChart (chart y) ∧ (chart y).toFun 0 = y)
    {chart' : fibreClasses 0 0 d q' → OrbifoldChart r (fibreClasses 0 0 d q')}
    (h' : ∀ y, IsFibreChart (chart' y) ∧ (chart' y).toFun 0 = y)
    (hc : ∀ x, c.IsCompatible (chart x)) (hc' : ∀ x, c'.IsCompatible (chart' x))
    {e e' : OrbifoldChart r (Moduli 0 0 d)} (hes : e.source = c.source)
    (he : e.toFun = ofFibreClass q ∘ c.toFun) (hes' : e'.source = c'.source)
    (he' : e'.toFun = ofFibreClass q' ∘ c'.toFun) : e.IsCompatible e' := by
  intro U hU hUo hne hmaps
  obtain ⟨U₁, hU₁, hU₁o, ⟨u₁, hu₁⟩, hinj⟩ := e.exists_injOn hU hUo hne
  -- a chart of the marked domains for the first triple
  obtain ⟨W₁, hW₁, hW₁o, hW₁ne, φ₁, hφ₁, hφ₁i, hφ₁s, hφ₁e⟩ := hc (c.toFun u₁)
    (U₁ ∩ c.toFun ⁻¹' (chart (c.toFun u₁)).target) (inter_subset_left.trans (hes ▸ hU₁.trans hU))
    ((c.continuousOn.mono (hes ▸ hU₁.trans hU)).isOpen_inter_preimage hU₁o
      (chart _).isOpen_target) ⟨u₁, hu₁, 0, (chart _).zero_mem, (h _).2⟩ fun _ hu => hu.2
  have hW₁U : W₁ ⊆ e.source := fun w hw => hU (hU₁ (hW₁ hw).1)
  -- one for the second triple
  obtain ⟨w₁, hw₁⟩ := hW₁ne
  obtain ⟨u₂, hu₂, hu₂w⟩ := hmaps (hU₁ (hW₁ hw₁).1)
  obtain ⟨W₂, hW₂, hW₂o, ⟨w₂, hw₂⟩, φ₂, hφ₂, hφ₂i, hφ₂s, hφ₂e⟩ := hc' (c'.toFun u₂)
    (e'.source ∩ e'.toFun ⁻¹' (e.toFun '' W₁) ∩ c'.toFun ⁻¹' (chart' (c'.toFun u₂)).target)
    (fun w hw => hes' ▸ hw.1.1)
    ((c'.continuousOn.mono fun w hw => hes' ▸ hw.1).isOpen_inter_preimage
      (e'.continuousOn.isOpen_inter_preimage e'.isOpen_source (e.isOpen_image W₁ hW₁U hW₁o))
        (chart' _).isOpen_target)
    ⟨u₂, ⟨hu₂, w₁, hw₁, hu₂w.symm⟩, 0, (chart' _).zero_mem, (h' _).2⟩ fun _ hu => hu.2
  -- a smooth point in both
  have hW₃o : IsOpen (W₁ ∩ e.toFun ⁻¹' (e'.toFun '' W₂)) :=
    (e.continuousOn.mono hW₁U).isOpen_inter_preimage hW₁o
      (e'.isOpen_image W₂ (fun w hw => (hW₂ hw).1.1) hW₂o)
  have hW₃ne : (W₁ ∩ e.toFun ⁻¹' (e'.toFun '' W₂)).Nonempty := by
    obtain ⟨w, hw, hww⟩ := (hW₂ hw₂).1.2
    exact ⟨w, hw, w₂, hw₂, hww.symm⟩
  obtain ⟨_, ⟨w, ⟨hw, w', hw', hww'⟩, rfl⟩, hn⟩ := (h (c.toFun u₁)).1.exists_mem_nodes_eq_zero
    (U := φ₁ '' (W₁ ∩ e.toFun ⁻¹' (e'.toFun '' W₂)))
    (image_subset_iff.2 fun w hw => hφ₁s hw.1)
    (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hW₃o (hφ₁.continuousOn.mono inter_subset_left)
      (hφ₁i.mono inter_subset_left)) (hW₃ne.image _)
  obtain ⟨V, hV, φ, hφ, hφw, hφs, hφe⟩ := (h (c.toFun u₁)).1.exists_transition_fibres hd hr hq hq'
    (h' (c'.toFun u₂)).1 (hφ₁s hw) hn (hφ₂s hw') (by
      have h1 := hφ₁e hw
      have h2 := hφ₂e hw'
      rw [comp_apply] at h1 h2
      rw [h1, h2]
      rw [he, he'] at hww'
      exact hww'.symm)
  obtain ⟨χ, hχ, hχo, hχφ⟩ := exists_differentiableOn_inverse hW₂o hφ₂ hφ₂i
  have hφ₁c : ContinuousAt φ₁ w := hφ₁.continuousOn.continuousAt (hW₁o.mem_nhds hw)
  have hφc : ContinuousAt φ (φ₁ w) := hφ.continuousOn.continuousAt hV
  have hev : W₁ ∩ φ₁ ⁻¹' (interior V ∩ φ ⁻¹' (φ₂ '' W₂)) ∈ 𝓝 w :=
    inter_mem (hW₁o.mem_nhds hw) (hφ₁c.preimage_mem_nhds (inter_mem (interior_mem_nhds.2 hV)
      (hφc.preimage_mem_nhds (hχo.mem_nhds ⟨w', hw', hφw.symm⟩))))
  obtain ⟨W, hW, hWo, hwW⟩ := _root_.mem_nhds_iff.1 hev
  have key (u) (hu : u ∈ W) : χ (φ (φ₁ u)) ∈ W₂ ∧ e'.toFun (χ (φ (φ₁ u))) = e.toFun u := by
    obtain ⟨hu1, hu2, v, hv, hvu⟩ := hW hu
    rw [← hvu, hχφ v hv]
    refine ⟨hv, ?_⟩
    have h1 := hφe (φ₁ u) (interior_subset hu2)
    have h2 := hφ₁e hu1
    have h3 := hφ₂e hv
    rw [comp_apply] at h2 h3
    rw [← hvu, h2, h3] at h1
    rw [he, he']
    exact h1
  refine ⟨W, fun u hu => hU₁ (hW₁ (hW hu).1).1, hWo, ⟨w, hwW⟩, χ ∘ φ ∘ φ₁, ?_,
    fun u hu u' hu' huu => hinj (hW₁ (hW hu).1).1 (hW₁ (hW hu').1).1 ?_,
    fun u hu => (hW₂ (key u hu).1).1.1, fun u hu => (key u hu).2⟩
  · exact hχ.comp (hφ.comp (hφ₁.mono fun u hu => (hW hu).1) fun u hu =>
      interior_subset (hW hu).2.1) fun u hu => (hW hu).2.2
  · rw [← (key u hu).2, ← (key u' hu').2]
    exact congrArg e'.toFun huu

/-- **Branch points are coordinates in the charts** near a map with simple branch points. -/
private theorem exists_branchPoints_eq (hd : 0 < d) (hr : r + 2 = 2 * d) (hq : Injective q)
    {c' : OrbifoldChart r (fibreClasses 0 0 d q)} (hc' : IsFibreChart c')
    (hc : ∃ ψ, c.IsLift c' id ψ) (hci : InjOn c.toFun c.source)
    {e : OrbifoldChart r (Moduli 0 0 d)} (he : e.toFun = ofFibreClass q ∘ c.toFun)
    {b : Fin r → ℂ} (hb : Injective b)
    (h0 : (e.toFun 0).branchPoints = Finset.univ.val.map fun j => (b j : OnePoint ℂ)) :
    ∃ N ∈ 𝓝 (0 : Fin r → ℂ), ∃ y : (Fin r → ℂ) → Fin r → ℂ, DifferentiableOn ℂ y N ∧ InjOn y N ∧
      y 0 = b ∧ ∀ v ∈ N, (e.toFun v).branchPoints =
        Finset.univ.val.map fun j => (y v j : OnePoint ℂ) := by
  obtain ⟨ψ, hψ⟩ := hc
  obtain ⟨ρ, hρ, -, hψd, -, hψe⟩ := hψ.exists_ball
  obtain ⟨f, C, hC, hC0⟩ := (c.toFun 0).2
  have hx : e.toFun 0 = f.toModuli := by rw [he, comp_apply, ofFibreClass_eq hq hd hC hC0]
  have hn : f.curve.nodes = 0 := nodes_eq_zero_of_nodup hd (by
    have h1 : f.toModuli.branchPoints.Nodup := by
      rw [← hx, h0]
      exact Finset.univ.nodup.map (OnePoint.coe_injective.comp hb)
    exact h1)
  obtain ⟨B, _, g, hB, -, hg, hB0, -, hinj, E, hE⟩ := hC.exists_isBallFamily hd hr hn hq hC
  have hg0 : (g ⟨0, mem_ball_self one_pos⟩).toModuli = f.toModuli := by
    rw [← ofFibreClass_eq hq hd hC hC0, ofFibreClass_eq hq hd (hg _).1 (hB0.trans hC0)]
  obtain ⟨N, hN, y, hy, hyi, hy0, hyN⟩ := hE.exists_branchPoints_eq hd hr hb
    (by rw [hg0, ← hx, h0])
  obtain ⟨V, hV, β, hβ, hβ0, hβB⟩ := hc'.exists_param hB (fun b => ⟨_, _, (hg b).1, rfl⟩)
    (fun b b' hbb => by
      obtain ⟨D, hD⟩ := (hg b).1.exists_keepsMarks_castLE hd hq
      exact hinj b b' D hD (hD.of_mk_eq_left hbb)) c'.zero_mem (by
        have h1 := hψ.apply_eq.self_of_nhds
        rw [hψ.map_zero] at h1
        rw [h1, id, ← hC0, hB0])
  have hβN : V ∩ β ⁻¹' N ∈ 𝓝 (ψ 0) := by
    rw [hψ.map_zero]
    exact inter_mem hV ((hβ.continuousOn.continuousAt hV).preimage_mem_nhds (hβ0.symm ▸ hN))
  refine ⟨c.source ∩ (ball 0 ρ ∩ ψ ⁻¹' (V ∩ β ⁻¹' N)),
    inter_mem (c.isOpen_source.mem_nhds c.zero_mem) (inter_mem (ball_mem_nhds 0 hρ)
      ((hψd.continuousOn.continuousAt (ball_mem_nhds 0 hρ)).preimage_mem_nhds hβN)), y ∘ β ∘ ψ,
    hy.comp (hβ.comp (hψd.mono fun v hv => hv.2.1) fun v hv => hv.2.2.1) fun v hv => hv.2.2.2,
    fun v hv v' hv' hvv => hci hv.1 hv'.1 ?_, ?_, fun v ⟨_, hv⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := hβB (ψ v) hv.2.2.1
    obtain ⟨h1', h2'⟩ := hβB (ψ v') hv'.2.2.1
    have h3 : β (ψ v) = β (ψ v') := hyi hv.2.2.2 hv'.2.2.2 hvv
    have h4 : c'.toFun (ψ v) = c'.toFun (ψ v') := Subtype.ext (by rw [h2, h2']; simp only [h3])
    exact (hψe hv.2.1).symm.trans (h4.trans (hψe hv'.2.1))
  · rw [comp_apply, comp_apply, hψ.map_zero, hβ0, hy0]
  · obtain ⟨h1, h2⟩ := hβB (ψ v) hv.2.1
    have h3 : c'.toFun (ψ v) = c.toFun v := hψe hv.1
    rw [he, comp_apply, ← h3, ofFibreClass_eq hq hd (hg _).1 h2.symm]
    exact hyN _ hv.2.2 h1

/-- The branch points are **holomorphic coordinates** of an atlas of stable maps of genus zero, near
the maps with different finite branch points. -/
def Moduli.HasBranchCoordinates (chart : Moduli 0 0 d → OrbifoldChart r (Moduli 0 0 d)) : Prop :=
  ∀ (x) (b : Fin r → ℂ), Injective b →
    x.branchPoints = Finset.univ.val.map (fun j => (b j : OnePoint ℂ)) →
      ∃ N ∈ 𝓝 (0 : Fin r → ℂ), ∃ y : (Fin r → ℂ) → Fin r → ℂ, DifferentiableOn ℂ y N ∧ InjOn y N ∧
        y 0 = b ∧ ∀ v ∈ N, ((chart x).toFun v).branchPoints =
          Finset.univ.val.map fun j => (y v j : OnePoint ℂ)

/-- **The space of stable maps of genus zero is an orbifold** of dimension `2 d - 2`. -/
theorem Moduli.exists_isOrbifoldAtlas (hd : 0 < d) (hr : r + 2 = 2 * d) :
    ∃ chart : Moduli 0 0 d → OrbifoldChart r (Moduli 0 0 d),
      IsOrbifoldAtlas Moduli.cardAut chart ∧ Moduli.HasBranchCoordinates chart := by
  have key (q : {q : Fin 3 → OnePoint ℂ // Injective q}) :
      ∃ chart : fibreClasses 0 0 d q.1 → OrbifoldChart r (fibreClasses 0 0 d q.1),
        ∀ y, IsFibreChart (chart y) ∧ (chart y).toFun 0 = y := by
    choose chart h using exists_isFibreChart hd hr q.2
    exact ⟨chart, h⟩
  choose chart h using key
  have hM (x : Moduli 0 0 d) : ∃ (q : {q : Fin 3 → OnePoint ℂ // Injective q})
      (y : fibreClasses 0 0 d q.1), ofFibreClass q.1 y = x := by
    obtain ⟨q, hq, y, hy⟩ := exists_ofFibreClass_eq hd x
    exact ⟨⟨q, hq⟩, y, hy⟩
  choose q y hy using hM
  choose c e hc he0 hes he hψ hci hcard using fun x =>
    exists_stableMapChart hd hr (q x).2 (h (q x)) (y x)
  refine ⟨e, ⟨fun x => (he0 x).trans (hy x), hcard, fun x x' => isCompatible_of_fibreClasses hd hr
    (q x).2 (q x').2 (h (q x)) (h (q x')) (hc x) (hc x') (hes x) (he x) (hes x') (he x')⟩,
    fun x b hb hx => exists_branchPoints_eq hd hr (q x).2 (h _ _).1 (hψ x) (hci x) (he x) hb ?_⟩
  rw [he0, hy, hx]

end GromovWitten.FixedMaps.StableMap
