import Canon.Lemmas.FurtherTheory.StolzTeichner.CoreModes
import Canon.Lemmas.FurtherTheory.StolzTeichner.IdentityFock
import Canon.Lemmas.FurtherTheory.StolzTeichner.SuperLine

/-!
# Boundary values of harmonic spinors are dense

## Main results

* `FurtherTheory.Collar.mem_closure_boundaryValues`: the boundary values of harmonic spinors near
  the core of a collar over a point are dense in the spinors on the core.
* `FurtherTheory.Collar.IsCliffordAlgebra.isFockModule_identity`: the Clifford algebra of a collar
  is the Fock module of its identity bordism.
-/

open TopologicalSpace Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory

open CSManifold SuperCylinder

variable {S : CSManifold.{0}} (hS : S.IsPoint) {Y : Collar S}

include hS

/-- The values of a function on the core of a collar along a curve of unit speed are smooth. -/
theorem Collar.contDiffAt_value {γ : ℝ → Y.core.space} {t : ℝ} (hγ : ContinuousAt γ t)
    (hc : ∀ c ∈ Y.atlas, Y.incl (γ t) ∈ c.domain → ∃ ε v : ℝ, Y.HasSign c (γ t) ε ∧
      ∀ᶠ r in 𝓝 t, Y.total.HasValue c.coords.z (Y.incl (γ r)) ↑(v + ε * r))
    {W : Opens Y.core.space} {F : Y.core.functions W} (ht : γ t ∈ W) {f : ℝ → ℂ}
    (hf : ∀ᶠ r in 𝓝 t, Y.core.HasValue F (γ r) (f r)) : ContDiffAt ℝ ∞ f t := by
  obtain ⟨O, hO, G, htO, e⟩ := Y.isEmbedding_incl.exists_pullback_eq F _ ht
  obtain ⟨c, hc', hy⟩ := Y.exists_chart (Y.incl (γ t))
  obtain ⟨ε, v, -, hv⟩ := hc c hc' hy
  obtain ⟨D, g, hg, hgc⟩ := (Y.isOpenEmbedding c hc').exists_pointModel hS
  have hi : Tendsto (fun r => Y.incl (γ r)) (𝓝 t) (𝓝 (Y.incl (γ t))) :=
    Y.incl.toContinuousMap.continuous.continuousAt.tendsto.comp hγ
  obtain ⟨H, hH⟩ : ∃ H : EuclideanSpace ℝ (Fin 2) → ℂ, ∀ x (hx : g x ∈ O), ContDiffAt ℝ ∞ H x.1 ∧
      ∀ w, Y.total.HasValue G (g x) w → H x.1 = w :=
    ⟨extendZero (body (g.pullback O G)).1, fun x hx =>
      ⟨contDiffAt_extendZero (body (g.pullback O G)) ⟨x.1, x, hx, rfl⟩, fun w hw =>
        (extendZero_apply (body (g.pullback O G)).1 ⟨x.1, x, hx, rfl⟩).trans
          ((hasValue_superDomain_iff hx).1 (hw.pullback g))⟩⟩
  have key : ∀ᶠ r in 𝓝 t, ContDiffAt ℝ ∞ H (ofComplex ↑(v + ε * r)) ∧
      f r = H (ofComplex ↑(v + ε * r)) := by
    filter_upwards [hf, hv, hi (O.2.mem_nhds htO), hi (c.domain.2.mem_nhds hy)]
      with r hr hr' hrO hrc
    change Y.incl (γ r) ∈ O at hrO
    change Y.incl (γ r) ∈ c.domain at hrc
    obtain ⟨w, hw⟩ := exists_hasValue hrO G
    have h₁ := hw.pullback Y.incl
    rw [e] at h₁
    rw [(hr.restrict hO hrO).unique (x := γ r) hrO h₁]
    obtain ⟨x, hx⟩ : ∃ x, g x = Y.incl (γ r) := hg.isOpenEmbedding.2.symm.subset hrc
    rw [← hx] at hrO hrc hr' hw
    have hrc' : x ∈ Opens.comap g.toContinuousMap c.domain := hrc
    have h₂ := hr'.pullback g
    rw [show g.pullback c.domain c.coords.z = _ from congrArg PlanePoint.z hgc] at h₂
    rw [h₂.unique hrc' ((hasValue_zCoord x).restrict le_top hrc'), ofComplex_splitPlane]
    exact ⟨(hH x hrO).1, ((hH x hrO).2 w hw).symm⟩
  exact (key.self_of_nhds.1.comp t (ofComplex.contDiff.comp (Complex.ofRealCLM.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ fun r : ℝ => v + ε * r))).contDiffAt).congr_of_eventuallyEq
      (key.mono fun r h => h.2)

/-- The boundary values of harmonic spinors near the core of a collar over a point are dense in the
spinors on the core. -/
theorem Collar.mem_closure_boundaryValues (a : Y.core.oddFunctions ⊤) :
    a ∈ @closure (Y.core.oddFunctions ⊤) ((Y.core.functionsTopology ⊤).induced Subtype.val)
      Y.boundaryValues := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  obtain ⟨k, ℓ, γ, hγ, hℓ, hb, hc⟩ := Y.exists_closedCurves
  obtain ⟨b₀, b, -, hu, hbv⟩ := exists_modes hS hγ hℓ hb hc
  choose r hr hr' using hu a
  have hsm (i) : ContDiff ℝ ∞ fun t => r (γ i t) := contDiff_iff_contDiffAt.2 fun t => by
    obtain ⟨W, h, h', F, ht, -, e⟩ := hr (γ i t)
    refine contDiffAt_value hS (hγ i t).le (hc i t) ht (F := F) ?_
    filter_upwards [(hγ i t).le (W.2.mem_nhds ht)] with s hs
    obtain ⟨w, hw⟩ := exists_hasValue hs F
    exact hr' _ w ⟨W, h, h', F, hs, hw, e⟩ ▸ hw
  choose c hcd hcs using fun i => exists_fourier (f := fun s => r (γ i (ℓ i * s)))
    ((hsm i).comp (contDiff_const.mul contDiff_id))
      fun s => by simp only [mul_add, mul_one, (hℓ i).2]
  let _ := Y.core.functionsTopology ⊤
  refine mem_closure_of_tendsto (b := atTop)
    (f := fun s : Finset ℤ => ∑ i, ∑ n ∈ s, c i n • b i n) ?_ (.of_forall fun s =>
      sum_mem fun i _ => sum_mem fun n _ => Submodule.smul_mem _ _ (hbv i n).1)
  rw [nhds_induced, tendsto_comap_iff]
  refine tendsto_functions_of_local fun y _ => ?_
  obtain ⟨⟨j, t⟩, -, rfl⟩ := hb.surjOn (mem_univ y)
  obtain ⟨W₁, h, h', F, ht, hFt, e⟩ := (hbv j 1).2 j t
  rw [if_pos rfl, zpow_one] at hFt
  obtain ⟨O, hO, htO, u, hu'⟩ := hFt 0 (wind_ne_zero _).symm
  rw [map_zero, sub_zero] at hu'
  obtain ⟨T, hT⟩ := Y.core.locallyTrivial (γ j t)
  have hj : IsOpen (range (γ j)) := isOpen_iff_mem_nhds.2 fun _ ⟨s, hs⟩ =>
    hs ▸ hγ j s ▸ range_mem_map
  let W : Opens Y.core.space := O ⊓ T.domain ⊓ ⟨range (γ j), hj⟩
  have hWO : W ≤ O := fun x hx => hx.1.1
  choose x hx hxW hxe using T.exists_eval (U := W)
  choose s hs using fun y => (hxW y).2
  let v : (smoothFunctions (T.coords W))ˣ := Units.map (M := Y.core.functions O)
    (body.comp ((T.onCoords W).comp (Y.core.restrict hWO).toAlgHom)) u
  have hv (y) : v.val.1 y = wind (s y / ℓ j) := by
    obtain ⟨w, hw⟩ := exists_hasValue (hO (hWO (hxW y))) F
    have h₁ := (hbv j 1).2 j (s y)
    rw [hs, if_pos rfl, zpow_one] at h₁
    have h₂ := (hw.restrict hO (hWO (hxW y))).restrict hWO (hxW y)
    rw [(hu (b j 1) (x y)).unique ⟨W₁, h, h', F, hO (hWO (hxW y)), hw, e⟩ h₁, ← hu',
      hasValue_iff T (hx y) (hxW y), ← hxe] at h₂
    exact h₂
  obtain ⟨g, hg, hg'⟩ := exists_tendstoSmooth_sum_zpow (u := v) (hcd j) fun y => by
    rw [hv, ← Complex.ofReal_div, norm_wind, Complex.ofReal_im, mul_zero, neg_zero, Real.exp_zero]
  let B := T.onCoords W (Y.core.restrict le_top b₀.1)
  have hB (a' : Y.core.oddFunctions ⊤) (G : smoothFunctions (T.coords W))
      (hG : ∀ y, HasCoefficient a'.1 b₀.1 (x y) (G.1 y)) :
      T.onCoords W (Y.core.restrict le_top a'.1) = ofSmooth _ G * B := by
    refine Subtype.ext (funext fun y => ?_)
    have h₁ (a : Y.core.functions ⊤) : (T.onCoords W (Y.core.restrict le_top a)).1 y =
        T.eval (hx y) (U := ⊤) trivial a := (hxe y _).trans (T.eval_restrict _ _ _ _)
    refine (h₁ a'.1).trans (((hG y).eval_eq T (by rw [Y.oddDim_core, hS.2.1]) b₀.2 (hx y) trivial
      trivial).trans ?_)
    rw [← h₁, Algebra.smul_def]
    rfl
  have hB' (i n) : T.onCoords W (Y.core.restrict le_top (b i n).1) =
      ofSmooth _ (if j = i then (v ^ n).val else 0) * B := hB _ _ fun y => by
    have h := (hbv i n).2 j (s y)
    rw [hs] at h
    convert h using 1
    split_ifs with hji
    · rw [zpow_apply, hv, hji]
    · rfl
  have ha : T.onCoords W (Y.core.restrict le_top a.1) = ofSmooth _ g * B := hB _ _ fun y => by
    have h := hcs j (s y / ℓ j)
    rw [mul_div_cancel₀ _ (hℓ j).1.ne', hs] at h
    have h' := hg' y
    rw [hv, ← Complex.ofReal_div] at h'
    exact h'.unique h ▸ hr (x y)
  refine ⟨W, le_top, ⟨⟨htO, hT⟩, t, rfl⟩, tendsto_pullback_of_le (.id Y.core) T (U := W)
    (fun x hx => hx.1.2) (l := atTop)
      (F := fun s : Finset ℤ => Y.core.restrict le_top (∑ i, ∑ n ∈ s, c i n • b i n).1)
        (a := Y.core.restrict le_top a.1) ?_⟩
  rw [ha]
  convert (TendstoGrassmann.ofSmooth hg).mul .const using 1
  refine funext fun s => ?_
  simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, map_sum, map_smul, hB']
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij => ?_]
  · simp only [if_pos, Finset.sum_mul, smul_mul_assoc]
  · simp [hij.symm]

omit hS in
/-- The Clifford algebra of a collar over a point is the Fock module of its identity bordism. -/
theorem Collar.IsCliffordAlgebra.isFockModule_identity {V : ModuleSheaf S}
    {m : ModuleSheaf.Bilinear V V V} {e : V.sections ⊤}
    {j : Y.core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤} (h : Y.IsCliffordAlgebra m e j) :
    (Bordism.refl Y).IsFockModule m e j m e j m m (Bordism.vacua ![] e) :=
  h.isFockModule_refl (mem_closure_boundaryValues h.1)

end FurtherTheory

end
