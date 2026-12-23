/-
Charts of the stable maps of genus zero with marked fibres.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ModuliAtlas
import Canon.Lemmas.GromovWitten.VirtualClass.FibreTopology
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.FewerMarks
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.LocalInverse
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.NearbyMaps
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.SphereFamily
import Canon.Lemmas.StableMappingClass.Recon.Framed.Forget
import Canon.Lemmas.StableMappingClass.Recon.Framed.Transition.PointLift

/-!
# Charts of marked domains in genus zero

The domain of a stable map of genus zero and degree `d`, with its fibres over three points as marks,
is determined near a given one by the zeros, the poles and one point of the third fibre.  So the
classes of these curves have the charts of the space of stable curves with `2 d + 1` marks.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.IsFibreChart`: charts without automorphisms to which holomorphic
  families lift.

## Main results

* `GromovWitten.FixedMaps.StableMap.exists_isFibreChart`: there is one at every class.
* `GromovWitten.FixedMaps.StableMap.IsFibreChart.exists_transition`: two families over one ball give
  a holomorphic transition map.
-/

open Function Set Filter Topology Metric StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace StableMappingClass.Moduli

variable {g m n r : ℕ} {σ : Fin m → Fin n}

/-- Isomorphic curves have the same marks of a curve. -/
theorem KeepsMarks.of_mk_eq {E : StableNodalCurve g n} {D D' : StableNodalCurve g m}
    (h : KeepsMarks E σ D) (hD : StableNodalCurve.Moduli.mk D = .mk D') : KeepsMarks E σ D' := by
  obtain ⟨e, he, hm⟩ := h
  obtain ⟨e', he', hm'⟩ := mk_eq_mk_iff.1 hD.symm
  refine ⟨⟨e'.toEquiv.trans e.toEquiv, e.mdifferentiable_toFun.comp e'.mdifferentiable_toFun,
    e'.mdifferentiable_invFun.comp e.mdifferentiable_invFun⟩, ?_, fun i => ?_⟩
  · rw [← he, ← he', ← image_comp, ← Sym2.map_comp]
    rfl
  · rw [← hm, hm']
    rfl

/-- A curve with some of the marks of a curve has those of every isomorphic one. -/
theorem KeepsMarks.of_mk_eq_left {E E' : StableNodalCurve g n} {D : StableNodalCurve g m}
    (h : KeepsMarks E σ D) (hE : StableNodalCurve.Moduli.mk E = .mk E') : KeepsMarks E' σ D := by
  obtain ⟨e, he, hm⟩ := h
  obtain ⟨e', he', hm'⟩ := mk_eq_mk_iff.1 hE
  refine ⟨⟨e.toEquiv.trans e'.toEquiv, e'.mdifferentiable_toFun.comp e.mdifferentiable_toFun,
    e.mdifferentiable_invFun.comp e'.mdifferentiable_invFun⟩, ?_, fun i => ?_⟩
  · rw [← he', ← he, ← image_comp, ← Sym2.map_comp]
    rfl
  · rw [hm', ← hm]
    rfl

/-- Curves with fewer marks have the same number of nodes. -/
theorem KeepsMarks.nodes_eq {E : StableNodalCurve g n} {D : StableNodalCurve g m}
    (h : KeepsMarks E σ D) : D.nodes = E.nodes := by
  obtain ⟨e, he, -⟩ := h
  rw [← ncard_nodePairs, ← ncard_nodePairs, ← he,
    ncard_image_of_injective _ (Sym2.map.injective e.toEquiv.injective)]

end StableMappingClass.Moduli

namespace GromovWitten.FixedMaps.StableMap

variable {d r : ℕ} {q : Fin 3 → OnePoint ℂ}

/-- A chart of the classes of marked domains without automorphisms to which ball families lift, and
in which the curves with nodes lie on hyperplanes. -/
structure IsFibreChart (c : OrbifoldChart r (fibreClasses 0 0 d q)) : Prop where
  subsingleton : Subsingleton c.G
  exists_lift : ∀ B : ball (0 : Fin r → ℂ) 1 → StableNodalCurve 0 (0 + 3 * d),
    StableNodalCurve.IsBallFamily r B → (∀ b, .mk (B b) ∈ fibreClasses 0 0 d q) →
      ∀ v ∈ c.source, (c.toFun v).1 = .mk (B ⟨0, mem_ball_self one_pos⟩) →
        ∃ ρ > (0 : ℝ), ∃ ψ : (Fin r → ℂ) → Fin r → ℂ, DifferentiableOn ℂ ψ (ball 0 ρ) ∧
          MapsTo ψ (ball 0 ρ) c.source ∧ ψ 0 = v ∧
            ∀ b (hb : b ∈ ball (0 : Fin r → ℂ) 1), b ∈ ball (0 : Fin r → ℂ) ρ →
              (c.toFun (ψ b)).1 = .mk (B ⟨b, hb⟩)
  exists_hyperplanes : ∃ (k : ℕ) (l : Fin k → (Fin r → ℂ) →L[ℂ] ℂ), Surjective (fun v i => l i v) ∧
    ∀ v ∈ c.source, (∀ i, l i v ≠ 0) → ∀ C, .mk C = (c.toFun v).1 → C.nodes = 0

/-- **There are charts at all classes of marked domains.** -/
theorem exists_isFibreChart (hd : 0 < d) (hr : r + 2 = 2 * d) (hq : Injective q)
    (y : fibreClasses 0 0 d q) :
    ∃ c : OrbifoldChart r (fibreClasses 0 0 d q), IsFibreChart c ∧ c.toFun 0 = y := by
  have h : 2 * d + 1 ≤ 0 + 3 * d := by omega
  obtain rfl : r = 3 * 0 + (2 * d + 1) - 3 := by omega
  obtain ⟨F, hF, hFm⟩ := exists_continuous_keepsMarks (g := 0) (m := 2 * d + 1) (by omega)
    (Fin.castLE_injective h)
  let p : fibreClasses 0 0 d q → StableNodalCurve.Moduli 0 (2 * d + 1) := F ∘ Subtype.val
  have hp : Continuous p := hF.comp continuous_subtype_val
  obtain ⟨_, f₀, C₀, hC₀, rfl⟩ := y
  obtain ⟨D₀, hD₀⟩ := hC₀.exists_keepsMarks_castLE hd hq
  -- the map is injective near the given point
  obtain ⟨O, hO, hOinj⟩ := hC₀.exists_nhds_mk_eq hd hq
  have hinj : InjOn p (Subtype.val ⁻¹' interior O) := by
    rintro ⟨_, f₁, C₁, h₁, rfl⟩ hO₁ ⟨_, f₂, C₂, h₂, rfl⟩ hO₂ h12
    obtain ⟨D₁, hD₁⟩ := h₁.exists_keepsMarks_castLE hd hq
    obtain ⟨D₂, hD₂⟩ := h₂.exists_keepsMarks_castLE hd hq
    exact Subtype.ext (hOinj h₁ h₂ (interior_subset hO₁) (interior_subset hO₂) hD₁
      (hD₂.of_mk_eq ((hFm hD₂).symm.trans (h12.symm.trans (hFm hD₁)))))
  -- it is open
  have hopen (U : Set (fibreClasses 0 0 d q)) (hU : IsOpen U) : IsOpen (p '' U) := by
    obtain ⟨V, hV, rfl⟩ := hU
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨⟨_, f₁, C₁, h₁, rfl⟩, hC₁, rfl⟩
    obtain ⟨D₁, hD₁⟩ := h₁.exists_keepsMarks_castLE hd hq
    have := h₁.eventually_exists_keepsMarks hd hq hD₁ (hV.mem_nhds hC₁)
    rw [← hFm hD₁] at this
    filter_upwards [this] with x ⟨f₂, C₂, D₂, h₂, hC₂, hD₂, hx⟩
    exact ⟨⟨_, f₂, C₂, h₂, rfl⟩, hC₂, (hFm hD₂).trans hx⟩
  -- a chart of the space of stable curves
  obtain ⟨_, chart, hat, -, -, hc⟩ := exists_atlas_hasHyperplanes 0 (2 * d + 1)
  obtain ⟨hcard, hlift, k, l, hl, -, hfam⟩ := hc (.mk D₀)
  have hsub : Subsingleton (chart (.mk D₀)).G := by
    have h1 := hcard 0 (chart (.mk D₀)).zero_mem D₀ (hat.apply_zero _).symm
    rw [automorphisms_eq_bot_of_genus_zero, Subgroup.card_bot] at h1
    have := (Nat.card_eq_one_iff_unique.1 h1.symm).1
    exact ⟨fun γ δ => congrArg Subtype.val (Subsingleton.elim
      (⟨γ, map_zero _⟩ : {γ // (chart (.mk D₀)).act γ 0 = 0}) ⟨δ, map_zero _⟩)⟩
  obtain ⟨c, hcG, hc0, hcs, hct, hcp⟩ := (chart (.mk D₀)).exists_of_injOn hp
    (isOpen_interior.preimage continuous_subtype_val) hinj (fun U _ hU => hopen U hU)
    (y := ⟨.mk C₀, f₀, C₀, hC₀, rfl⟩) (mem_interior_iff_mem_nhds.2 hO)
    ((hat.apply_zero _).trans (hFm hD₀).symm)
  refine ⟨c, ⟨hcG, fun B hB hBY v hv hvB => ?_, k, l, hl, fun v hv hlv C hC => ?_⟩, hc0⟩
  · choose f C hfC hCB using hBY
    have hfB b : IsFibreCurve (f b) q (B b) := (hfC b).of_mk_eq (hCB b).symm
    choose D hD using fun b => (hfB b).exists_keepsMarks_castLE hd hq
    obtain ⟨ρ, hρ, ψ, hψd, hψs, hψ0, hψ⟩ := hlift D (isBallFamily_of_keepsMarks hB hD) v (hcs hv)
      (by rw [← hcp v hv, ← hFm (hD _), ← hvB]; rfl)
    have hcB : Continuous fun b => StableNodalCurve.Moduli.mk (B b) := by
      obtain ⟨B', rfl⟩ := BallFamilyData.exists_of_isBallFamily hB
      exact B'.continuous_mk_curve
    have hev : ∀ᶠ b in 𝓝 (0 : Fin (3 * 0 + (2 * d + 1) - 3) → ℂ), b ∈ ball 0 ρ ∧ ψ b ∈ c.source ∧
        ∀ hb : b ∈ ball 0 1, StableNodalCurve.Moduli.mk (B ⟨b, hb⟩) ∈ interior O := by
      refine (isOpen_ball.eventually_mem (mem_ball_self hρ)).and (.and ?_ ?_)
      · have h1 := (hψd.continuousOn.continuousAt (ball_mem_nhds 0 hρ)).tendsto
        rw [hψ0] at h1
        exact h1.eventually (c.isOpen_source.mem_nhds hv)
      · have h1 : {b | StableNodalCurve.Moduli.mk (B b) ∈ interior O} ∈
            𝓝 (⟨0, mem_ball_self one_pos⟩ : ball (0 : Fin (3 * 0 + (2 * d + 1) - 3) → ℂ) 1) := by
          refine hcB.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
          rw [← hvB]
          exact hct (mem_image_of_mem _ hv)
        rw [nhds_subtype_eq_comap] at h1
        obtain ⟨t, ht, hts⟩ := mem_comap.1 h1
        filter_upwards [ht] with b hb hb1
        exact hts (show (⟨b, hb1⟩ : ball (0 : Fin (3 * 0 + (2 * d + 1) - 3) → ℂ) 1).1 ∈ t from hb)
    obtain ⟨ρ', hρ', hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
    refine ⟨ρ', hρ', ψ, hψd.mono fun b h => (hb b h).1, fun b h => (hb b h).2.1, hψ0,
      fun b hb1 h => ?_⟩
    refine congrArg Subtype.val (hinj (x₂ := ⟨.mk (B ⟨b, hb1⟩), _, _, hfB _, rfl⟩)
      (hct (mem_image_of_mem _ (hb b h).2.1)) ((hb b h).2.2 hb1) ?_)
    exact (hcp _ (hb b h).2.1).trans ((hψ b hb1 (hb b h).1).trans (hFm (hD _)).symm)
  · obtain ⟨f, C', hfC, hC'⟩ := (c.toFun v).2
    obtain ⟨D, hD⟩ := (hfC.of_mk_eq (hC.trans hC'.symm)).exists_keepsMarks_castLE hd hq
    obtain ⟨ρ, hρ, B, hB, hBv⟩ := hfam v (hcs hv) hlv
    have h1 : StableNodalCurve.Moduli.mk (B ⟨0, mem_ball_self one_pos⟩) = .mk D := by
      rw [hBv, ← hFm hD, hC, smul_zero, add_zero]
      exact (hcp v hv).symm
    obtain ⟨e, he, -⟩ := mk_eq_mk_iff.1 h1
    rw [← hD.nodes_eq, ← ncard_nodePairs, ← he,
      ncard_image_of_injective _ (Sym2.map.injective e.toEquiv.injective), ncard_nodePairs]
    exact hB.1 _

section Transition

variable {c : OrbifoldChart r (fibreClasses 0 0 d q)}
  {B : ball (0 : Fin r → ℂ) 1 → StableNodalCurve 0 (0 + 3 * d)}

/-- **The parameters of an injective ball family** are holomorphic in the chart. -/
theorem IsFibreChart.exists_param (hc : IsFibreChart c) (hB : StableNodalCurve.IsBallFamily r B)
    (hBY : ∀ b, .mk (B b) ∈ fibreClasses 0 0 d q)
    (hinj : ∀ b b', StableNodalCurve.Moduli.mk (B b) = .mk (B b') → b = b') {v : Fin r → ℂ}
    (hv : v ∈ c.source) (h0 : (c.toFun v).1 = .mk (B ⟨0, mem_ball_self one_pos⟩)) :
    ∃ V ∈ 𝓝 v, ∃ β : (Fin r → ℂ) → Fin r → ℂ, DifferentiableOn ℂ β V ∧ β v = 0 ∧
      ∀ u ∈ V, ∃ hb : β u ∈ ball (0 : Fin r → ℂ) 1, (c.toFun u).1 = .mk (B ⟨β u, hb⟩) := by
  obtain ⟨ρ, hρ, ψ, hψ, hψs, hψ0, hψB⟩ := hc.exists_lift B hB hBY v hv h0
  have h1 : ball (0 : Fin r → ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have h2 : ball (0 : Fin r → ℂ) (min ρ 1) ⊆ ball 0 1 := ball_subset_ball (min_le_right _ _)
  have hi : InjOn ψ (ball 0 (min ρ 1)) := fun a ha b hb hab => congrArg Subtype.val
    (hinj ⟨a, h2 ha⟩ ⟨b, h2 hb⟩ (by rw [← hψB a (h2 ha) (h1 ha), ← hψB b (h2 hb) (h1 hb), hab]))
  obtain ⟨β, hβ, ho, hβψ⟩ := exists_differentiableOn_inverse isOpen_ball (hψ.mono h1) hi
  have h0' := mem_ball_self (x := (0 : Fin r → ℂ)) (lt_min hρ one_pos)
  refine ⟨_, ho.mem_nhds ⟨0, h0', hψ0⟩, β, hβ, hψ0 ▸ hβψ 0 h0', ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  rw [hβψ b hb]
  exact ⟨h2 hb, hψB b _ (h1 hb)⟩

variable {q' : Fin 3 → OnePoint ℂ} {c' : OrbifoldChart r (fibreClasses 0 0 d q')}
  {B' : ball (0 : Fin r → ℂ) 1 → StableNodalCurve 0 (0 + 3 * d)}

/-- Two ball families over one ball, of which the first is injective, give a transition map. -/
theorem IsFibreChart.exists_transition (hc : IsFibreChart c) (hc' : IsFibreChart c')
    (hB : StableNodalCurve.IsBallFamily r B) (hB' : StableNodalCurve.IsBallFamily r B')
    (hBY : ∀ b, .mk (B b) ∈ fibreClasses 0 0 d q) (hBY' : ∀ b, .mk (B' b) ∈ fibreClasses 0 0 d q')
    (hinj : ∀ b b', StableNodalCurve.Moduli.mk (B b) = .mk (B b') → b = b') {v v' : Fin r → ℂ}
    (hv : v ∈ c.source) (h0 : (c.toFun v).1 = .mk (B ⟨0, mem_ball_self one_pos⟩))
    (hv' : v' ∈ c'.source) (h0' : (c'.toFun v').1 = .mk (B' ⟨0, mem_ball_self one_pos⟩)) :
    ∃ V ∈ 𝓝 v, ∃ φ : (Fin r → ℂ) → Fin r → ℂ, DifferentiableOn ℂ φ V ∧ φ v = v' ∧
      MapsTo φ V c'.source ∧
        ∀ u ∈ V, ∃ b, (c.toFun u).1 = .mk (B b) ∧ (c'.toFun (φ u)).1 = .mk (B' b) := by
  obtain ⟨V, hV, β, hβ, hβv, hβB⟩ := hc.exists_param hB hBY hinj hv h0
  obtain ⟨ρ, hρ, ψ, hψ, hψs, hψ0, hψB⟩ := hc'.exists_lift B' hB' hBY' v' hv' h0'
  have hcont : ContinuousAt β v := hβ.continuousOn.continuousAt hV
  have hρV : β ⁻¹' ball 0 ρ ∈ 𝓝 v := hcont.preimage_mem_nhds (hβv ▸ ball_mem_nhds _ hρ)
  refine ⟨V ∩ β ⁻¹' ball 0 ρ, inter_mem hV hρV, ψ ∘ β, hψ.comp (hβ.mono inter_subset_left)
    fun u hu => hu.2, (congrArg ψ hβv).trans hψ0, fun u hu => hψs hu.2, fun u hu => ?_⟩
  obtain ⟨hb, h⟩ := hβB u hu.1
  exact ⟨_, h, hψB _ hb hu.2⟩

end Transition

end GromovWitten.FixedMaps.StableMap
