/-
Charts of curve bundles over subspaces of the moduli space.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Orbibundle
import Canon.Lemmas.GromovWitten.VirtualClass.CocycleChart

/-!
# Curve bundles over subspaces

A bundle over the moduli space of stable curves, restricted to any subspace, is a complex vector
bundle over an orbifold.  Over each point its charts are linear coordinates of the fibre of a curve.

## Main results

* `GromovWitten.CurveBundle.exists_isOrbibundleChart`.
-/

open Set Filter Topology StableMappingClass.Moduli

universe u

noncomputable section

namespace GromovWitten.CurveBundle

variable {g n : ℕ} {ι : Type} [Fintype ι] {w : ι → ℕ} (V : CurveBundle g n w)

/-- **A curve bundle of weights one has charts over every subspace** of the moduli space, in which
the vectors over a point are parametrised linearly by the fibre of a curve. -/
theorem exists_isOrbibundleChart (hw : ∀ i, w i = 1) (hg : 2 < 2 * g + n) {T B : Type u}
    [TopologicalSpace T] [TopologicalSpace B] [MulAction ℂ T] {p : C(T, B)} {i : T → V.Total}
    {j : B → StableNodalCurve.Moduli g n} (hi : IsEmbedding i) (hj : IsEmbedding j)
    (his : ∀ (a : ℂ) x, i (a • x) = a • i x) (hij : ∀ x, (i x).proj = j (p x))
    (hr : ∀ x b, x.proj = j b → x ∈ range i) (b : B) :
    ∃ (U : Type) (_ : TopologicalSpace U) (φ : C(U, B))
      (ψ : C(U × (Fin (Fintype.card ι) → ℂ), T)),
      T2Space U ∧ b ∈ range φ ∧ IsOrbibundleChart p φ ψ ∧ ∀ u, ∃ C,
        ∃ L : (Fin (Fintype.card ι) → ℂ) ≃ₗ[ℂ] V.fibre C, ∀ y, i (ψ (u, y)) = Total.mk (L y) := by
  obtain ⟨C, hC⟩ : ∃ C, StableNodalCurve.Moduli.mk C = j b := Quot.exists_rep _
  obtain ⟨c, h0, -, -, -, ⟨X⟩⟩ := exists_curveChart hg C
  let R : (Fin (Fintype.card ι) → ℂ) ≃L[ℂ] (ι → ℂ) :=
    (LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFin ι)).toContinuousLinearEquiv
  let S : Set (Fin (3 * g + n - 3) → ℂ) := {v | ∀ γ, c.act γ v ∈ V.chartBase X}
  have hS : IsOpen S := by
    simp only [S, ofPred_forall]
    exact isOpen_iInter_of_finite fun γ => (V.isOpen_chartBase X).preimage (c.act γ).continuous
  have hSb (v) (hv : v ∈ S) : v ∈ V.chartBase X := by
    have := hv 1
    rwa [map_one] at this
  have hSc (v) (hv : v ∈ S) : v ∈ c.source := (hSb v hv).1
  have hSa (γ : c.G) (v) (hv : v ∈ S) : c.act γ v ∈ S := fun δ => by
    have := hv (δ * γ)
    rwa [map_mul] at this
  let U := {u : Fin (3 * g + n - 3) → ℂ // u ∈ S ∧ c.toFun u ∈ range j}
  choose φ hφ using fun u : U => u.2.2
  have hψ (q : U × (Fin (Fintype.card ι) → ℂ)) : V.ofChart X (q.1, R q.2) ∈ range i :=
    hr _ (φ q.1) ((X.apply_eq _ (hSc _ q.1.2.1)).symm.trans (hφ q.1).symm)
  choose ψ hψ using hψ
  have hφc : Continuous φ := by
    rw [hj.continuous_iff, show j ∘ φ = fun u : U => c.toFun u from funext hφ]
    exact c.continuousOn.comp_continuous continuous_subtype_val fun u => hSc _ u.2.1
  have hψc : Continuous ψ := by
    rw [hi.continuous_iff, show i ∘ ψ = fun q : U × _ => V.ofChart X (q.1.1, R q.2) from funext hψ]
    exact (V.continuousOn_ofChart X).comp_continuous ((continuous_subtype_val.comp
      continuous_fst).prodMk (R.continuous.comp continuous_snd)) fun q => ⟨hSb _ q.1.2.1, trivial⟩
  let _ : MulAction c.G U :=
    { smul γ u := ⟨c.act γ u, hSa γ _ u.2.1, by
        rw [← (c.eq_iff u (hSc _ u.2.1) _ (c.act_mem γ _ (hSc _ u.2.1))).2 ⟨γ, rfl⟩]
        exact u.2.2⟩
      one_smul u := Subtype.ext (DFunLike.congr_fun (map_one c.act) u.1)
      mul_smul γ δ u := Subtype.ext (DFunLike.congr_fun (map_mul c.act γ δ) u.1) }
  have : ContinuousConstSMul c.G U :=
    ⟨fun γ => ((c.act γ).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let K (γ : c.G) (u : U) : (Fin (Fintype.card ι) → ℂ) →L[ℂ] (Fin (Fintype.card ι) → ℂ) :=
    (R.symm : (ι → ℂ) →L[ℂ] _).comp ((V.cocycle X γ u).comp (R : _ →L[ℂ] (ι → ℂ)))
  have h0U : (0 : Fin (3 * g + n - 3) → ℂ) ∈ S := fun γ => by
    rw [map_zero]
    exact ⟨c.zero_mem, by rw [X.param_zero]; exact V.zero_mem_domain _ _⟩
  have hφo : IsOpenMap φ := fun O hO => by
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    have h := c.isOpen_image (O' ∩ S) (fun u hu => hSc u hu.2) (hO'.inter hS)
    convert h.preimage hj.continuous using 1
    ext b
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, ⟨hu, u.2.1⟩, (hφ u).symm⟩
    · rintro ⟨u, hu, hub⟩
      exact ⟨⟨u, hu.2, b, hub.symm⟩, hu.1, hj.injective ((hφ _).trans hub)⟩
  have hproj (u : Fin (3 * g + n - 3) → ℂ) (hu : u ∈ S) (y : ι → ℂ) :
      (V.ofChart X (u, y)).proj = c.toFun u := (X.apply_eq _ (hSc _ hu)).symm
  have hp (u : U) (y : Fin (Fintype.card ι) → ℂ) : p (ψ (u, y)) = φ u :=
    hj.injective (by rw [← hij, hψ, hproj _ u.2.1, hφ])
  have hψo : IsOpenMap ψ := fun O hO => by
    obtain ⟨O', hO', rfl⟩ := (Topology.IsInducing.subtypeVal.prodMap .id).isOpen_iff.1 hO
    have h := V.isOpen_image_ofChart X (O := (S ×ˢ univ) ∩ {q | (q.1, R.symm q.2) ∈ O'})
      ((hS.prod isOpen_univ).inter (hO'.preimage (by fun_prop))) fun q hq => ⟨hSb _ hq.1.1, trivial⟩
    convert h.preimage hi.continuous using 1
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1.1, R q.2), ⟨⟨q.1.2.1, trivial⟩, by simpa [Prod.map] using hq⟩,
        (hψ q).symm⟩
    · rintro ⟨q, ⟨hq, hqO⟩, hqx⟩
      have hqj : c.toFun q.1 ∈ range j := ⟨p x, by rw [← hij, ← hqx, hproj _ hq.1]⟩
      exact ⟨(⟨q.1, hq.1, hqj⟩, R.symm q.2), hqO, hi.injective ((hψ _).trans (by simpa using hqx))⟩
  have hrψ : range ψ = p ⁻¹' range φ := by
    refine Subset.antisymm (range_subset_iff.2 fun q => ⟨q.1, (hp _ _).symm⟩) ?_
    rintro x ⟨u, hu⟩
    obtain ⟨C', v, hv⟩ := Total.exists_mk (i x)
    have h : StableNodalCurve.Moduli.mk C' = StableNodalCurve.Moduli.mk (X.curve u) := by
      rw [← Total.proj_mk v, hv, hij, ← hu, hφ]
      exact X.apply_eq _ (hSc _ u.2.1)
    obtain ⟨e, he⟩ := mk_eq_mk_iff.1 h
    refine ⟨(u, R.symm (V.frame _ _ _ (V.map e he v))), hi.injective ?_⟩
    rw [hψ, ← hv, R.apply_symm_apply]
    exact Total.mk_eq_mk_iff.2 ⟨_, he.symm, by rw [LinearEquiv.symm_apply_apply, V.map_symm_map]⟩
  have hs (a : ℂ) (u : U) (y : Fin (Fintype.card ι) → ℂ) : ψ (u, a • y) = a • ψ (u, y) := by
    refine hi.injective ?_
    rw [his, hψ, hψ]
    have h := V.symm_frame_weights X.discs X.normalises (X.param u) a (R y)
    simp only [hw, pow_one] at h
    rw [map_smul]
    exact congrArg Total.mk h
  have hc (γ : c.G) : Continuous (K γ) := continuous_const.clm_comp
    (((V.continuousOn_cocycle X γ).comp_continuous continuous_subtype_val fun u =>
      ⟨hSc _ u.2.1, (hSb _ u.2.1).2, (u.2.1 γ).2⟩).clm_comp continuous_const)
  have h1 (u : U) : K 1 u = 1 := by
    ext1 y
    simp [K, V.cocycle_one X (hSc _ u.2.1)]
  have hmul (γ δ : c.G) (u : U) : K (γ * δ) u = K γ (δ • u) * K δ u := by
    ext1 y
    have h := V.cocycle_mul X γ δ (hSc _ u.2.1)
    simp only [K, h]
    exact congrArg R.symm (congrArg _ (R.apply_symm_apply _).symm)
  have hU (u v : U) : φ u = φ v ↔ ∃ γ : c.G, γ • u = v := by
    rw [← hj.injective.eq_iff, hφ, hφ, c.eq_iff _ (hSc _ u.2.1) _ (hSc _ v.2.1)]
    exact exists_congr fun γ => (Subtype.ext_iff (a1 := γ • u)).symm
  have hV (u v : U) (y z : Fin (Fintype.card ι) → ℂ) :
      ψ (u, y) = ψ (v, z) ↔ ∃ γ : c.G, γ • u = v ∧ K γ u y = z := by
    rw [← hi.injective.eq_iff, hψ, hψ, V.ofChart_eq_ofChart_iff X (hSc _ u.2.1) (hSc _ v.2.1)]
    exact exists_congr fun γ => and_congr (Subtype.ext_iff (a1 := γ • u)).symm
      R.symm_apply_eq.symm
  obtain ⟨N, ψ', hN, hc, hψ'⟩ := IsOrbibundleChart.exists_of_cocycle (p := p) (φ := ⟨φ, hφc⟩)
    (ψ := ⟨ψ, hψc⟩) hφo hψo hrψ hp hs hc h1 hmul hU hV ⟨0, h0U, b, hC.symm.trans h0.symm⟩
  refine ⟨N, inferInstance, _, ψ', inferInstance, ⟨⟨_, hN⟩, hj.injective ?_⟩, hc, fun u => ?_⟩
  · exact (hφ _).trans (h0.trans hC)
  · obtain ⟨A, hA⟩ := hψ' u
    exact ⟨_, A.trans (R.toLinearEquiv.trans (V.frame X.discs X.normalises (X.param u)).symm),
      fun y => (congrArg i (hA y)).trans (hψ _)⟩

end GromovWitten.CurveBundle
