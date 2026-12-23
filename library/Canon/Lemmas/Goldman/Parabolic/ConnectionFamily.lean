/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Gauge.FlatDeformation.Surface
import Canon.Lemmas.Gauge.FlatHolonomy.ProductBundle
import Canon.Lemmas.Geometry.Manifold.Slice.OrbitSection
import Canon.Lemmas.Goldman.Parabolic.ConnectionIntegral

/-!
# The form of Atiyah, Bott and Goldman on families of flat connections

Near every point the holonomies of a family with the form of Atiyah, Bott and Goldman are those of a
smooth family of flat connections, and the form is the integral over the surface of the product of
the variations of the connections.

## Main results

* `Goldman.IsAtiyahBottGoldmanForm.exists_flatConnections`: the family through a flat connection on
  the product bundle.
* `Goldman.IsAtiyahBottGoldmanAtlas.exists_flatConnections`: the form of the moduli space for a
  surface with boundary and a connected group.
-/

open Bundle PrincipalBundle FlatConnection Set Filter Topology
open FundamentalGroup (Concat)
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

attribute [local instance] PrincipalBundle.trivialChartedSpace PrincipalBundle.isManifold_trivial

variable {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G] [CompactSpace G] [ContinuousMul G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {W : Type*}
  [TopologicalSpace W] [ChartedSpace K W] [IsManifold J ∞ W]
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {g r : ℕ} {x : S} {a b : Fin g → Concat S x}
  {ℓ : Fin r → Concat S x} {z : Concat S x × Concat S x →₀ ℤ} {m : LieGroup.OrthogonalStructure I G}
  {hol : W → Concat S x →* G} {β : (w : W) → TangentSpace J w [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The form as an integral over the surface.**  Let the holonomies round the boundary stay in
their conjugacy classes near `w₀`, and let `Θ₀` be a flat connection on `S × G` with the holonomy
`hol w₀`.  Near `w₀` the homomorphisms `hol w` are the holonomies of a smooth family of flat
connections through `Θ₀`, and the form is the integral over `S` of the product of the variations
`A i` of these connections, read at the points `(s, 1)`. -/
theorem IsAtiyahBottGoldmanForm.exists_flatConnections
    (h : IsAtiyahBottGoldmanForm I J m a b ℓ z hol β) (hz : IsRelativeFundamentalGroupCycle o x ℓ z)
    {w₀ : W} (hC : ∀ᶠ w in 𝓝 w₀, ∀ j, IsConj (hol w₀ (ℓ j)) (hol w (ℓ j)))
    {Θ₀ : (trivial S G).flatConnections I ((𝓡∂ 2).prod I) (isSmooth_trivial (𝓡∂ 2) I S G)}
    (hΘ₀ : FlatBundle.HasHolonomy ⟨trivial S G, isSmooth_trivial (𝓡∂ 2) I S G, Θ₀.1, Θ₀.2⟩ x
      (hol w₀)) :
    ∃ (U : Set W) (Θ : W → (trivial S G).flatConnections I ((𝓡∂ 2).prod I)
        (isSmooth_trivial (𝓡∂ 2) I S G)), IsOpen U ∧ w₀ ∈ U ∧ Θ w₀ = Θ₀ ∧
      ContMDiffOn (J.prod ((𝓡∂ 2).prod I).tangent) 𝓘(ℝ, E) ∞
        (fun q : W × TangentBundle ((𝓡∂ 2).prod I) (trivial S G).E =>
          @id E ((Θ q.1).1 q.2.1 q.2.2)) (U ×ˢ univ) ∧
      ∀ w ∈ U, FlatBundle.HasHolonomy
          ⟨trivial S G, isSmooth_trivial (𝓡∂ 2) I S G, (Θ w).1, (Θ w).2⟩ x (hol w) ∧
        ∀ v : Fin 2 → TangentSpace J w,
          ∃ A : Fin 2 → (s : S) → TangentSpace (𝓡∂ 2) s [⋀^Fin 1]→L[ℝ] E,
            (∀ i s (u : EuclideanSpace ℝ (Fin 2)), A i s ![u] = mfderiv J 𝓘(ℝ, E) (fun w =>
              @id E ((Θ w).1 ((s, 1) : S × G) ((u, 0) : EuclideanSpace ℝ (Fin 2) × E))) w (v i)) ∧
            β w v = Manifold.integral (𝓡∂ 2) o
              (Manifold.wedgeOne (𝓡∂ 2) m.formCLM (A 0) (A 1)) := by
  have := hz.isCompactConnected.2
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let I' := (𝓡∂ 2).prod I
  let hP := isSmooth_trivial (𝓡∂ 2) I S G
  let σ : S → (trivial S G).E := fun s => ((s, 1) : S × G)
  have hσ : ContMDiff (𝓡∂ 2) I' ∞ σ := contMDiff_id.prodMk contMDiff_const
  have hσp : ∀ y, (trivial S G).proj (σ y) = y := fun _ => rfl
  have htr : ∀ Θ : (trivial S G).flatConnections I I' hP,
      ∃ τ, IsFlatTransport (𝓡∂ 2) I' Θ.1 σ τ := fun Θ =>
    exists_isFlatTransport Θ.2.1 hσp fun y => by
      obtain ⟨U, s, hs, hy, -⟩ := PrincipalBundle.exists_isHorizontalSection Θ.2 (σ y)
      exact ⟨U, s, hy, hs⟩
  obtain ⟨τ₀, hτ₀⟩ := htr Θ₀
  obtain ⟨c, hc⟩ := Quotient.exact ((FlatBundle.hasHolonomy_iff_homConj_eq hσp hτ₀).1 hΘ₀)
  have hcγ : ∀ γ, c * hol w₀ γ * c⁻¹ = τ₀.loopHom x γ := fun γ => (DFunLike.congr_fun hc γ).symm
  -- smooth conjugators round the boundary
  choose k hk₀ hk using fun j => LieGroup.exists_contMDiffAt_conj_eq (I := I) (J := J)
    (f := fun w => hol w (ℓ j)) (.of_forall fun w => h.isFamily.1 (ℓ j) w)
    (hC.mono fun w hw => hw j)
  obtain ⟨O, hOk, hO, hwO⟩ := eventually_nhds_iff.1 (eventually_all.2 hk)
  -- parameters in a chart
  set φ := extChartAt J w₀
  have hφ0 : φ.symm (φ w₀) = w₀ := extChartAt_to_inv w₀
  obtain ⟨r₁, hr₁, hr₁O, hr₁v⟩ := exists_parameter_cutoff
    ((continuousOn_extChartAt_symm w₀).isOpen_inter_preimage (isOpen_extChartAt_target w₀) hO)
    (v₀ := φ w₀) ⟨mem_extChartAt_target w₀, by rwa [mem_preimage, hφ0]⟩
  let ψ : F → W := fun v => φ.symm (r₁ v)
  have hψ : ContMDiff 𝓘(ℝ, F) J ∞ ψ := (contMDiffOn_extChartAt_symm w₀).comp_contMDiff
    hr₁.contMDiff fun v => (hr₁O v).1
  have hψ0 : ψ (φ w₀) = w₀ := (congrArg φ.symm hr₁v.self_of_nhds).trans hφ0
  let ρ : F → Concat S x →* G := fun v => (MulAut.conj c).toMonoidHom.comp (hol (ψ v))
  have hρ : ∀ v γ, ρ v γ = c * hol (ψ v) γ * c⁻¹ := fun v γ => rfl
  have hks : ∀ v j, ContMDiffAt 𝓘(ℝ, F) I ∞ (fun v => k j (ψ v)) v := fun v j =>
    (hOk _ (hr₁O v).2 j).1.comp v (hψ v)
  obtain ⟨Θ, O', κ, hΘ, hΘs, hΘ0, hO', hbd, hcon, hκ, hev⟩ :=
    exists_flatConnections_of_boundary_conj (hP := hP) hz.exists_boundaryCircles Θ₀.2 hσp hτ₀
      (ρ := ρ) (v₀ := φ w₀) (n := fun v j => c * k j (ψ v) * c⁻¹)
      (fun γ => ((contMDiff_const (c := c)).mul ((h.isFamily.1 γ).comp hψ)).mul
        (contMDiff_const (c := c⁻¹)))
      (MonoidHom.ext fun γ => by rw [hρ, hψ0, hcγ])
      (fun j v => (contMDiffAt_const.mul (hks v j)).mul contMDiffAt_const)
      (fun j => by rw [hψ0, hk₀, mul_one, mul_inv_cancel]) fun v j => by
        rw [hρ, hρ, hψ0, (hOk (ψ v) (hr₁O v).2 j).2]
        group
  -- the family where its holonomy is known
  obtain ⟨O₂, hO₂, hO₂o, hv₀O₂⟩ := eventually_nhds_iff.1 hev
  obtain ⟨r₂, hr₂, hr₂O, hr₂v⟩ := exists_parameter_cutoff hO₂o hv₀O₂
  choose T hT using fun v => htr ⟨Θ (r₂ v), hΘ _⟩
  have hTγ : ∀ v γ, hol (ψ (r₂ v)) γ =
      c⁻¹ * κ (r₂ v) * (T v).loopHom x γ * (c⁻¹ * κ (r₂ v))⁻¹ := fun v γ => by
    have e := hO₂ _ (hr₂O v) (T v) (hT v) γ
    rw [hρ, mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq] at e
    rw [e]
    group
  obtain ⟨B, hB, hBo, hv₀B⟩ := eventually_nhds_iff.1 (hr₁v.and hr₂v)
  set U := φ.source ∩ φ ⁻¹' B
  have hUo : IsOpen U := isOpen_extChartAt_preimage' w₀ hBo
  have hφs : ContMDiffOn J 𝓘(ℝ, F) ∞ φ U :=
    (contMDiffOn_extChartAt (I := J) (n := ∞) (x := w₀)).mono fun w hw => by
      rw [← extChartAt_source J]
      exact hw.1
  have hψφ : ∀ w ∈ U, ψ (r₂ (φ w)) = w := fun w hw => by
    show φ.symm (r₁ (r₂ (φ w))) = w
    rw [(hB _ hw.2).2, (hB _ hw.2).1, φ.left_inv hw.1]
  refine ⟨U, fun w => ⟨Θ (r₂ (φ w)), hΘ _⟩, hUo, ⟨mem_extChartAt_source w₀, hv₀B⟩,
    Subtype.ext ((congrArg Θ hr₂v.self_of_nhds).trans hΘ0), ?_, fun w hw => ⟨?_, fun v => ?_⟩⟩
  · exact hΘs.comp_contMDiffOn (((hr₂.contMDiff.comp_contMDiffOn hφs).comp contMDiffOn_fst
      fun q hq => hq.1).prodMk contMDiffOn_snd)
  · refine (FlatBundle.hasHolonomy_iff_homConj_eq
      (X := ⟨trivial S G, hP, Θ (r₂ (φ w)), hΘ _⟩) hσp (hT (φ w))).2
      (Quotient.sound ⟨(c⁻¹ * κ (r₂ (φ w)))⁻¹, MonoidHom.ext fun γ => ?_⟩)
    show (T (φ w)).loopHom x γ = _ * hol w γ * _⁻¹
    have e := hTγ (φ w) γ
    rw [hψφ w hw] at e
    rw [e]
    group
  · have hψr : ContMDiff 𝓘(ℝ, F) J ∞ fun v => ψ (r₂ v) := hψ.comp hr₂.contMDiff
    have hφd : MDifferentiableAt J 𝓘(ℝ, F) φ w :=
      (hφs.contMDiffAt (hUo.mem_nhds hw)).mdifferentiableAt (by simp)
    let u : Fin 2 → F := fun i => mfderiv J 𝓘(ℝ, F) φ w (v i)
    -- the family along the section `s ↦ (s, 1)`
    have hd : ∀ (s : S) (u : EuclideanSpace ℝ (Fin 2)),
        (mfderiv (𝓡∂ 2) I' σ s u : EuclideanSpace ℝ (Fin 2) × E) = (u, 0) := fun s u =>
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × E => L u)
        (mfderiv_prod_left (I := 𝓡∂ 2) (I' := I) (x₀ := s) (y₀ := (1 : G)))
    let L : S → F → EuclideanSpace ℝ (Fin 2) →L[ℝ] E := fun s v =>
      Θ (r₂ v) (σ s) ∘L mfderiv (𝓡∂ 2) I' σ s
    have hL : ∀ s, ContDiff ℝ ∞ (L s) := fun s => contDiff_clm_apply_iff.2 fun u =>
      (hΘs.comp (hr₂.contMDiff.prodMk (contMDiff_const
        (c := (⟨σ s, mfderiv (𝓡∂ 2) I' σ s u⟩ : TangentBundle I' (trivial S G).E))))).contDiff
    have hLd : ∀ s u v v', fderiv ℝ (L s) v v' u = fderiv ℝ (fun v => L s v u) v v' :=
      fun s u v v' => (DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp v
        ((hL s).differentiable (by simp) v).hasFDerivAt).fderiv v').symm
    refine ⟨fun i s => .ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) E (0 : Fin 1)
      (fderiv ℝ (L s) (φ w) (u i)), fun i s u' => ?_, ?_⟩
    · have e := mfderiv_comp_apply (I'' := 𝓘(ℝ, E)) (g := fun v => L s v u') (f := φ) w
        ((contDiff_clm_apply_iff.1 (hL s) u').contMDiff.mdifferentiableAt (by simp)) hφd (v i)
      rw [mfderiv_eq_fderiv] at e
      refine (hLd s u' (φ w) (u i)).trans (e.symm.trans (congrArg (fun f : W → E =>
        (mfderiv J 𝓘(ℝ, E) f w (v i) : E)) (funext fun w => ?_)))
      exact congrArg (fun c : EuclideanSpace ℝ (Fin 2) × E =>
        (Θ (r₂ (φ w)) ((s, 1) : S × G) c : E)) (hd s u')
    · have hβ : ∀ {w w' : W} (_ : w = w') {v v' : Fin 2 → F} (_ : v = v'), β w v = β w' v' := by
        rintro _ _ rfl _ _ rfl
        rfl
      have hΘr : ContMDiff (𝓘(ℝ, F).prod I'.tangent) 𝓘(ℝ, E) ∞
          fun q : F × TangentBundle I' (trivial S G).E => @id E (Θ (r₂ q.1) q.2.1 q.2.2) :=
        hΘs.comp ((hr₂.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
      have key := h.apply_mfderiv_eq_integral hz (P := trivial S G) (hP := hP)
        (Θ := fun v => Θ (r₂ v)) (fun v => hΘ (r₂ v)) hΘr hO' hbd
        (fun v v' p hp => (hcon _ p hp).trans (hcon _ p hp).symm) hσ hσp hT hψr
        (k := fun v => c⁻¹ * κ (r₂ v)) (contMDiff_const.mul (hκ.comp hr₂.contMDiff)) hTγ (φ w) u
        (A := fun i s => .ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) E (0 : Fin 1)
          (fderiv ℝ (L s) (φ w) (u i))) fun i s u' => hLd s u' (φ w) (u i)
      refine (hβ (hψφ w hw).symm (funext fun i => ?_)).trans key
      have e := mfderiv_comp_apply (I'' := J) (g := fun v => ψ (r₂ v)) (f := φ) w
        (hψr.mdifferentiableAt (by simp)) hφd (v i)
      have hid : (fun v => ψ (r₂ v)) ∘ φ =ᶠ[𝓝 w] id := eventually_of_mem (hUo.mem_nhds hw) hψφ
      exact (congrArg (fun L : F →L[ℝ] F => L (v i)) (hid.mfderiv_eq.trans mfderiv_id)).symm.trans e

/-- **The form of the moduli space.**  Over a surface with boundary and for a connected group, the
points of the moduli space near a given one are, in every chart, the classes of a smooth family of
flat connections on `S × G`, and the form of the chart is the integral over `S` of the product of
the variations of these connections. -/
theorem IsAtiyahBottGoldmanAtlas.exists_flatConnections [ConnectedSpace G] {n : ℕ} {X : Type*}
    [TopologicalSpace X] {Q : SymplecticOrbifoldAtlas n X} {ℓ : Fin (r + 1) → Concat S x}
    {C : Fin (r + 1) → ConjClasses G} {e : X → boundaryHolonomyModuli ℓ C}
    (h : IsAtiyahBottGoldmanAtlas I Q m a b ℓ z e) (hz : IsRelativeFundamentalGroupCycle o x ℓ z)
    {c : TopologicalOrbifold.Chart n X} (hc : c ∈ Q.charts) (w₀ : c.cover) :
    ∃ (U : Set c.cover) (Θ : c.cover → (trivial S G).flatConnections I ((𝓡∂ 2).prod I)
        (isSmooth_trivial (𝓡∂ 2) I S G)), IsOpen U ∧ w₀ ∈ U ∧
      ContMDiffOn ((𝓡 n).prod ((𝓡∂ 2).prod I).tangent) 𝓘(ℝ, E) ∞
        (fun q : c.cover × TangentBundle ((𝓡∂ 2).prod I) (trivial S G).E =>
          @id E ((Θ q.1).1 q.2.1 q.2.2)) (U ×ˢ univ) ∧
      ∀ w ∈ U, (∃ φ, CharacterVariety.HomConj.mk φ = (e (c.proj w)).1 ∧ FlatBundle.HasHolonomy
          ⟨trivial S G, isSmooth_trivial (𝓡∂ 2) I S G, (Θ w).1, (Θ w).2⟩ x φ) ∧
        ∀ v : Fin 2 → TangentSpace (𝓡 n) w,
          ∃ A : Fin 2 → (s : S) → TangentSpace (𝓡∂ 2) s [⋀^Fin 1]→L[ℝ] E,
            (∀ i s (u : EuclideanSpace ℝ (Fin 2)), A i s ![u] = mfderiv (𝓡 n) 𝓘(ℝ, E) (fun w =>
              @id E ((Θ w).1 ((s, 1) : S × G) ((u, 0) : EuclideanSpace ℝ (Fin 2) × E))) w (v i)) ∧
            (Q.form c hc).toFun w v = Manifold.integral (𝓡∂ 2) o
              (Manifold.wedgeOne (𝓡∂ 2) m.formCLM (A 0) (A 1)) := by
  obtain ⟨hol, hhol, hform⟩ := h.exists_holonomy c hc
  have := hz.isCompactConnected.2
  obtain ⟨Θ₀, hΘ₀⟩ := FlatBundle.exists_trivial_hasHolonomy (I := I) hform.isSurfaceData.1 (hol w₀)
  have hC : ∀ w j, ConjClasses.mk (hol w (ℓ j)) = C j := fun w j => by
    obtain ⟨φ, hφ, hφC⟩ := (e (c.proj w)).2
    obtain ⟨k, hk⟩ := Quotient.exact (hφ.trans (hhol w).symm)
    rw [← hφC, ConjClasses.mk_eq_mk_iff_isConj]
    exact (isConj_iff.2 ⟨k, (DFunLike.congr_fun hk (ℓ j)).symm⟩).symm
  obtain ⟨U, Θ, hU, hwU, -, hΘ, hUΘ⟩ := hform.exists_flatConnections hz (w₀ := w₀)
    (.of_forall fun w j => ConjClasses.mk_eq_mk_iff_isConj.1 ((hC w₀ j).trans (hC w j).symm)) hΘ₀
  exact ⟨U, Θ, hU, hwU, hΘ, fun w hw => ⟨⟨hol w, hhol w, (hUΘ w hw).1⟩, (hUΘ w hw).2⟩⟩

end Goldman
