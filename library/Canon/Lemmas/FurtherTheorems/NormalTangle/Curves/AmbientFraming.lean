/-
Isotopies of framed tangles of dimension one are ambient isotopies.
-/
import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.Lemmas.Knot.Cobordism.FamilyInverse
import Canon.Lemmas.Knot.SphereTangents
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.AmbientEnds
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.FixedEnds
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Reframing

/-!
# Isotopies of framed tangles as isotopies of the space

Two framed tangles with the same ends are isotopic exactly if an isotopy of the space that moves no
point off the open cube carries the curves of one to those of the other, and the framing of one to a
framing that is homotopic to that of the other with fixed ends.

The derivatives of the isotopy carry normal vectors to vectors that are independent modulo the
tangent ones.  These become normal vectors again by the map `v ↦ ∑ i, ⟪n i, v⟫ • n i`, where `n` is
any basis of the normal space; for an orthonormal one it is the orthogonal projection.

## Main results

* `FurtherTheorems.FramedCurves.isFamily_symm_preimage`: a framed tangle moved by diffeomorphisms.
* `FurtherTheorems.FramedCurves.isFamily_still_of_frames`: a framing changed by a homotopy.
* `FurtherTheorems.FramedCurves.isIsotopic_iff_exists_diffeomorph`: isotopies are isotopies of the
  space.
-/

open Set Filter Topology HigherBord
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

/-! ### Independence modulo tangent vectors -/

section Independence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*}

/-- The derivative of a diffeomorphism carries independent normal vectors of the preimage of a
submanifold to vectors that are independent modulo its tangent vectors. -/
theorem linearIndependent_mkQ_fderiv {N : Set E} (φ : E ≃ₘ[ℝ] E) {x : E} (hx : φ x ∈ N) {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquation N (φ x) F) {v : ι → E} (hv : LinearIndependent ℝ v)
    (hvN : ∀ i, v i ∈ (tangentSpace (φ ⁻¹' N) x)ᗮ) :
    LinearIndependent ℝ ((tangentSpace N (φ x)).mkQ ∘ fun i => fderiv ℝ φ x (v i)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hsurj := LinearMap.injective_iff_surjective.1
    (Knot.BallCurve.fderiv_diffeomorph_injective φ x)
  have htan := tangentSpace_preimage_of_transverse φ.contMDiff.contDiff hx hF (by
    rw [LinearMap.range_eq_top.2 hsurj, top_sup_eq])
  refine hv.map (f := (tangentSpace N (φ x)).mkQ ∘ₗ (fderiv ℝ φ x : E →ₗ[ℝ] E)) ?_
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← htan]
  refine (Submodule.orthogonal_disjoint _).symm.mono_left (Submodule.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  exact hvN i

/-- Vectors `v` that are independent modulo a subspace `K` are turned into a basis of the orthogonal
complement of `K`, and this is joined by segments of independent vectors to every family `g` that
is positive on `v`. -/
theorem linearIndependent_segment [Fintype ι] {K : Submodule ℝ E} {n g v : ι → E}
    (hn : Submodule.span ℝ (range n) = Kᗮ) (hv : LinearIndependent ℝ (K.mkQ ∘ v))
    (hg : ∀ c : ι → ℝ, c ≠ 0 → 0 < ⟪∑ j, c j • g j, ∑ j, c j • v j⟫) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ fun j => (1 - s) • g j + s • ∑ i, ⟪n i, v j⟫ • n i := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  by_contra hne
  have hc0 : c ≠ 0 := fun h => hne fun i => congrFun h i
  set w := ∑ j, c j • v j with hw
  let S : E →ₗ[ℝ] E := ∑ i, (innerₛₗ ℝ (n i)).smulRight (n i)
  have hS : ∀ e, S e = ∑ i, ⟪n i, e⟫ • n i := fun e => by simp [S]
  have h1 : (∑ j, c j • ((1 - s) • g j + s • S (v j))) = (1 - s) • (∑ j, c j • g j) + s • S w := by
    simp only [hw, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib, smul_add,
      smul_comm (c _)]
  simp only [← hS] at hc
  have h2 : (1 - s) * ⟪∑ j, c j • g j, w⟫ + s * ∑ i, ⟪n i, w⟫ ^ 2 = 0 := by
    have h3 : ⟪S w, w⟫ = ∑ i, ⟪n i, w⟫ ^ 2 := by
      rw [hS, sum_inner]
      simp only [real_inner_smul_left, sq]
    rw [← h3, ← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, ← h1, hc,
      inner_zero_left]
  have h4 : 0 ≤ ∑ i, ⟪n i, w⟫ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h5 : s = 1 := by
    by_contra h6
    have h7 := mul_pos (sub_pos.2 (lt_of_le_of_ne hs.2 h6)) (hg c hc0)
    linarith [mul_nonneg hs.1 h4]
  have h6 : ∑ i, ⟪n i, w⟫ ^ 2 = 0 := by simpa [h5] using h2
  have h7 : w ∈ K := by
    rw [← Submodule.orthogonal_orthogonal K, ← hn, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun u _ => ⟪u, w⟫ = 0) ?_ (by simp)
      (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha => by rw [real_inner_smul_left, ha, mul_zero]) hu
    rintro _ ⟨i, rfl⟩
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h6 i (Finset.mem_univ i))
  refine hne (Fintype.linearIndependent_iff.1 hv c ?_)
  have h8 : K.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero K).2 h7
  rwa [hw, map_sum] at h8

end Independence

/-! ### Moving the curves -/

variable {k : ℕ} {a b : List Bool} {M N : FramedCurves k a b}
  {ψ : ℝ → EuclideanSpace ℝ (Fin (k + 2)) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin (k + 2))}

/-- The derivative of a smooth map that moves no point off the open cube is the identity there. -/
theorem fderiv_eq_id {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiff ℝ ∞ φ) (h : ∀ x i, x i ∉ Ioo (0 : ℝ) 1 → φ x = x)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hx : x i ∉ Ioo (0 : ℝ) 1) :
    fderiv ℝ φ x = ContinuousLinearMap.id ℝ _ := by
  let c : ℝ := if x i ≤ 0 then -1 else 1
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => x + (t * c) • EuclideanSpace.single i 1
  have hγ : Continuous γ := by fun_prop
  have hγi : ∀ t, 0 < t → γ t i ∉ Icc (0 : ℝ) 1 := fun t ht => by
    have h1 : γ t i = x i + t * c := by simp [γ]
    rw [h1]
    by_cases hc : x i ≤ 0
    · simp only [c, if_pos hc]
      exact fun h2 => absurd h2.1 (by linarith)
    · have h3 : 1 ≤ x i := not_lt.1 fun h4 => hx ⟨not_le.1 hc, h4⟩
      simp only [c, if_neg hc]
      exact fun h2 => absurd h2.2 (by linarith)
  have key : ∀ t, 0 < t → fderiv ℝ φ (γ t) = ContinuousLinearMap.id ℝ _ := fun t ht => by
    have h1 : φ =ᶠ[𝓝 (γ t)] id := by
      have hO : IsOpen {z : EuclideanSpace ℝ (Fin n) | z i ∉ Icc (0 : ℝ) 1} :=
        (isClosed_Icc.preimage (by fun_prop)).isOpen_compl
      filter_upwards [hO.mem_nhds (hγi t ht)] with z hz
      exact h z i fun h2 => hz (Ioo_subset_Icc_self h2)
    rw [h1.fderiv_eq, fderiv_id]
  have h2 : Tendsto (fun t => fderiv ℝ φ (γ t)) (𝓝[>] 0) (𝓝 (fderiv ℝ φ (γ 0))) :=
    (((hφ.continuous_fderiv (by simp)).comp hγ).tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 : γ 0 = x := by simp [γ]
  rw [← h3]
  exact tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht using (key t ht).symm))

/-- The inverse of a diffeomorphism that fixes a point fixes it. -/
theorem symm_apply_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E ≃ₘ[ℝ] E}
    {x : E} (h : φ x = x) : φ.symm x = x :=
  φ.toEquiv.symm_apply_eq.2 h.symm

/-- **Moving a framed tangle** by diffeomorphisms that move no point off the open cube.  The bases
are moved by the adjoints of the derivatives of the inverse maps. -/
theorem isFamily_symm_preimage (M : FramedCurves k a b)
    (hψ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin (k + 2)) => ψ p.1 p.2)
    (hψi : ∀ t x i, x i ∉ Ioo (0 : ℝ) 1 → ψ t x = x) :
    IsFamily a b {y | (ψ y.2).symm y.1 ∈ M.carrier} fun y j =>
      ContinuousLinearMap.adjoint (fderiv ℝ (ψ y.2).symm y.1)
        (M.frameAt ((ψ y.2).symm y.1) j) := by
  have hψs : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => (ψ y.2).symm y.1 :=
    (Knot.contDiff_symm_family ψ hψ).comp (contDiff_snd.prodMk contDiff_fst)
  have hd : ∀ y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ,
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => (ψ y.2).symm y.1) y).comp
        (ContinuousLinearMap.inl ℝ _ ℝ) = fderiv ℝ (ψ y.2).symm y.1 := fun y => by
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (k + 2)) => (x, y.2))
      (ContinuousLinearMap.inl ℝ _ ℝ) y.1 := (hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1)
    exact ((hψs.differentiable (by simp) y).hasFDerivAt.comp y.1 h1).fderiv.symm
  have hS := M.isFamily_still
  have hends {s : Set ℝ} (hs : ∀ t ∈ s, t ∉ Ioo (0 : ℝ) 1) (u : ℝ)
      (x : EuclideanSpace ℝ (Fin (k + 2))) (hx : x height ∈ s) :
      ((x, u) ∈ {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | (ψ y.2).symm y.1 ∈ M.carrier} ↔
        x ∈ M.carrier) ∧ (x ∈ M.carrier → (fun j => ContinuousLinearMap.adjoint
          (fderiv ℝ (ψ u).symm x) (M.frameAt ((ψ u).symm x) j)) = M.frameAt x) := by
    have h1 := symm_apply_eq_self (hψi u x _ (hs _ hx))
    refine ⟨by simp only [mem_ofPred_eq, h1], fun _ => ?_⟩
    rw [h1, fderiv_eq_id (ψ u).symm.contMDiff.contDiff
      (fun z i hz => symm_apply_eq_self (hψi u z i hz)) (hs _ hx), ContinuousLinearMap.adjoint_id]
    rfl
  refine ⟨M.isClosed_carrier.preimage hψs.continuous, fun y hy i => ?_, fun y hy => ?_,
    fun u => (hS.bottom u).congr (hends (fun t ht h => absurd h.1 (not_lt.2 ht)) u),
    fun u => (hS.top u).congr (hends (fun t ht h => absurd h.2 (not_lt.2 ht)) u)⟩
  · by_contra hi
    exact hi (M.mem_Ioo y.1 (symm_apply_eq_self (hψi y.2 y.1 _ hi) ▸ hy) i)
  · have h1 := (hS.framed ((ψ y.2).symm y.1, y.2) hy).preimage (y := y) (σ := id) hψs contDiff_id
      fun w => by
        obtain ⟨w', hw⟩ := LinearMap.injective_iff_surjective.1
          (Knot.BallCurve.fderiv_diffeomorph_injective (ψ y.2).symm y.1) w
        refine ⟨w', 0, fun c F _ => map_zero _, ?_⟩
        rw [add_zero, ← hw, ← hd]
        rfl
    simp only [hd] at h1
    exact h1

/-! ### Changing the framing -/

theorem orthonormal_signFrame (s : Bool) :
    Orthonormal ℝ (signFrame s : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) := by
  have h : Orthonormal ℝ fun j : Fin (k + 1) =>
      (EuclideanSpace.single j.castSucc 1 : EuclideanSpace ℝ (Fin (k + 2))) := by
    simpa [Function.comp_def] using (EuclideanSpace.basisFun (Fin (k + 2)) ℝ).orthonormal.comp _
      (Fin.castSucc_injective (k + 1))
  cases s
  exacts [h.comp_linearIsometryEquiv (coordReflection row), h]

/-- **Changing the framing** of a tangle along a homotopy of trivialisations of the normal bundle
that is constant at the ends.  The vectors of the homotopy are turned into normal ones. -/
theorem isFamily_still_of_frames (N : FramedCurves k a b)
    {H : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    (hH : ContinuousOn H N.still)
    (hi : ∀ y ∈ N.still, LinearIndependent ℝ ((tangentSpace N.carrier y.1).mkQ ∘ H y))
    (he : ∀ y ∈ N.still, y.1 height ∉ Ioo (0 : ℝ) 1 → H y = N.frameAt y.1) :
    IsFamily a b N.still fun y j => ∑ i, ⟪N.frameAt y.1 i, H y j⟫ • N.frameAt y.1 i := by
  have hN := N.isFamily_still
  have hends {s : Set ℝ} {v : List Bool} (hs : ∀ t ∈ s, t ∉ Ioo (0 : ℝ) 1) (u : ℝ)
      (h : IsStandard {x | (x, u) ∈ N.still} N.frameAt s v) :
      IsStandard {x | (x, u) ∈ N.still}
        (fun x j => ∑ i, ⟪N.frameAt x i, H (x, u) j⟫ • N.frameAt x i) s v := by
    refine h.congr fun x hx => ⟨Iff.rfl, fun hxN => ?_⟩
    obtain ⟨c, hc⟩ := ((h.sameRow (y := x) (fun _ => rfl) hx hx).2 hxN).2
    have h1 := orthonormal_iff_ite.1 (orthonormal_signFrame (k := k) c)
    funext j
    rw [he (x, u) hxN (hs _ hx)]
    simp [hc, h1]
  refine ⟨hN.isClosed, hN.mem_Ioo, fun y hy => ⟨(hN.framed y hy).submersive, ?_, ?_,
    fun j e h => ?_⟩, fun u => hends (fun t ht h => absurd h.1 (not_lt.2 ht)) u (hN.bottom u),
    fun u => hends (fun t ht h => absurd h.2 (not_lt.2 ht)) u (hN.top u)⟩
  · have h1 := continuousWithinAt_pi.1 (hN.framed y hy).continuousWithinAt
    have h2 := continuousWithinAt_pi.1 (hH y hy)
    exact continuousWithinAt_pi.2 fun j => tendsto_finsetSum _ fun i _ =>
      Tendsto.smul (Tendsto.inner (h1 i) (h2 j)) (h1 i)
  · have h1 := linearIndependent_segment (K := tangentSpace N.carrier y.1) (n := N.frameAt y.1)
      (g := H y) (v := H y) (by rw [N.frameAt_eq hy, N.framing.span_frame]) (hi y hy)
      (fun c hc => real_inner_self_pos.2 fun h0 => hc (funext fun j =>
        Fintype.linearIndependent_iff.1 (hi y hy).of_comp c h0 j)) (s := 1) (by simp)
    simpa using h1
  · rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ => by
      rw [real_inner_smul_left, (hN.framed y hy).inner_eq_zero i h, mul_zero]

/-! ### Isotopies of the space -/

/-- Framed tangles are isotopic if an isotopy of the space that moves no point off the open cube
carries the curves of one to those of the other and its framing to one that is homotopic to that of
the other. -/
theorem isIsotopic_of_diffeomorph
    (hψ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin (k + 2)) => ψ p.1 p.2)
    (h0 : ∀ x, ψ 0 x = x) (hψi : ∀ t x i, x i ∉ Ioo (0 : ℝ) 1 → ψ t x = x)
    (hMN : ψ 1 '' M.carrier = N.carrier)
    {H : unitInterval × N.carrier → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    (hH : Continuous H)
    (hi : ∀ p, LinearIndependent ℝ ((tangentSpace N.carrier p.2.1).mkQ ∘ H p))
    (he : ∀ p, p.2.1 height ∉ Ioo (0 : ℝ) 1 → H p = N.framing.frame p.2)
    (h1 : ∀ x, H (1, x) = N.framing.frame x)
    (hd : ∀ (x : M.carrier) (hx : ψ 1 x ∈ N.carrier) j,
      H (0, ⟨ψ 1 x, hx⟩) j = fderiv ℝ (ψ 1) x (M.framing.frame x j)) : M.IsIsotopic N := by
  classical
  let H' : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) :=
    fun y => if h : y.1 ∈ N.carrier then H (projIcc 0 1 zero_le_one y.2, ⟨y.1, h⟩) else 0
  have hH' : ∀ x (hx : x ∈ N.carrier) u, H' (x, u) = H (projIcc 0 1 zero_le_one u, ⟨x, hx⟩) :=
    fun x hx u => dif_pos hx
  have h₂ := N.isFamily_still_of_frames (H := H') (by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hH.comp (g := H) (f := fun y : N.still => (projIcc (0 : ℝ) 1 zero_le_one y.1.2,
      (⟨y.1.1, y.2⟩ : N.carrier))) ?_).congr fun y => (hH' y.1.1 y.2 y.1.2).symm
    fun_prop) (fun y hy => hH' y.1 hy y.2 ▸ hi (_, ⟨y.1, hy⟩)) fun y hy hye => by
      rw [N.frameAt_eq hy, ← he (projIcc 0 1 zero_le_one y.2, ⟨y.1, hy⟩) hye]
      exact hH' y.1 hy y.2
  have h₁ := M.isFamily_symm_preimage hψ hψi
  have hmem : ∀ x, (ψ 1).symm x ∈ M.carrier ↔ x ∈ N.carrier := fun x => by
    rw [← hMN]
    exact ⟨fun h => ⟨_, h, (ψ 1).apply_symm_apply x⟩, by
      rintro ⟨z, hz, rfl⟩
      rwa [(ψ 1).symm_apply_apply]⟩
  have hspan : ∀ x ∈ N.carrier,
      Submodule.span ℝ (range (N.frameAt x)) = (tangentSpace N.carrier x)ᗮ := fun x hx => by
    rw [N.frameAt_eq hx, N.framing.span_frame]
  -- the moved tangle
  have e₁ : M.IsIsotopic (h₁.curves 1) := by
    have h2 : ⇑(ψ 0).symm = id := funext fun x => symm_apply_eq_self (h0 x)
    refine h₁.isIsotopic ⟨fun x => ?_, fun x hx => ?_⟩ (h₁.has_curves 1)
    · simp only [mem_ofPred_eq, h2, id]
    · simp only [h2, fderiv_id, ← M.frameAt_eq hx, ContinuousLinearMap.adjoint_id]
      rfl
  -- its framing is that at the start of the homotopy
  have e₂ : (h₁.curves 1).IsIsotopic (h₂.curves 0) := by
    refine isIsotopic_of_frames h₂ (fun x => (hmem x).symm) fun x hx s hs => ?_
    have hxN := (hmem x).1 hx
    obtain ⟨z, hz, rfl⟩ := hMN.symm.subset hxN
    have h2 : ∀ j, H' (ψ 1 z, 0) j = fderiv ℝ (ψ 1) z (M.frameAt z j) := fun j => by
      rw [M.frameAt_eq hz, ← hd ⟨z, hz⟩ hxN, hH' _ hxN]
      simp
    have h3 : (h₁.curves 1).frameAt (ψ 1 z) = fun j => ContinuousLinearMap.adjoint
        (fderiv ℝ (ψ 1).symm (ψ 1 z)) (M.frameAt z j) := by
      rw [(h₁.curves 1).frameAt_eq hx]
      refine (h₁.has_curves 1).2 _ hx |>.symm.trans ?_
      simp only [(ψ 1).symm_apply_apply]
    have h4 := hi (0, ⟨ψ 1 z, hxN⟩)
    rw [show H (0, ⟨ψ 1 z, hxN⟩) = H' (ψ 1 z, 0) by rw [hH' _ hxN]; simp] at h4
    rw [h3]
    refine linearIndependent_segment (hspan _ hxN) h4 (fun c hc => ?_) hs
    simp only [h2, ← map_smul, ← map_sum]
    rw [ContinuousLinearMap.adjoint_inner_left, Knot.BallCurve.fderiv_symm_fderiv]
    refine real_inner_self_pos.2 fun h0 => hc (funext fun j => ?_)
    refine Fintype.linearIndependent_iff.1 ?_ c h0 j
    rw [M.frameAt_eq hz]
    exact M.framing.linearIndependent_frame _
  -- the framing of `N` is that at the end
  have e₃ : N.IsIsotopic (h₂.curves 1) := by
    refine isIsotopic_of_frames h₂ (fun x => Iff.rfl) fun x hx s hs => ?_
    have h2 : H' (x, 1) = N.frameAt x := by
      rw [hH' x hx, N.frameAt_eq hx, ← h1]
      simp
    have h3 := hi (1, ⟨x, hx⟩)
    rw [h1, ← N.frameAt_eq hx] at h3
    simp only [h2]
    exact linearIndependent_segment (hspan x hx) h3 (fun c hc => real_inner_self_pos.2 fun h0 =>
      hc (funext fun j => Fintype.linearIndependent_iff.1 h3.of_comp c h0 j)) hs
  exact ((e₁.trans e₂).trans (h₂.isIsotopic (h₂.has_curves 0) (h₂.has_curves 1))).trans e₃.symm

/-- **Isotopies of framed tangles are isotopies of the space.**  Two framed tangles with the same
ends are isotopic if and only if there are diffeomorphisms `ψ t` of the space, smooth in `t` and in
the point, that start with the identity and move no point off the open cube, such that `ψ 1` carries
the curves of one tangle to those of the other and the framing of one to a framing that is homotopic
to that of the other.  The homotopy `H` consists of trivialisations of the normal bundle, as the
quotient by the tangent vectors, and is constant at the ends. -/
theorem isIsotopic_iff_exists_diffeomorph
    (hMN : M.framing.EqOn N.framing {x | x height ∉ Ioo (0 : ℝ) 1}) :
    M.IsIsotopic N ↔
      ∃ ψ : ℝ → EuclideanSpace ℝ (Fin (k + 2)) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin (k + 2)),
        ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (k + 2)) => ψ p.1 p.2) ∧
        (∀ x, ψ 0 x = x) ∧ (∀ t x i, x i ∉ Ioo (0 : ℝ) 1 → ψ t x = x) ∧
        ψ 1 '' M.carrier = N.carrier ∧
        ∃ H : unitInterval × N.carrier → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)),
          Continuous H ∧
          (∀ p, LinearIndependent ℝ ((tangentSpace N.carrier p.2.1).mkQ ∘ H p)) ∧
          (∀ p, p.2.1 height ∉ Ioo (0 : ℝ) 1 → H p = N.framing.frame p.2) ∧
          (∀ x, H (1, x) = N.framing.frame x) ∧
          ∀ (x : M.carrier) (hx : ψ 1 x ∈ N.carrier) j,
            H (0, ⟨ψ 1 x, hx⟩) j = fderiv ℝ (ψ 1) x (M.framing.frame x j) := by
  refine ⟨fun h => ?_, fun ⟨ψ, hψ, h0, hψi, hψM, H, hH, hi, he, h1, hd⟩ =>
    isIsotopic_of_diffeomorph hψ h0 hψi hψM hH hi he h1 hd⟩
  have hends {x : EuclideanSpace ℝ (Fin (k + 2))} (hx : x height ∉ Ioo (0 : ℝ) 1) :
      (x ∈ N.carrier ↔ x ∈ M.carrier) ∧ (x ∈ M.carrier → N.frameAt x = M.frameAt x) :=
    ⟨(hMN x hx).1.symm, fun hxM => by
      have hxN := (hMN x hx).1.1 hxM
      rw [M.frameAt_eq hxM, N.frameAt_eq hxN]
      exact ((hMN x hx).2 hxM hxN).symm⟩
  obtain ⟨q, hq, hMq⟩ := (M.isFamily_still.bottom 0).exists_runs
  obtain ⟨r, hr, hMr⟩ := (M.isFamily_still.top 0).exists_runs
  have hNq : Runs N.carrier N.frameAt (Iic 0) a q := Runs.congr hMq fun x hx =>
    hends fun h => absurd h.1 (not_lt.2 hx)
  have hNr : Runs N.carrier N.frameAt (Ici 1) b r := Runs.congr hMr fun x hx =>
    hends fun h => absurd h.2 (not_lt.2 hx)
  obtain ⟨T, f, hT, hM, hN, hTr⟩ := h.exists_runs hq hr hMq hMr hNq hNr
  obtain ⟨ψ, hψ, h0, hψi, hψT⟩ := hT.exists_diffeomorph (fun u => (hTr u).1) fun u => (hTr u).2
  have hψs := Knot.contDiff_symm_family ψ hψ
  -- the position at the time `s` of the point that arrives at `x`
  let Y : ℝ × EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2)) := fun p =>
    ψ p.1 ((ψ 1).symm p.2)
  have hY : ContDiff ℝ ∞ Y := hψ.comp (contDiff_fst.prodMk
    ((hψs.comp (contDiff_const.prodMk contDiff_id)).comp contDiff_snd))
  have hYT : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ N.carrier, (Y (s, x), s) ∈ T := fun s hs x hx => by
    refine (hψT s hs _).2 ((hψT 1 (by simp) _).1 ?_)
    rw [(ψ 1).apply_symm_apply]
    exact (hN.1 x).2 hx
  -- the motion from the time `s` to the end
  let φ : ℝ → EuclideanSpace ℝ (Fin (k + 2)) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin (k + 2)) := fun s =>
    (ψ s).symm.trans (ψ 1)
  have hφ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin (k + 2)) => φ p.1 p.2 :=
    hψ.comp (contDiff_const.prodMk hψs)
  have hφY : ∀ s x, φ s (Y (s, x)) = x := fun s x => by simp [φ, Y]
  have hφT : ∀ s ∈ Icc (0 : ℝ) 1, φ s ⁻¹' N.carrier = {x | (x, s) ∈ T} := fun s hs => by
    ext x
    have h1 := hψT s hs ((ψ s).symm x)
    rw [(ψ s).apply_symm_apply] at h1
    exact (hN.1 _).symm.trans ((hψT 1 (by simp) _).trans h1.symm)
  have hdφ : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (k + 2)) =>
      fderiv ℝ (φ p.1) (Y p) := by
    refine (ContDiff.fderiv (m := ∞) (n := 0)
      (f := fun (p : ℝ × EuclideanSpace ℝ (Fin (k + 2))) x => φ p.1 x) ?_
      (hY.of_le (by simp)) (by simp)).continuous
    exact hφ.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hfT : ContinuousOn f T := fun y hy => (hT.framed y hy).continuousWithinAt
  refine ⟨ψ, hψ, h0, hψi, ?_, fun p j => fderiv ℝ (φ p.1) (Y (p.1, p.2))
    (f (Y (p.1, p.2), p.1) j), ?_, fun p => ?_, fun p hp => ?_, fun x => ?_, fun x hx j => ?_⟩
  · ext x
    refine ⟨?_, fun hx => ⟨(ψ 1).symm x, ?_, (ψ 1).apply_symm_apply x⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact (hN.1 _).1 ((hψT 1 (by simp) z).2 ((hM.1 z).2 hz))
    · refine (hM.1 _).1 ((hψT 1 (by simp) _).1 ?_)
      rw [(ψ 1).apply_symm_apply]
      exact (hN.1 x).2 hx
  · have hi : Continuous fun p : unitInterval × N.carrier =>
        ((p.1 : ℝ), (p.2 : EuclideanSpace ℝ (Fin (k + 2)))) := by fun_prop
    have h1 : Continuous fun p : unitInterval × N.carrier => f (Y (p.1, p.2), p.1) :=
      hfT.comp_continuous ((hY.continuous.comp hi).prodMk
        (continuous_subtype_val.comp continuous_fst)) fun p => hYT _ p.1.2 _ p.2.2
    exact continuous_pi fun j => (hdφ.comp hi).clm_apply ((continuous_apply j).comp h1)
  · have hy := hYT p.1 p.1.2 p.2 p.2.2
    have hfr := hT.framed _ hy
    have hx := hφY p.1 p.2
    obtain ⟨F, hF⟩ := N.framing.isSubmanifold p.2 p.2.2
    have h1 := linearIndependent_mkQ_fderiv (φ p.1) (x := Y (p.1, p.2)) (N := N.carrier)
      (by rw [hx]; exact p.2.2) (by rw [hx]; exact hF) hfr.linearIndependent fun j => by
        rw [hφT p.1 p.1.2]
        exact (Submodule.mem_orthogonal' _ _).2 fun e he =>
          hfr.inner_eq_zero j (hfr.mem_tangentSpace_iff.1 he)
    rwa [hx] at h1
  · have hYp : Y (p.1, p.2) = p.2 :=
      (congrArg (ψ p.1) (symm_apply_eq_self (hψi 1 _ _ hp))).trans (hψi _ _ _ hp)
    have hφp : fderiv ℝ (φ p.1) p.2 = ContinuousLinearMap.id ℝ _ :=
      fderiv_eq_id (φ p.1).contMDiff.contDiff (fun z i hz =>
        (congrArg (ψ 1) (symm_apply_eq_self (hψi p.1 z i hz))).trans (hψi 1 z i hz)) hp
    have hfp : f (p.2, p.1) = N.framing.frame p.2 := by
      rw [← N.frameAt_eq p.2.2]
      rcases le_or_gt (p.2.1 height) 0 with h1 | h1
      · obtain ⟨i, hi⟩ := (hNq p.2 h1).1.1 p.2.2
        exact (((hTr p.1).1 p.2 h1).2 i hi).trans ((hNq p.2 h1).2 i hi).symm
      · have h2 : 1 ≤ p.2.1 height := not_lt.1 fun h3 => hp ⟨h1, h3⟩
        obtain ⟨i, hi⟩ := (hNr p.2 h2).1.1 p.2.2
        exact (((hTr p.1).2 p.2 h2).2 i hi).trans ((hNr p.2 h2).2 i hi).symm
    funext j
    beta_reduce
    rw [hYp, hφp, hfp]
    rfl
  · have h1 : Y (1, x) = x := (ψ 1).apply_symm_apply x
    have h2 : ⇑(φ 1) = id := funext (ψ 1).apply_symm_apply
    funext j
    simp only [Icc.coe_one, h1, h2, fderiv_id, hN.2 x x.2]
    rfl
  · have h1 : Y (0, ψ 1 x) = x := (h0 _).trans ((ψ 1).symm_apply_apply x)
    have h2 : ⇑(φ 0) = ψ 1 := funext fun z => congrArg (ψ 1) (symm_apply_eq_self (h0 z))
    simp only [Icc.coe_zero, h1, h2, hM.2 x x.2]

end FurtherTheorems.FramedCurves
