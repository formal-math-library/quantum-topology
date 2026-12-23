/-
Positive bases of collared surfaces in other product coordinates.
-/
import Canon.Lemmas.FloerLinks.Ball.CompositeSurface
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.FoamCategories.Ball.Cobordism

/-!
# Positive bases along a collar

A surface collared at a sphere is, in every product collar of the sphere in which it is a product
as well, oriented in the same way: the collar direction, with the sign of the given collar, and
the velocity of the link form a positive basis.  The surface's parametrisations at an edge point
show this: both directions point into the half-plane and the velocity runs along its edge.

## Main results

* `FloerLinks.Ball.mem_frames_of_det_pos`: positive changes of positive bases.
* `FloerLinks.Ball.exists_tangent_of_curve`: a curve leaving an edge point of a surface points
  into the half-plane.
* `FloerLinks.Ball.mem_frames_of_product`: the basis in another collar.
-/

open FoamCat Knot Set Filter Metric Module Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

open LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The plane `ℝ²`. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

section Change

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W]

/-- A positive change of a positive basis of a surface is a positive basis. -/
theorem mem_frames_of_det_pos (A : OrientedSurface I W) {y : W} {u v : TangentSpace I y}
    (h : ((⟨y, u⟩, ⟨y, v⟩) : TangentBundle I W × TangentBundle I W) ∈ A.frames)
    {a b c d : ℝ} (hdet : 0 < a * d - b * c) :
    ((⟨y, a • u + c • v⟩, ⟨y, b • u + d • v⟩) : TangentBundle I W × TangentBundle I W) ∈
      A.frames := by
  obtain ⟨S, _, _, _, _, _, oS, ι, -, hι, -, -, -, hf⟩ := A.exists_parametrization'
  rw [hf] at h ⊢
  obtain ⟨s, B, hB, he⟩ := h
  obtain rfl : y = ι s := congrArg (fun p : TangentBundle I W × TangentBundle I W => p.1.proj) he
  simp only [Prod.mk.injEq, Bundle.TotalSpace.mk_inj] at he
  obtain ⟨rfl, rfl⟩ := he
  let M : Fin 2 → TangentSpace (𝓡∂ 2) s := ![a • B 0 + c • B 1, b • B 0 + d • B 1]
  have hM : B.det M = a * d - b * c := by
    simp [M, Basis.det_apply, Basis.toMatrix_apply, Matrix.det_fin_two]
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det B).2 (hM ▸ hdet.ne'.isUnit)
  refine ⟨s, Basis.mk hli hsp.ge, ?_, ?_⟩
  · rw [← hB, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.coe_mk, hM]
    exact hdet
  · simp only [Basis.coe_mk, M, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul]

end Change

/-- A curve that leaves an edge point of a parametrised surface along it has the image of a vector
of the half-plane as velocity. -/
theorem exists_tangent_of_curve {F C : Set E4} {P : Set (E4 × E4 × E4)} {D : Set E2}
    {e : E2 → E4} (h : IsSurfaceParam F C P D e) {q₀ : E2} (hq : q₀ ∈ D) (h0 : q₀ 0 = 0)
    {x : ℝ → E4} {x' : E4} (hx0 : x 0 = e q₀) (hx : HasDerivWithinAt x x' (Ici 0) 0)
    (hF : ∀ᶠ τ in 𝓝[Ici 0] (0 : ℝ), x τ ∈ F) :
    ∃ c : E2, x' = fderiv ℝ e q₀ c ∧ 0 ≤ c 0 := by
  obtain ⟨W, ρ, D₁, hW, hρ, hD₁, hq₁, hD₁D, hρe⟩ :=
    exists_left_inverse_immersion h.isOpen hq h.contDiffOn (h.injective q₀ hq)
  obtain ⟨U, hU, hUe⟩ := h.image D₁ hD₁D hD₁
  have hqU : x 0 ∈ U := hx0 ▸ (hUe.le ⟨q₀, ⟨hq₁, h0.ge⟩, rfl⟩).2
  have hW0 : x 0 ∈ W := hx0 ▸ (hρe q₀ hq₁).1
  set y : ℝ → E2 := ρ ∘ x with hy
  have hy0 : y 0 = q₀ := by rw [hy, comp_apply, hx0, (hρe q₀ hq₁).2]
  have hev : ∀ᶠ τ in 𝓝[Ici 0] (0 : ℝ), x τ = e (y τ) ∧ 0 ≤ y τ 0 := by
    filter_upwards [hF, hx.continuousWithinAt.preimage_mem_nhdsWithin (hU.mem_nhds hqU)]
      with τ hτF hτU
    obtain ⟨q, ⟨hqD, hq0⟩, hqe⟩ := hUe.ge ⟨hτF, hτU⟩
    have hyq : y τ = q := by rw [hy, comp_apply, ← hqe, (hρe q hqD).2]
    rw [hyq]
    exact ⟨hqe.symm, hq0⟩
  set c : E2 := fderiv ℝ ρ (x 0) x' with hc
  have hyd : HasDerivWithinAt y c (Ici 0) 0 :=
    ((hρ.contDiffAt (hW.mem_nhds hW0)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivWithinAt 0 hx
  refine ⟨c, ?_, ?_⟩
  · have he : HasFDerivAt e (fderiv ℝ e q₀) (y 0) := by
      rw [hy0]
      exact ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)).differentiableAt
        (by simp)).hasFDerivAt
    have h' : HasDerivWithinAt x (fderiv ℝ e q₀ c) (Ici 0) 0 :=
      (he.comp_hasDerivWithinAt 0 hyd).congr_of_eventuallyEq
        (hev.mono fun τ hτ => hτ.1) (by rw [comp_apply, hy0]; exact hx0)
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hx h'
  · have hd : HasDerivWithinAt (fun τ => y τ 0) (c 0) (Ici 0) 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hyd
    have hlim := hasDerivWithinAt_iff_tendsto_slope.1 hd
    rw [show Ici (0 : ℝ) \ {0} = Ioi 0 by ext; simp [lt_iff_le_and_ne, eq_comm]] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [hev.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self), self_mem_nhdsWithin]
      with τ hτ hτ0
    rw [slope_def_field, hy0, h0, sub_zero, sub_zero]
    exact div_nonneg hτ.2 (le_of_lt hτ0)

variable {W : BallLink}

/-- The velocity of a curve in `ℝ⁴` from its differential as a map of manifolds. -/
theorem hasDerivWithinAt_of_hasMFDerivWithinAt {f : ℝ → E4} {L : ℝ →L[ℝ] E4} {A : Set ℝ} {x : ℝ}
    (h : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 4) f A x L) : HasDerivWithinAt f (L 1) A x := by
  have h' : HasFDerivWithinAt f L A x := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h
  exact h'.hasDerivWithinAt

/-- The velocity of a vertical line of a collar, in coordinates. -/
theorem hasDerivWithinAt_vertical {δ : ℝ} (hδ : 0 < δ) {K : W.space → E4}
    (hK : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ K) {c : sphere (0 : E4) 1 × ℝ → W.space}
    (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ c (univ ×ˢ Ico 0 δ))
    (p : sphere (0 : E4) 1) :
    HasDerivWithinAt (fun τ => K (c (p, τ))) (mfderiv (𝓡∂ 4) (𝓡 4) K (c (p, 0))
      (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c (univ ×ˢ Ico 0 δ) (p, 0) (0, (1 : ℝ))) : E4)
      (Ici 0) 0 := by
  have h := (((hK _).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt (p, (0 : ℝ))
    ((hc (p, 0) ⟨mem_univ _, le_rfl, hδ⟩).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt).comp (0 : ℝ)
    ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) p (0 : ℝ)).prodMk
      (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ))).hasMFDerivWithinAt (s := Ico 0 δ)
    fun τ hτ => ⟨mem_univ _, hτ⟩
  have hd := hasDerivWithinAt_of_hasMFDerivWithinAt h
  exact hd.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hδ)

/-- **Another collar gives the same orientation.**  In a product collar `c'` of the sphere in
which the surface is a product too, the collar direction with the sign `s`, then the velocity, is
a positive basis of the surface. -/
theorem mem_frames_of_product {A bd : Set W.space} {n : ℕ} {γ : Fin n → ℝ → W.space} {s : ℝ}
    {S : OrientedSurface (𝓡∂ 4) W.space} (h : IsCollaredAlong A bd γ s S)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (γ i)) (hγS : ∀ i t, γ i t ∈ S.boundary)
    (hγbd : ∀ i t, γ i t ∈ bd) {δ : ℝ} (hδ : 0 < δ) {c' : sphere (0 : E4) 1 × ℝ → W.space}
    (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ c' (univ ×ˢ Ico 0 δ))
    (hinj : InjOn c' (univ ×ˢ Ico 0 δ))
    (hd : ∀ q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 δ,
      Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c' (univ ×ˢ Ico 0 δ) q))
    (hbd : bd ⊆ c' '' (univ ×ˢ {0})) {p : sphere (0 : E4) 1} {i : Fin n} {t : ℝ}
    (hp : c' (p, 0) = γ i t) (hmem : ∀ τ ∈ Ico 0 δ, c' (p, τ) ∈ S.carrier) :
    ((⟨γ i t, s • mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c' (univ ×ˢ Ico 0 δ) (p, 0)
        (0, (1 : ℝ))⟩,
      ⟨γ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (γ i) t (1 : ℝ)⟩) :
        TangentBundle (𝓡∂ 4) W.space × TangentBundle (𝓡∂ 4) W.space) ∈ S.frames := by
  obtain ⟨ε, c, hε, hcs, -, -, hcbd, -, -, hcar, hfr⟩ := h
  obtain ⟨κ⟩ := nonempty_unitCoordinates W
  obtain ⟨T, _, _, _, _, _, oS, ι, hι, hιi, hιd, hSc, hSb, hSf⟩ := S.exists_parametrization'
  obtain ⟨s₀, hs₀, hs₀e⟩ : γ i t ∈ ι '' (𝓡∂ 2).boundary T := hSb ▸ hγS i t
  obtain ⟨D, e, q₀, hq₀, hq₀0, he, hpar⟩ := exists_param_of_surface oS (κ.contMDiff.comp hι)
    (κ.injective.comp hιi) (κ.injective_mfderiv_comp hι hιd) s₀
  rw [range_comp, ← hSc, image_comp, ← hSb, ← κ.image_coordPair oS hι, ← hSf] at hpar
  replace he : e q₀ = κ.toFun (γ i t) := by rw [he, comp_apply, hs₀e]
  have hq₀z : q₀ 0 = 0 := (hpar.mem_edge q₀ hq₀ hq₀0).1 (he ▸ mem_image_of_mem _ (hγS i t))
  have hbdcar : S.boundary ⊆ S.carrier := by
    rw [hSb, hSc]
    exact image_subset_range _ _
  -- the velocity runs along the edge
  set V : E4 := (mfderiv (𝓡∂ 4) (𝓡 4) κ.toFun (γ i t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (γ i) t (1 : ℝ)) : E4) with hVdef
  have hκγ : HasDerivAt (fun u => κ.toFun (γ i u)) V t := by
    have h := ((κ.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      ((hγ i t).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (hasDerivWithinAt_of_hasMFDerivWithinAt
      (h.hasMFDerivWithinAt (s := univ))).hasDerivAt univ_mem
  have hline : ∀ σ : ℝ, ∃ b : E2, σ • V = fderiv ℝ e q₀ b ∧ 0 ≤ b 0 := fun σ => by
    have hu : HasDerivAt (fun u : ℝ => t + σ * u) σ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add t
    refine exists_tangent_of_curve hpar hq₀ hq₀z (x := fun u => κ.toFun (γ i (t + σ * u)))
      (by simp [he]) ((hκγ.scomp_of_eq (0 : ℝ) hu (by simp)).hasDerivWithinAt) ?_
    exact Eventually.of_forall fun u => mem_image_of_mem _ (hbdcar (hγS i _))
  obtain ⟨b, hb, hb0⟩ := hline 1
  obtain ⟨b', hb', hb'0⟩ := hline (-1)
  rw [one_smul] at hb
  have hbz : b 0 = 0 := by
    have : b' = -b := hpar.injective q₀ hq₀ (by rw [map_neg, ← hb', ← hb, neg_one_smul])
    rw [this] at hb'0
    have : (-b) 0 = -(b 0) := rfl
    linarith
  -- a collar line points into the half-plane
  have hvert : ∀ {c₁ : sphere (0 : E4) 1 × ℝ → W.space} {δ₁ : ℝ} {p₁ : sphere (0 : E4) 1},
      0 < δ₁ → ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ c₁ (univ ×ˢ Ico 0 δ₁) →
      c₁ (p₁, 0) = γ i t → (∀ τ ∈ Ico 0 δ₁, c₁ (p₁, τ) ∈ S.carrier) →
      ∃ a : E2, (mfderiv (𝓡∂ 4) (𝓡 4) κ.toFun (γ i t)
        (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c₁ (univ ×ˢ Ico 0 δ₁) (p₁, 0) (0, (1 : ℝ))) :
          E4) = fderiv ℝ e q₀ a ∧ 0 ≤ a 0 := fun {c₁ δ₁ p₁} hδ₁ hc₁ hp₁ hm₁ => by
    refine exists_tangent_of_curve hpar hq₀ hq₀z (x := fun τ => κ.toFun (c₁ (p₁, τ)))
      (by rw [hp₁, he]) ?_ ?_
    · have h := hasDerivWithinAt_vertical hδ₁ κ.contMDiff hc₁ p₁
      rwa [hp₁] at h
    · filter_upwards [Ico_mem_nhdsGE hδ₁] with τ hτ using mem_image_of_mem _ (hm₁ τ hτ)
  obtain ⟨a', ha', ha'0⟩ := hvert hδ hc hp hmem
  obtain ⟨⟨p₁, r⟩, ⟨-, hr⟩, hp₁⟩ := hcbd.ge (hγbd i t)
  obtain rfl : r = 0 := hr
  obtain ⟨a, ha, ha0⟩ := hvert hε hcs hp₁ fun τ hτ =>
    (hcar.ge ⟨(p₁, τ), ⟨⟨mem_univ _, hτ⟩, i, t, hp₁⟩, rfl⟩).1
  -- the given basis in the half-plane
  obtain ⟨α, β, hdet, hα, hβ⟩ := (hpar.mem_pairs q₀ hq₀ hq₀0 _ _).1
    (show (e q₀, _, _) ∈ κ.pairs S from ⟨_, hfr p₁ i t hp₁, Prod.ext he.symm rfl⟩)
  obtain rfl : β = b := hpar.injective q₀ hq₀ (hβ.symm.trans hb)
  obtain rfl : α = s • a := hpar.injective q₀ hq₀ (hα.symm.trans (by
    rw [map_smul, ← ha]
    exact map_smul _ _ _))
  have hdet' : 0 < s * (a 0 * β 1) := by
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul, hbz, mul_zero, sub_zero] at hdet
    linarith
  -- the new line is transverse to the edge
  have ha'pos : 0 < a' 0 := ha'0.lt_of_ne fun hz => by
    have hβ1 : β 1 ≠ 0 := fun hz => by simp [hz] at hdet'
    have hpar' : a' = (a' 1 / β 1) • β := PiLp.ext fun k => by
      fin_cases k
      · simp [hbz, ← hz]
      · simp [hβ1]
    let j : sphere (0 : E4) 1 → E4 := fun q => κ.toFun (c' (q, 0))
    have h0D : ∀ q : sphere (0 : E4) 1,
        (q, (0 : ℝ)) ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 δ :=
      fun q => ⟨mem_univ _, le_rfl, hδ⟩
    have hbot : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun q : sphere (0 : E4) 1 => c' (q, 0) :=
      hc.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) h0D
    have hjd : ∀ (q : sphere (0 : E4) 1) (w : TangentSpace (𝓡 3) q),
        (mfderiv (𝓡 3) (𝓡 4) j q w : E4) = (mfderiv (𝓡∂ 4) (𝓡 4) κ.toFun (c' (q, 0))
          (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c' (univ ×ˢ Ico 0 δ) (q, 0)
            (w, (0 : ℝ))) : E4) := fun q w => by
      have h := (((κ.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt
        (q, (0 : ℝ)) ((hc _ (h0D q)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).comp q
        ((hasMFDerivAt_id (I := 𝓡 3) q).prodMk
          (hasMFDerivAt_const (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) q)).hasMFDerivWithinAt (s := univ)
        fun r _ => h0D r
      exact DFunLike.congr_fun (hasMFDerivWithinAt_univ.1 h).mfderiv w
    choose ℓ hℓ using fun u : ℝ => hbd (hγbd i u)
    have hℓ0 : ∀ u, c' ((ℓ u).1, 0) = γ i u := fun u => by
      have h1 : (ℓ u).2 = 0 := (hℓ u).1.2
      rw [← (hℓ u).2, ← h1]
    have hℓt : (ℓ t).1 = p := congrArg Prod.fst (hinj (h0D _) (h0D p) ((hℓ0 t).trans hp.symm))
    have hjinj : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 4) j q) := fun q w w' hw => by
      have h1 := (hjd q w).symm.trans (Eq.trans hw (hjd q w'))
      exact congrArg Prod.fst ((hd _ (h0D q)).1 ((κ.bijective_mfderiv _).1 h1))
    have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun u => (ℓ u).1 :=
      Manifold.contMDiff_of_comp_eq_of_injective_mfderiv (κ.contMDiff.comp hbot)
        (κ.injective.comp fun q q' hq => congrArg Prod.fst (hinj (h0D q) (h0D q') hq)) hjinj
        (g := fun u => κ.toFun (γ i u)) (κ.contMDiff.comp (hγ i))
        fun u => congrArg κ.toFun (hℓ0 u)
    -- the velocity is horizontal, the vertical line is not
    obtain ⟨w, hw⟩ : ∃ w : TangentSpace (𝓡 3) p, V = (mfderiv (𝓡∂ 4) (𝓡 4) κ.toFun (c' (p, 0))
        (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c' (univ ×ˢ Ico 0 δ) (p, 0)
          (w, (0 : ℝ))) : E4) := by
      refine hℓt ▸ ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => (ℓ u).1) t (1 : ℝ), ?_⟩
      rw [← hjd]
      have h := ((κ.contMDiff.comp hbot).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
        (hsm.mdifferentiableAt (by simp)).hasMFDerivAt
      have e1 : (κ.toFun ∘ fun q : sphere (0 : E4) 1 => c' (q, 0)) ∘ (fun u => (ℓ u).1) =
          fun u => κ.toFun (γ i u) := funext fun u => congrArg κ.toFun (hℓ0 u)
      rw [e1] at h
      exact hκγ.unique ((hasDerivWithinAt_of_hasMFDerivWithinAt
        (h.hasMFDerivWithinAt (s := univ))).hasDerivAt univ_mem)
    have h1 := congrArg (fderiv ℝ e q₀) hpar'
    rw [map_smul, ← ha', ← hb, hw] at h1
    rw [← hp] at h1
    let dκ : E4 →L[ℝ] E4 := mfderiv (𝓡∂ 4) (𝓡 4) κ.toFun (c' (p, 0))
    let dc : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] E4 :=
      mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c' (univ ×ˢ Ico 0 δ) (p, 0)
    let w' : EuclideanSpace ℝ (Fin 3) := w
    have h2 : dc (0, 1) = (a' 1 / β 1) • dc (w', 0) := (κ.bijective_mfderiv _).1
      (h1.trans (map_smul dκ _ _).symm)
    have h3 : ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) = (a' 1 / β 1) • (w', (0 : ℝ)) :=
      (hd _ (h0D p)).1 (h2.trans (map_smul dc _ _).symm)
    exact one_ne_zero (α := ℝ) (by simpa using congrArg Prod.snd h3)
  -- conclusion
  have hnew : (e q₀, fderiv ℝ e q₀ (s • a'), fderiv ℝ e q₀ β) ∈ κ.pairs S := by
    refine (hpar.mem_pairs q₀ hq₀ hq₀0 _ _).2 ⟨_, _, ?_, rfl, rfl⟩
    have h1 : 0 < s * β 1 := pos_of_mul_pos_left (by linarith [hdet'] : 0 < s * β 1 * a 0) ha0
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul, hbz, mul_zero, sub_zero]
    nlinarith
  obtain ⟨r, hr, hre⟩ := hnew
  refine mem_of_eq_of_mem (κ.coordPair_inj (p := (⟨γ i t, _⟩, ⟨γ i t, _⟩)) rfl
    (UnitCoordinates.proj_eq_of_mem_frames hr).2 (Eq.trans ?_ hre.symm)) hr
  refine Prod.ext he.symm (Prod.ext ?_ hb)
  refine (map_smul (mfderiv (𝓡∂ 4) (𝓡 4) κ.toFun (γ i t)) s _).trans ?_
  rw [map_smul, ← ha']
  rfl

end FloerLinks.Ball

end
