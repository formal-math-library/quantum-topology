/-
The stack of two readings reads a surface glued from two.
-/
import Canon.Lasagna.FramedLink
import Canon.Lemmas.FloerLinks.Ball.CompositeReading.Frames
import Canon.Lemmas.Knot.Cobordism.TimeCritical
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.GluedChart
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SurfaceReading

/-!
# Readings of glued surfaces

Let a surface in a gluing of two bordisms of 3-spheres be glued from surfaces of the two pieces.  If
these are read as link cobordisms of space, in product coordinates with one parametrisation of the
middle sphere, then the stack of the two cobordisms is the glued surface read in the glued
coordinates.  Away from the middle height its positive bases are those of the halves.  At the middle
height they are given by the collar of the second bordism.

## Main results

* `FurtherTheorems.LinksInSpheres.IsReadIn.mem_frames_of_piece`: bases in the halves.
* `FurtherTheorems.LinksInSpheres.mem_frames_of_middle`: bases at the middle height.
* `FurtherTheorems.LinksInSpheres.isReadIn_stack`: the stack reads the glued surface.
-/

open BordismB FoamCat Knot Set Manifold Function Metric FloerLinks.Ball
open Lasagna.GlTwo (R3)
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

/-- Of two positive bases of a surface at one point the second is a positive change of the
first. -/
theorem exists_eq_of_mem_frames {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] (A : OrientedSurface I W) {y : W}
    {u v u' v' : TangentSpace I y}
    (h : ((⟨y, u⟩, ⟨y, v⟩) : TangentBundle I W × TangentBundle I W) ∈ A.frames)
    (h' : ((⟨y, u'⟩, ⟨y, v'⟩) : TangentBundle I W × TangentBundle I W) ∈ A.frames) :
    ∃ a b c d : ℝ, 0 < a * d - b * c ∧ u' = a • u + c • v ∧ v' = b • u + d • v := by
  obtain ⟨S, _, _, _, _, _, oS, ι, -, hι, -, -, -, hf⟩ := A.exists_parametrization'
  obtain ⟨s, B, -, he⟩ := hf.le h
  obtain ⟨s', B', -, he'⟩ := hf.le h'
  obtain rfl : y = ι s := congrArg (fun p : TangentBundle I W × TangentBundle I W => p.1.proj) he
  obtain rfl : s = s' :=
    hι (congrArg (fun p : TangentBundle I W × TangentBundle I W => p.1.proj) he')
  simp only [Prod.mk.injEq, Bundle.TotalSpace.mk_inj] at he he'
  have key : ∀ i, mfderiv (𝓡∂ 2) I ι s (B' i) = B.repr (B' i) 0 • u + B.repr (B' i) 1 • v :=
    fun i => by
      conv_lhs => rw [← B.sum_repr (B' i), Fin.sum_univ_two, map_add, map_smul, map_smul]
      rw [he.1, he.2]
  have e₁ := he'.1.trans (key 0)
  have e₂ := he'.2.trans (key 1)
  exact ⟨_, _, _, _, det_pos_of_mem_frames A h h' e₁ e₂, e₁, e₂⟩

section Piece

variable {Y Z : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]
  [IsManifold (𝓡∂ 4) ∞ Y] [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 4) Z]
  {C : OrientedSurface (𝓡∂ 4) Y} {Θ : S₃ × ℝ → Y} {q : S₃} {τ : R3 → S₃}
  {n₀ n₁ : ℕ} {A₀ : Knot.Link (𝓡 3) R3 n₀} {A₁ : Knot.Link (𝓡 3) R3 n₁}
  {S : Knot.LinkCobordism A₀ A₁}

/-- **Bases in a half.**  A chart of a piece has, in the coordinates, the positive bases of the
surface, carried by the map that carries the coordinates. -/
theorem IsReadIn.mem_frames_of_piece (hS : IsReadIn C Θ τ S)
    (hΘ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Θ (univ ×ˢ Icc 0 1)) (hτ : IsSphereChart q τ)
    {D : Set (R3 × ℝ)} {c : R3 × ℝ → ((R3 × ℝ) →L[ℝ] ℝ) × ((R3 × ℝ) →L[ℝ] ℝ)} {I : Set ℝ} {m k : ℝ}
    (h : IsPieceOn D c I S m k) (hI : IsOpen I) (hm : 0 < m)
    (hI01 : ∀ t ∈ I, m * t + k ∈ Ioo (0 : ℝ) 1) {j : Y → Z} (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    {G : S₃ × ℝ → Z} (hG : ∀ p, ∀ t ∈ I, G (p, t) = j (Θ (p, m * t + k)))
    {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → R3 × ℝ} (hφ : IsPositiveChart D c U φ) {v : ℝ × ℝ} (hv : v ∈ U)
    (hvI : (φ v).2 ∈ I) :
    let F : ℝ × ℝ → Z := fun w => G (τ (φ w).1, (φ w).2)
    ((⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v ((0, 1) : ℝ × ℝ)⟩,
      ⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v ((1, 0) : ℝ × ℝ)⟩) :
        TangentBundle (𝓡∂ 4) Z × TangentBundle (𝓡∂ 4) Z) ∈
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) j) (tangentMap (𝓡∂ 4) (𝓡∂ 4) j) '' C.frames := by
  intro F
  have hUo : IsOpen (U ∩ (fun q => (φ q).2) ⁻¹' I) :=
    (continuous_snd.comp_continuousOn hφ.contDiffOn.continuousOn).isOpen_inter_preimage hφ.isOpen hI
  have hχ := h.isPositiveChart_comp hI hm (hφ.mono inter_subset_left hUo) fun q hq => hq.2
  set χ := timeAffine (F := R3) m k hm.ne' ∘ φ
  set F₀ : ℝ × ℝ → Y := fun w => Θ (τ (χ w).1, (χ w).2)
  have hfr := hS.mem_frames _ χ hχ v ⟨hv, hvI⟩ (hI01 _ hvI)
  have heq : F =ᶠ[𝓝 v] j ∘ F₀ := by
    filter_upwards [hUo.mem_nhds ⟨hv, hvI⟩] with w hw using hG _ _ hw.2
  have hF₀ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F₀ v :=
    (mdifferentiableAt_slab hΘ hτ (hI01 _ hvI)).comp v
      (hχ.differentiableAt ⟨hv, hvI⟩).mdifferentiableAt
  have hd : ∀ u, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v u =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) j (F₀ v) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F₀ v u) := fun u =>
    DFunLike.congr_fun ((((hj _).mdifferentiableAt (by simp)).hasMFDerivAt.comp v
      hF₀.hasMFDerivAt).congr_of_eventuallyEq heq).mfderiv u
  exact ⟨_, hfr, Prod.ext
    (Bundle.TotalSpace.ext heq.eq_of_nhds.symm (heq_of_eq (hd _).symm))
    (Bundle.TotalSpace.ext heq.eq_of_nhds.symm (heq_of_eq (hd _).symm))⟩

end Piece

variable {L M N : ClosedOrientedManifold 3} {W₁ : BordismB L M} {W₂ : BordismB M N}
  {V : BordismB L N} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}

/-- The bicollar has the differential of the collar of the second bordism. -/
theorem tangentMap_bicollar (hj : IsGluing W₁ W₂ V j₁ j₂) (t : EuclideanHalfSpace 1) (y : M.carrier)
    (a : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 3)) :
    tangentMap (𝓡∂ 4) (𝓡∂ 4) j₂
        (tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) W₂.inCollar ⟨(t, y), (a, w)⟩) =
      tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) (bicollar W₁ W₂ j₁ j₂)
        ⟨(halfLineCoord t, y), (a 0, w)⟩ := by
  have h₁ : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord t
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.hasMFDerivAt.comp t
      (ModelWithCorners.hasMFDerivAt (𝓡∂ 1))
  have h₂ := (h₁.comp (t, y) (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 3) (t, y))).prodMk
    (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 3) (t, y))
  rw [← tangentMap_comp_at _ (hj.contMDiff_right.mdifferentiableAt (by simp))
    ((W₂.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp)), hj.comp_inCollar_eq,
    tangentMap_comp_at _ (hj.contMDiff_bicollar.mdifferentiableAt (by simp)) h₂.mdifferentiableAt]
  refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  exact DFunLike.congr_fun h₂.mfderiv (a, w)

/-- The bicollar is an immersion on the side of the second bordism. -/
theorem injective_mfderiv_bicollar (hj : IsGluing W₁ W₂ V j₁ j₂) {t : ℝ} (ht : 0 ≤ t)
    (y : M.carrier) : Injective
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) (bicollar W₁ W₂ j₁ j₂) (t, y)) := by
  obtain ⟨t, rfl⟩ : ∃ t', halfLineCoord t' = t := ⟨halfLineMk t, halfLineCoord_mk_of_nonneg ht⟩
  have hB : ∀ u : ℝ × EuclideanSpace ℝ (Fin 3), _ := fun u =>
    tangentMap_bicollar hj t y (EuclideanSpace.single 0 u.1) u.2
  simp only [PiLp.single_apply, if_true] at hB
  intro u u' h
  have h' := (hB u).trans ((congrArg (Bundle.TotalSpace.mk _) h).trans (hB u').symm)
  have hc := ((W₂.isLocalDiffeomorph_inCollar (t, y)).mfderivToContinuousLinearEquiv
    (by simp)).injective (hj.injective_mfderiv_right _ ((Bundle.TotalSpace.mk_inj ..).1 h'))
  have h₁ := congrArg (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) => z.1 0) hc
  have h₂ := congrArg (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) => z.2) hc
  exact Prod.ext (by simpa using h₁) h₂

/-- The differential of a surface of space read near the middle sphere. -/
theorem mk_mfderiv_middle (hj : IsGluing W₁ W₂ V j₁ j₂) {h : R3 → M.carrier}
    (hh : ContMDiff (𝓡 3) (𝓡 3) ∞ h) {ψ : ℝ × ℝ → R3 × ℝ} {v : ℝ × ℝ}
    (hψ : DifferentiableAt ℝ ψ v) {F : ℝ × ℝ → V.carrier}
    (hF : F =ᶠ[𝓝 v] fun w => bicollar W₁ W₂ j₁ j₂ (2 * (ψ w).2 + -1, h (ψ w).1)) {t a : ℝ}
    {x w : R3} {u : ℝ × ℝ} (hv : ψ v = (x, t)) (hu : fderiv ℝ ψ v u = (w, a)) :
    (⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v u⟩ : TangentBundle (𝓡∂ 4) V.carrier) =
      tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) (bicollar W₁ W₂ j₁ j₂)
        ⟨(2 * t + -1, h x), (2 * a, mfderiv (𝓡 3) (𝓡 3) h x w)⟩ := by
  have d₁ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun w => 2 * (ψ w).2 + -1) v
      ((2 : ℝ) • (ContinuousLinearMap.snd ℝ R3 ℝ).comp (fderiv ℝ ψ v)) :=
    ((hψ.hasFDerivAt.snd.const_mul 2).add_const (-1)).hasMFDerivAt
  have d₂ := ((hh (ψ v).1).mdifferentiableAt (by simp)).hasMFDerivAt.comp v
    hψ.hasFDerivAt.fst.hasMFDerivAt
  have d := ((hj.contMDiff_bicollar _).mdifferentiableAt (by simp)).hasMFDerivAt.comp v
    (d₁.prodMk d₂)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv.symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu.symm
  exact Bundle.TotalSpace.ext hF.eq_of_nhds
    (heq_of_eq (DFunLike.congr_fun (d.congr_of_eventuallyEq hF).mfderiv u))

/-- **Bases at the middle height.**  There the collar of the second bordism gives a positive basis,
and all positive charts of the cobordism induce its orientation. -/
theorem mem_frames_of_middle (hj : IsGluing W₁ W₂ V j₁ j₂) {h : R3 → M.carrier}
    (hh : ContMDiff (𝓡 3) (𝓡 3) ∞ h) {P : R3 × ℝ → V.carrier} {C : OrientedSurface (𝓡∂ 4) V.carrier}
    {n₀ n₁ n₂ : ℕ} {A₀ : Knot.Link (𝓡 3) R3 n₀} {A₁ : Knot.Link (𝓡 3) R3 n₁}
    {A₂ : Knot.Link (𝓡 3) R3 n₂} {X : LinkCobordism A₀ A₂} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (hcol : IsCollarOn X.carrier X.coframe (Ioo (1 / 2 - η) (1 / 2 + η)) A₁)
    (hP : ∀ x, ∀ t ∈ Ioo (1 / 2 - η) (1 / 2 + η),
      P (x, t) = bicollar W₁ W₂ j₁ j₂ (2 * t + -1, h x))
    (hbase : ∀ i s, ∃ w : EuclideanSpace ℝ (Fin 3), ∀ t ∈ Ico 0 η,
      (tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) (bicollar W₁ W₂ j₁ j₂)
          ⟨(t, h (A₁ i s)), ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))⟩,
        tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) (bicollar W₁ W₂ j₁ j₂)
          ⟨(t, h (A₁ i s)), ((0 : ℝ), w)⟩) ∈ C.frames)
    (hup : ∀ U φ, IsPositiveChart X.carrier X.coframe U φ → ∀ v ∈ U, (φ v).2 ∈ Ioo (1 / 2 : ℝ) 1 →
      ((⟨P (φ v), mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (fun w => P (φ w)) v ((0, 1) : ℝ × ℝ)⟩,
        ⟨P (φ v), mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (fun w => P (φ w)) v ((1, 0) : ℝ × ℝ)⟩) :
          TangentBundle (𝓡∂ 4) V.carrier × TangentBundle (𝓡∂ 4) V.carrier) ∈ C.frames)
    {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → R3 × ℝ} (hφ : IsPositiveChart X.carrier X.coframe U φ)
    {v : ℝ × ℝ} (hv : v ∈ U) (hvt : (φ v).2 = 1 / 2) :
    ((⟨P (φ v), mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (fun w => P (φ w)) v ((0, 1) : ℝ × ℝ)⟩,
      ⟨P (φ v), mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (fun w => P (φ w)) v ((1, 0) : ℝ × ℝ)⟩) :
        TangentBundle (𝓡∂ 4) V.carrier × TangentBundle (𝓡∂ 4) V.carrier) ∈ C.frames := by
  have hI : (1 / 2 : ℝ) ∈ Ioo (1 / 2 - η) (1 / 2 + η) := ⟨by linarith, by linarith⟩
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 (((hcol _ (hvt ▸ hI)).1 (φ v).1).1 (hφ.mapsTo hv))
  obtain ⟨w, hw⟩ := hbase i s
  -- the cylinder over the middle link
  set ξ : ℝ × ℝ → R3 × ℝ := fun q => (A₁ i q.1, q.2)
  have hξ : IsPositiveChart X.carrier X.coframe
      (Ioo (s - Real.pi) (s + Real.pi) ×ˢ Ioo (1 / 2 - η) (1 / 2 + η)) ξ := by
    refine (isPositiveChart_cylinderMap A₁ X.coframe i isOpen_Ioo s le_rfl fun t ht u => ?_
      ).of_inter_eq (U₀ := {p | p.2 ∈ Ioo (1 / 2 - η) (1 / 2 + η)})
      (isOpen_Ioo.preimage continuous_snd) ?_ (fun q hq => hq.2) fun _ _ => rfl
    · rw [(hcol t ht).2 i u]
      exact wedge_collarCoframe_pos (A₁.deriv_ne_zero i u)
    · ext p
      exact and_congr_left fun hp => ((hcol p.2 hp).1 p.1).symm
  have hs' : s ∈ Ioo (s - Real.pi) (s + Real.pi) := by constructor <;> linarith [Real.pi_pos]
  have hnear : ∀ {ψ : ℝ × ℝ → R3 × ℝ} {r : ℝ × ℝ}, DifferentiableAt ℝ ψ r →
      (ψ r).2 ∈ Ioo (1 / 2 - η) (1 / 2 + η) → (fun w => P (ψ w)) =ᶠ[𝓝 r]
        fun w => bicollar W₁ W₂ j₁ j₂ (2 * (ψ w).2 + -1, h (ψ w).1) := fun hψ hr => by
    filter_upwards [hψ.continuousAt.snd.preimage_mem_nhds (isOpen_Ioo.mem_nhds hr)] with w hw
      using hP _ _ hw
  -- the direction of the link
  set ℓ : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) h (A₁ i s) (deriv (A₁ i) s)
  obtain ⟨β, hβ, hβw⟩ : ∃ β : ℝ, 0 < β ∧ ℓ = β • w := by
    obtain ⟨t, ht0, ht1⟩ : ∃ t : ℝ, 1 / 2 < t ∧ t < 1 / 2 + η / 2 :=
      ⟨1 / 2 + η / 4, by linarith, by linarith⟩
    have ht : t ∈ Ioo (1 / 2 - η) (1 / 2 + η) := ⟨by linarith, by linarith⟩
    have hfr := hup _ ξ hξ (s, t) ⟨hs', ht⟩ ⟨ht0, show t < 1 by linarith⟩
    have hξd := hξ.differentiableAt (q := (s, t)) ⟨hs', ht⟩
    rw [mk_mfderiv_middle hj hh hξd (hnear hξd ht) rfl (A₁.fderiv_cylinderMap_snd i (s, t)),
      mk_mfderiv_middle hj hh hξd (hnear hξd ht) rfl (A₁.fderiv_cylinderMap_fst i (s, t))] at hfr
    obtain ⟨a, b, c, d, hdet, h₁, h₂⟩ :=
      exists_eq_of_mem_frames C (hw (2 * t + -1) ⟨by linarith, by linarith⟩) hfr
    let D : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] E₄ :=
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) (bicollar W₁ W₂ j₁ j₂) (2 * t + -1, h (A₁ i s))
    have hD : Injective D := injective_mfderiv_bicollar hj (by linarith) _
    have hlin : ∀ x y : ℝ, x • D (1, 0) + y • D (0, w) = D (x, y • w) := fun x y => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    have e₁ := hD (h₁.trans (hlin a c))
    have e₂ := hD (h₂.trans (hlin b d))
    have ha : 2 * 1 = a := congrArg Prod.fst e₁
    have hb : 2 * 0 = b := congrArg Prod.fst e₂
    refine ⟨d, ?_, congrArg Prod.snd e₂⟩
    rw [← ha, ← hb] at hdet
    linarith
  -- the chart against the cylinder
  have hr : ((s, 1 / 2) : ℝ × ℝ) ∈
      Ioo (s - Real.pi) (s + Real.pi) ×ˢ Ioo (1 / 2 - η) (1 / 2 + η) := ⟨hs', hI⟩
  have hp : φ v = (A₁ i s, 1 / 2) := Prod.ext hs.symm hvt
  obtain ⟨a, b, c, d, hdet, h₁, h₂⟩ := hφ.exists_fderiv_eq hξ hv hr hp
  rw [A₁.fderiv_cylinderMap_fst, A₁.fderiv_cylinderMap_snd, Prod.smul_mk, Prod.smul_mk,
    Prod.mk_add_mk, smul_zero, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at h₁ h₂
  have hφd := hφ.differentiableAt hv
  rw [mk_mfderiv_middle hj hh hφd (hnear hφd (hvt ▸ hI)) hp h₁,
    mk_mfderiv_middle hj hh hφd (hnear hφd (hvt ▸ hI)) hp h₂]
  let D : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] E₄ :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) (bicollar W₁ W₂ j₁ j₂) (0, h (A₁ i s))
  have hlin : ∀ x y : ℝ, D (2 * y, mfderiv (𝓡 3) (𝓡 3) h (A₁ i s) (x • deriv (A₁ i) s)) =
      (2 * y) • D (1, 0) + (x * β) • D (0, w) := fun x y => by
    rw [← map_smul, ← map_smul, ← map_add]
    refine congrArg D (Prod.ext (by simp) ((map_smul _ x _).trans ?_))
    show x • ℓ = _
    simp [hβw, smul_smul]
  rw [show (2 : ℝ) * (1 / 2) + -1 = 0 by norm_num]
  have hpos : 0 < 2 * d * (a * β) - 2 * c * (b * β) := by nlinarith
  refine mem_of_eq_of_mem ?_ (mem_frames_of_det_pos C (hw 0 ⟨le_rfl, hη⟩) hpos)
  exact Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (hlin b d)))
    (Bundle.TotalSpace.ext rfl (heq_of_eq (hlin a c)))

/-- **The stack of two readings reads the glued surface** in glued coordinates.  The surfaces of the
two bordisms are the product over one link `K` near the middle sphere. -/
theorem isReadIn_stack (hj : IsGluing W₁ W₂ V j₁ j₂) {f : S₃ → L.carrier} {g : S₃ → M.carrier}
    {k : S₃ → N.carrier} {Θ₁ : S₃ × ℝ → W₁.carrier} {Θ₂ : S₃ × ℝ → W₂.carrier}
    (h₁ : IsSlabChart W₁ f g Θ₁) (h₁' : IsCollaredChart W₁ f g Θ₁) (h₂ : IsSlabChart W₂ g k Θ₂)
    (h₂' : IsCollaredChart W₂ g k Θ₂) {C₁ : OrientedSurface (𝓡∂ 4) W₁.carrier}
    {C₂ : OrientedSurface (𝓡∂ 4) W₂.carrier} {C : OrientedSurface (𝓡∂ 4) V.carrier}
    (hcar : C.carrier = j₁ '' C₁.carrier ∪ j₂ '' C₂.carrier)
    (hfr : C.frames =
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) j₁) (tangentMap (𝓡∂ 4) (𝓡∂ 4) j₁) '' C₁.frames ∪
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) j₂) (tangentMap (𝓡∂ 4) (𝓡∂ 4) j₂) '' C₂.frames)
    {K : Lasagna.OrientedFramedLink (𝓡 3) M.carrier}
    (hK₁ : ∀ y, W₁.outCollar (halfLineMk 0, y) ∈ C₁.carrier ↔ y ∈ K.carrier)
    (hK₂ : ∃ ε : ℝ, 0 < ε ∧ ∀ t : EuclideanHalfSpace 1, t.1 0 < ε →
      (∀ y, W₂.inCollar (t, y) ∈ C₂.carrier ↔ y ∈ K.carrier) ∧ ∀ v ∈ K.tangents,
        (tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) W₂.inCollar
            ⟨(t, v.proj), (EuclideanSpace.single (0 : Fin 1) 1, (0 : EuclideanSpace ℝ (Fin 3)))⟩,
          tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) W₂.inCollar
            ⟨(t, v.proj), ((0 : EuclideanSpace ℝ (Fin 1)), v.2)⟩) ∈ C₂.frames)
    {q : S₃} {τ : R3 → S₃} (hτ : IsSphereChart q τ) {n₀ n₁ n₂ : ℕ} {A₀ : Knot.Link (𝓡 3) R3 n₀}
    {A₁ : Knot.Link (𝓡 3) R3 n₁} {A₂ : Knot.Link (𝓡 3) R3 n₂} {S : LinkCobordism A₀ A₁}
    {T : LinkCobordism A₁ A₂} (hS : IsReadIn C₁ Θ₁ τ S) (hT : IsReadIn C₂ Θ₂ τ T) :
    IsReadIn C (gluedChart (j₁ ∘ Θ₁) (j₂ ∘ Θ₂)) τ (S.stack T) := by
  set G := gluedChart (j₁ ∘ Θ₁) (j₂ ∘ Θ₂)
  obtain ⟨δ, hδ, hK₂⟩ := hK₂
  have hseam : ∀ y, W₂.inCollar (halfLineMk 0, y) ∈ C₂.carrier ↔ y ∈ K.carrier :=
    (hK₂ _ (by simpa [halfLineMk] using hδ)).1
  have hlow : ∀ p, ∀ t ≤ (1 / 2 : ℝ), G (p, t) = j₁ (Θ₁ (p, 2 * t + 0)) := fun p t ht =>
    gluedChart_lower _ _ ht
  have hup : ∀ p, ∀ t ≥ (1 / 2 : ℝ), G (p, t) = j₂ (Θ₂ (p, 2 * t + -1)) := fun p t ht =>
    gluedChart_upper (h₁.agree hj h₂) ht
  have hupper : ∀ U φ, IsPositiveChart (S.stack T).carrier (S.stack T).coframe U φ → ∀ v ∈ U,
      (φ v).2 ∈ Ioo (1 / 2 : ℝ) 1 →
      ((⟨G (τ (φ v).1, (φ v).2),
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (fun w => G (τ (φ w).1, (φ w).2)) v ((0, 1) : ℝ × ℝ)⟩,
        ⟨G (τ (φ v).1, (φ v).2),
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (fun w => G (τ (φ w).1, (φ w).2)) v ((1, 0) : ℝ × ℝ)⟩) :
          TangentBundle (𝓡∂ 4) V.carrier × TangentBundle (𝓡∂ 4) V.carrier) ∈ C.frames :=
    fun U φ hφ v hv hvt => hfr.ge (Or.inr (hT.mem_frames_of_piece h₂.contMDiffOn hτ
      ((LinkCobordism.stack_isPieceOn_right S T).mono
        fun t (ht : t ∈ Ioo (1 / 2 : ℝ) 1) => ht.1.le) isOpen_Ioo two_pos
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) hj.contMDiff_right
      (fun p t ht => hup p t ht.1.le) hφ hv hvt))
  refine ⟨fun x t ht => ?_, fun U φ hφ v hv hvt => ?_⟩
  · rcases le_total t (1 / 2) with h | h
    · rw [(LinkCobordism.stack_isPieceOn_left S T t h x).1,
        hS.mem_iff _ _ ⟨by linarith [ht.1], by linarith⟩, hlow _ _ h, hcar]
      refine ⟨fun hw => Or.inl (mem_image_of_mem j₁ hw), ?_⟩
      rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
      · exact hj.injective_left he ▸ hw
      · obtain ⟨y, hy, rfl⟩ := (hj.eq_iff _ _).1 he.symm
        rw [hy, hK₁, ← hseam]
        exact hw
    · rw [(LinkCobordism.stack_isPieceOn_right S T t h x).1,
        hT.mem_iff _ _ ⟨by linarith, by linarith [ht.2]⟩, hup _ _ h, hcar]
      refine ⟨fun hw => Or.inr (mem_image_of_mem j₂ hw), ?_⟩
      rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
      · obtain ⟨y, rfl, hy⟩ := (hj.eq_iff _ _).1 he
        rw [hy, hseam, ← hK₁]
        exact hw
      · exact hj.injective_right he ▸ hw
  · rcases lt_trichotomy (φ v).2 (1 / 2) with h | h | h
    · exact hfr.ge (Or.inl (hS.mem_frames_of_piece h₁.contMDiffOn hτ
        ((LinkCobordism.stack_isPieceOn_left S T).mono
          fun t (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) => ht.2.le) isOpen_Ioo two_pos
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) hj.contMDiff_left
        (fun p t ht => hlow p t ht.2.le) hφ hv ⟨hvt.1, h⟩))
    · obtain ⟨η₁, hη₁, hB⟩ := h₁.exists_eq_bicollar hj h₁' h₂ h₂'
      obtain ⟨η₂, hη₂, hcol⟩ := exists_isCollarOn_stack_middle S T
      obtain ⟨η₃, hη₃, hbot⟩ := T.bottom'
      obtain ⟨η, hη, hm₁, hm₂, hm, hm'⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ δ ∧ η ≤ 1 / 2 :=
        ⟨min (min η₁ η₂) (min δ (1 / 2)), by positivity, by simp, by simp, by simp, by simp⟩
      refine mem_frames_of_middle hj (h := fun x => g (τ x)) (P := fun w => G (τ w.1, w.2))
        (h₁.contMDiff_top.comp hτ.1) hη hm'
        (hcol.mono (Ioo_subset_Ioo (by linarith) (by linarith)))
        (fun x t ht => hB _ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩) (fun i s => ?_) hupper hφ
        hv h
      have hmem : g (τ (A₁ i s)) ∈ K.carrier := by
        rw [← hseam, ← h₂.bottom, ← hT.mem_iff _ _ ⟨le_rfl, zero_le_one⟩, (hbot 0 hη₃).1]
        exact mem_iUnion.2 ⟨i, s, rfl⟩
      obtain ⟨v, hvK, he⟩ := hmem
      refine ⟨v.2, fun t ht => he ▸ ?_⟩
      obtain ⟨t, rfl⟩ : ∃ t', halfLineCoord t' = t :=
        ⟨halfLineMk t, halfLineCoord_mk_of_nonneg ht.1⟩
      have e₁ := tangentMap_bicollar hj t v.proj (EuclideanSpace.single 0 1) 0
      have e₂ := tangentMap_bicollar hj t v.proj 0 v.2
      rw [PiLp.single_apply, if_pos rfl] at e₁
      rw [PiLp.zero_apply] at e₂
      exact mem_of_eq_of_mem (Prod.ext e₁.symm e₂.symm)
        (hfr.ge (Or.inr (mem_image_of_mem _ ((hK₂ t (ht.2.trans_le hm)).2 v hvK))))
    · exact hupper U φ hφ v hv ⟨h, hvt.2⟩

end FurtherTheorems.LinksInSpheres

end
