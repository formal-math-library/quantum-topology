/-
Shells over link cobordisms with a given nowhere tangent field.
-/
import Canon.Lemmas.FoamCategories.Lasagna.RadialShells
import Canon.Lemmas.Knot.Cobordism.SurfaceAtlas
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.SurfaceTangent
import Canon.Lemmas.Lasagna.Twist.Shells.Collar
import Canon.Lemmas.Lasagna.Twist.Shells.Ends

/-!
# Shells over framed link cobordisms

A link cobordism with a smooth field that is nowhere tangent to it and is horizontal at the two
ends is put in the shell `1/2 ≤ ‖v‖ ≤ 1` of the ball by `Lasagna.radialPoint` as a diagram: its
surface is the smooth surface with boundary of the cobordism, oriented against the coframe, so
that (outward, direction of the links) is positive at both ends, and framed by the field.

## Main results

* `Lasagna.exists_isShellOver_of_field`: the diagram.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Space times time. -/
private abbrev E31 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- A smooth map with a smooth field of vectors along it is smooth in the tangent bundle. -/
theorem contMDiff_vectorAlong {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] {f u : F → E4} (hf : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ f)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ u) :
    ContMDiff (𝓡∂ 2) (𝓡 4).tangent ∞ fun s => (⟨f s, u s⟩ : TangentBundle (𝓡 4) E4) := fun s => by
  rw [Bundle.contMDiffAt_totalSpace]
  exact ⟨hf s, (hu s).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)⟩

/-- The vector of `ℝ⁴` of the image of a vector of space. -/
theorem sphereVec_tangentMap_stereoInv (x w : EuclideanSpace ℝ (Fin 3)) :
    sphereVec (tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨x, w⟩) =
      fderiv ℝ (fun y => (Knot.stereoInv y : E4)) x w := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 4) x
    ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp) :
      MDifferentiableAt (𝓡 3) (𝓡 4) (Subtype.val : sphere (0 : E4) 1 → E4) (Knot.stereoInv x))
    (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h w).symm

variable {m m' : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'}

section Tangent

variable {S : Knot.LinkCobordism L L'} [ChartedSpace (EuclideanHalfSpace 2) S.surface]
  [IsManifold (𝓡∂ 2) ∞ S.surface]

omit [IsManifold (𝓡∂ 2) ∞ S.surface] in
/-- **The basis at a level** at which the cobordism is a cylinder over a link: (outward, the
velocity of the link), a basis with negative exterior product. -/
theorem exists_end_basis
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E31) ∞ (Subtype.val : S.surface → E31))
    (hinj : ∀ x : S.surface,
      Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) x))
    {k : ℕ} {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {τ : ℝ}
    (hco : ∀ i t, S.coframe (M i t, τ) = Knot.collarCoframe (deriv (M i) t))
    (hev : ∀ᶠ t in 𝓝 τ, ∀ x ∈ M.carrier, (x, t) ∈ S.carrier) {i : Fin k} {t a : ℝ} (ha : 0 < a)
    {x : S.surface} (hx : (x : E31) = (M i t, τ)) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) x),
      Knot.wedge (S.coframe x)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) x (b 0))
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) x (b 1)) < 0 ∧
      fderiv ℝ radialPoint (x : E31)
          ((mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) x :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] E31) (b 0)) = (Knot.stereoInv (M i t) : E4) ∧
      fderiv ℝ radialPoint (x : E31)
          ((mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) x :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] E31) (b 1)) = ((1 + τ) / 2) • sphereVec
        ⟨M.toSphere i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.toSphere i) t (1 : ℝ)⟩ := by
  obtain ⟨dv, hdv⟩ : ∃ dv : EuclideanSpace ℝ (Fin 2) →L[ℝ] E31,
      dv = mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) x := ⟨_, rfl⟩
  have hΦ : ∀ v, ∃ w, dv w = fderiv ℝ (fun q : ℝ × ℝ => (M i q.1, q.2)) (t, τ) v :=
    hdv ▸ mem_range_mfderiv_val hι hinj ((M.contDiff_cylinderMap i).differentiable (by simp) _)
      (((continuous_snd.tendsto (t, τ)).eventually hev).mono fun q hq =>
        hq _ (mem_iUnion.2 ⟨i, q.1, rfl⟩)) hx.symm
  obtain ⟨w₀, hw₀⟩ := hΦ ((2 : ℝ) • (0, 1))
  obtain ⟨w₁, hw₁⟩ := hΦ (a • (1, 0))
  rw [map_smul, M.fderiv_cylinderMap_snd, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one] at hw₀
  rw [map_smul, M.fderiv_cylinderMap_fst, Prod.smul_mk, smul_zero] at hw₁
  have hv : deriv (M i) t ≠ 0 := M.deriv_ne_zero i t
  have hli : LinearIndependent ℝ (![w₀, w₁] : Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
    rw [LinearIndependent.pair_iff]
    intro c d hcd
    have h := congrArg dv hcd
    rw [map_add, map_smul, map_smul, hw₀, hw₁, map_zero] at h
    simp [Prod.ext_iff, hv, ha.ne'] at h
    exact h.symm
  let b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb0 : b 0 = w₀ := by simp [b]
  have hb1 : b 1 = w₁ := by simp [b]
  have key : Knot.wedge (S.coframe (x : E31)) (dv (b 0)) (dv (b 1)) < 0 ∧
      fderiv ℝ radialPoint (x : E31) (dv (b 0)) = (Knot.stereoInv (M i t) : E4) ∧
      fderiv ℝ radialPoint (x : E31) (dv (b 1)) = ((1 + τ) / 2) • sphereVec
        ⟨M.toSphere i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.toSphere i) t (1 : ℝ)⟩ := by
    rw [hb0, hb1, hw₀, hw₁, hx, hco, FoamCat.RadialShells.fderiv_radialPoint,
      FoamCat.RadialShells.fderiv_radialPoint, FoamCat.RadialShells.sphereVec_toSphere]
    refine ⟨?_, by simp, by simp⟩
    simp [Knot.wedge, Knot.collarCoframe]
    positivity
  subst hdv
  exact ⟨b, key⟩

end Tangent

/-- The links at the two levels of a shell. -/
theorem radialPoint_mem_iff {S : Knot.LinkCobordism L L'} {p : sphere (0 : E4) 1} :
    ((1 / 2 : ℝ) • (p : E4) ∈ radialPoint '' S.surface ↔ p ∈ Knot.stereoInv '' L.carrier) ∧
      ((1 : ℝ) • (p : E4) ∈ radialPoint '' S.surface ↔ p ∈ Knot.stereoInv '' L'.carrier) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨⟨x, τ⟩, hq, he⟩
    obtain ⟨e₁, e₂⟩ := eq_of_radialPoint_eq_smul (by linarith [hq.2.1]) (by norm_num) he
    obtain rfl : τ = 0 := by norm_num at e₁; exact e₁
    exact ⟨x, mem_surface_levels.1.1 hq, e₂⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, 0), mem_surface_levels.1.2 hx, by simp [radialPoint]⟩
  · rintro ⟨⟨x, τ⟩, hq, he⟩
    obtain ⟨e₁, e₂⟩ := eq_of_radialPoint_eq_smul (by linarith [hq.2.1]) one_pos he
    obtain rfl : τ = 1 := by norm_num at e₁; exact e₁
    exact ⟨x, mem_surface_levels.2.1 hq, e₂⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, 1), mem_surface_levels.2.2 hx, by simp [radialPoint]⟩

/-- The points of a link seen in the sphere. -/
theorem carrier_eq_of_tangents {K : SphereLink}
    (hK : K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨L.toSphere i t,
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩}) :
    K.carrier = Knot.stereoInv '' L.carrier := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [hK] at hv
    obtain ⟨i, t, a, -, rfl⟩ := hv
    exact ⟨L i t, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    refine ⟨⟨L.toSphere i t, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩, ?_, rfl⟩
    rw [hK]
    exact ⟨i, t, 1, one_pos, rfl⟩

/-- **A shell with a given framing.**  A cobordism with a field that is smooth near its surface,
nowhere tangent to it and at the two ends horizontal and the framing of the links `K` and `K'`
gives a diagram from `K` to `K'` which is a shell over it. -/
theorem exists_isShellOver_of_field (S : Knot.LinkCobordism L L') {K K' : SphereLink}
    (hK : K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨L.toSphere i t,
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩})
    (hK' : K'.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨L'.toSphere i t,
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L'.toSphere i) t (1 : ℝ)⟩})
    {ν : E31 → E31} {O : Set E31} (hO : IsOpen O) (hSO : S.surface ⊆ O)
    (hν : ContDiffOn ℝ ∞ ν O)
    (hνt : ∀ V χ, Knot.IsPositiveChart S.carrier S.coframe V χ → ∀ q ∈ V, χ q ∈ S.surface →
      ν (χ q) ∉ LinearMap.range (fderiv ℝ χ q : ℝ × ℝ →ₗ[ℝ] E31))
    (hn : ∀ v ∈ K.framing, ∃ x ∈ L.carrier, (ν (x, 0)).2 = 0 ∧
      v = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨x, (ν (x, 0)).1⟩)
    (hn' : ∀ v ∈ K'.framing, ∃ x ∈ L'.carrier, (ν (x, 1)).2 = 0 ∧
      v = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨x, (ν (x, 1)).1⟩) :
    ∃ E : Diagram (fun _ : Unit => K) K', E.IsShellOver S := by
  obtain ⟨cs, hman, hsd, hinj, hbd⟩ := S.exists_chartedSpace
  let _ := cs
  have := hman
  have hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E31) ∞ (Subtype.val : S.surface → E31) := hsd.contMDiff
  obtain ⟨o, ho⟩ := Knot.exists_orientation_of_wedge_neg (S := S.carrier) (c := S.coframe)
    (F := S.surface) (fun _ hy => hy.1) hι hinj fun x => S.exists_chart' x.1 x.2.1
  have : CompactSpace S.surface := isCompact_iff_compactSpace.1 S.isCompact'
  have hgt : ∀ q ∈ S.surface, -1 < q.2 := fun q hq => by linarith [hq.2.1]
  let dv : ∀ x : S.surface, EuclideanSpace ℝ (Fin 2) →L[ℝ] E31 := fun x =>
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) x
  let ι : S.surface → E4 := fun s => radialPoint s
  let u : S.surface → E4 := fun s => fderiv ℝ radialPoint (s : E31) (ν s)
  have hιs : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ ι := contDiff_radialPoint.contMDiff.comp hι
  have hdι : ∀ (s : S.surface) (w : EuclideanSpace ℝ (Fin 2)),
      (mfderiv (𝓡∂ 2) (𝓡 4) ι s : EuclideanSpace ℝ (Fin 2) →L[ℝ] E4) w =
        fderiv ℝ radialPoint (s : E31) (dv s w) := fun s w => by
    have h := mfderiv_comp_apply s
      ((contDiff_radialPoint.differentiable (by simp) (s : E31)).mdifferentiableAt)
      ((hι s).mdifferentiableAt (by simp)) w
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hDi : ∀ s : S.surface, Injective (fderiv ℝ radialPoint (s : E31)) := fun s =>
    injective_fderiv_radialPoint (hgt _ s.2)
  have hνs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E31) ∞ fun s : S.surface => ν s := fun s =>
    (((hν.contDiffAt (hO.mem_nhds (hSO s.2))).contMDiffAt).comp s (hι s) :)
  have hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ u :=
    ((contDiff_radialPoint.fderiv_right (m := ∞) (by simp)).contMDiff.comp hι).clm_apply hνs
  -- the field is nowhere tangent
  have hne : ∀ (s : S.surface) (w : EuclideanSpace ℝ (Fin 2)), ν s ≠ dv s w := by
    intro s w h
    obtain ⟨V, χ, hχ, r, hr, hrs⟩ := S.exists_chart' s.1 s.2.1
    obtain ⟨g, hg⟩ := hχ.exists_coordinate (F := S.surface) (fun _ hy => hy.1) hι ⟨r, hr, hrs⟩
    obtain ⟨hgs, hgV, hgχ⟩ := hg.self_of_nhds
    refine hνt V χ hχ _ hgV (hgχ ▸ s.2) ?_
    rw [← hgχ, h, show dv s w = _ from Knot.mfderiv_val_eq_of_coordinate
      (hgs.mdifferentiableAt (by simp)) (hχ.differentiableAt hgV) (hg.mono fun y hy => hy.2.2) w]
    exact LinearMap.mem_range_self _ _
  let T : Surface (𝓡 4) E4 :=
    { carrier := range ι
      boundary := ι '' (𝓡∂ 2).boundary S.surface
      frames := {p | ∃ (s : S.surface) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun s) ∧
        p = (⟨ι s, mfderiv (𝓡∂ 2) (𝓡 4) ι s (b 0)⟩, ⟨ι s, mfderiv (𝓡∂ 2) (𝓡 4) ι s (b 1)⟩)}
      normal := range fun s => (⟨ι s, u s⟩ : TangentBundle (𝓡 4) E4)
      exists_parametrization' := ⟨S.surface, _, inferInstance, inferInstance, cs, hman, o, ι, _,
        hιs, fun s s' h => Subtype.ext (injOn_radialPoint (hgt _ s.2) (hgt _ s'.2) h),
        fun s w w' h => hinj s (hDi s (((hdι s w).symm.trans h).trans (hdι s w'))),
        contMDiff_vectorAlong hιs hus, fun _ => rfl, fun s w h => hne s w (hDi s
          ((eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2).trans (hdι s w))),
        rfl, rfl, rfl, rfl⟩ }
  have hcar : T.carrier = radialPoint '' S.surface := (range_comp' _ _).trans (by simp)
  -- the bases at the ends
  have hframe : ∀ {k : ℕ} {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {τ : ℝ}
      (_ : ∀ x, (x, τ) ∈ S.surface ↔ x ∈ M.carrier)
      (_ : ∀ i t, S.coframe (M i t, τ) = Knot.collarCoframe (deriv (M i) t))
      (_ : ∀ᶠ t in 𝓝 τ, ∀ x ∈ M.carrier, (x, t) ∈ S.carrier) {ρ : ℝ} (_ : (1 + τ) / 2 = ρ)
      (i : Fin k) (t a : ℝ), 0 < a →
      ((⟨ρ • (Knot.stereoInv (M i t) : E4), (Knot.stereoInv (M i t) : E4)⟩ :
          TangentBundle (𝓡 4) E4),
        (⟨ρ • (Knot.stereoInv (M i t) : E4), ρ • sphereVec ⟨M.toSphere i t,
          a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.toSphere i) t (1 : ℝ)⟩⟩ :
          TangentBundle (𝓡 4) E4)) ∈ T.frames := by
    intro k M τ hmem hco hev ρ hρ i t a ha
    subst hρ
    let x : S.surface := ⟨(M i t, τ), (hmem _).2 (mem_iUnion.2 ⟨i, t, rfl⟩)⟩
    obtain ⟨b, hw, h0, h1⟩ := exists_end_basis hι hinj hco hev ha (x := x) rfl
    refine ⟨x, b, (ho x b).2 hw, Prod.ext ?_ ?_⟩ <;> refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    · exact ((hdι x (b 0)).trans h0).symm
    · exact ((hdι x (b 1)).trans h1).symm
  -- the vectors at the ends
  have hfield : ∀ {x : EuclideanSpace ℝ (Fin 3)} {τ : ℝ}, (x, τ) ∈ S.surface →
      (ν (x, τ)).2 = 0 → ∀ {ρ : ℝ}, (1 + τ) / 2 = ρ →
      (⟨ρ • (Knot.stereoInv x : E4), ρ • sphereVec
        (tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨x, (ν (x, τ)).1⟩)⟩ :
          TangentBundle (𝓡 4) E4) ∈ T.normal := fun {x τ} hx h0 {ρ} hρ => by
    subst hρ
    refine ⟨⟨_, hx⟩, Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
    show fderiv ℝ radialPoint (x, τ) (ν (x, τ)) = _
    rw [sphereVec_tangentMap_stereoInv, ← Prod.mk.eta (p := ν (x, τ)), h0,
      FoamCat.RadialShells.fderiv_radialPoint]
    simp
  have hKc := carrier_eq_of_tangents hK
  have hKc' := carrier_eq_of_tangents hK'
  obtain ⟨ε, hε, hbot⟩ := S.bottom'
  obtain ⟨η, hη, htop⟩ := S.top'
  have hcr : T.Crosses (Ball.affine 0 (1 / 2) (by norm_num)) K :=
    Surface.crosses_centred (by norm_num)
      (fun p => by rw [hcar, hKc]; exact radialPoint_mem_iff.1)
      (fun v hv => by
        rw [hK] at hv
        obtain ⟨i, t, a, ha, rfl⟩ := hv
        have h := hframe (fun x => mem_surface_levels.1) (fun j s => (hbot 0 hε).2 j s)
          ((eventually_lt_nhds hε).mono fun t ht x hx => ((hbot t ht).1 x).2 hx)
          (ρ := 1 / 2) (by norm_num) i t a ha
        exact h)
      (fun v hv => by
        obtain ⟨x, hx, h0, rfl⟩ := hn v hv
        exact hfield (mem_surface_levels.1.2 hx) h0 (by norm_num))
  have hcr' : T.Crosses (Ball.affine 0 1 one_pos) K' :=
    Surface.crosses_centred one_pos
      (fun p => by rw [hcar, hKc']; exact radialPoint_mem_iff.2)
      (fun v hv => by
        rw [hK'] at hv
        obtain ⟨i, t, a, ha, rfl⟩ := hv
        have h := hframe (fun x => mem_surface_levels.2) (fun j s => (htop 1 (by linarith)).2 j s)
          ((eventually_gt_nhds (show 1 - η < (1 : ℝ) by linarith)).mono
            fun t ht x hx => ((htop t ht).1 x).2 hx) (ρ := 1) (by norm_num) i t a ha
        exact h)
      (fun v hv => by
        obtain ⟨x, hx, h0, rfl⟩ := hn' v hv
        exact hfield (mem_surface_levels.2.2 hx) h0 (by norm_num))
  have hstd : Ball.affine 0 1 one_pos = Ball.standard := by
    simp only [Ball.affine, Ball.standard, Ball.mk.injEq]
    funext p
    simp
  have hb : ∀ p : E4, (Ball.affine 0 (1 / 2) (by norm_num)).toFun p = (1 / 2 : ℝ) • p :=
    fun p => zero_add _
  refine ⟨{
    ball := fun _ => Ball.affine 0 (1 / 2) (by norm_num)
    surface := T
    disjoint' := fun i j h => absurd (Subsingleton.elim i j) h
    inter_image' := fun _ => Subset.antisymm ?_ fun x hx => ?_
    crosses' := fun _ => hcr
    image_subset' := fun _ => ?_
    carrier_subset' := ?_
    crosses_standard' := hstd ▸ hcr'
    boundary_eq' := ?_ }, fun p _ => hb p, hcar⟩
  · rintro x ⟨hx, p, hp, rfl⟩
    rw [hcar] at hx
    obtain ⟨q, hq, he⟩ := hx
    have hn := congrArg norm he
    rw [hb, norm_radialPoint (hgt q hq).le, norm_smul, Real.norm_of_nonneg (by norm_num)] at hn
    have hp1 : ‖p‖ = 1 := by
      have := mem_closedBall_zero_iff.1 hp
      nlinarith [hq.2.1]
    refine ⟨⟨p, mem_sphere_zero_iff_norm.2 hp1⟩, ?_, rfl⟩
    rw [hKc, ← radialPoint_mem_iff.1]
    exact ⟨q, hq, he.trans (hb p)⟩
  · rw [← hcr.1] at hx
    exact ⟨hx.1, image_mono sphere_subset_closedBall
      (by obtain ⟨p, rfl⟩ := hx.2; exact ⟨p, p.2, rfl⟩)⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [hb, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_closedBall_zero_iff.1 hp]
  · rw [hcar]
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_closedBall_zero_iff, norm_radialPoint (hgt q hq).le]
    linarith [hq.2.2]
  · rw [iUnion_const, hKc, hKc', image_image, image_image]
    show ι '' (𝓡∂ 2).boundary S.surface = _
    rw [hbd]
    ext y
    constructor
    · rintro ⟨⟨⟨x, τ⟩, hq⟩, hl, rfl⟩
      rcases hl with hl | hl <;> obtain rfl : τ = _ := hl
      · exact .inr ⟨x, mem_surface_levels.1.1 hq,
          by simp [ι, radialPoint, Ball.sphereMap, Ball.affine]⟩
      · exact .inl ⟨x, mem_surface_levels.2.1 hq,
          by simp [ι, radialPoint, Ball.sphereMap, Ball.standard]⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨⟨(x, 1), mem_surface_levels.2.2 hx⟩, .inr rfl,
          by simp [ι, radialPoint, Ball.sphereMap, Ball.standard]⟩
      · exact ⟨⟨(x, 0), mem_surface_levels.1.2 hx⟩, .inl rfl,
          by simp [ι, radialPoint, Ball.sphereMap, Ball.affine]⟩

end Lasagna

end
