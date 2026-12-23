/-
The slice of a neck round changes of a crossing, with its bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.ConeCollar
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.OneForm
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Double
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.ChangeBundle
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CollarBundle
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.InCube
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusOrientation
import Canon.Lemmas.FurtherProofs.SplitCircles.CircleSphere

/-!
# The slice of a neck

A neck in the place of the changes of a crossing has a collar.  It is the product of a line and an
orbifold with a bundle over split circles, which is the bundle of the changes near the neck.

## Main result

* `FurtherProofs.SingularCube.IsHostChange.exists_sliceDatum`
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter Function Manifold Metric Set
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace SkeinTriangle SplitCircles

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A collar keeps one of the orientations of the slice. -/
private theorem exists_orientation (o' : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))
    {c : ℝ × CircleSphere → ℝ × (Circle × ℂ)} (hc : ∀ p ∈ Ioo (-1 : ℝ) 1 ×ˢ univ,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞ c p) :
    ∃ o : Manifold.Orientation (𝓡 3) CircleSphere, ∀ p ∈ Ioo (-1 : ℝ) 1 ×ˢ univ,
      (realLine.prod o).PreservesAt (realLine.prod o') c p := by
  let o := torusOrientation
  rcases (realLine.prod o).forall_preservesAt_or_forall_neg (realLine.prod o') (n := ∞) (by simp)
    (isPreconnected_Ioo.prod isPreconnected_univ) hc with h | h
  · exact ⟨o, h⟩
  · refine ⟨-o, fun p hp => ?_⟩
    rw [Manifold.Orientation.prod_neg]
    have h1 := (h p hp).neg_neg
    rwa [Manifold.Orientation.neg_neg] at h1

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T}
  {S : InstantonKnot.MetricFrame (𝓡 3) Y 3} {C : ConeStructure (𝓡 3) Y} {q : X ≃ₜ Y} {ε m K : ℝ}
  {Ψ : Circle × ℂ → Y} {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {G : QuaternionBundle R}
  {a b : ℝ} {θ : ℝ × Y → ℝ}

/-- The time which depends on the place. -/
private def timeMap (Ψ : Circle × ℂ → Y) (θ : ℝ × Y → ℝ) (x : ℝ × (Circle × ℂ)) :
    ℝ × (Circle × ℂ) :=
  (θ (x.1, Ψ x.2), x.2)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] in
private theorem isLocalDiffeomorph_timeMap (hΨ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ)
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ θ)
    (hθ' : ∀ t y, 0 < deriv (fun t => θ (t, y)) t) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞
      (timeMap Ψ θ) :=
  isLocalDiffeomorph_prodMk_snd (θ := fun x => θ (x.1, Ψ x.2))
    (hθ.comp (contMDiff_fst.prodMk (hΨ.comp contMDiff_snd))) fun t y => (hθ' t (Ψ y)).ne'

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  [SigmaCompactSpace Y] [TopologicalSpace Y] in
private theorem injective_timeMap (hθ' : ∀ t y, 0 < deriv (fun t => θ (t, y)) t) :
    Injective (timeMap Ψ θ) := fun x y h => by
  have h1 : x.2 = y.2 := (Prod.ext_iff.1 h).2
  have h2 : θ (x.1, Ψ x.2) = θ (y.1, Ψ y.2) := (Prod.ext_iff.1 h).1
  rw [h1] at h2
  exact Prod.ext ((strictMono_of_deriv_pos fun t => hθ' t (Ψ y.2)).injective h2) h1

/-- The middle of the collar meets the core of the solid torus at the poles. -/
private theorem snd_eq_zero {j : Circle × S2 → ℝ × (Circle × ℂ)} {f : ℝ × (Circle × ℂ) → ℝ}
    {c : ℝ × (Circle × S2) → ℝ × (Circle × ℂ)} (h : IsNeckCollar ε j f c) (hj : IsNeckMap K ε j f)
    {u : Circle × S2} (hu : |u.2.1 0| = 1) : (c (0, u)).2.2 = 0 := by
  have h0 := EuclideanSpace.real_norm_sq_eq u.2.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three, ← sq_abs (u.2.1 0), hu] at h0
  have h1 : u.2.1 1 = 0 := by nlinarith [sq_nonneg (u.2.1 1), sq_nonneg (u.2.1 2)]
  have h2 : u.2.1 2 = 0 := by nlinarith [sq_nonneg (u.2.1 1), sq_nonneg (u.2.1 2)]
  have h3 : (⟨(poleTurn u).2.1 1, (poleTurn u).2.1 2⟩ : ℂ) = 0 := by
    rw [(poleTurn_apply u).2]
    refine Complex.ext ?_ ?_ <;> simp [h1, h2]
  rw [h.apply_zero u fun x hx => ?_]
  · obtain ⟨-, -, r, -, h4, -⟩ := hj.apply (poleTurn u)
    rw [h4, h3, mul_zero]
  · obtain ⟨-, -, r, hr, h4⟩ := hx
    rw [h3, eq_comm, neg_eq_zero, mul_eq_zero, Complex.ofReal_eq_zero] at h4
    exact (h4.elim hr.ne' (Complex.exp_ne_zero _)).elim

/-- **The bundle near a neck** in the place of changes, in the time `θ`. -/
theorem IsHostChange.exists_sliceDatum (hε : 0 < ε) (hm : 5 ≤ m) (hεm : 2 * (√3 * ε) * m < 1)
    (hΨ : IsHost F S C q (√3 * ε) m Ψ) {a b : ℝ} (hG : IsHostChange F G S q (√3 * ε) m Ψ a b)
    {j : Circle × S2 → ℝ × (Circle × ℂ)} {f : ℝ × (Circle × ℂ) → ℝ} (hj : IsNeckMap K ε j f)
    {A : Set ℝ} {r r' : ℝ} (hA : IsRow A r r') {g : ℝ × ℝ → ℝ} (hg : IsRowBump A r r' g)
    (hr' : r' < 1) {c : ℝ × (Circle × S2) → ℝ × (Circle × ℂ)} (hc : IsNeckCollar ε j f c)
    {θ : ℝ × Y → ℝ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ θ)
    (hθ' : ∀ t y, 0 < deriv (fun t => θ (t, y)) t) (hθab : ∀ p, θ p ∈ Ioo (a - 4) (b + 4))
    (hD : ∀ (p : ℝ × (Circle × S2)) (i : D.Index), p.1 ∈ Ioo (-1 : ℝ) 1 →
      (θ ((c p).1, Ψ (c p).2), Ψ (c p).2) ∈ D.source i →
        IsConformalAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2)))
          (fun p => D.equation i (θ ((c p).1, Ψ (c p).2), Ψ (c p).2))
            (fun p => (poleMap g p.2).1) p)
    (hK0 : 0 < K) (hK : K ≤ 1 / 2) (hKm : 27 / K ^ 2 + 6 ≤ m ^ 2) (hεK : 32 * ε ≤ K)
    (hε' : ε ≤ 1 / 100)
    (hg' : ∀ y ∈ Icc (-Real.pi) Real.pi, ∀ z, g (y, z) = 1 → y ^ 2 + z ^ 2 < (4 * ε) ^ 2)
    (hD' : ∀ {i : D.Index} {p : ℝ × (Circle × ℂ)}, (θ (p.1, Ψ p.2), Ψ p.2) ∈ D.source i →
      p.2.2 = 0 → IsConformalAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ)))
        (fun p => D.equation i (θ (p.1, Ψ p.2), Ψ p.2)) (fun p => p.2.2) p)
    (hC : ∀ p : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖p‖ → ‖p‖ ≤ m →
      Ψ (tonguePoint (√3 * ε) p) ∈ C.zeros → p 1 ^ 2 ≤ p 0 ^ 2 + p 2 ^ 2) :
    ∃ δ₀ > 0, ∀ δ κ, 0 < δ → 0 < κ → κ * δ ≤ δ₀ → ∃ (N : SliceDatum (𝓡 3))
      (e : N.Slice ≃ₜ Circle × S2) (k : ℝ × ℝ × ℝ → RegularPart (𝓡 3) N.Slice)
      (U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (c' : OpenPartialHomeomorph (ℝ × N.Slice) (ConeManifold D))
      (n : ℝ × N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), N.bundle.IsSplit (discs A r) k U ∧
        IsSplitSlice N ∧ c'.source = Ioo (-δ) δ ×ˢ univ ∧ (∀ p ∈ c'.source, c' p =
          (θ ((c (κ * p.1, e p.2)).1, Ψ (c (κ * p.1, e p.2)).2), Ψ (c (κ * p.1, e p.2)).2)) ∧
        N.frame.cylinder.IsPositive R c' ∧ (∀ x p q, n x (p * q) = n x p * n x q) ∧
        N.bundle.cylinder.IsCovered G.toMetricBundle c' n := by
  let φ : CircleSphere ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ (Circle × S2) :=
    Remodel.diffeomorph productChange (Circle × S2)
  let Φ : ℝ × CircleSphere → ℝ × (Circle × S2) := Prod.map id φ
  have hΦ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2))) ∞ Φ :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap φ.isLocalDiffeomorph
  have hΨd := hΨ.isLocalDiffeomorph
  obtain ⟨o', ho'⟩ := hΨ.exists_preserves_tonguePoint
  obtain ⟨oY, hSo, hΨo⟩ := hΨ.exists_preserves ho'
  -- the collar in its own time
  let c₁ (p : ℝ × (Circle × S2)) : ℝ × (Circle × ℂ) := timeMap Ψ θ (c p)
  let c₂ (p : ℝ × CircleSphere) : ℝ × (Circle × ℂ) := c₁ (p.1, φ p.2)
  have hc₂ (p) (hp : p ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set CircleSphere)) :
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞ c₂ p :=
    ((hΦ p).comp _ _ (hc.isLocalDiffeomorphAt (p := Φ p) hp.1)).comp _ _
      (isLocalDiffeomorph_timeMap hΨd.contMDiff hθ hθ' (c (Φ p)))
  obtain ⟨o, ho⟩ := exists_orientation o' hc₂
  obtain ⟨_, _, _, T₀, F₀, U, k, V, hF₀, hk⟩ := exists_isSplit_poleMap hg hr' o
  -- the collar in the orbifold of the changes
  let μ : ℝ × (Circle × ℂ) → ℝ × Y := Prod.map id Ψ
  have hμ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ μ :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap hΨd
  have hμo : (realLine.prod o').Preserves (realLine.prod oY) μ :=
    Orientation.Preserves.prodMap (fun t => Orientation.preservesAt_id _ t) hΨo mdifferentiable_id
      (hΨd.contMDiff.mdifferentiable (by simp))
  obtain ⟨c', hc's, hc'μ, hc'⟩ := hF₀.isHopfSpace.exists_isPositive (P := μ ∘ c₂) hF₀.isHopfMap
    (fun x => (φ x).1.coe_ne_zero) hF₀.isOver hG.isPositiveOver hSo.cylinder
    (isOpen_Ioo.prod isOpen_univ : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set CircleSphere)))
    (fun p hp p' hp' h => injective_id.prodMap φ.injective (hc.injOn ⟨hp.1, trivial⟩
      ⟨hp'.1, trivial⟩ (injective_timeMap hθ' (injective_id.prodMap hΨ.injective h))))
    (fun p hp => ⟨(hc₂ p hp).comp _ _ (hμ _), Orientation.PreservesAt.comp (hμo _) (ho p hp)
      ((hμ _).mdifferentiableAt (by simp)) ((hc₂ p hp).mdifferentiableAt (by simp))⟩)
    (fun p hp l hl => (hD (Φ p) l hp.1 hl).comp hΦ.contMDiff)
  have h0 (z : CircleSphere) : ((0 : ℝ), z) ∈ c'.source := hc's.ge ⟨by norm_num, trivial⟩
  -- the bundle of the changes
  have h3 : (0 : ℝ) < √3 := by positivity
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨_, T', F', U', V', hF', hV', hV''⟩ := hG.exists_isCoveredAt (by positivity)
    (by nlinarith) hΨ ho'
  obtain ⟨W, hW, hW'⟩ := hG.exists_isCoveredAt_selfDualAlgebra (K := K / √3) (by positivity)
    (by positivity) ((div_le_iff₀ h3).2 (by nlinarith)) hm (by
      rw [div_pow, h3', div_div_eq_mul_div]
      linarith) hεm hΨ hC
  obtain ⟨δ, hδ, hδc, n, hn, hn'⟩ := hc.exists_isCovered hj hε hε' hK0 (by linarith) hεK hg hr' hg'
    (fun u hu => by
      obtain ⟨i, hi⟩ := D.exists_mem_source (μ (c₁ (0, u)))
      have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), u), ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2)))
          (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞ c p := by
        filter_upwards [continuousAt_fst.eventually (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
          one_pos)] with p hp using (hc.isLocalDiffeomorphAt hp).contMDiffAt
      exact ((hD' hi (snd_eq_zero hc hj hu)).comp_of_eventually h1).symm.trans
        (hD (0, u) i (by norm_num) hi))
    φ hF₀ IsInvolutive.isLocallyDouble hF' (c₁ := c₁) (fun _ => rfl)
    (fun p hp => ⟨hc₂ p ⟨hp, trivial⟩, ho p ⟨hp, trivial⟩⟩) hc' h0 (μ := μ) (fun p _ => hc'μ p)
    (V := fun p => V' p.2) (fun p => hV' p.2) (fun u hu => hV'' _ (hθab _) _ hu) hW
    (fun u p hp hp1 hp2 => by
      have h4 : tonguePoint (√3 * ε) ((√3)⁻¹ • p) = tonguePoint ε p := by
        rw [← tonguePoint_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ h3.ne', one_mul,
          tonguePoint_smul]
      have h5 (i : Fin 3) : ((√3)⁻¹ • p) i = (√3)⁻¹ * p i := rfl
      have h6 : μ (c₁ (0, u)) = ((c₁ (0, u)).1, Ψ (tonguePoint (√3 * ε) ((√3)⁻¹ • p))) := by
        rw [h4, ← hp]
        rfl
      rw [h6]
      refine hW' _ (hθab _) _ ?_ ?_
      · have h7 : √3 * ε * ((√3)⁻¹ * p 1) = ε * p 1 := by field_simp
        rw [h5, h7, ← mul_one_div_cancel hε.ne', ← mul_neg]
        exact mul_le_mul_of_nonneg_left hp1 hε.le
      · have h7 : ((√3)⁻¹ * p 0) ^ 2 + ((√3)⁻¹ * p 2) ^ 2 + K / √3 * ((√3)⁻¹ * p 1) =
            (p 0 ^ 2 + p 2 ^ 2 + K * p 1) / √3 ^ 2 := by field_simp
        rw [h5, h5, h5, h7, div_pow, h3']
        linarith)
  obtain ⟨w, hw, hw0⟩ := hF₀.isHopfSpace.exists_isSmooth_ne_zero hF₀.isHopfMap hF₀.isOver
  refine ⟨δ, hδ, fun δ' κ hδ' hκ hκδ => ?_⟩
  -- another unit of the time
  let τ : OpenPartialHomeomorph ℝ ℝ := (Homeomorph.mulLeft₀ κ hκ.ne').toOpenPartialHomeomorph
  have hτ := (MetricBundle.AgreesAlong.refl F₀.toMetricBundle).prod (τ := τ)
    (contDiff_const.mul contDiff_id).contDiffOn (contDiff_const.mul contDiff_id).contDiffOn
    fun t _ => by
      show 0 < deriv (fun t => κ * t) t
      rw [deriv_const_mul_field, deriv_id'', mul_one]
      exact hκ
  have hs : IsOpen (Ioo (-δ') δ' ×ˢ (univ : Set CircleSphere)) := isOpen_Ioo.prod isOpen_univ
  let N : SliceDatum (𝓡 3) :=
    letI := borel CircleSphere
    haveI : BorelSpace CircleSphere := ⟨rfl⟩
    { Slice := CircleSphere, frame := T₀, bundle := F₀, term := 0 }
  refine ⟨N, φ.toHomeomorph, k, V, ((τ.prod (.refl _)).trans (c'.restrOpen (Ioo (-δ) δ ×ˢ univ)
    (isOpen_Ioo.prod isOpen_univ))).restrOpen _ hs, fun p => n (κ * p.1, p.2), hk,
    ⟨inferInstanceAs (ConnectedSpace CircleSphere), ‹_›, ⟨A, r, r', k, V, hA, hk⟩,
      T₀.isSlight_compl_regular (by simp), w, hw, hw0⟩, ?_, fun p _ => hc'μ _,
    (hτ.isPositive.trans (hc'.restrOpen _)).restrOpen hs, fun x => hn _, ?_⟩
  · have h4 (t : ℝ) (ht : t ∈ Ioo (-δ') δ') : κ * t ∈ Ioo (-δ) δ := by
      rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos hκ]
      exact (mul_lt_mul_of_pos_left (abs_lt.2 ht) hκ).trans_le hκδ
    exact inter_eq_right.2 fun p hp => ⟨⟨trivial, trivial⟩, hδc ⟨h4 _ hp.1, trivial⟩, h4 _ hp.1,
      trivial⟩
  · exact .of_forall fun p hp => ⟨_, .rfl, _, hp.1, .rfl, hτ.isCovered.trans hn'⟩

end FurtherProofs.SingularCube
