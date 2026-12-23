/-
The product of an interval and a link in a 3-sphere as an oriented surface.
-/
import Canon.Lasagna.FramedLink
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Height
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SpaceEmbedding
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SphereAnnuli

/-!
# Product surfaces

Over a link in a 3-sphere lies a surface in the product of the unit interval with the 3-sphere.

## Main results

* `FurtherTheorems.LinksInSpheres.exists_productSurface`: this surface, with its orientation.
-/

open scoped Manifold ContDiff EuclideanSpace
open Set Function Metric Manifold FoamCat Lasagna

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The chain rule for maps into a normed space. -/
theorem mvfderiv_comp_vec {E E' F H H' A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace B]
    [ChartedSpace H' B] {g : B → F} {f : A → B} {x : A}
    (hg : MDifferentiableAt I' 𝓘(ℝ, F) g (f x)) (hf : MDifferentiableAt I I' f x)
    (v : TangentSpace I x) :
    mvfderiv I (g ∘ f) x v = mvfderiv I' g (f x) (mfderiv I I' f x v) :=
  mfderiv_comp_apply x hg hf v

variable {W N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The thickened 3-sphere `W` as a product with the unit sphere. -/
def unitSphereProduct (e : W ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × N))
    (ν : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1) :
    W ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × sphere (0 : E4) 1) :=
  e.trans ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr ν)

section Maps

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ N]

variable (e : W ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × N))

/-- The height is smooth. -/
theorem contMDiff_height : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (height e) :=
  contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp e.contMDiff)

/-- The projection is smooth. -/
theorem contMDiff_foot : ContMDiff (𝓡∂ 4) (𝓡 3) ∞ (foot e) :=
  contMDiff_snd.comp e.contMDiff

/-- The boundary of a thickened 3-sphere is made of the points of height zero and one. -/
theorem mem_boundary_iff_height (w : W) :
    w ∈ (𝓡∂ 4).boundary W ↔ height e w = 0 ∨ height e w = 1 := by
  rw [← e.preimage_boundary (by simp), mem_preimage,
    ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
  constructor
  · rintro ⟨h | h, -⟩
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · rintro (h | h)
    · exact ⟨Or.inl (Subtype.ext h), mem_univ _⟩
    · exact ⟨Or.inr (Subtype.ext h), mem_univ _⟩

/-- The differential of the embedding in the shell. -/
theorem mvfderiv_shellMap (ν : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1) (w : W)
    (u : TangentSpace (𝓡∂ 4) w) :
    mvfderiv (𝓡∂ 4) (shellMap (unitSphereProduct e ν)) w u =
      ((1 + height e w) / 2) • mvfderiv (𝓡 3) (fun x => (ν x : E4)) (foot e w)
        (mfderiv (𝓡∂ 4) (𝓡 3) (foot e) w u) +
      (mvfderiv (𝓡∂ 4) (height e) w u / 2) • (ν (foot e w) : E4) := by
  have h1 : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℝ) (height e) w :=
    (contMDiff_height e w).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡∂ 4) (𝓡 3) (foot e) w :=
    (contMDiff_foot e w).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt (𝓡 3) (𝓡 4) (fun x => (ν x : E4)) (foot e w) :=
    (((contMDiff_coe_sphere (n := 3)).comp ν.contMDiff) _).mdifferentiableAt (n := ∞) (by simp)
  have hc : ∀ c : ℝ, MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℝ) (fun _ : W => c) w := fun c =>
    mdifferentiableAt_const
  have h4 := (hc (1 / 2)).mul ((hc 1).add h1)
  have e1 : shellMap (unitSphereProduct e ν) =
      ((fun _ : W => (1 / 2 : ℝ)) * ((fun _ => 1) + height e)) •
        ((fun x => (ν x : E4)) ∘ foot e) := funext fun y => by
    simp only [Pi.smul_apply', Pi.mul_apply, Pi.add_apply]
    rw [one_div, inv_mul_eq_div]
    rfl
  rw [e1, mvfderiv_smul h4 (h3.comp w h2), mvfderiv_mul (hc _) ((hc 1).add h1),
    mvfderiv_add (hc 1) h1, mvfderiv_const, mvfderiv_const]
  simp only [smul_zero, add_zero, zero_add, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Pi.mul_apply, Pi.add_apply, comp_apply, smul_eq_mul,
    one_div, inv_mul_eq_div]
  exact congrArg (fun z => _ • z + _) (mvfderiv_comp_vec h3 h2 u)

end Maps

/-- The surface `P` is the product of the segment and the link `K`, in product coordinates.  A
vector that raises the height at a fixed point of the 3-manifold, followed by a vector in the
direction of the link, is a positive basis. -/
def IsProductSurface (e : W ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × N))
    (K : OrientedFramedLink (𝓡 3) N) (P : OrientedSurface (𝓡∂ 4) W) : Prop :=
  (∀ w, w ∈ P.carrier ↔ foot e w ∈ K.carrier) ∧
  P.boundary = P.carrier ∩ (𝓡∂ 4).boundary W ∧
  ∀ (w : W) (u v : TangentSpace (𝓡∂ 4) w), mfderiv (𝓡∂ 4) (𝓡 3) (foot e) w u = 0 →
    0 < mvfderiv (𝓡∂ 4) (height e) w u → mvfderiv (𝓡∂ 4) (height e) w v = 0 →
    (⟨foot e w, mfderiv (𝓡∂ 4) (𝓡 3) (foot e) w v⟩ : TangentBundle (𝓡 3) N) ∈ K.tangents →
    ((⟨w, u⟩, ⟨w, v⟩) : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W) ∈ P.frames

/-- Over a link in a 3-sphere lies a surface in the product of the unit interval with the
3-sphere. -/
theorem exists_productSurface (e : W ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × N))
    (ν : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1) (K : OrientedFramedLink (𝓡 3) N) :
    ∃ P : OrientedSurface (𝓡∂ 4) W, IsProductSurface e K P := by
  obtain ⟨n, L, -, -, -, -, -, hK, -⟩ := K.exists_parametrization'
  have hc := isSphereLink_of_link ν L
  set c : Fin n → ℝ → E4 := fun i t => (ν (L i t) : E4)
  have hκ := isSpaceEmbedding_shellMap (unitSphereProduct e ν)
  set κ := shellMap (unitSphereProduct e ν)
  set ρ := shellInverse (unitSphereProduct e ν)
  have hκw : ∀ w, κ w = ((1 + height e w) / 2) • (ν (foot e w) : E4) := fun w => rfl
  have hn : ∀ w, ‖κ w‖ = (1 + height e w) / 2 := fun w => norm_shellMap _ w
  have hmem : ∀ w, (1 + height e w) / 2 ∈ Icc (1 / 2 : ℝ) 1 := fun w =>
    ⟨by linarith [(e w).1.2.1, show height e w = (e w).1 from rfl],
      by linarith [(e w).1.2.2, show height e w = (e w).1 from rfl]⟩
  have hcar : ∀ x, x ∈ K.carrier ↔ ∃ i t, L i t = x := fun x => by
    rw [OrientedFramedLink.carrier, hK]
    constructor
    · rintro ⟨-, ⟨i, t, a, -, rfl⟩, rfl⟩
      exact ⟨i, t, rfl⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
  have hex : ∀ (r : ℝ) (x : N), r ∈ Icc (1 / 2 : ℝ) 1 → ∃ w, κ w = r • (ν x : E4) :=
    fun r x hr => ⟨e.symm (⟨2 * r - 1, by linarith [hr.1], by linarith [hr.2]⟩, x), by
      rw [hκw, height, foot, e.apply_symm_apply]
      congr 1
      ring⟩
  have hann : ∀ q, ∃ w, κ w = annuli c q := fun q =>
    hex _ (L (Sheets.index q) (Complex.arg (RoundAnnulus.plane q))) (RoundAnnulus.norm_plane_mem q)
  have hκι : ∀ q, κ ((ρ ∘ annuli c) q) = annuli c q := fun q => by
    obtain ⟨w, hw⟩ := hann q
    rw [comp_apply, ← hw, hκ.leftInverse]
  have hι : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ (ρ ∘ annuli c) :=
    hκ.contMDiffOn_inverse.comp_contMDiff hc.contMDiff_annuli hann
  have hdι : ∀ q (v : TangentSpace (𝓡∂ 2) q), mvfderiv (𝓡∂ 4) κ ((ρ ∘ annuli c) q)
      (mfderiv (𝓡∂ 2) (𝓡∂ 4) (ρ ∘ annuli c) q v) = mvfderiv (𝓡∂ 2) (annuli c) q v := fun q v => by
    rw [← mvfderiv_comp_vec ((hκ.contMDiff _).mdifferentiableAt (by simp))
      ((hι q).mdifferentiableAt (by simp)), show κ ∘ (ρ ∘ annuli c) = annuli c from funext hκι]
  have hval : ∀ q, (1 + height e ((ρ ∘ annuli c) q)) / 2 = ‖RoundAnnulus.plane q‖ ∧
      foot e ((ρ ∘ annuli c) q) = L (Sheets.index q) (Complex.arg (RoundAnnulus.plane q)) :=
    fun q => by
      have h1 := hκι q
      have h2 : (1 + height e ((ρ ∘ annuli c) q)) / 2 = ‖RoundAnnulus.plane q‖ := by
        rw [← hn, h1, hc.norm_annuli]
      refine ⟨h2, ν.injective (Subtype.ext ?_)⟩
      rw [hκw, h2] at h1
      exact smul_right_injective _ (norm_ne_zero_iff.2 (RoundAnnulus.plane_ne_zero q)) h1
  let P : OrientedSurface (𝓡∂ 4) W := ⟨range (ρ ∘ annuli c), _, _,
    Sheets (Fin n) RoundAnnulus.Pt, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, RoundAnnulus.orientation, ρ ∘ annuli c, hι,
    fun q q' h => hc.injective_annuli (by rw [← hκι q, h, hκι]), fun q v v' h =>
      hc.injective_mfderiv_annuli q ((hdι q v).symm.trans ((congrArg _ h).trans (hdι q v'))),
    rfl, rfl, rfl⟩
  refine ⟨P, fun w => ?_, ?_, fun w u v hu hu' hv hv' => ?_⟩
  · rw [hcar]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, _, (hval q).2.symm⟩
    · rintro ⟨i, t, h⟩
      obtain ⟨q, -, hq, -⟩ := hc.exists_annuli_eq i (hmem w) t
      exact ⟨q, by rw [comp_apply, hq, show c i t = ν (foot e w) by rw [← h], ← hκw,
        hκ.leftInverse]⟩
  · have hb : ∀ q, q ∈ (𝓡∂ 2).boundary (Sheets (Fin n) RoundAnnulus.Pt) ↔
        (ρ ∘ annuli c) q ∈ (𝓡∂ 4).boundary W := fun q => by
      rw [RoundAnnulus.mem_boundary_sheets_iff, mem_boundary_iff_height e, ← (hval q).1]
      constructor
      · rintro (h | h)
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      · rintro (h | h)
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
    ext w
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_range_self q, (hb q).1 hq⟩
    · rintro ⟨⟨q, rfl⟩, hq⟩
      exact ⟨q, (hb q).2 hq, rfl⟩
  · rw [hK] at hv'
    obtain ⟨i, t, a, ha, hv'⟩ := hv'
    have hft : foot e w = L i t := congrArg Bundle.TotalSpace.proj hv'
    have hr := hmem w
    obtain ⟨q, -, hq, b, hb, h0, h1⟩ := hc.exists_annuli_eq i hr t
    obtain rfl : (ρ ∘ annuli c) q = w := by
      rw [comp_apply, hq, show c i t = ν (foot e w) by rw [hft], ← hκw, hκ.leftInverse]
    have hr0 : 0 < (1 + height e ((ρ ∘ annuli c) q)) / 2 := lt_of_lt_of_le (by norm_num) hr.1
    refine (mem_frames_iff (S := P) ⟨q, b, hb, rfl⟩).2
      ⟨mvfderiv (𝓡∂ 4) (height e) _ u / 2 / ((1 + height e ((ρ ∘ annuli c) q)) / 2), 0, 0, a,
        ?_, hκ.injective_mfderiv _ (?_ : mvfderiv (𝓡∂ 4) κ _ u = mvfderiv (𝓡∂ 4) κ _ _),
        hκ.injective_mfderiv _ (?_ : mvfderiv (𝓡∂ 4) κ _ v = mvfderiv (𝓡∂ 4) κ _ _)⟩
    · rw [mul_zero, sub_zero]
      exact mul_pos (div_pos (div_pos hu' two_pos) hr0) ha
    · rw [zero_smul, add_zero, map_smul, hdι, show mvfderiv (𝓡∂ 2) (annuli c) q (b 0) = _ from h0,
        smul_smul, div_mul_cancel₀ _ hr0.ne', mvfderiv_shellMap, hu, map_zero, smul_zero, zero_add,
        hft]
    · have e1 : mvfderiv (𝓡 3) (fun x => (ν x : E4)) (foot e ((ρ ∘ annuli c) q))
          (mfderiv (𝓡∂ 4) (𝓡 3) (foot e) _ v) = a • deriv (c i) t := by
        refine (congrArg (fun p : TangentBundle (𝓡 3) N =>
          mvfderiv (𝓡 3) (fun x => (ν x : E4)) p.proj p.2) hv').trans ?_
        refine (map_smul _ _ _).trans (congrArg (a • ·) ?_)
        refine (mvfderiv_comp_vec (((((contMDiff_coe_sphere (n := 3)).comp ν.contMDiff) _)
          |>.mdifferentiableAt (n := ∞) (by simp))) ((L.contMDiff i t).mdifferentiableAt
            (by simp)) (1 : ℝ)).symm.trans ?_
        exact (DFunLike.congr_fun mfderiv_eq_fderiv (1 : ℝ)).trans
          (fderiv_apply_one_eq_deriv (f := c i))
      rw [zero_smul, zero_add, map_smul, hdι, show mvfderiv (𝓡∂ 2) (annuli c) q (b 1) = _ from h1,
        smul_comm, mvfderiv_shellMap, hv, zero_div, zero_smul, add_zero, e1]

end FurtherTheorems.LinksInSpheres

end
