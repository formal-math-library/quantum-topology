/-
A link cobordism as a family of level sets over the time.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Basic
import Canon.Lemmas.Lasagna.Pole.Tilt

/-!
# Cobordisms as families over the line

Near each of its points a link cobordism is the zero set of a pair of equations in space-time,
oriented by it.  So it is a family of levels over the time, and it is the path cobordism of the
time itself, rested near the two ends where it is a collar.

## Main definitions and results

* `Lasagna.GlTwo.LevelFamily.ofCobordism S`: the family.
* `LevelFamily.isRegular_ofCobordism`: its regular parameters.
* `LevelFamily.exists_profile`: the cobordism is the path cobordism of a rested time.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

variable {u w a b : R3 × ℝ}

/-- Exchanging the last two vectors of a frame changes the sign. -/
theorem frameDet_swap_right (u w a b : R3 × ℝ) : frameDet u w b a = -frameDet u w a b := by
  simp [frameDet, minor]
  ring

/-- A frame of nonzero determinant is a basis. -/
theorem combination_eq_zero (h : frameDet u w a b ≠ 0) {x y z r : ℝ}
    (he : x • u + y • w + z • a + r • b = 0) : x = 0 ∧ y = 0 ∧ z = 0 ∧ r = 0 := by
  rw [frameDet_eq_det] at h
  have hv : Matrix.vecMul ![x, y, z, r]
      (Matrix.of ![stCoord u, stCoord w, stCoord a, stCoord b]) = 0 := by
    rw [← stCoord_combination]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, he]
    funext i
    fin_cases i <;> rfl
  have h0 := Matrix.eq_zero_of_vecMul_eq_zero h hv
  exact ⟨congrFun h0 0, congrFun h0 1, congrFun h0 2, congrFun h0 3⟩

/-- Preimages of the same two vectors complete a frame of the kernel in one sign. -/
theorem frameDet_pos_congr {D : R3 × ℝ →L[ℝ] ℝ × ℝ} {a' b' : R3 × ℝ} (hu : D u = 0) (hw : D w = 0)
    (hli : ∀ x y : ℝ, x • u + y • w = 0 → x = 0 ∧ y = 0) (ha : D a = (1, 0)) (hb : D b = (0, 1))
    (ha' : D a' = (1, 0)) (hb' : D b' = (0, 1)) :
    0 < frameDet u w a b ↔ 0 < frameDet u w a' b' :=
  frameDet_pos_iff hu hw hli ha hb (by simp [ha', hb', pairDet])

/-- The determinant of a frame is continuous in its first two vectors. -/
theorem continuous_frameDet_left (a b : R3 × ℝ) :
    Continuous fun z : (R3 × ℝ) × (R3 × ℝ) => frameDet z.1 z.2 a b := by
  have hc : ∀ i, Continuous fun p : R3 × ℝ => stCoord p i := fun i => by
    fin_cases i <;> simp [stCoord] <;> fun_prop
  have hm : ∀ i j, Continuous fun z : (R3 × ℝ) × (R3 × ℝ) => minor z.1 z.2 i j := fun i j =>
    (((hc i).comp continuous_fst).mul ((hc j).comp continuous_snd)).sub
      (((hc j).comp continuous_fst).mul ((hc i).comp continuous_snd))
  exact ((((((hm 0 1).mul continuous_const).sub ((hm 0 2).mul continuous_const)).add
    ((hm 0 3).mul continuous_const)).add ((hm 1 2).mul continuous_const)).sub
      ((hm 1 3).mul continuous_const)).add ((hm 2 3).mul continuous_const)

/-- Frames of positive sign form an open set. -/
theorem isOpen_setOf_frameDet_pos {X : Type*} [TopologicalSpace X] {V : Set X} (hV : IsOpen V)
    {f g : X → R3 × ℝ} (hf : ContinuousOn f V) (hg : ContinuousOn g V) (a b : R3 × ℝ) :
    IsOpen {q | q ∈ V ∧ 0 < frameDet (f q) (g q) a b} :=
  ((continuous_frameDet_left a b).comp_continuousOn (hf.prodMk hg)).isOpen_inter_preimage hV
    isOpen_Ioi

/-- An injective map of the plane is completed by another to a frame of positive sign. -/
theorem exists_positive_normal (D : ℝ × ℝ →L[ℝ] R3 × ℝ) (hDi : Function.Injective D) :
    ∃ ι : ℝ × ℝ →L[ℝ] R3 × ℝ, 0 < frameDet (D (1, 0)) (D (0, 1)) (ι (1, 0)) (ι (0, 1)) := by
  obtain ⟨P, hP⟩ := (LinearMap.range D.toLinearMap).exists_isCompl
  have hdim : Module.finrank ℝ P = Module.finrank ℝ (ℝ × ℝ) := by
    have h := Submodule.finrank_add_eq_of_isCompl hP
    rw [LinearMap.finrank_range_of_inj hDi] at h
    simp [Module.finrank_prod] at h ⊢
    omega
  set e : (ℝ × ℝ) ≃ₗ[ℝ] P := LinearEquiv.ofFinrankEq _ _ hdim.symm
  set ι : ℝ × ℝ →L[ℝ] R3 × ℝ := LinearMap.toContinuousLinearMap (P.subtype ∘ₗ e.toLinearMap)
  have hne : frameDet (D (1, 0)) (D (0, 1)) (ι (1, 0)) (ι (0, 1)) ≠ 0 := by
    rw [frameDet_eq_det]
    intro h
    obtain ⟨c, hc, h0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    have hs : D (c 0, c 1) + ι (c 2, c 3) = 0 := by
      rw [Knot.continuousLinearMap_apply_prodMk D, Knot.continuousLinearMap_apply_prodMk ι,
        ← add_assoc]
      apply stCoord_injective
      rw [stCoord_combination, h0]
      funext i
      fin_cases i <;> rfl
    have hm : D (c 0, c 1) ∈ P := by
      rw [eq_neg_of_add_eq_zero_left hs]
      exact P.neg_mem (e _).2
    have h1 : D (c 0, c 1) = 0 :=
      Submodule.disjoint_def.1 hP.disjoint _ (LinearMap.mem_range_self _ _) hm
    rw [h1, zero_add] at hs
    have h2 : (c 2, c 3) = 0 := e.injective (Subtype.ext (by simpa [ι] using hs))
    have h3 := (injective_iff_map_eq_zero _).1 hDi _ h1
    rw [Prod.mk_eq_zero] at h2 h3
    exact hc (funext fun i => by fin_cases i <;> simp [h2.1, h2.2, h3.1, h3.2])
  rcases hne.lt_or_gt with h | h
  · refine ⟨ι.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)), ?_⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [frameDet_swap_right]
    linarith
  · exact ⟨ι, h⟩

namespace LevelFamily

variable {L M : SpaceLink} (S : Knot.LinkCobordism L.2 M.2)

theorem fderiv_pathPoint_id (z v : R3 × ℝ) : fderiv ℝ (pathPoint id) z v = (v.2, v.1) := by
  rw [fderiv_pathPoint contDiff_id]
  simp

/-- Equations of the cobordism near their zeros that give it its orientation. -/
def IsCoorienting (U : Set (ℝ × R3)) (g : ℝ × R3 → ℝ × ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ g U ∧ (∀ p ∈ U, (p.2, p.1) ∈ S.carrier ↔ g p = 0) ∧
    (∀ p ∈ U, (p.2, p.1) ∈ S.carrier → Function.Surjective (fderiv ℝ g p)) ∧
    ∀ V φ, Knot.IsPositiveChart S.carrier S.coframe V φ → ∀ r ∈ V, pathPoint id (φ r) ∈ U →
      ∀ a b, fderiv ℝ (g ∘ pathPoint id) (φ r) a = (1, 0) →
        fderiv ℝ (g ∘ pathPoint id) (φ r) b = (0, 1) →
          0 < frameDet (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1)) a b

/-- The partial derivatives of a positive parametrisation are independent. -/
theorem chart_independent {S : Knot.LinkCobordism L.2 M.2} {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → R3 × ℝ} (hφ : Knot.IsPositiveChart S.carrier S.coframe V φ) {r : ℝ × ℝ}
    (hr : r ∈ V) (x y : ℝ)
    (h : x • fderiv ℝ φ r (1, 0) + y • fderiv ℝ φ r (0, 1) = 0) : x = 0 ∧ y = 0 := by
  rw [← Knot.continuousLinearMap_apply_prodMk] at h
  exact Prod.mk_eq_zero.1 ((injective_iff_map_eq_zero _).1 (hφ.injective_fderiv hr) _ h)

/-- Equations of the cobordism vanish on the derivative of a parametrisation. -/
theorem equation_apply_chart {S : Knot.LinkCobordism L.2 M.2} {U : Set (ℝ × R3)}
    {g : ℝ × R3 → ℝ × ℝ} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (h0 : ∀ p ∈ U, (p.2, p.1) ∈ S.carrier → g p = 0) {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → R3 × ℝ}
    (hφ : Knot.IsPositiveChart S.carrier S.coframe V φ) {r : ℝ × ℝ} (hr : r ∈ V)
    (hrU : pathPoint id (φ r) ∈ U) (v : ℝ × ℝ) :
    fderiv ℝ (g ∘ pathPoint id) (φ r) (fderiv ℝ φ r v) = 0 := by
  have hG : DifferentiableAt ℝ (g ∘ pathPoint id) (φ r) :=
    ((hg.contDiffAt (hU.mem_nhds hrU)).differentiableAt (by simp)).comp (φ r)
      ((contDiff_pathPoint contDiff_id).differentiable (by simp) _)
  have hev : (g ∘ pathPoint id) ∘ φ =ᶠ[𝓝 r] fun _ => 0 := by
    have hc : ContinuousAt (pathPoint id ∘ φ) r :=
      (contDiff_pathPoint contDiff_id).continuous.continuousAt.comp
        (hφ.differentiableAt hr).continuousAt
    filter_upwards [hφ.isOpen.mem_nhds hr, hc.preimage_mem_nhds (hU.mem_nhds hrU)] with q hq hqU
    exact h0 _ hqU (hφ.mapsTo hq)
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp r hG (hφ.differentiableAt hr),
    hev.fderiv_eq, fderiv_fun_const]
  rfl

/-- Near each point the cobordism has coorienting equations. -/
theorem exists_coorienting {p : ℝ × R3} (hp : (p.2, p.1) ∈ S.carrier) :
    ∃ U g, IsCoorienting S U g ∧ p ∈ U := by
  obtain ⟨V, φ, hφ, r, hr, hrp⟩ := S.exists_chart' _ hp
  set D := fderiv ℝ φ r with hD
  have hDi : Function.Injective D := hφ.injective_fderiv hr
  obtain ⟨ι, hι⟩ := exists_positive_normal D hDi
  -- coordinates by the frame
  set V₁ : Set (ℝ × ℝ) := {q | q ∈ V ∧
    0 < frameDet (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) (ι (1, 0)) (ι (0, 1))}
  have hV₁ : IsOpen V₁ :=
    have hd := hφ.contDiffOn.continuousOn_fderiv_of_isOpen hφ.isOpen (by simp)
    isOpen_setOf_frameDet_pos hφ.isOpen (hd.clm_apply continuousOn_const)
      (hd.clm_apply continuousOn_const) _ _
  set F : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun z => φ z.1 + ι z.2
  have hFs : ∀ z : (ℝ × ℝ) × (ℝ × ℝ), z.1 ∈ V → ContDiffAt ℝ ∞ F z := fun z hz =>
    ((hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hz)).comp z contDiffAt_fst).add
      (ι.contDiff.comp contDiff_snd).contDiffAt
  have hFd : ∀ z : (ℝ × ℝ) × (ℝ × ℝ), z.1 ∈ V →
      HasFDerivAt F ((fderiv ℝ φ z.1).coprod ι) z := fun z hz => by
    refine (((hφ.differentiableAt hz).hasFDerivAt.comp z hasFDerivAt_fst).add
      (ι.hasFDerivAt.comp z hasFDerivAt_snd)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  have hbij : ∀ q ∈ V₁, Function.Bijective ((fderiv ℝ φ q).coprod ι) := by
    intro q hq
    have hinj : Function.Injective ((fderiv ℝ φ q).coprod ι) := by
      refine (injective_iff_map_eq_zero _).2 ?_
      rintro ⟨⟨x, y⟩, z, t⟩ h
      rw [ContinuousLinearMap.coprod_apply, Knot.continuousLinearMap_apply_prodMk _ x y,
        Knot.continuousLinearMap_apply_prodMk _ z t, ← add_assoc] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := combination_eq_zero hq.2.ne' h
      rfl
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod])).1 hinj⟩
  let E : ∀ q ∈ V₁, ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] R3 × ℝ := fun q hq =>
    (LinearEquiv.ofBijective ((fderiv ℝ φ q).coprod ι).toLinearMap (hbij q hq)).toContinuousLinearEquiv
  have hr₁ : r ∈ V₁ := ⟨hr, hι⟩
  have hd0 : HasFDerivAt F (E r hr₁ : _ →L[ℝ] _) (r, (0 : ℝ × ℝ)) := hFd (r, 0) hr
  set Φ₀ := (hFs (r, 0) hr).toOpenPartialHomeomorph F hd0 (by simp)
  set Φ := Φ₀.restrOpen (V₁ ×ˢ univ) (hV₁.prod isOpen_univ)
  have hΦr : (r, (0 : ℝ × ℝ)) ∈ Φ.source :=
    ⟨(hFs (r, 0) hr).mem_toOpenPartialHomeomorph_source hd0 (by simp), hr₁, mem_univ _⟩
  have hsrc : ∀ z ∈ Φ.source, z.1 ∈ V₁ := fun z hz => hz.2.1
  have hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target := fun y hy => by
    have hz := hsrc _ (Φ.map_target hy)
    exact (OpenPartialHomeomorph.contDiffAt_symm Φ (f₀' := E _ hz) hy
      (hFd _ hz.1) (hFs _ hz.1)).contDiffWithinAt
  -- the part of the surface
  have hslice : IsOpen {q : ℝ × ℝ | (q, (0 : ℝ × ℝ)) ∈ Φ.source} :=
    Φ.open_source.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨O, hO, hOe⟩ := hφ.exists_isOpen_image (fun q hq => (hsrc _ hq).1) hslice
  set U : Set (ℝ × R3) := {z | (z.2, z.1) ∈ Φ.target ∩ O}
  set g : ℝ × R3 → ℝ × ℝ := fun z => (Φ.symm (z.2, z.1)).2
  have hUo : IsOpen U := (Φ.open_target.inter hO).preimage (continuous_snd.prodMk continuous_fst)
  have hgs : ContDiffOn ℝ ∞ g U :=
    contDiff_snd.comp_contDiffOn
      (hΦs.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun z hz => hz.1)
  have hzero : ∀ z ∈ U, (z.2, z.1) ∈ S.carrier ↔ g z = 0 := by
    intro z hz
    constructor
    · intro hS
      obtain ⟨q, hq, hqe⟩ : (z.2, z.1) ∈ φ '' {q : ℝ × ℝ | (q, (0 : ℝ × ℝ)) ∈ Φ.source} :=
        hOe ▸ ⟨hS, hz.2⟩
      show (Φ.symm (z.2, z.1)).2 = 0
      have hF : Φ (q, (0 : ℝ × ℝ)) = (z.2, z.1) := by
        show φ q + ι 0 = _
        rw [map_zero, add_zero, hqe]
      rw [← hF, Φ.left_inv hq]
    · intro h
      have hs := Φ.map_target hz.1
      have hF : F (Φ.symm (z.2, z.1)) = (z.2, z.1) := Φ.right_inv hz.1
      have hq : φ (Φ.symm (z.2, z.1)).1 = (z.2, z.1) := by
        have h' : (Φ.symm (z.2, z.1)).2 = 0 := h
        simpa [F, h'] using hF
      rw [← hq]
      exact hφ.mapsTo (hsrc _ hs).1
  -- the derivative of the equations
  have hgd : ∀ y ∈ Φ.target, ∀ z, fderiv ℝ (g ∘ pathPoint id) y
      (((fderiv ℝ φ (Φ.symm y).1).coprod ι) z) = z.2 := by
    intro y hy z
    have hz := hsrc _ (Φ.map_target hy)
    have hcomp : g ∘ pathPoint id = Prod.snd ∘ Φ.symm := rfl
    have hG : DifferentiableAt ℝ Φ.symm y :=
      (hΦs.contDiffAt (Φ.open_target.mem_nhds hy)).differentiableAt (by simp)
    have hev : (Prod.snd ∘ Φ.symm) ∘ F =ᶠ[𝓝 (Φ.symm y)] Prod.snd :=
      eventually_of_mem (Φ.open_source.mem_nhds (Φ.map_target hy)) fun x hx =>
        congrArg Prod.snd (Φ.left_inv hx)
    have hFy : F (Φ.symm y) = y := Φ.right_inv hy
    have h1 := (differentiableAt_snd.comp y hG).hasFDerivAt
    rw [← hFy] at h1
    have h2 := (h1.comp (Φ.symm y) (hFd _ hz.1)).congr_of_eventuallyEq hev.symm
    have h3 := congrArg (fun T : _ →L[ℝ] ℝ × ℝ => T z)
      (h2.unique hasFDerivAt_snd)
    rw [hcomp]
    simpa [hFy] using h3
  refine ⟨U, g, ⟨hUo, hgs, hzero, fun z hz hS y => ?_, fun W ξ hξ s hs hsU a b ha hb => ?_⟩, ?_⟩
  · have h := hgd (z.2, z.1) hz.1 (0, y)
    rw [fderiv_comp _ ((hgs.contDiffAt (hUo.mem_nhds hz)).differentiableAt (by simp))
      ((contDiff_pathPoint contDiff_id).differentiable (by simp) _),
      ContinuousLinearMap.comp_apply] at h
    exact ⟨_, h⟩
  · obtain ⟨q, hq, hqe⟩ : ξ s ∈ φ '' {q : ℝ × ℝ | (q, (0 : ℝ × ℝ)) ∈ Φ.source} :=
      hOe ▸ ⟨hξ.mapsTo hs, hsU.2⟩
    have hq₁ := hsrc _ hq
    obtain ⟨x, y, z, t, hdet, e1, e2⟩ := hξ.exists_fderiv_eq hφ hs hq₁.1 hqe.symm
    rw [e1, e2, frameDet_change_left]
    refine mul_pos (by linarith) ?_
    have hD : ∀ v, fderiv ℝ (g ∘ pathPoint id) (ξ s) (ι v) = v := fun v => by
      have hsymm : Φ.symm (ξ s) = (q, (0 : ℝ × ℝ)) := by
        rw [← hqe]
        have hF : Φ (q, (0 : ℝ × ℝ)) = φ q := by
          show φ q + ι 0 = _
          rw [map_zero, add_zero]
        rw [← hF, Φ.left_inv hq]
      simpa [hsymm] using hgd (ξ s) hsU.1 (0, v)
    have hk := equation_apply_chart hUo hgs (fun z hz => (hzero z hz).1) hφ hq₁.1 (hqe.symm ▸ hsU)
    rw [hqe] at hk
    exact (frameDet_pos_congr (hk _) (hk _) (chart_independent hφ hq₁.1) (hD _) (hD _) ha hb).1
      hq₁.2
  · show (p.2, p.1) ∈ Φ.target ∩ O
    have hF : F (r, 0) = (p.2, p.1) := by
      show φ r + ι 0 = _
      rw [map_zero, add_zero, hrp]
    exact ⟨hF ▸ Φ.map_source hΦr, ((hOe ▸ mem_image_of_mem φ (show r ∈ {q | _} from hΦr) :
      φ r ∈ S.carrier ∩ O).2 |> (hrp ▸ ·))⟩

/-- Over compact times the prolonged surface is compact. -/
theorem isCompact_carrier_inter {K : Set ℝ} (hK : IsCompact K) :
    IsCompact {p : ℝ × R3 | (p.2, p.1) ∈ S.carrier ∧ p.1 ∈ K} := by
  obtain ⟨ε₀, hε₀, hb⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, ht⟩ := S.top'
  have hlink : ∀ c ∈ Icc (0 : ℝ) 1, IsCompact {x : R3 | (x, c) ∈ S.carrier} := fun c hc => by
    have h := (S.isCompact'.inter_right (isClosed_singleton.preimage continuous_snd :
      IsClosed (Prod.snd ⁻¹' ({c} : Set ℝ)))).image continuous_fst
    convert h using 1
    ext x
    constructor
    · intro hx
      exact ⟨(x, c), ⟨⟨hx, hc⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨y, t⟩, ⟨⟨hy, -⟩, rfl : t = c⟩, rfl⟩
      exact hy
  have hset : {p : ℝ × R3 | (p.2, p.1) ∈ S.carrier ∧ p.1 ∈ K} =
      Prod.swap '' (S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} ∩ Prod.snd ⁻¹' K) ∪
        (K ∩ Iic 0) ×ˢ {x : R3 | (x, (0 : ℝ)) ∈ S.carrier} ∪
          (K ∩ Ici 1) ×ˢ {x : R3 | (x, (1 : ℝ)) ∈ S.carrier} := by
    ext ⟨t, x⟩
    constructor
    · rintro ⟨hS, hK'⟩
      rcases le_or_gt t 0 with h | h
      · exact Or.inl (Or.inr ⟨⟨hK', h⟩, ((hb 0 hε₀).1 x).2 (((hb t (by linarith)).1 x).1 hS)⟩)
      rcases le_or_gt t 1 with h1 | h1
      · exact Or.inl (Or.inl ⟨(x, t), ⟨⟨hS, h.le, h1⟩, hK'⟩, rfl⟩)
      · exact Or.inr ⟨⟨hK', h1.le⟩, ((ht 1 (by linarith)).1 x).2
          (((ht t (by linarith)).1 x).1 hS)⟩
    · rintro ((⟨⟨y, s⟩, ⟨⟨hy, -⟩, hK'⟩, he⟩ | ⟨⟨hK', h⟩, hS⟩) | ⟨⟨hK', h⟩, hS⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨hy, hK'⟩
      · exact ⟨((hb t (by simp at h; linarith)).1 x).2 (((hb 0 hε₀).1 x).1 hS), hK'⟩
      · exact ⟨((ht t (by simp at h; linarith)).1 x).2 (((ht 1 (by linarith)).1 x).1 hS), hK'⟩
  rw [hset]
  exact (((S.isCompact'.inter_right (hK.isClosed.preimage continuous_snd)).image
    continuous_swap).union ((hK.inter_right isClosed_Iic).prod (hlink 0 (by simp)))).union
      ((hK.inter_right isClosed_Ici).prod (hlink 1 (by simp)))

/-- A link cobordism as a family of levels over the time. -/
def ofCobordism : LevelFamily ℝ where
  dom := univ
  isOpen_dom' := isOpen_univ
  carrier := {p | (p.2, p.1) ∈ S.carrier}
  proper' K _ hK := by
    convert isCompact_carrier_inter S hK using 1
    ext p
    simp [mem_prod]
  IsEquation := IsCoorienting S
  isEquation' U g h := ⟨h.1, h.2.1, h.2.2.1, fun p hp => h.2.2.2.1 p hp.1 hp.2⟩
  exists_equation' p hp _ := exists_coorienting S hp
  compatible' U g U' g' h h' p hp hpU hpU' a b ha hb := by
    obtain ⟨V, φ, hφ, r, hr, hrp⟩ := S.exists_chart' _ hp
    have e : pathPoint id (φ r) = p := by rw [hrp]; rfl
    have hd : ∀ U₀ g₀, IsCoorienting S U₀ g₀ → p ∈ U₀ → ∀ v : ℝ × R3,
        fderiv ℝ (g₀ ∘ pathPoint id) (φ r) (v.2, v.1) = fderiv ℝ g₀ p v := by
      intro U₀ g₀ h₀ hpU₀ v
      rw [fderiv_comp (φ r)
        (((h₀.2.1.contDiffAt (h₀.1.mem_nhds (e.symm ▸ hpU₀))).differentiableAt (by simp)))
        ((contDiff_pathPoint contDiff_id).differentiable (by simp) _),
        ContinuousLinearMap.comp_apply, fderiv_pathPoint_id, e]
    have ha₁ := (hd U g h hpU a).trans ha
    have hb₁ := (hd U g h hpU b).trans hb
    have ha₂ := hd U' g' h' hpU' a
    have hb₂ := hd U' g' h' hpU' b
    set D' := fderiv ℝ (g' ∘ pathPoint id) (φ r)
    have hk' := equation_apply_chart h'.1 h'.2.1 (fun z hz => (h'.2.2.1 z hz).1) hφ hr
      (e.symm ▸ hpU')
    have hli := chart_independent hφ hr
    have hs : Function.Surjective D' := fun y => by
      obtain ⟨v, hv⟩ := h'.2.2.2.1 p hpU' hp y
      exact ⟨(v.2, v.1), (hd U' g' h' hpU' v).trans hv⟩
    obtain ⟨n₁, hn₁⟩ := hs (1, 0)
    obtain ⟨n₂, hn₂⟩ := hs (0, 1)
    have hpos := h.2.2.2.2 V φ hφ r hr (e.symm ▸ hpU) _ _ ha₁ hb₁
    have hpos' := h'.2.2.2.2 V φ hφ r hr (e.symm ▸ hpU') _ _ hn₁ hn₂
    obtain ⟨x, y, ea⟩ := exists_eq_of_apply_eq (hk' _) (hk' _) hli hn₁ hn₂ (a.2, a.1)
    obtain ⟨x', y', eb⟩ := exists_eq_of_apply_eq (hk' _) (hk' _) hli hn₁ hn₂ (b.2, b.1)
    rw [ea, eb, frameDet_change_right, ha₂, hb₂] at hpos
    exact (mul_pos_iff_of_pos_right hpos').1 hpos

@[simp] theorem mem_carrier_ofCobordism (p : ℝ × R3) :
    p ∈ (ofCobordism S).carrier ↔ (p.2, p.1) ∈ S.carrier := Iff.rfl

/-- A time without critical points is regular. -/
theorem isRegular_ofCobordism {c : ℝ} (hc : Pole.IsRegularLevel S c) :
    (ofCobordism S).IsRegular c := by
  refine ⟨mem_univ _, fun U g hg x hx y => ?_⟩
  obtain ⟨hU, hgs, hzero, hsurj, -⟩ := hg
  obtain ⟨V, φ, hφ, r, hr, hrp⟩ := S.exists_chart' _ hx.2
  have hne := hc V φ hφ r hr (congrArg Prod.snd hrp)
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (fun q => (φ q).2) r v ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (ContinuousLinearMap.ext h)
  have hd : fderiv ℝ (fun q => (φ q).2) r v = (fderiv ℝ φ r v).2 := by
    rw [show (fun q => (φ q).2) = Prod.snd ∘ φ from rfl,
      fderiv_comp r differentiableAt_snd (hφ.differentiableAt hr)]
    simp [fderiv_snd]
  rw [hd] at hv
  set n := fderiv ℝ φ r v
  have e : pathPoint id (φ r) = (c, x) := by rw [hrp]; rfl
  have hk := equation_apply_chart hU hgs (fun z hz => (hzero z hz).1) hφ hr (e.symm ▸ hx.1) v
  rw [fderiv_comp (φ r) (((hgs.contDiffAt (hU.mem_nhds (e.symm ▸ hx.1))).differentiableAt
      (by simp))) ((contDiff_pathPoint contDiff_id).differentiable (by simp) _),
    ContinuousLinearMap.comp_apply, fderiv_pathPoint_id, e] at hk
  obtain ⟨⟨t, z⟩, hy⟩ := hsurj _ hx.1 hx.2 y
  refine ⟨z - (t / n.2) • n.1, ?_⟩
  have he : ((0 : ℝ), z - (t / n.2) • n.1) = (t, z) - (t / n.2) • (n.2, n.1) := by
    refine Prod.ext ?_ rfl
    simp [div_mul_cancel₀ _ hv]
  show fderiv ℝ g (c, x) (0, z - (t / n.2) • n.1) = y
  rw [he, map_sub, map_smul, hy, hk, smul_zero, sub_zero]

/-- A path of times is transversal if it moves or passes a regular time. -/
theorem isTransversal_of_deriv {W : LevelFamily ℝ} {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hrest : ∃ ε > 0, (∀ t < ε, τ t = τ 0) ∧ ∀ t > 1 - ε, τ t = τ 1) (hdom : ∀ t, τ t ∈ W.dom)
    (h : ∀ t, deriv τ t ≠ 0 ∨ W.IsRegular (τ t)) : W.IsTransversal τ := by
  refine ⟨hτ, hrest, hdom, fun U g hg z hz y => ?_⟩
  rcases h z.2 with hd | hr
  · obtain ⟨v, hv⟩ := (W.isEquation' U g hg).2.2.2 _ hz y
    refine ⟨(v.2, v.1 / deriv τ z.2), ?_⟩
    rw [fderiv_comp_pathPoint hτ hg hz.1, smul_eq_mul, div_mul_cancel₀ _ hd]
    exact hv
  · obtain ⟨v, hv⟩ := hr.2 U g hg z.1 hz y
    refine ⟨(v, 0), ?_⟩
    rw [fderiv_comp_pathPoint hτ hg hz.1]
    simpa [pathPoint] using hv

/-- Over a collar the cylinder parametrisations are positive. -/
theorem exists_cylinder_chart {I : Set ℝ} (hI : IsOpen I) {K : SpaceLink}
    (hcol : Knot.IsCollarOn S.carrier S.coframe I K.2) {x : R3} {t : ℝ} (ht : t ∈ I)
    (hx : (x, t) ∈ S.carrier) :
    ∃ i s, K.2 i s = x ∧ ∀ t' ∈ I, ∃ W ξ, Knot.IsPositiveChart S.carrier S.coframe W ξ ∧
      (s, t') ∈ W ∧ ξ (s, t') = (x, t') ∧ fderiv ℝ ξ (s, t') (1, 0) = (deriv (K.2 i) s, 0) ∧
      fderiv ℝ ξ (s, t') (0, 1) = (0, 1) := by
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 (((hcol t ht).1 x).1 hx)
  refine ⟨i, s, hs, fun t' ht' => ⟨Ioo (s - Real.pi) (s + Real.pi) ×ˢ I,
    fun q => (K.2 i q.1, q.2), ?_, ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ht'⟩,
    by show (K.2 i s, t') = _; rw [hs], K.2.fderiv_cylinderMap_fst i _, K.2.fderiv_cylinderMap_snd i _⟩⟩
  have hch : Knot.IsPositiveChart {p : R3 × ℝ | p.1 ∈ K.2.carrier} S.coframe
      (Ioo (s - Real.pi) (s + Real.pi) ×ˢ I) (fun q : ℝ × ℝ => (K.2 i q.1, q.2)) := by
    refine Knot.isPositiveChart_cylinderMap K.2 S.coframe i hI s le_rfl fun τ hτ s' => ?_
    rw [(hcol τ hτ).2 i s']
    exact Knot.wedge_collarCoframe_pos (K.2.deriv_ne_zero i s')
  refine hch.of_inter_eq (U₀ := {p | p.2 ∈ I}) (hI.preimage continuous_snd) ?_
    (fun q hq => hq.2) fun _ _ => rfl
  ext q
  exact ⟨fun h => ⟨((hcol _ h.2).1 q.1).2 h.1, h.2⟩, fun h => ⟨((hcol _ h.2).1 q.1).1 h.1, h.2⟩⟩

/-- The cobordism is the path cobordism of every time profile that is the time outside collars
and moves the times of each collar inside it. -/
theorem isPathCobordism_of_collar {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (h : ∀ t, τ =ᶠ[𝓝 t] id ∨ ∃ (I : Set ℝ) (K : SpaceLink),
      IsOpen I ∧ Knot.IsCollarOn S.carrier S.coframe I K.2 ∧ t ∈ I ∧ τ t ∈ I) :
    (ofCobordism S).IsPathCobordism τ S := by
  refine ⟨Set.ext fun ⟨x, t⟩ => ?_, fun V φ hφ r hr U g hg hrU a b ha hb => ?_⟩
  · rcases h t with he | ⟨I, K, hI, hcol, ht, hτt⟩
    · show (x, t) ∈ S.carrier ↔ (x, τ t) ∈ S.carrier
      rw [he.self_of_nhds]
      rfl
    · exact ((hcol t ht).1 x).trans ((hcol (τ t) hτt).1 x).symm
  obtain ⟨hUo, hgs, hzero, -, hor⟩ := hg
  rcases h (φ r).2 with he | ⟨I, K, hI, hcol, ht, hτt⟩
  · have hev : g ∘ pathPoint τ =ᶠ[𝓝 (φ r)] g ∘ pathPoint id := by
      filter_upwards [continuous_snd.continuousAt.eventually he] with z hz
      simp [pathPoint, show τ z.2 = z.2 from hz]
    have hpt : pathPoint τ (φ r) = pathPoint id (φ r) := by
      simp [pathPoint, he.self_of_nhds]
    rw [hev.fderiv_eq] at ha hb
    exact hor V φ hφ r hr (hpt ▸ hrU) a b ha hb
  obtain ⟨i, s, hs, hchart⟩ := exists_cylinder_chart S hI hcol ht (hφ.mapsTo hr)
  obtain ⟨W, ξ, hξ, hξW, hξe, hξ1, hξ2⟩ := hchart _ ht
  obtain ⟨W', ξ', hξ', hξW', hξe', hξ'1, hξ'2⟩ := hchart _ hτt
  obtain ⟨x, y, z, w, hdet, e1, e2⟩ := hφ.exists_fderiv_eq hξ hr hξW (by rw [hξe])
  rw [e1, e2, frameDet_change_left, hξ1, hξ2]
  refine mul_pos (by linarith) ?_
  set v := deriv (K.2 i) s
  set q : ℝ × R3 := (τ (φ r).2, (φ r).1)
  have hqU : q ∈ U := hrU
  have hq : pathPoint id (ξ' (s, τ (φ r).2)) = q := by rw [hξe']; rfl
  have hgd : DifferentiableAt ℝ g q :=
    (hgs.contDiffAt (hUo.mem_nhds hqU)).differentiableAt (by simp)
  have hG : ∀ n : R3 × ℝ, fderiv ℝ (g ∘ pathPoint τ) (φ r) n =
      fderiv ℝ g q (n.2 • deriv τ (φ r).2, n.1) := fun n => by
    rw [fderiv_comp (φ r) (show DifferentiableAt ℝ g (pathPoint τ (φ r)) from hgd)
      ((contDiff_pathPoint hτ).differentiable (by simp) _), ContinuousLinearMap.comp_apply,
      fderiv_pathPoint hτ]
    rfl
  have hG₀ : ∀ n : R3 × ℝ, fderiv ℝ (g ∘ pathPoint id) (ξ' (s, τ (φ r).2)) n =
      fderiv ℝ g q (n.2, n.1) := fun n => by
    rw [fderiv_comp _ (by rw [hq]; exact hgd)
      ((contDiff_pathPoint contDiff_id).differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, fderiv_pathPoint_id, hq]
  have hk := equation_apply_chart hUo hgs (fun z hz => (hzero z hz).1) hξ' hξW'
    (hq.symm ▸ hqU)
  have hv : fderiv ℝ g q (0, v) = 0 := by
    have := hk (1, 0)
    rwa [hξ'1, hG₀] at this
  have hup : fderiv ℝ g q (1, 0) = 0 := by
    have := hk (0, 1)
    rwa [hξ'2, hG₀] at this
  have hsc : ∀ c : ℝ, fderiv ℝ g q (c, 0) = 0 := fun c => by
    rw [show ((c, 0) : ℝ × R3) = c • (1, 0) by simp, map_smul, hup, smul_zero]
  have hsplit : ∀ (c : ℝ) (m : R3), fderiv ℝ g q (c, m) = fderiv ℝ g q (0, m) := fun c m => by
    rw [show ((c, m) : ℝ × R3) = (c, 0) + (0, m) by simp, map_add, hsc, zero_add]
  rw [hG, hsplit] at ha hb
  have hpos := hor W' ξ' hξ' (s, τ (φ r).2) hξW' (hq.symm ▸ hqU) (a.1, 0) (b.1, 0)
    (by rw [hG₀]; exact ha) (by rw [hG₀]; exact hb)
  rw [hξ'1, hξ'2] at hpos
  have hli := chart_independent hξ' hξW'
  rw [hξ'1, hξ'2] at hli
  exact (frameDet_pos_congr (D := fderiv ℝ (g ∘ pathPoint τ) (φ r))
    (by rw [hG, hsplit]; exact hv) (by rw [hG, hsplit]; exact map_zero _)
    hli (by rw [hG, hsplit]; exact ha) (by rw [hG, hsplit]; exact hb)
    (by rw [hG, hsplit]; exact ha) (by rw [hG, hsplit]; exact hb)).1 hpos

/-- A cobordism is the path cobordism of the time rested near the ends. -/
theorem exists_profile :
    ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ τ 1 = 1 ∧ (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, 0 ≤ deriv τ t) ∧
      (∀ t, deriv τ t ≠ 0 ∨ (t < 1 / 2 ∧ τ t = 0) ∨ (1 / 2 < t ∧ τ t = 1)) ∧
      (ofCobordism S).IsRegular 0 ∧ (ofCobordism S).IsRegular 1 ∧
      (ofCobordism S).IsTransversal τ ∧ (ofCobordism S).IsPathCobordism τ S := by
  obtain ⟨ε₀, hε₀, hb⟩ := S.exists_isCollarOn_bottom
  obtain ⟨ε₁, hε₁, ht⟩ := S.exists_isCollarOn_top
  set ε := min (min ε₀ ε₁) (1 / 4)
  have hε : 0 < ε := lt_min (lt_min hε₀ hε₁) (by norm_num)
  have hεq : ε ≤ 1 / 4 := min_le_right _ _
  have hb' : Knot.IsCollarOn S.carrier S.coframe (Iio ε) L.2 :=
    hb.mono (Iio_subset_Iio ((min_le_left _ _).trans (min_le_left _ _)))
  have ht' : Knot.IsCollarOn S.carrier S.coframe (Ioi (1 - ε)) M.2 :=
    ht.mono (Ioi_subset_Ioi (sub_le_sub_left ((min_le_left _ _).trans (min_le_right _ _)) _))
  set δ := ε / 4
  have hδε : δ = ε / 4 := rfl
  have hδ : 0 < δ := by positivity
  have h24 : δ < 2 * δ := by linarith
  set s := Knot.smoothStep δ (2 * δ)
  have hs : ContDiff ℝ ∞ s := Knot.contDiff_smoothStep _ _
  set τ : ℝ → ℝ := fun t => t * s t + (1 - t) * (1 - s (1 - t))
  have hτ : ContDiff ℝ ∞ τ := (contDiff_id.mul hs).add
    ((contDiff_const.sub contDiff_id).mul (contDiff_const.sub (hs.comp
      (contDiff_const.sub contDiff_id))))
  have hlow : ∀ t ≤ 1 - 2 * δ, τ t = t * s t := fun t ht => by
    simp [τ, s, Knot.smoothStep_of_ge h24 (show 2 * δ ≤ 1 - t by linarith)]
  have hhigh : ∀ t, 2 * δ ≤ t → τ t = 1 - (1 - t) * s (1 - t) := fun t ht => by
    simp [τ, s, Knot.smoothStep_of_ge h24 ht]
    ring
  have hzero : ∀ t ≤ δ, τ t = 0 := fun t ht => by
    rw [hlow t (by linarith)]
    simp [s, Knot.smoothStep_of_le h24 ht]
  have hone : ∀ t, 1 - δ ≤ t → τ t = 1 := fun t ht => by
    rw [hhigh t (by linarith)]
    simp [s, Knot.smoothStep_of_le h24 (show 1 - t ≤ δ by linarith)]
  have hspos : ∀ t, δ < t → 0 < s t := fun t ht =>
    Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith))
  have hsd : ∀ t, HasDerivAt s (deriv s t) t := fun t =>
    (hs.differentiable (by simp) t).hasDerivAt
  have hsd0 : ∀ t, 0 ≤ deriv s t := fun t => (Knot.monotone_smoothStep h24).deriv_nonneg
  have hd : ∀ t, δ < t → t < 1 - δ → 0 < deriv τ t := fun t h1 h2 => by
    rcases le_or_gt t (1 / 2) with h | h
    · have he : τ =ᶠ[𝓝 t] fun u => u * s u :=
        eventually_of_mem (Iio_mem_nhds (show t < 1 - 2 * δ by linarith)) fun u hu =>
          hlow u (le_of_lt hu)
      rw [he.deriv_eq, ((hasDerivAt_id' t).fun_mul (hsd t)).deriv, one_mul]
      nlinarith [hspos t h1, hsd0 t]
    · have he : τ =ᶠ[𝓝 t] fun u => 1 - (1 - u) * s (1 - u) :=
        eventually_of_mem (Ioi_mem_nhds (show 2 * δ < t by linarith)) fun u hu =>
          hhigh u (le_of_lt hu)
      have h3 : HasDerivAt (fun u => 1 - (1 - u) * s (1 - u))
          (s (1 - t) + (1 - t) * deriv s (1 - t)) t :=
        ((((hasDerivAt_id' t).const_sub 1).fun_mul
          ((hsd (1 - t)).comp t ((hasDerivAt_id' t).const_sub 1))).const_sub 1).congr_deriv
          (by simp [Function.comp_apply]; ring)
      rw [he.deriv_eq, h3.deriv]
      nlinarith [hspos (1 - t) (by linarith), hsd0 (1 - t)]
  have hmono : Monotone τ := by
    refine monotone_of_deriv_nonneg (hτ.differentiable (by simp)) fun t => ?_
    rcases lt_trichotomy t δ with h | rfl | h
    · have he : τ =ᶠ[𝓝 t] fun _ => 0 :=
        eventually_of_mem (Iio_mem_nhds h) fun u hu => hzero u (le_of_lt hu)
      rw [he.deriv_eq, deriv_const]
    · have : IsLocalMin τ δ := eventually_of_mem (Iio_mem_nhds (show δ < 1 - 2 * δ by linarith))
        fun u hu => by
          rw [hzero δ le_rfl, hlow u (le_of_lt hu)]
          rcases le_or_gt u δ with h | h
          · simp [s, Knot.smoothStep_of_le h24 h]
          · exact mul_nonneg (by linarith) (hspos u h).le
      rw [IsLocalMin.deriv_eq_zero this]
    rcases lt_trichotomy t (1 - δ) with h' | rfl | h'
    · exact (hd t h h').le
    · have : IsLocalMax τ (1 - δ) := eventually_of_mem (Ioi_mem_nhds (show 2 * δ < 1 - δ by linarith))
        fun u hu => by
          show τ u ≤ τ (1 - δ)
          rw [hone (1 - δ) le_rfl, hhigh u (le_of_lt hu)]
          rcases le_or_gt (1 - u) δ with h | h
          · simp [s, Knot.smoothStep_of_le h24 h]
          · nlinarith [hspos (1 - u) h]
      rw [IsLocalMax.deriv_eq_zero this]
    · have he : τ =ᶠ[𝓝 t] fun _ => 1 :=
        eventually_of_mem (Ioi_mem_nhds h') fun u hu => hone u (le_of_lt hu)
      rw [he.deriv_eq, deriv_const]
  have hsplit : ∀ t, deriv τ t ≠ 0 ∨ (t < 1 / 2 ∧ τ t = 0) ∨ (1 / 2 < t ∧ τ t = 1) := fun t => by
    by_cases h1 : t ≤ δ
    · exact Or.inr (Or.inl ⟨by linarith, hzero t h1⟩)
    by_cases h2 : 1 - δ ≤ t
    · exact Or.inr (Or.inr ⟨by linarith, hone t h2⟩)
    exact Or.inl (hd t (lt_of_not_ge h1) (lt_of_not_ge h2)).ne'
  have h0 : τ 0 = 0 := hzero 0 hδ.le
  have h1 : τ 1 = 1 := hone 1 (by linarith)
  have hr : ∀ (I : Set ℝ) (K : SpaceLink), IsOpen I → Knot.IsCollarOn S.carrier S.coframe I K.2 →
      ∀ c ∈ I, (ofCobordism S).IsRegular c := fun I K hI hcol c hc =>
    isRegular_ofCobordism S fun V φ hφ q hq hqc hzero' => by
      obtain ⟨e, he⟩ := Pole.exists_vertical hφ hI hcol hq (hqc.symm ▸ hc)
      have h := DFunLike.congr_fun hzero' e
      rw [show (fun r => (φ r).2) = Prod.snd ∘ φ from rfl,
        fderiv_comp q differentiableAt_snd (hφ.differentiableAt hq)] at h
      simp [fderiv_snd, he] at h
  have hr0 := hr _ L isOpen_Iio hb' 0 hε
  have hr1 := hr _ M isOpen_Ioi ht' 1 (show 1 - ε < 1 by linarith)
  refine ⟨τ, h0, h1, fun t => ?_, fun t => hmono.deriv_nonneg, hsplit, hr0, hr1, ?_, ?_⟩
  · exact ⟨hzero (min t δ) (min_le_right _ _) ▸ hmono (min_le_left _ _),
      hone (max t (1 - δ)) (le_max_right _ _) ▸ hmono (le_max_left _ _)⟩
  · refine isTransversal_of_deriv hτ ⟨δ, hδ, fun t ht => by rw [hzero t ht.le, h0],
      fun t ht => by rw [hone t (le_of_lt ht), h1]⟩ (fun _ => mem_univ _) fun t => ?_
    rcases hsplit t with h | h | h
    · exact Or.inl h
    · exact Or.inr (h.2 ▸ hr0)
    · exact Or.inr (h.2 ▸ hr1)
  · refine isPathCobordism_of_collar S hτ fun t => ?_
    rcases lt_or_ge t (3 * δ) with h | h
    · refine Or.inr ⟨_, L, isOpen_Iio, hb', show t < ε by linarith, ?_⟩
      show τ t < ε
      exact (hmono h.le).trans_lt (by
        rw [hlow _ (by linarith)]
        nlinarith [Knot.smoothStep_le_one δ (2 * δ) (3 * δ), hspos (3 * δ) (by linarith)])
    rcases lt_or_ge (1 - 3 * δ) t with h' | h'
    · refine Or.inr ⟨_, M, isOpen_Ioi, ht', show 1 - ε < t by linarith, ?_⟩
      show 1 - ε < τ t
      exact lt_of_lt_of_le (by
        rw [hhigh _ (by linarith)]
        nlinarith [Knot.smoothStep_le_one δ (2 * δ) (1 - (1 - 3 * δ)),
          hspos (1 - (1 - 3 * δ)) (by linarith)]) (hmono h'.le)
    · refine Or.inl (eventually_of_mem (Ioo_mem_nhds (show 2 * δ < t by linarith)
        (show t < 1 - 2 * δ by linarith)) fun u hu => ?_)
      rw [hlow u hu.2.le]
      simp [s, Knot.smoothStep_of_ge h24 hu.1.le]

end LevelFamily

end Lasagna.GlTwo

end
